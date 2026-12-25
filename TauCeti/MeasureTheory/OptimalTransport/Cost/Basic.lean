/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The transport cost of two measures

Given a cost $`c : X \times Y \to \mathbb{R}\ge0\infty`, the _transport cost_ of $`\mu` and $`\nu`
is the infimum of $`\int^- c(z)\, d\pi(z)` over the couplings $`\pi` of $`\mu` and $`\nu`. This is
the value of the primal Kantorovich problem, and it is the root definition of optimal transport:
every later notion — Wasserstein distance, Kantorovich duality, transport maps — is a statement
about this number or about the plans that attain it.

The definition is made for arbitrary measures on arbitrary measurable spaces, with an
extended-nonnegative cost integrated by {name}`MeasureTheory.lintegral`. Nothing is assumed about
topology, finiteness, or normalisation, and no compactness is built in. An empty feasible set — for
instance measures of different total mass — gives the value $`\infty`, as does a cost that is too
large on every plan; the two are separated by
{forward}`TauCeti.exists_isCoupling_of_transportCost_ne_top`.

## Main definitions

* {forward_lean}`TauCeti.transportCost c μ ν` — the infimum of $`\int^- c(z)\, d\pi(z)` over
  the couplings $`\pi` of $`\mu` and $`\nu`;
* {forward_lean}`TauCeti.IsOptimalCoupling c π μ ν` — the predicate cutting out the optimal plans:
  $`\pi` is a coupling of $`\mu` and $`\nu` whose cost is
  {forward_lean (ns := TauCeti)}`transportCost c μ ν`.

## Main statements

* {forward}`TauCeti.transportCost_le_lintegral` and {forward}`TauCeti.le_transportCost` — the two
  halves of the universal property of the infimum, with {forward}`TauCeti.transportCost_lt_iff` its
  order-theoretic restatement;
* {forward}`TauCeti.transportCost_mono`, {forward}`TauCeti.transportCost_congr`,
  {forward}`TauCeti.transportCost_const`, {forward}`TauCeti.transportCost_const_mul` and
  {forward}`TauCeti.transportCost_add_split` — monotonicity in the cost, invariance under a change
  of cost that is a.e. invisible to every feasible plan, the value of a constant cost, positive
  scaling, and the effect of adding integrable terms depending on one variable each;
* {forward}`TauCeti.transportCost_ne_top_of_bddAbove` — an upper bound on a real cost ensures finite
  transport value for a feasible pair of finite measures;
* {forward}`TauCeti.transportCost_comp_swap`, {forward}`TauCeti.transportCost_comm` and
  {forward}`TauCeti.transportCost_comp_prodMap` — functoriality: exchanging the two factors,
  symmetry for a symmetric cost, and invariance under measurable equivalences of the two factors;
* {forward}`TauCeti.transportCost_dirac_left`, {forward}`TauCeti.transportCost_dirac_right` and
  {forward}`TauCeti.transportCost_dirac_dirac` — the exact value when either marginal is a Dirac
  measure, where the plan is unique;
* {forward}`TauCeti.isOptimalCoupling_iff` — optimality is minimality among feasible plans, so it
  does not depend on the value {forward_lean (ns := TauCeti)}`transportCost c μ ν` being finite,
  with the left and right Dirac lemmas giving the first families of optimal plans;
* {forward}`TauCeti.transportCost_le_lintegral_of_hasLaw` — the Monge-to-Kantorovich inequality: the
  transport cost of $`\mu` and $`\nu` is at most the cost $`\int^- c(x, T(x))\, d\mu(x)` of any
  transport map $`T` from $`\mu` to $`\nu`, with {forward}`TauCeti.isOptimalCoupling_graphPlan_iff`
  its equality case.

## Implementation notes

The infimum is written as an iterated {name}`iInf` over plans and over proofs of
{name}`TauCeti.IsCoupling`, so that it is $`\infty` on an empty feasible set with no case split, and
so that {forward}`TauCeti.transportCost_le_lintegral` is {name}`iInf₂_le`.

Invariance of the transport cost under a change of the cost function needs the two costs to agree
a.e. for _every_ feasible plan, not merely $`\mu \otimes \nu`-a.e.: a coupling can be singular with
respect to the product measure — the diagonal plan of $`\mu` with itself on a diffuse $`\mu` is — so
a $`\mu \otimes \nu`-null set can carry all the mass of some competitor. This is why
{forward}`TauCeti.transportCost_congr` quantifies over plans.

Measurability of the cost is assumed only where it is used, namely in the theorems that move an
integral along a pushforward by a map that is not an equivalence (the Dirac formulas).
Pushing along a measurable equivalence ({forward}`TauCeti.transportCost_comp_swap`,
{forward}`TauCeti.transportCost_comp_prodMap`) and the order-theoretic API need none.

The Monge-to-Kantorovich inequality is a statement about the transport cost, so it is stated
here; the graph plan that witnesses it and the change of variables it uses come from
{module}`TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic`, which is below this module. Its
inequality half needs no measurability of the cost at all, since only one half of the change of
variables, {name}`MeasureTheory.lintegral_map_le`, is used.

This is the nonnegative-cost interface. The parallel signed {name}`EReal` interface for costs
bounded below by an integrable split function is a separate definition family, in
{module -checked}`TauCeti.MeasureTheory.OptimalTransport.Cost.BoundedBelow`.

## References

* C. Villani, _Topics in Optimal Transportation_, Graduate Studies in Mathematics 58, 2003, §1.1.1,
  where "Kantorovich's mass transportation problem consists in minimizing the linear functional
  $`\pi \mapsto \int c \, d\pi`" over the transference plans. Villani takes $`\mu` and $`\nu` to be
  probability measures and $`c` nonnegative measurable; {forward}`TauCeti.transportCost` drops the
  normalisation and reads $`c` into $`\mathbb{R}\ge0\infty`, so an infeasible pair simply gets the
  value $`\infty`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

universe u v w

variable {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
  {c c' : X × Y → ℝ≥0∞} {π σ : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} {T : X → Y}
  {a : ℝ≥0∞}

/-- The transport cost of {lean}`μ` and {lean}`ν` for the cost function {lean}`c`: the infimum of
$`\int^- c(z)\, d\pi(z)` over the couplings $`\pi` of {lean}`μ` and {lean}`ν`. It is $`\infty` when
{lean}`μ` and {lean}`ν` have no coupling at all. -/
def transportCost (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν), ∫⁻ z, c z ∂π

/-- The transport cost as the infimum of the costs of all feasible plans. -/
theorem transportCost_def :
    transportCost c μ ν = ⨅ (π : Measure (X × Y)) (_ : IsCoupling π μ ν), ∫⁻ z, c z ∂π :=
  (rfl)

/-- Every coupling bounds the transport cost from above. -/
theorem transportCost_le_lintegral (hπ : IsCoupling π μ ν) (c : X × Y → ℝ≥0∞) :
    transportCost c μ ν ≤ ∫⁻ z, c z ∂π :=
  iInf₂_le π hπ

/-- A bound valid on every coupling bounds the transport cost from below. -/
theorem le_transportCost (h : ∀ π, IsCoupling π μ ν → a ≤ ∫⁻ z, c z ∂π) :
    a ≤ transportCost c μ ν :=
  le_iInf₂ h

/-- The transport cost is below a threshold exactly when some coupling is. -/
theorem transportCost_lt_iff :
    transportCost c μ ν < a ↔ ∃ π, IsCoupling π μ ν ∧ ∫⁻ z, c z ∂π < a := by
  simp only [transportCost, iInf_lt_iff, exists_prop]

/-- Measures with no coupling — for instance, by {name}`TauCeti.exists_isCoupling_iff`, a finite
measure and a measure of a different total mass — have transport cost $`\infty`. -/
theorem transportCost_eq_top_of_not_exists_isCoupling (h : ¬ ∃ π, IsCoupling π μ ν)
    (c : X × Y → ℝ≥0∞) : transportCost c μ ν = ⊤ :=
  eq_top_iff.2 <| le_transportCost fun π hπ ↦ absurd ⟨π, hπ⟩ h

/-- Measures of different total mass have transport cost $`\infty`. -/
theorem transportCost_eq_top_of_measure_univ_ne (h : μ univ ≠ ν univ)
    (c : X × Y → ℝ≥0∞) : transportCost c μ ν = ⊤ :=
  transportCost_eq_top_of_not_exists_isCoupling (fun ⟨_, hπ⟩ ↦ h hπ.measure_univ_eq) c

/-- A finite transport cost is witnessed by a coupling. The converse fails: a coupling of
infinite cost leaves the transport cost $`\infty`, which is why this is not stated as an
$`\iff` with {name}`TauCeti.transportCost_eq_top_of_not_exists_isCoupling`. -/
theorem exists_isCoupling_of_transportCost_ne_top (h : transportCost c μ ν ≠ ⊤) :
    ∃ π, IsCoupling π μ ν := by
  obtain ⟨π, hπ, -⟩ := transportCost_lt_iff.1 h.lt_top
  exact ⟨π, hπ⟩

/-- A probability measure whose transport cost to {lean}`ν` is finite has a probability measure
{lean}`ν` as target. -/
theorem isProbabilityMeasure_right_of_transportCost_ne_top [IsProbabilityMeasure μ]
    (h : transportCost c μ ν ≠ ⊤) : IsProbabilityMeasure ν :=
  (exists_isCoupling_of_transportCost_ne_top h).choose_spec.isProbabilityMeasure_right

/-- A probability measure that is the target of a finite transport cost has a probability measure
{lean}`μ` as source. -/
theorem isProbabilityMeasure_left_of_transportCost_ne_top [IsProbabilityMeasure ν]
    (h : transportCost c μ ν ≠ ⊤) : IsProbabilityMeasure μ :=
  ⟨by rw [(exists_isCoupling_of_transportCost_ne_top h).choose_spec.measure_univ_eq, measure_univ]⟩

/-- The transport cost is monotone in the cost function. -/
@[gcongr]
theorem transportCost_mono (h : c ≤ c') : transportCost c μ ν ≤ transportCost c' μ ν :=
  iInf₂_mono fun _ _ ↦ lintegral_mono h

/-- Two costs that agree almost everywhere for every feasible plan have the same transport cost.
Agreeing {lean}`μ.prod ν`-almost everywhere is _not_ enough: a coupling may be singular with respect
to the product measure. -/
theorem transportCost_congr (h : ∀ π, IsCoupling π μ ν → c =ᵐ[π] c') :
    transportCost c μ ν = transportCost c' μ ν :=
  le_antisymm (iInf₂_mono fun π hπ ↦ (lintegral_congr_ae (h π hπ)).le)
    (iInf₂_mono fun π hπ ↦ (lintegral_congr_ae (h π hπ)).ge)

section Const

/-- A constant cost has transport cost that constant times the total mass, as soon as some
coupling exists. -/
theorem transportCost_const (h : ∃ π, IsCoupling π μ ν) (a : ℝ≥0∞) :
    transportCost (fun _ ↦ a) μ ν = a * μ univ := by
  obtain ⟨π₀, hπ₀⟩ := h
  refine le_antisymm ?_ (le_transportCost fun π hπ ↦ ?_)
  · calc transportCost (fun _ ↦ a) μ ν ≤ ∫⁻ _, a ∂π₀ := transportCost_le_lintegral hπ₀ _
      _ = a * μ univ := by rw [lintegral_const, hπ₀.measure_univ_left]
  · rw [lintegral_const, hπ.measure_univ_left]

/-- For a feasible pair of measures with finite first marginal, a real cost bounded above
has finite transport value after applying {name}`ENNReal.ofReal`. -/
theorem transportCost_ne_top_of_bddAbove [IsFiniteMeasure μ] {c : X × Y → ℝ}
    (hπ : ∃ π, IsCoupling π μ ν) (hc : BddAbove (range c)) :
    transportCost (fun z ↦ ENNReal.ofReal (c z)) μ ν ≠ ∞ := by
  obtain ⟨M, hM⟩ := hc
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M * μ univ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)) ?_
  rw [← transportCost_const hπ]
  exact transportCost_mono fun z ↦ ENNReal.ofReal_le_ofReal (hM (mem_range_self z))

/-- The zero cost has zero transport cost, as soon as some coupling exists. Feasibility is needed:
with no coupling the value is $`\infty`. This is also why {forward}`TauCeti.transportCost_const_mul`
excludes the scalar $`0`, for which its right-hand side would read $`0 \cdot \infty = 0`. -/
theorem transportCost_zero (h : ∃ π, IsCoupling π μ ν) :
    transportCost (fun _ ↦ (0 : ℝ≥0∞)) μ ν = 0 := by
  rw [transportCost_const h, zero_mul]

/-- Scaling the cost by a nonzero finite constant scales the transport cost. -/
theorem transportCost_const_mul (ha₀ : a ≠ 0) (ha : a ≠ ⊤) :
    transportCost (fun z ↦ a * c z) μ ν = a * transportCost c μ ν := by
  simp only [transportCost, lintegral_const_mul' _ _ ha, ← ENNReal.mul_iInf_of_ne ha₀ ha]

end Const

section Split

variable {f : X → ℝ≥0∞} {g : Y → ℝ≥0∞}

/-- The cost of a fixed plan splits off the terms depending on one variable each: those
contribute the two marginal integrals, which do not depend on the plan. -/
theorem IsCoupling.lintegral_add_split (hπ : IsCoupling π μ ν) (hf : Measurable f)
    (hg : Measurable g) (c : X × Y → ℝ≥0∞) :
    ∫⁻ z, (c z + f z.1 + g z.2) ∂π = ∫⁻ z, c z ∂π + ∫⁻ x, f x ∂μ + ∫⁻ y, g y ∂ν := by
  have hf' : Measurable fun z : X × Y ↦ f z.1 := hf.comp measurable_fst
  have hg' : Measurable fun z : X × Y ↦ g z.2 := hg.comp measurable_snd
  have hfst : ∫⁻ z, f z.1 ∂π = ∫⁻ x, f x ∂μ := by
    rw [← hπ.fst_eq]
    exact (lintegral_map hf measurable_fst).symm
  have hsnd : ∫⁻ z, g z.2 ∂π = ∫⁻ y, g y ∂ν := by
    rw [← hπ.snd_eq]
    exact (lintegral_map hg measurable_snd).symm
  rw [lintegral_add_right _ hg', lintegral_add_right _ hf', hfst, hsnd]

/-- Adding to the cost a term in the first variable and a term in the second shifts the
transport cost by the two marginal integrals. Both sides are $`\infty` when there is no coupling, so
no feasibility hypothesis is needed. -/
theorem transportCost_add_split (hf : Measurable f) (hg : Measurable g) :
    transportCost (fun z ↦ c z + f z.1 + g z.2) μ ν
      = transportCost c μ ν + ∫⁻ x, f x ∂μ + ∫⁻ y, g y ∂ν := by
  simp only [transportCost, ENNReal.iInf_add]
  exact iInf_congr fun π ↦ iInf_congr fun hπ ↦ hπ.lintegral_add_split hf hg c

end Split

section Functoriality

/-- The transport cost is unchanged by exchanging the two factors, the cost being transported
along the same exchange. -/
theorem transportCost_comp_swap (μ : Measure X) (ν : Measure Y) :
    transportCost (fun z ↦ c z.swap) ν μ = transportCost c μ ν := by
  refine le_antisymm (le_transportCost fun π hπ ↦ ?_) (le_transportCost fun σ hσ ↦ ?_)
  · calc transportCost (fun z ↦ c z.swap) ν μ ≤ ∫⁻ w, c w.swap ∂π.map Prod.swap :=
        transportCost_le_lintegral hπ.swap _
      _ = ∫⁻ z, c z ∂π :=
        lintegral_map_equiv (μ := π) (fun w : Y × X ↦ c w.swap) MeasurableEquiv.prodComm
  · calc transportCost c μ ν ≤ ∫⁻ z, c z ∂σ.map Prod.swap :=
        transportCost_le_lintegral hσ.swap _
      _ = ∫⁻ w, c w.swap ∂σ := lintegral_map_equiv c MeasurableEquiv.prodComm

/-- A symmetric cost gives a symmetric transport cost. -/
theorem transportCost_comm {c : X × X → ℝ≥0∞}
    (hsymm : ∀ x y, c (x, y) = c (y, x)) (μ ν : Measure X) :
    transportCost c μ ν = transportCost c ν μ := by
  have h : (fun z : X × X ↦ c z.swap) = c := funext fun z ↦ hsymm z.2 z.1
  rw [← transportCost_comp_swap μ ν, h]

/-- The transport cost is invariant under measurable equivalences of the two factors: pushing
the marginals forward and transporting the cost back gives the same value. -/
theorem transportCost_comp_prodMap (e : X ≃ᵐ X') (f : Y ≃ᵐ Y') {c : X' × Y' → ℝ≥0∞}
    (μ : Measure X) (ν : Measure Y) :
    transportCost (fun z ↦ c (e z.1, f z.2)) μ ν = transportCost c (μ.map e) (ν.map f) := by
  have key (π : Measure (X × Y)) :
      ∫⁻ w, c w ∂π.map (Prod.map e f) = ∫⁻ z, c (e z.1, f z.2) ∂π :=
    lintegral_map_equiv c (e.prodCongr f)
  refine le_antisymm (le_transportCost fun σ hσ ↦ ?_) (le_transportCost fun π hπ ↦ ?_)
  · have hmap : (σ.map (Prod.map e.symm f.symm)).map (Prod.map e f) = σ :=
      MeasurableEquiv.map_map_symm (ν := σ) (e.prodCongr f)
    have hπ : IsCoupling (σ.map (Prod.map e.symm f.symm)) μ ν :=
      (isCoupling_map_prodMap_iff e f).1 (by rw [hmap]; exact hσ)
    calc transportCost (fun z ↦ c (e z.1, f z.2)) μ ν
        ≤ ∫⁻ z, c (e z.1, f z.2) ∂σ.map (Prod.map e.symm f.symm) :=
          transportCost_le_lintegral hπ _
      _ = ∫⁻ w, c w ∂σ := by rw [← key, hmap]
  · calc transportCost c (μ.map e) (ν.map f) ≤ ∫⁻ w, c w ∂π.map (Prod.map e f) :=
        transportCost_le_lintegral (hπ.map e.measurable f.measurable) _
      _ = ∫⁻ z, c (e z.1, f z.2) ∂π := key π

end Functoriality

section Dirac

/-- A Dirac source has exactly one coupling with each probability target, so its transport cost
is an integral against the target. -/
theorem transportCost_dirac_left [IsProbabilityMeasure ν] (hc : Measurable c) (x : X) :
    transportCost c (Measure.dirac x) ν = ∫⁻ y, c (x, y) ∂ν := by
  refine le_antisymm ?_ (le_transportCost fun π hπ ↦ ?_)
  · calc transportCost c (Measure.dirac x) ν ≤ ∫⁻ z, c z ∂ν.map (Prod.mk x) :=
        transportCost_le_lintegral (isCoupling_map_prodMk x ν) _
      _ = ∫⁻ y, c (x, y) ∂ν := lintegral_map hc measurable_prodMk_left
  · rw [hπ.eq_map_prodMk, lintegral_map hc measurable_prodMk_left]

/-- A Dirac target has exactly one coupling with each probability source, so its transport cost
is an integral against the source. -/
theorem transportCost_dirac_right [IsProbabilityMeasure μ] (hc : Measurable c) (y : Y) :
    transportCost c μ (Measure.dirac y) = ∫⁻ x, c (x, y) ∂μ := by
  rw [← transportCost_comp_swap μ (Measure.dirac y)]
  exact transportCost_dirac_left (hc.comp measurable_swap) y

/-- Two Dirac measures have exactly one coupling, so their transport cost is the value of the
cost at the pair. -/
theorem transportCost_dirac_dirac (hc : Measurable c) (x : X) (y : Y) :
    transportCost c (Measure.dirac x) (Measure.dirac y) = c (x, y) := by
  have hcx : Measurable fun y : Y ↦ c (x, y) := hc.comp measurable_prodMk_left
  rw [transportCost_dirac_left hc x, lintegral_dirac' _ hcx]

end Dirac

/-- {lean}`IsOptimalCoupling c π μ ν` says that the plan {lean}`π` solves the primal transport
problem: it couples {lean}`μ` and {lean}`ν`, and its cost is the transport cost of the pair. The
optimal plans are the set cut out by this predicate. -/
structure IsOptimalCoupling (c : X × Y → ℝ≥0∞) (π : Measure (X × Y)) (μ : Measure X)
    (ν : Measure Y) : Prop extends IsCoupling π μ ν where
  /-- An optimal coupling attains the transport cost. -/
  lintegral_eq : ∫⁻ z, c z ∂π = transportCost c μ ν

namespace IsOptimalCoupling

/-- An optimal coupling costs no more than any other coupling of the same pair. -/
theorem lintegral_le (h : IsOptimalCoupling c π μ ν) (hσ : IsCoupling σ μ ν) :
    ∫⁻ z, c z ∂π ≤ ∫⁻ z, c z ∂σ :=
  h.lintegral_eq.trans_le (transportCost_le_lintegral hσ c)

/-- Pushing an optimal coupling forward along measurable equivalences gives an optimal coupling
for the pushed-forward marginals and the transported cost. -/
protected theorem map (e : X ≃ᵐ X') (f : Y ≃ᵐ Y') {c : X' × Y' → ℝ≥0∞}
    (h : IsOptimalCoupling (fun z ↦ c (e z.1, f z.2)) π μ ν) :
    IsOptimalCoupling c (π.map (Prod.map e f)) (μ.map e) (ν.map f) where
  toIsCoupling := h.toIsCoupling.map e.measurable f.measurable
  lintegral_eq := by
    -- `rw [lintegral_map_equiv]` cannot see that `Prod.map e f` is the coercion of the measurable
    -- equivalence `e.prodCongr f`; the two agree by definition, so `show` states the rewrite
    -- with `Prod.map e f` and proves it by `lintegral_map_equiv` at `e.prodCongr f`.
    rw [show ∫⁻ z, c z ∂π.map (Prod.map e f) = ∫⁻ z, c (e z.1, f z.2) ∂π from
      lintegral_map_equiv c (e.prodCongr f), ← transportCost_comp_prodMap e f μ ν]
    exact h.lintegral_eq

/-- Exchanging the two coordinates of an optimal coupling gives an optimal coupling for the
exchanged cost. -/
protected theorem swap (h : IsOptimalCoupling c π μ ν) :
    IsOptimalCoupling (fun z ↦ c z.swap) (π.map Prod.swap) ν μ where
  toIsCoupling := h.toIsCoupling.swap
  lintegral_eq := by
    -- As for `map`: `Prod.swap` is, by definition, the coercion of `MeasurableEquiv.prodComm`,
    -- which is the form `lintegral_map_equiv` needs; `show` states the rewrite with `Prod.swap`.
    rw [show ∫⁻ z, c z.swap ∂π.map Prod.swap = ∫⁻ z, c z ∂π from
      lintegral_map_equiv (μ := π) (fun z : Y × X ↦ c z.swap) MeasurableEquiv.prodComm,
      transportCost_comp_swap μ ν]
    exact h.lintegral_eq

/-- A convex combination of optimal plans is optimal for the same marginals and cost. The cost need
not be measurable, and the optimal value may be infinite. The weights may lie in any semiring acting
on measures through $`\mathbb{R}\ge0\infty`, such as $`\mathbb{R}\ge0` or $`\mathbb{R}\ge0\infty`.
-/
theorem smul_add_smul (hπ : IsOptimalCoupling c π μ ν) {σ : Measure (X × Y)}
    (hσ : IsOptimalCoupling c σ μ ν) {R : Type*} [Semiring R] [Module R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] {a b : R} (hab : a + b = 1) :
    IsOptimalCoupling c (a • π + b • σ) μ ν where
  toIsCoupling := hπ.toIsCoupling.smul_add_smul hσ.toIsCoupling hab
  lintegral_eq := by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      hπ.lintegral_eq, hσ.lintegral_eq, ← add_smul, hab, one_smul]

end IsOptimalCoupling

/-- Optimality is minimality among the feasible plans. This form of the definition avoids the
value {lean}`transportCost c μ ν`, so it is the one to check when that value may be $`\infty`. -/
theorem isOptimalCoupling_iff :
    IsOptimalCoupling c π μ ν ↔
      IsCoupling π μ ν ∧ ∀ σ, IsCoupling σ μ ν → ∫⁻ z, c z ∂π ≤ ∫⁻ z, c z ∂σ :=
  ⟨fun h ↦ ⟨h.toIsCoupling, fun _ hσ ↦ h.lintegral_le hσ⟩, fun ⟨hπ, h⟩ ↦
    ⟨hπ, le_antisymm (le_transportCost h) (transportCost_le_lintegral hπ c)⟩⟩

/-- Scaling a cost by a finite nonnegative constant preserves optimality, including when the
constant is zero or the optimal cost is infinite. No measurability of the cost is required. -/
protected theorem IsOptimalCoupling.const_mul (h : IsOptimalCoupling c π μ ν)
    {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    IsOptimalCoupling (fun z ↦ a * c z) π μ ν := by
  refine isOptimalCoupling_iff.2 ⟨h.toIsCoupling, fun σ hσ ↦ ?_⟩
  rw [lintegral_const_mul' a c ha, lintegral_const_mul' a c ha]
  exact mul_le_mul_of_nonneg_left (h.lintegral_le hσ) (by positivity)

/-- Every coupling out of a Dirac measure is optimal, because there is only one. No measurability
of the cost is needed. -/
theorem IsCoupling.isOptimalCoupling_dirac_left
    {x : X} (hπ : IsCoupling π (Measure.dirac x) ν) :
    IsOptimalCoupling c π (Measure.dirac x) ν :=
  isOptimalCoupling_iff.2 ⟨hπ, fun _ hσ ↦ by rw [hπ.eq_map_prodMk, hσ.eq_map_prodMk]⟩

/-- Every coupling into a Dirac measure is optimal, because there is only one. No measurability
of the cost is needed. -/
theorem IsCoupling.isOptimalCoupling_dirac_right
    {y : Y} (hπ : IsCoupling π μ (Measure.dirac y)) :
    IsOptimalCoupling c π μ (Measure.dirac y) := by
  have hπ' : IsOptimalCoupling (fun z : Y × X ↦ c z.swap) (π.map Prod.swap)
      (Measure.dirac y) μ :=
    hπ.swap.isOptimalCoupling_dirac_left
  have hπ'' := hπ'.swap
  have hmap : (π.map Prod.swap).map Prod.swap = π :=
    MeasurableEquiv.map_map_symm (ν := π) MeasurableEquiv.prodComm
  rw [hmap] at hπ''
  simpa [Function.comp_def] using hπ''

section Monge

/-- *The Monge problem dominates the Kantorovich problem*: the transport cost of {lean}`μ` and
{lean}`ν` is at most the cost of any transport map from {lean}`μ` to {lean}`ν`, that is, of any map
whose graph plan {name}`TauCeti.graphPlan` is a coupling of the two. Only one half of the change of
variables is needed, {name}`MeasureTheory.lintegral_map_le`, so the cost needs no measurability. -/
theorem transportCost_le_lintegral_of_hasLaw (hT : HasLaw T ν μ) (c : X × Y → ℝ≥0∞) :
    transportCost c μ ν ≤ ∫⁻ x, c (x, T x) ∂μ := by
  refine (transportCost_le_lintegral (isCoupling_graphPlan hT) c).trans ?_
  rw [graphPlan_def]
  exact lintegral_map_le _ (aemeasurable_id.prodMk hT.aemeasurable)

/-- The graph plan of a transport map is an optimal plan exactly when the transport cost equals
the cost of the map: the equality case of {name}`TauCeti.transportCost_le_lintegral_of_hasLaw`. -/
theorem isOptimalCoupling_graphPlan_iff (hT : HasLaw T ν μ)
    (hc : AEMeasurable c (graphPlan T μ)) :
    IsOptimalCoupling c (graphPlan T μ) μ ν ↔ transportCost c μ ν = ∫⁻ x, c (x, T x) ∂μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨isCoupling_graphPlan hT, ?_⟩⟩
  · rw [← h.lintegral_eq, lintegral_graphPlan hT.aemeasurable hc]
  · rw [lintegral_graphPlan hT.aemeasurable hc, h]

end Monge

end TauCeti
