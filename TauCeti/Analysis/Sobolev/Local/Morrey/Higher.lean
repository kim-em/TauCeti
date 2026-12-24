/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Morrey
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Planar
import TauCeti.Analysis.Sobolev.Local.Wkp
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Lp.FiniteDimensional
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher-order Morrey embedding for local Sobolev maps on planar domains

Let $`\Omega \subseteq \mathbb{C}` be open, let $`F` be a finite-dimensional real normed space, let
$`2 < p \le \infty` and let $`k \ge 0`. This file proves that a map
$`u \in W^{k+1,p}_{\mathrm{loc}}(\Omega, F)`, in the sense of
$`\operatorname{MemWkpLoc}(p, \Omega, k + 1)`, agrees almost everywhere on $`\Omega` with a map $`g`
of class $`C^k` on $`\Omega`, whose first derivative is a weak derivative of $`u` (for $`k \ge 1`)
and whose $`k`-th derivative lies in $`W^{1,p}_{\mathrm{loc}}` and is Hölder continuous with
exponent $`\alpha = 1 - 2 / p` on compact subsets of $`\Omega`, with the local bound

$`\|D^kg(x) - D^kg(y)\| \le C \|D(D^kg)\|_{L^p(B(x, 2|x - y|))} |x - y|^{\alpha}`
whenever $`\operatorname{closedBall}(x, 2|x - y|) \subseteq \Omega`.

Here $`D^kg = \operatorname{iteratedFDeriv}(\mathbb{R}, k, g)` and $`D(D^kg)` is any weak derivative
of it on $`\Omega`. The constant $`C` depends only on $`p`, $`k` and $`F`. Equivalently,
$`W^{k,p}_{\mathrm{loc}}` maps have $`C^{k-1, 1-2/p}` representatives for $`k \ge 1`.

## Proof

The order-one case is {name}`TauCeti.MemWkpLoc.continuousOn_preciseRepresentative` together with the
local Morrey inequality {name}`TauCeti.MemWkpLoc.exists_dist_preciseRepresentative_le`. Higher
orders follow by induction on $`k`: a weak derivative of $`u \in W^{k+2,p}_{\mathrm{loc}}` lies in
$`W^{k+1,p}_{\mathrm{loc}}`, so it has a $`C^k` representative by induction, and a function whose
weak derivative is $`C^k` has a $`C^{k+1}` representative
({name}`TauCeti.HasWeakFDerivOn.exists_contDiffOn_succ_ae_eq`).

For the Hölder bound, the classical derivative of a $`C^1` representative $`g` of $`u` is a weak
derivative of $`u` lying in the preceding local Sobolev class
({name}`TauCeti.MemWkpLoc.hasWeakFDerivOn_fderiv_of_contDiffOn`), so by induction
$`\operatorname{iteratedFDeriv}(\mathbb{R}, k, g)` lies in $`W^{1,p}_{\mathrm{loc}}`
({name}`TauCeti.MemWkpLoc.iteratedFDeriv_of_contDiffOn`). The order-one estimates then apply to it.
These two derivative results hold for every $`p` and live in
{module}`TauCeti.Analysis.Sobolev.Local.Basic`. The finite-dimensionality of the space of
$`k`-multilinear maps needed by the order-one estimates is
{name}`ContinuousMultilinearMap.instModuleFinite`.

## Main declarations

* {forward}`TauCeti.MemWkpLoc.exists_contDiffOn_ae_eq`: $`W^{k+1,p}_{\mathrm{loc}} \subseteq C^k`
  for $`p > 2`, and {forward}`TauCeti.MemWkpLoc.contDiffOn_of_continuousOn`: every continuous
  representative is $`C^k`.
* {forward}`TauCeti.MemWkpLoc.memLpLoc_top`:
  $`W^{1,p}_{\mathrm{loc}} \subseteq L^{\infty}_{\mathrm{loc}}` for $`p > 2`.
* {forward}`TauCeti.MemWkpLoc.exists_dist_iteratedFDeriv_le`: the local Morrey inequality for the
  top derivative.
* {forward}`TauCeti.MemWkpLoc.exists_holderOnWith_iteratedFDeriv_of_isCompact`: Hölder continuity of
  the top derivative on compact subsets of $`\Omega`.
* {forward}`TauCeti.MemWkpLoc.exists_contDiffOn_holderOnWith_iteratedFDeriv_ball`: for real-valued
  maps and $`2 < p < \infty`, the local $`C^{j,1-2/p}` bound on a disc whose closure lies in
  $`\Omega`, by the norm in $`W^{j+1,p}` of the disc.
* {forward}`TauCeti.MemWkpLoc.exists_contDiffOn_holderOnWith_iteratedFDeriv_ball_basis`: the same
  bound for values in a finite-dimensional space, by the norms in $`W^{j+1,p}` of the disc of the
  coordinates in a finite basis.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix B.1 (Morrey's embedding for local Sobolev spaces).
* L. C. Evans, _Partial Differential Equations_, §5.6.2, Theorem 5 and §5.6.3.
-/

public section

noncomputable section

open Metric Set MeasureTheory Module TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {Ω : Opens ℂ}
  {k : ℕ} {u g : ℂ → F}

/-! ### Morrey's embedding at higher order -/

variable [FiniteDimensional ℝ F]

/-- *Morrey's embedding $`W^{k+1,p}_{\mathrm{loc}} \subseteq C^k` for $`p > 2`.* A map
{lean}`MemWkpLoc p Ω (k + 1) u` agrees almost everywhere on {lean}`Ω` with a map $`g` that is $`C^k`
on {lean}`Ω`. For $`k \ge 1` the classical derivative of $`g` is a weak derivative of {lean}`u`
({name}`TauCeti.MemWkpLoc.hasWeakFDerivOn_fderiv_of_contDiffOn`), and the {lean}`k`-th derivative of
$`g` is Hölder continuous with exponent $`1 - 2 / p` on compact subsets of {lean}`Ω`
({forward}`TauCeti.MemWkpLoc.exists_holderOnWith_iteratedFDeriv_of_isCompact`). -/
theorem MemWkpLoc.exists_contDiffOn_ae_eq (hp : 2 < p) (hu : MemWkpLoc p Ω (k + 1) u) :
    ∃ g : ℂ → F, ContDiffOn ℝ k g Ω ∧ u =ᵐ[volume.restrict Ω] g := by
  induction k generalizing F with
  | zero =>
    refine ⟨preciseRepresentative volume u, ?_, ?_⟩
    · simpa using hu.continuousOn_preciseRepresentative hp
    · exact hu.memLpLoc.ae_eq_preciseRepresentative (one_le_two.trans hp.le)
  | succ k ih =>
    obtain ⟨D, hD, hDk⟩ := hu.exists_weakFDeriv_of_isOpen
    obtain ⟨h, hh, hDh⟩ := ih hDk
    obtain ⟨g, hg, hug, -⟩ := (hD.congr_ae_deriv hDh).exists_contDiffOn_succ_ae_eq (n := k) hh
    exact ⟨g, by exact_mod_cast hg, hug⟩

/-- *Continuous representatives are $`C^k`.* For $`p > 2`, every representative of
{lean}`MemWkpLoc p Ω (k + 1) u` that is continuous on {lean}`Ω` is $`C^k` on {lean}`Ω`: it agrees on
{lean}`Ω` with the $`C^k` representative of {name}`TauCeti.MemWkpLoc.exists_contDiffOn_ae_eq`. -/
theorem MemWkpLoc.contDiffOn_of_continuousOn (hp : 2 < p) (hu : MemWkpLoc p Ω (k + 1) u)
    (hg : ContinuousOn g Ω) (hug : u =ᵐ[volume.restrict Ω] g) : ContDiffOn ℝ k g Ω := by
  obtain ⟨g', hg', hug'⟩ := hu.exists_contDiffOn_ae_eq hp
  exact hg'.congr (Measure.eqOn_open_of_ae_eq (hug.symm.trans hug') Ω.isOpen hg hg'.continuousOn)

/-- *$`W^{1,p}_{\mathrm{loc}}` is locally bounded for $`p > 2`.* A map {lean}`MemWkpLoc p Ω 1 u`
agrees almost everywhere on {lean}`Ω` with a continuous map, by Morrey's embedding, so it is locally
$`L^{\infty}` on {lean}`Ω`. -/
theorem MemWkpLoc.memLpLoc_top (hp : 2 < p) (hu : MemWkpLoc p Ω 1 u) : MemLpLoc ⊤ Ω u := by
  obtain ⟨g, hg, hug⟩ := (hu : MemWkpLoc p Ω (0 + 1) u).exists_contDiffOn_ae_eq hp
  exact hg.continuousOn.memLpLoc.congr_ae hug.symm

/-- The {lean}`k`-th derivative of a $`C^k` representative of {lean}`MemWkpLoc p Ω (k + 1) u` lies
in $`\operatorname{MemWkpLoc}(p, \Omega, 1)`, is continuous on {lean}`Ω`, and therefore equals its
precise representative there. -/
private theorem iteratedFDeriv_memWkpLoc_one_and_eqOn (hu : MemWkpLoc p Ω (k + 1) u)
    (hg : ContDiffOn ℝ k g Ω) (hug : u =ᵐ[volume.restrict Ω] g) :
    MemWkpLoc p Ω 1 (iteratedFDeriv ℝ k g) ∧
      EqOn (preciseRepresentative volume (iteratedFDeriv ℝ k g)) (iteratedFDeriv ℝ k g) Ω := by
  have h1 := hu.iteratedFDeriv_of_contDiffOn (by rw [Opens.interior_coe])
    (by rwa [Opens.interior_coe]) hug
  have hcont : ContinuousOn (iteratedFDeriv ℝ k g) Ω :=
    ContinuousOn.continuousOn_iteratedFDeriv hg Ω.isOpen le_rfl
  exact ⟨h1, eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    (hcont.locallyIntegrableOn Ω.isOpen.measurableSet) (Filter.EventuallyEq.refl _ _) hcont⟩

/-- *The local Morrey inequality at higher order.* Let $`2 < p \le \infty`, $`\alpha = 1 - 2 / p`
and $`k \ge 0`. There is a constant $`C > 0`, depending only on {lean}`p`, {lean}`k` and {lean}`F`,
such that the following holds. Let $`u \in \operatorname{MemWkpLoc}(p, \Omega, k + 1)`, let $`g` be
$`C^k` on $`\Omega` and equal to $`u` almost everywhere on $`\Omega`, and let $`E` be a weak
derivative of $`D^kg = \operatorname{iteratedFDeriv}(\mathbb{R}, k, g)` on $`\Omega`, which exists
since $`D^kg \in \operatorname{MemWkpLoc}(p, \Omega, 1)`
({name}`TauCeti.MemWkpLoc.iteratedFDeriv_of_contDiffOn`). If
$`\operatorname{closedBall}(x, 2 |x - y|) \subseteq \Omega`, then

$`\|D^kg(x) - D^kg(y)\| \le C \|E\|_{L^p(B(x, 2 |x - y|))} |x - y|^{\alpha}`. -/
theorem MemWkpLoc.exists_dist_iteratedFDeriv_le (hp : 2 < p) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens ℂ} {u g : ℂ → F}
      {E : ℂ → ℂ →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ) F},
      MemWkpLoc p Ω (k + 1) u → ContDiffOn ℝ k g Ω → u =ᵐ[volume.restrict Ω] g →
      HasWeakFDerivOn volume Ω (iteratedFDeriv ℝ k g) E →
      ∀ {x y : ℂ}, closedBall x (2 * dist x y) ⊆ Ω →
        dist (iteratedFDeriv ℝ k g x) (iteratedFDeriv ℝ k g y) ≤
          C * (eLpNorm E p (volume.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  obtain ⟨C, hC, hdist⟩ := MemWkpLoc.exists_dist_preciseRepresentative_le
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ) F) hp
  refine ⟨C, hC, fun {Ω u g E} hu hg hug hE x y hxy => ?_⟩
  obtain ⟨h1, heq⟩ := iteratedFDeriv_memWkpLoc_one_and_eqOn hu hg hug
  have hx : x ∈ (Ω : Set ℂ) := hxy (mem_closedBall_self (by positivity))
  have hy : y ∈ (Ω : Set ℂ) := hxy (by
    rw [mem_closedBall, dist_comm]
    linarith [dist_nonneg (x := x) (y := y)])
  rw [← heq hx, ← heq hy]
  exact hdist h1 hE hxy

/-- *Morrey's embedding at higher order on compact sets.* If $`2 < p \le \infty`, {lean}`g` is
$`C^k` on {lean}`Ω` and agrees almost everywhere on {lean}`Ω` with {lean}`MemWkpLoc p Ω (k + 1) u`,
then {lean}`iteratedFDeriv ℝ k g` is Hölder continuous with exponent $`1 - 2 / p` on every compact
subset of {lean}`Ω`: {lean}`g` is a $`C^{k, 1 - 2/p}` representative of {lean}`u`. -/
theorem MemWkpLoc.exists_holderOnWith_iteratedFDeriv_of_isCompact (hp : 2 < p)
    (hu : MemWkpLoc p Ω (k + 1) u) (hg : ContDiffOn ℝ k g Ω) (hug : u =ᵐ[volume.restrict Ω] g)
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - 2 / p).toNNReal (iteratedFDeriv ℝ k g) K := by
  obtain ⟨h1, heq⟩ := iteratedFDeriv_memWkpLoc_one_and_eqOn hu hg hug
  obtain ⟨C, hC⟩ := h1.exists_holderOnWith_preciseRepresentative_of_isCompact hp hK hKΩ
  refine ⟨C, fun x hx y hy => ?_⟩
  rw [← heq (hKΩ hx), ← heq (hKΩ hy)]
  exact hC x hx y hy

/-- *Local $`C^{j,1-2/q}` bounds on a disc.* For $`2 < q < \infty`, a centre {lean}`c` and a radius
{lean}`s` there is a constant $`K` such that, for every open $`\Omega` containing the closure of
{lean}`ball c s`, every real $`u \in \operatorname{MemWkpLoc}(q, \Omega, j + 1)` is represented on
{lean}`ball c s` by some $`v \in W^{j+1,q}(\operatorname{ball}(c, s))` and agrees almost everywhere
there with a map $`g` that is $`C^j` on {lean}`ball c s`, whose derivatives of order $`i \le j` are
bounded by $`K \|v\|` and Hölder of exponent $`1 - 2 / q` with constant $`K \|v\|` on
{lean}`ball c s`. -/
theorem MemWkpLoc.exists_contDiffOn_holderOnWith_iteratedFDeriv_ball {q : ℝ≥0}
    [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (c : ℂ) (s : ℝ) (j : ℕ) :
    ∃ K : ℝ≥0, ∀ {Ω : Opens ℂ} (u : ℂ → ℝ), closure (ball c s) ⊆ Ω →
      MemWkpLoc q Ω (j + 1) u →
      ∃ v : Wkp volume (⟨ball c s, isOpen_ball⟩ : Opens ℂ) q (j + 1),
        Wkp.value (j + 1) v =ᵐ[volume.restrict (ball c s)] u ∧
        ∃ g : ℂ → ℝ, ContDiffOn ℝ j g (ball c s) ∧ u =ᵐ[volume.restrict (ball c s)] g ∧
          ∀ i ≤ j, (∀ z ∈ ball c s, ‖iteratedFDeriv ℝ i g z‖ ≤ K * ‖v‖) ∧
            HolderOnWith (K * ‖v‖₊) (1 - 2 / q) (iteratedFDeriv ℝ i g) (ball c s) := by
  obtain ⟨K, hK⟩ := Wkp.exists_contDiffOn_holderOnWith_iteratedFDeriv_complexBall c s hq j
  refine ⟨K, fun u hsub hu => ?_⟩
  obtain ⟨v, hv⟩ := hu.exists_wkp (W := ⟨ball c s, isOpen_ball⟩)
    ((isCompact_closedBall c s).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    hsub
  obtain ⟨g, hg, hvg, hb⟩ := hK v
  exact ⟨v, hv, g, hg, hv.symm.trans hvg, hb⟩


/-- *Local $`C^{j,1-2/q}` bounds on a disc, for finite-dimensional values.* For $`2 < q < \infty`, a
finite basis {lean}`b` of {lean}`F`, a centre {lean}`c` and a radius {lean}`s` there is a constant
$`K` such that, for every open $`\Omega` containing the closure of {lean}`ball c s`, every
$`u \in \operatorname{MemWkpLoc}(q, \Omega, j + 1)` with values in {lean}`F` has coordinates in
{lean}`b` represented on {lean}`ball c s` by elements $`v(l)` of
$`W^{j+1,q}(\operatorname{ball}(c, s))`, and agrees almost everywhere on {lean}`ball c s` with a map
$`g` that is $`C^j` on {lean}`ball c s`, whose derivatives of order $`i \le j` are bounded by
$`K \sum_l \|v(l)\|` and Hölder of exponent $`1 - 2 / q` with constant $`K \sum_l \|v(l)\|` on
{lean}`ball c s`. This is
{name}`TauCeti.MemWkpLoc.exists_contDiffOn_holderOnWith_iteratedFDeriv_ball` applied to each
coordinate. -/
theorem MemWkpLoc.exists_contDiffOn_holderOnWith_iteratedFDeriv_ball_basis {q : ℝ≥0}
    [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) {ι : Type*} [Fintype ι] (b : Basis ι ℝ F) (c : ℂ)
    (s : ℝ) (j : ℕ) :
    ∃ K : ℝ≥0, ∀ {Ω : Opens ℂ} (u : ℂ → F), closure (ball c s) ⊆ Ω →
      MemWkpLoc q Ω (j + 1) u →
      ∃ v : ι → Wkp volume (⟨ball c s, isOpen_ball⟩ : Opens ℂ) q (j + 1),
        (∀ l, Wkp.value (j + 1) (v l) =ᵐ[volume.restrict (ball c s)] fun z => b.coord l (u z)) ∧
        ∃ g : ℂ → F, ContDiffOn ℝ j g (ball c s) ∧ u =ᵐ[volume.restrict (ball c s)] g ∧
          ∀ i ≤ j, (∀ z ∈ ball c s, ‖iteratedFDeriv ℝ i g z‖ ≤ K * ∑ l, ‖v l‖) ∧
            HolderOnWith (K * ∑ l, ‖v l‖₊) (1 - 2 / q) (iteratedFDeriv ℝ i g) (ball c s) := by
  obtain ⟨K, hK⟩ := exists_contDiffOn_holderOnWith_iteratedFDeriv_ball (j := j) hq c s
  -- Coordinates `ℓ l` and the inverse maps `A l : t ↦ t • b l`.
  set ℓ : ι → F →L[ℝ] ℝ := fun l => (b.coord l).toContinuousLinearMap
  set A : ι → ℝ →L[ℝ] F := fun l => (ContinuousLinearMap.id ℝ ℝ).smulRight (b l)
  refine ⟨(∑ l, ‖A l‖₊) * K, fun {Ω} u hsub hu => ?_⟩
  choose v hv g hg hug hb using fun l =>
    hK (Ω := Ω) (fun z => ℓ l (u z)) hsub (hu.clm_comp (ℓ l))
  refine ⟨v, hv, fun z => ∑ l, A l (g l z),
    ContDiffOn.sum fun l _ => (A l).contDiff.comp_contDiffOn (hg l), ?_, fun i hi => ?_⟩
  · exact (b.ae_eq_sum_smul_of_coord_ae_eq hug).trans
      (Filter.Eventually.of_forall fun z => by simp [A])
  · have h := norm_iteratedFDeriv_le_and_holderOnWith_sum_comp_left A (c := fun l => ‖v l‖₊)
      (fun l z hz => ((hg l).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hi))
      fun l => ⟨fun z hz => by simpa using (hb l i hi).1 z hz, (hb l i hi).2⟩
    exact ⟨fun z hz => by simpa using h.1 z hz, h.2⟩

end TauCeti
