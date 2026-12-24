/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ChargePositivity
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ClosedCurve
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Regularity
public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.RingTheory.Polynomial.Vieta
import scripts.DocRoles

set_option doc.verso true

/-!
# The positive cohomology assignment of the root multigraph

Let $`b_1, \ldots, b_m` be $`C^1` functions on an open set $`U` of the base $`\mathbb{C}`, with
$`b_j(y) = e_j(R(y))` for the multiset $`R(y)` of the $`m` roots of

$`P_y(W) = \prod_{a \in R(y)} (W - a) = W^m - b_1(y) W^{m-1} + \cdots + (-1)^m b_m(y)`,

solving the equation of the elementary symmetric functions of $`m` solutions of the real
Cauchy–Riemann operator $`D_C = \bar\partial + \nu W + \mu \bar W`,

$`\bar\partial b_j + j \nu b_j + \left(\sum_{w \in R} \bar w \, e_{j-1}(R \setminus w)\right) \mu = 0`,
$`1 \le j \le m`.

In Taubes's analysis of Seiberg–Witten solutions concentrating along a pseudoholomorphic curve $`C`,
these are the limits of the Newton coefficients of the normal moments of the curvature current, and
the root multigraph $`Z = \{(y, w) : y \in U, w \in R(y)\}` in the normal model
$`\mathbb{C} \times \mathbb{C}`, with the almost complex structure $`J_N` of $`D_C`
({name}`TauCeti.smoothNormalModelStructure`), is the candidate limiting curve. Taubes reconstructs a
pseudoholomorphic curve from a closed set together with a positive cohomology assignment to it
({name}`TauCeti.PositiveCohomologyAssignment`). This file supplies that assignment for the root
multigraph, on the open set $`V = U \times \mathbb{C}` of the points lying over $`U`, with the
restriction of $`J_N` (smooth coefficients $`\nu`, $`\mu` are assumed so that $`J_N` is a smooth
almost complex structure).

* *The root polynomial.* $`(y, w) \mapsto P_y(w)` is a continuous function on $`V`
  ({forward}`TauCeti.rootPolynomialMap`): by Vieta's formulas it is the polynomial in $`w` with
  coefficients $`\pm b_j(y)`. Its zero set is the root multigraph
  ({forward}`TauCeti.preimage_rootPolynomialMap_zero`).
* *Positivity.* A disc $`\sigma` in $`V` meeting the multigraph, with compact preimage of it, that
  is the restriction of a map pseudoholomorphic on the unit disc for the restriction of $`J_N`, has
  positive zero charge for the root polynomial
  ({forward}`TauCeti.zeroCharge_rootPolynomialMap_pos`). Read through the inclusion
  $`V \subseteq \mathbb{C} \times \mathbb{C}`, such a map is $`J_N`-holomorphic in the sense of
  {name}`TauCeti.IsJHolomorphicOn` ({name}`TauCeti.isPseudoholomorphicOn_iff_isJHolomorphicOn`),
  hence $`C^1`, smooth coefficients being Hölder continuous
  ({name}`TauCeti.IsJHolomorphicOn.contDiffOn_one_of_normalModelStructure`). So the positivity of
  intersections of $`C^1` $`J_N`-holomorphic discs with the root multigraph applies
  ({name}`TauCeti.zeroCharge_pos_of_isJHolomorphicOn_normalModelStructure`).
* *The assignment.* The integer of a disc $`\sigma` with compact preimage of $`Z` is the zero charge
  of $`\sigma` for the root polynomial ({name}`ContinuousMap.zeroCharge`): the number of zeros of
  $`P_{\sigma_1}(\sigma_2)` on the disc, counted with their topological multiplicities
  ({forward}`TauCeti.PositiveCohomologyAssignment.rootMultigraph`,
  {forward}`TauCeti.PositiveCohomologyAssignment.charge_rootMultigraph`). The vacuum, homotopy,
  degree and additivity laws hold for the zero charges of every continuous function, and positivity
  is the previous item.
* *Vertical discs.* The disc $`z \mapsto (y_0, c + r z)` in the fibre over $`y_0` has zero charge
  the number of roots $`a \in R(y_0)`, with multiplicity, in the open disc of centre $`c` and radius
  $`r` ({forward}`TauCeti.zeroCharge_rootPolynomialMap_eq_card_filter`, from the root count
  {name}`ContinuousMap.zeroCharge_eq_card_filter_norm_sub_lt`). When that disc contains all of them,
  its integer is $`m`: the multigraph has degree $`m` over the base
  ({forward}`TauCeti.PositiveCohomologyAssignment.charge_rootMultigraph_eq_of_forall_norm_sub_lt`).

The general theory of positive cohomology assignments applies to this one: for instance, when
$`\sigma^{-1}(Z)` is finite, the integer of $`\sigma` is the sum of its local charges at the points
of $`\sigma^{-1}(Z)` ({name}`TauCeti.PositiveCohomologyAssignment.charge_eq_sum_localCharge`).

## Main definitions

* {forward}`TauCeti.rootPolynomialMap`: the root polynomial $`(y, w) \mapsto P_y(w)` on the points
  over $`U`.
* {forward}`TauCeti.PositiveCohomologyAssignment.rootMultigraph`: the positive cohomology assignment
  of the root multigraph for $`J_N`.

## Main results

* {forward}`TauCeti.zeroCharge_rootPolynomialMap_pos`: positivity on pseudoholomorphic discs.
* {forward}`TauCeti.zeroCharge_rootPolynomialMap_eq_card_filter`: the zero charges of vertical
  discs.
* {forward}`TauCeti.PositiveCohomologyAssignment.charge_rootMultigraph_eq_of_forall_norm_sub_lt`:
  the degree $`m` of the multigraph over the base.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 6 and 7.
-/

public section

noncomputable section

open Complex Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Complex.UnitDisc

namespace TauCeti

variable {U : Opens ℂ} {m : ℕ} {b : ℕ → ℂ → ℂ} {R : ℂ → Multiset ℂ}

/-- *The root polynomial* $`(y, w) \mapsto P_y(w) = \prod_{a \in R(y)} (w - a)` on the open set
{lean}`Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U` of the points of
$`\mathbb{C} \times \mathbb{C}` lying over {lean}`U`. It is continuous because, by Vieta's formulas,
it is $`w^m + \sum_{j = 1}^m (-1)^j b_j(y) w^{m-j}` for coefficients $`b_j(y) = e_j(R(y))`
continuous on {lean}`U`. -/
def rootPolynomialMap (hb : ∀ j ∈ Finset.Icc 1 m, ContinuousOn (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j) :
    C(Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U, ℂ) where
  toFun p := ((R (p : ℂ × ℂ).1).map fun a ↦ (p : ℂ × ℂ).2 - a).prod
  continuous_toFun := by
    have hfst : Continuous fun p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U ↦
        (p : ℂ × ℂ).1 := continuous_fst.comp continuous_subtypeVal
    have hsnd : Continuous fun p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U ↦
        (p : ℂ × ℂ).2 := continuous_snd.comp continuous_subtypeVal
    have hΨ : Continuous fun p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U ↦
        (p : ℂ × ℂ).2 ^ m +
          ∑ j ∈ Finset.Icc 1 m, (-1) ^ j * b j (p : ℂ × ℂ).1 * (p : ℂ × ℂ).2 ^ (m - j) :=
      (hsnd.pow m).add (continuous_finsetSum _ fun j hj ↦
        (continuous_const.mul ((hb j hj).comp_continuous hfst fun p ↦ p.property)).mul (hsnd.pow _))
    exact hΨ.congr fun p ↦ Multiset.pow_add_sum_eq_prod_map_sub (hR _ p.property).1
      (hR _ p.property).2 _

section RootPolynomial

variable {hb : ∀ j ∈ Finset.Icc 1 m, ContinuousOn (b j) U}
  {hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j}

@[simp]
theorem rootPolynomialMap_apply (p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U) :
    rootPolynomialMap hb hR p = ((R (p : ℂ × ℂ).1).map fun a ↦ (p : ℂ × ℂ).2 - a).prod :=
  (rfl)

/-- The root polynomial vanishes exactly on the root multigraph: $`P_y(w) = 0` if and only if
$`w \in R(y)`. -/
theorem rootPolynomialMap_eq_zero_iff {p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U} :
    rootPolynomialMap hb hR p = 0 ↔ (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1 := by
  simp [Multiset.prod_eq_zero_iff, sub_eq_zero]

/-- The zero set of the root polynomial is the root multigraph $`\{(y, w) : y \in U, w \in R(y)\}`.
-/
theorem preimage_rootPolynomialMap_zero :
    rootPolynomialMap hb hR ⁻¹' {0} =
      {p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1} :=
  Set.ext fun _ ↦ rootPolynomialMap_eq_zero_iff

/-! ### Vertical discs -/

/-- *The zero charges of vertical discs.* Let {lean}`σ` be the disc $`z \mapsto (y_0, c + r z)` of
radius $`r > 0` in the fibre over $`y_0 \in U`. Its zero charge for the root polynomial is the
number of roots $`a \in R(y_0)`, counted with multiplicity, in the open disc of centre {lean}`c` and
radius {lean}`r`. -/
theorem zeroCharge_rootPolynomialMap_eq_card_filter {y₀ c : ℂ} {r : ℝ} (hr : 0 < r)
    {σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)}
    (hσ : ∀ z : 𝔻, (σ z : ℂ × ℂ) = (y₀, c + r * (z : ℂ))) :
    (rootPolynomialMap hb hR).zeroCharge σ = Multiset.card ((R y₀).filter fun a ↦ ‖a - c‖ < r) :=
  ContinuousMap.zeroCharge_eq_card_filter_norm_sub_lt hr fun z ↦ by simp [hσ]

end RootPolynomial

variable {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ}

/-- *Positivity of the integers of the root multigraph.* Under the hypotheses of
{forward}`TauCeti.PositiveCohomologyAssignment.rootMultigraph`, let {lean}`σ` be a disc in the
points of $`\mathbb{C} \times \mathbb{C}` over {lean}`U`, with compact preimage of the root
multigraph and meeting it, which is the restriction of a map {lean}`u` pseudoholomorphic on the unit
disc for the restriction of $`J_N`. Then the zero charge of {lean}`σ` for the root polynomial is
positive. -/
theorem zeroCharge_rootPolynomialMap_pos (hν : ContDiff ℝ ∞ fun y ↦ ν y 1)
    (hμ : ContDiff ℝ ∞ fun y ↦ μ y 1) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)}
    (h : IsCompact (σ ⁻¹' {p | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1}))
    {u : ℂ → Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U} (hu : ∀ z : 𝔻, u z = σ z)
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
      ((smoothNormalModelStructure hν hμ).restrictOpen
        (Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)) u (ball 0 1))
    (hZ : ∃ z, (σ z : ℂ × ℂ).2 ∈ R (σ z : ℂ × ℂ).1) :
    0 < (rootPolynomialMap (fun j hj ↦ (hb j hj).continuousOn) hR).zeroCharge σ := by
  -- Read the disc in `ℂ × ℂ`: it is `J_N`-holomorphic in the sense of `IsJHolomorphicOn`.
  have hhol' : IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
      (normalModelStructure (ν · 1) (μ · 1)) (fun t ↦ (u t : ℂ × ℂ)) (ball 0 1) := by
    have h := (((smoothNormalModelStructure hν hμ).isPseudoholomorphic_subtype_val
      (Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)).isPseudoholomorphicOn univ).comp hhol
      (mapsTo_univ _ _)
    rw [isPseudoholomorphicOn_iff_isJHolomorphicOn,
      funext (AlmostComplexStructure.constSmooth_almostComplexStructureAt _),
      funext (almostComplexStructureAt_smoothNormalModelStructure hν hμ)] at h
    exact h
  have huU : MapsTo (fun t ↦ (u t : ℂ × ℂ).1) (ball 0 1) U := fun t _ ↦ (u t).property
  -- Smooth coefficients are Lipschitz, hence Hölder, on compact sets, so the disc is `C¹`.
  have huC := hhol'.contDiffOn_one_of_normalModelStructure one_pos
    (fun K _ hK ↦ ((hν.of_le (by simp)).locallyLipschitz (𝕂 := ℝ)).locallyLipschitzOn
      |>.exists_holderOnWith_of_isCompact le_rfl hK (subset_univ K))
    (fun K _ hK ↦ ((hμ.of_le (by simp)).locallyLipschitz (𝕂 := ℝ)).locallyLipschitzOn
      |>.exists_holderOnWith_of_isCompact le_rfl hK (subset_univ K)) isOpen_ball huU
  -- A conjugate-linear form `L` on `ℂ` is `L 1 • conj`, so the forms are continuous.
  have hform {L : ℂ → ℂ →L⋆[ℂ] ℂ} (hL : ContDiff ℝ ∞ fun y ↦ L y 1) : ContinuousOn L U := by
    have hL' : L = fun y ↦ L y 1 • ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ) := by
      funext y
      refine ContinuousLinearMap.ext fun ξ ↦ ?_
      conv_lhs => rw [← mul_one ξ, ← smul_eq_mul, ContinuousLinearMap.map_smulₛₗ]
      simp [mul_comm]
    rw [hL']
    exact hL.continuous.continuousOn.smul continuousOn_const
  refine zeroCharge_pos_of_isJHolomorphicOn_normalModelStructure U.isOpen hb hR (hform hν)
    (hform hμ) heq huU huC hhol' (fun z ↦ by rw [← hu z, rootPolynomialMap_apply])
    (by rwa [preimage_rootPolynomialMap_zero]) ?_
  obtain ⟨z, hz⟩ := hZ
  exact ⟨z, rootPolynomialMap_eq_zero_iff.2 hz⟩

/-- *The positive cohomology assignment of the root multigraph.* Let $`b_1, \ldots, b_m` be $`C^1`
on the open set {lean}`U`, with $`b_j(y) = e_j(R(y))` for multisets $`R(y)` of {lean}`m` points,
solving the equation of the elementary symmetric functions of {lean}`m` solutions of
$`D_C = \bar\partial + \nu W + \mu \bar W`, with {lean}`ν` and {lean}`μ` smooth. The zero charges of
the root polynomial $`(y, w) \mapsto P_y(w)` ({name}`TauCeti.rootPolynomialMap`) form a positive
cohomology assignment to the root multigraph $`\{(y, w) : y \in U, w \in R(y)\}` in the points of
$`\mathbb{C} \times \mathbb{C}` over {lean}`U`, for the restriction of the structure $`J_N` of
$`D_C`. -/
def PositiveCohomologyAssignment.rootMultigraph (hν : ContDiff ℝ ∞ fun y ↦ ν y 1)
    (hμ : ContDiff ℝ ∞ fun y ↦ μ y 1) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    PositiveCohomologyAssignment
      ((smoothNormalModelStructure hν hμ).restrictOpen
        (Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U))
      {p : Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1} where
  charge σ _ := (rootPolynomialMap (fun j hj ↦ (hb j hj).continuousOn) hR).zeroCharge σ
  charge_eq_zero _ _ hZ := ContinuousMap.zeroCharge_eq_zero_of_forall_ne_zero fun z hz ↦
    hZ z (rootPolynomialMap_eq_zero_iff.1 hz)
  charge_eq_of_homotopy F hF _ _ :=
    ContinuousMap.zeroCharge_eq_of_homotopy _ F (by rwa [preimage_rootPolynomialMap_zero])
  charge_comp o _ h _ hθ _ :=
    ContinuousMap.zeroCharge_comp o (by rwa [preimage_rootPolynomialMap_zero]) hθ
  charge_eq_sum _ h c r hc hr hdisj hcov _ :=
    ContinuousMap.zeroCharge_eq_sum (by rwa [preimage_rootPolynomialMap_zero]) c r hc hr hdisj
      fun z hz ↦ hcov z (rootPolynomialMap_eq_zero_iff.1 hz)
  charge_pos _ h _ hu hhol _ hZ := zeroCharge_rootPolynomialMap_pos hν hμ hb hR heq h hu hhol hZ

section RootMultigraph

variable (hν : ContDiff ℝ ∞ fun y ↦ ν y 1) (hμ : ContDiff ℝ ∞ fun y ↦ μ y 1)
  (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
  (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
  (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
    ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)

/-- The integer of a disc for the root multigraph is its zero charge for the root polynomial. -/
@[simp]
theorem PositiveCohomologyAssignment.charge_rootMultigraph
    (σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U))
    (h : IsCompact (σ ⁻¹' {p | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1})) :
    (rootMultigraph hν hμ hb hR heq).charge σ h =
      (rootPolynomialMap (fun j hj ↦ (hb j hj).continuousOn) hR).zeroCharge σ :=
  (rfl)

/-- *The root multigraph has degree {lean}`m` over the base.* A vertical disc
$`z \mapsto (y_0, c + r z)`, $`r > 0`, whose open disc of centre {lean}`c` and radius {lean}`r`
contains every root $`a \in R(y_0)`, has integer {lean}`m` for the root multigraph: it meets the
multigraph in the {lean}`m` roots over {lean}`y₀`, counted with multiplicity. -/
theorem PositiveCohomologyAssignment.charge_rootMultigraph_eq_of_forall_norm_sub_lt
    {y₀ c : ℂ} {r : ℝ} (hr : 0 < r) {σ : C(𝔻, Opens.comap (ContinuousMap.fst : C(ℂ × ℂ, ℂ)) U)}
    (hσ : ∀ z : 𝔻, (σ z : ℂ × ℂ) = (y₀, c + r * (z : ℂ))) (hroots : ∀ a ∈ R y₀, ‖a - c‖ < r)
    (h : IsCompact (σ ⁻¹' {p | (p : ℂ × ℂ).2 ∈ R (p : ℂ × ℂ).1})) :
    (rootMultigraph hν hμ hb hR heq).charge σ h = m := by
  have hy₀ : y₀ ∈ U := by
    simpa [hσ] using (σ 0).property
  rw [charge_rootMultigraph, zeroCharge_rootPolynomialMap_eq_card_filter hr hσ,
    Multiset.filter_eq_self.2 hroots, (hR y₀ hy₀).1]

end RootMultigraph

end TauCeti
