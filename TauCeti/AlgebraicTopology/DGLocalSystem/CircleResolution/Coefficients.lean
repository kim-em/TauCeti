/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.CircleResolution
public import TauCeti.AlgebraicTopology.DGLocalSystem.Covering
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.TwoGenerators
public import TauCeti.LinearAlgebra.Prod.Swap
import scripts.DocRoles

set_option doc.verso true

/-!
# The circle with coefficients in a DG local system concentrated in degree zero

Let $`\gamma` be a Moore loop at $`b` and $`K` the free module of the twisting cocycle
{name}`TauCeti.loopCellCocycle` of $`\gamma` over $`R`, with generators $`e_0` of index $`0` and
$`e_1` of index $`1` and $`D e_1 = ([\gamma] - [1]) e_0`. For the complex unit circle and its
counterclockwise loop {name}`Circle.expLoop`, $`K` is Brown's semi-free resolution of $`R` over the
chains $`C_*(\Omega S^1; R)` on the Moore loops
({name}`TauCeti.exists_loopCellCocycle_expLoop_differential_eq_of_loopCellAugmentation_eq_zero`), so
the twisted complex $`\mathcal{F} \otimes K` with coefficients in a DG local system $`\mathcal{F}`
represents the derived tensor product $`\mathcal{F} \otimes^{\mathbf{L}} R`, the homology of the
circle with coefficients in $`\mathcal{F}`
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.DerivedTensor")}`TauCeti.nonempty_loopCellCocycle_localizedFunctor_iso_derivedTensor_loopChainAugmentation`).
For other loops going once around a circle, such as {lean}`AddCircle.zsmulLoop 1 0 1` on
$`\mathbb{R} / \mathbb{Z}`, this is expected but not proved; the computation below does not use it
and holds for any Moore loop.

This file computes that twisted complex when $`\mathcal{F}` is concentrated in degree zero, as the
DG local system of a covering map is
({name}`IsCoveringMap.isConcentratedInDegreeZero_liftingLocalSystem`). Write $`T` for the action of
the point chain $`[\gamma]` on $`\mathcal{F}`, the action
{name (full := TauCeti.DGRightModuleCat.IsConcentratedInDegreeZero.representation)}`DGRightModuleCat.IsConcentratedInDegreeZero.representation`
of the inverse of the class of $`\gamma` in the fundamental group. The complex has two nonzero
terms, $`\mathcal{F} e_1` in degree $`-1` and $`\mathcal{F} e_0` in degree $`0`, and its
differential sends $`\alpha e_1` to $`(T \alpha - \alpha) e_0`
({forward}`TauCeti.loopCellCocycle_coefficientDifferential_single_inr`). The homology of a
row-finite twisting cocycle on two generators of indices $`1` and $`0` is computed in general
({name}`TauCeti.RowFiniteTwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero`); for
the entry $`[\gamma] - [1]` it gives, through the grading bridge $`C^{-q} = C_q`,

* $`H_0` is the module of coinvariants $`\mathcal{F} / \operatorname{range}(T - 1)`
  ({forward}`TauCeti.loopCellCocycleHomologyZeroIso`);
* $`H_1` is the module of invariants $`\ker (T - 1)`
  ({forward}`TauCeti.loopCellCocycleHomologyNegOneIso`);
* all other homology vanishes
  ({forward}`TauCeti.isZero_loopCellCocycle_coefficientCochainComplex_homology`).

This is the classical computation of the homology of the circle with local coefficients. For the
singular homology of the circle with a classical local system the same modules appear
({name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Circle.LocalCoefficients")}`TauCeti.circleTwistedHomologyIso₀`,
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Circle.LocalCoefficients")}`TauCeti.circleTwistedHomologyIso₁`);
here they are computed on the twisted complex of the DG local system, the complex that Brown's model
and the DG Morse complex produce.

For the double cover $`x \mapsto 2 \cdot x` of $`\mathbb{R} / \mathbb{Z}`, whose DG local system is
$`R^2` with the generator of the fundamental group acting by the swap
({name}`TauCeti.representation_liftingLocalSystemEquiv_addCircleDoubleCover`), the coinvariants are
$`R` through the sum of the coordinates and the invariants are the diagonal $`R`. So the twisted
homology is $`R` in degrees $`0` and $`-1` and vanishes elsewhere
({forward}`TauCeti.nonempty_loopCellCocycle_homology_iso_addCircleDoubleCover`): it is the homology
of the total space $`S^1` of the cover, as the fibration theorem predicts. With the trivial action
of the loops on $`R^2` it would be $`R^2` in both degrees
({forward}`TauCeti.nonempty_loopCellCocycle_homology_iso_of_forall_op_smul_eq`), the homology of the
total space $`S^1 \sqcup S^1` of the trivial double cover, so the monodromy is visible in the
twisted homology.

## Main definitions

* {forward}`TauCeti.loopCellCocycleHomologyZeroIso`: $`H^0(\mathcal{F} \otimes K)` is the module of
  coinvariants of $`T`.
* {forward}`TauCeti.loopCellCocycleHomologyNegOneIso`: $`H^{-1}(\mathcal{F} \otimes K)` is the
  module of invariants of $`T`.

## Main results

* {forward}`TauCeti.loopCellCocycle_coefficientDifferential_single_inl`,
  {forward}`TauCeti.loopCellCocycle_coefficientDifferential_single_inr`: the differential of the
  twisted complex.
* {forward}`TauCeti.loopCellCocycleHomologyZeroIso_hom_homologyπ`,
  {forward}`TauCeti.coe_loopCellCocycleHomologyNegOneIso_hom_homologyπ`: the two isomorphisms read
  off the coefficient of $`e_0`, respectively $`e_1`, of a cycle.
* {forward}`TauCeti.isZero_loopCellCocycle_coefficientCochainComplex_homology`: the twisted homology
  vanishes outside degrees $`0` and $`-1`.
* {forward}`TauCeti.nonempty_loopCellCocycle_homology_iso_of_forall_op_smul_eq`: with the trivial
  action the twisted homology is $`\mathcal{F}` in degrees $`0` and $`-1`.
* {forward}`TauCeti.nonempty_loopCellCocycle_homology_iso_addCircleDoubleCover`: for the double
  cover of the circle, the twisted homology is $`R` in degrees $`0` and $`-1`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the fibration
  theorem).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients).
-/

public noncomputable section

open CategoryTheory Limits MulOpposite

universe u w

namespace TauCeti

variable {R : Type u} [CommRing R] {B : TopCat.{u}} {b : B} {𝓕 : DGLocalSystem.{w} B b R}
  (h𝓕 : 𝓕.IsConcentratedInDegreeZero) (γ : MooreLoopSpace B b)

/-! ### The differential -/

section Differential

include h𝓕

/-- On a DG local system concentrated in degree zero, the differential of the twisted complex of
{lean}`TauCeti.loopCellCocycle R γ` vanishes on the vectors $`\alpha e_0`. -/
theorem loopCellCocycle_coefficientDifferential_single_inl (α : 𝓕) :
    (loopCellCocycle R γ).coefficientDifferential 𝓕.isDGRightModule
      (Finsupp.single (Sum.inl ()) α) = 0 := by
  rw [(loopCellCocycle R γ).coefficientDifferential_single _ _ (h𝓕.mem_grading_zero α),
    h𝓕.differential_eq_zero, loopCellCocycle_m_inl]
  simp

/-- On a DG local system concentrated in degree zero, the differential of the twisted complex of
{lean}`TauCeti.loopCellCocycle R γ` sends $`\alpha e_1` to $`([\gamma] \alpha - \alpha) e_0`. -/
theorem loopCellCocycle_coefficientDifferential_single_inr (α : 𝓕) :
    (loopCellCocycle R γ).coefficientDifferential 𝓕.isDGRightModule
        (Finsupp.single (Sum.inr ()) α) =
      Finsupp.single (Sum.inl ())
        (op (cubicalChainPoint (MooreLoopSpace B b) R γ) • α - α) := by
  rw [(loopCellCocycle R γ).coefficientDifferential_single _ _ (h𝓕.mem_grading_zero α),
    h𝓕.differential_eq_zero, loopCellCocycle_m_inr, Finsupp.sum_single_index (by simp)]
  simp [sub_smul]

end Differential

/-! ### The homology of the twisted complex -/

section Homology

/-- The generators of {name}`TauCeti.loopCellCocycle` of $`\gamma` over $`R` are $`e_1` and
$`e_0`. -/
private theorem forall_eq_inr_or_eq_inl (z : Unit ⊕ Unit) : z = Sum.inr () ∨ z = Sum.inl () := by
  rcases z with ⟨⟩ | ⟨⟩ <;> simp

include h𝓕

/-- $`T - 1` sends {lean}`α` to $`[\gamma] \alpha - \alpha`, where $`T` is the action of the point
chain of {lean}`γ`. -/
private theorem representation_inv_sub_one_apply (α : 𝓕) :
    (h𝓕.representation (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ - 1) α =
      op (cubicalChainPoint (MooreLoopSpace B b) R γ) • α - α := by
  rw [LinearMap.sub_apply, h𝓕.representation_fundamentalGroupHom_inv_apply, one_apply_eq_self]

/-- Right multiplication by the entry $`[\gamma] - [1]` of the cocycle is $`T - 1`, where $`T` is
the action of the point chain of {lean}`γ`. -/
private theorem toLinearMap_op_loopCellCocycle_m :
    DistribSMul.toLinearMap R 𝓕 (op ((loopCellCocycle R γ).m (Sum.inr ()) (Sum.inl ()))) =
      h𝓕.representation (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ - 1 :=
  LinearMap.ext fun α ↦ by
    rw [representation_inv_sub_one_apply, DistribSMul.toLinearMap_apply, loopCellCocycle_m_inr,
      Finsupp.single_eq_same, MulOpposite.op_sub, MulOpposite.op_one, sub_smul, one_smul]

/-- *The twisted homology of the circle in degree $`0` is the module of coinvariants*: the homology
of degree $`0` of the twisted complex of {lean}`TauCeti.loopCellCocycle R γ` with coefficients in a
DG local system {lean}`𝓕` concentrated in degree zero is
$`\mathcal{F} / \operatorname{range}(T - 1)`, where $`T` is the action of the point chain of
{lean}`γ`, the action of the inverse of the class of {lean}`γ`
({name}`DGRightModuleCat.IsConcentratedInDegreeZero.representation_fundamentalGroupHom_inv_apply`).
-/
def loopCellCocycleHomologyZeroIso :
    ((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).homology 0 ≅
      ModuleCat.of R (𝓕 ⧸ LinearMap.range
        (h𝓕.representation (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ - 1)) :=
  (((loopCellCocycle R γ).homologyZeroLinearEquivOfIsConcentratedInDegreeZero
      forall_eq_inr_or_eq_inl rfl rfl h𝓕).trans
    (Submodule.quotEquivOfEq _ _ (by rw [toLinearMap_op_loopCellCocycle_m h𝓕]))).toModuleIso

/-- *The twisted homology of the circle in degree $`-1` is the module of invariants*: the homology
of degree $`-1` of the twisted complex of {lean}`TauCeti.loopCellCocycle R γ` with coefficients in a
DG local system {lean}`𝓕` concentrated in degree zero is $`\ker (T - 1)`, where $`T` is the action
of the point chain of {lean}`γ`, the action of the inverse of the class of {lean}`γ`
({name}`DGRightModuleCat.IsConcentratedInDegreeZero.representation_fundamentalGroupHom_inv_apply`).
-/
def loopCellCocycleHomologyNegOneIso :
    ((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).homology (-1) ≅
      ModuleCat.of R (LinearMap.ker
        (h𝓕.representation (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ - 1)) :=
  (((loopCellCocycle R γ).homologyNegOneLinearEquivOfIsConcentratedInDegreeZero
      forall_eq_inr_or_eq_inl rfl rfl h𝓕).trans
    (LinearEquiv.ofEq _ _ (by rw [toLinearMap_op_loopCellCocycle_m h𝓕]))).toModuleIso

/-- The isomorphism {name}`TauCeti.loopCellCocycleHomologyZeroIso` sends the class of a cycle to the
class of its coefficient of $`e_0`. -/
@[simp]
theorem loopCellCocycleHomologyZeroIso_hom_homologyπ
    (z : ((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).cycles 0) :
    (loopCellCocycleHomologyZeroIso h𝓕 γ).hom
        (((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).homologyπ 0 z) =
      Submodule.Quotient.mk (((loopCellCocycle R γ).coefficientCochainComplexXEquiv
        𝓕.isDGRightModule 0
          (((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).iCycles 0 z) :
            Unit ⊕ Unit →₀ 𝓕) (Sum.inl ())) := by
  simp only [loopCellCocycleHomologyZeroIso, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  exact (congrArg _
    ((loopCellCocycle R γ).homologyZeroLinearEquivOfIsConcentratedInDegreeZero_homologyπ
      forall_eq_inr_or_eq_inl rfl rfl h𝓕 z)).trans (Submodule.quotEquivOfEq_mk _ _ _ _)

/-- The isomorphism {name}`TauCeti.loopCellCocycleHomologyNegOneIso` sends the class of a cycle to
its coefficient of $`e_1`. -/
@[simp]
theorem coe_loopCellCocycleHomologyNegOneIso_hom_homologyπ
    (z : ((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).cycles (-1)) :
    ((loopCellCocycleHomologyNegOneIso h𝓕 γ).hom
        (((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).homologyπ (-1) z) :
          𝓕) =
      ((loopCellCocycle R γ).coefficientCochainComplexXEquiv 𝓕.isDGRightModule (-1)
        (((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).iCycles (-1) z) :
          Unit ⊕ Unit →₀ 𝓕) (Sum.inr ()) := by
  simp only [loopCellCocycleHomologyNegOneIso, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact (loopCellCocycle R γ).coe_homologyNegOneLinearEquivOfIsConcentratedInDegreeZero_homologyπ
    forall_eq_inr_or_eq_inl rfl rfl h𝓕 z

/-- The twisted homology of the circle with coefficients in a DG local system concentrated in
degree zero vanishes outside degrees $`0` and $`-1`. -/
theorem isZero_loopCellCocycle_coefficientCochainComplex_homology {n : ℤ} (h₀ : n ≠ 0)
    (h₁ : n ≠ -1) :
    IsZero (((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).homology n) :=
  (loopCellCocycle R γ).isZero_coefficientCochainComplex_homology_of_isConcentratedInDegreeZero
    forall_eq_inr_or_eq_inl rfl rfl h𝓕 h₀ h₁

/-- *With the trivial action the twisted homology is {lean}`𝓕` in degrees $`0` and $`-1`.* If the
point chain of {lean}`γ` acts trivially on a DG local system {lean}`𝓕` concentrated in degree zero,
the twisted homology of the circle is {lean}`𝓕` in degrees $`0` and $`-1`, the homology of the
circle with constant coefficients {lean}`𝓕`. -/
theorem nonempty_loopCellCocycle_homology_iso_of_forall_op_smul_eq
    (h : ∀ α : 𝓕, op (cubicalChainPoint (MooreLoopSpace B b) R γ) • α = α) :
    Nonempty (((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).homology 0 ≅
        ModuleCat.of R 𝓕) ∧
      Nonempty (((loopCellCocycle R γ).coefficientCochainComplex 𝓕.isDGRightModule).homology (-1) ≅
        ModuleCat.of R 𝓕) := by
  have hT : h𝓕.representation (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ - 1 = 0 :=
    LinearMap.ext fun α ↦ by
      rw [representation_inv_sub_one_apply, h, sub_self, LinearMap.zero_apply]
  refine ⟨⟨loopCellCocycleHomologyZeroIso h𝓕 γ ≪≫
    (Submodule.quotEquivOfEqBot _ (by rw [hT, LinearMap.range_zero])).toModuleIso⟩,
    ⟨loopCellCocycleHomologyNegOneIso h𝓕 γ ≪≫
      (LinearEquiv.ofTop _ (by rw [hT, LinearMap.ker_zero])).toModuleIso⟩⟩

end Homology

/-! ### The double cover of the circle -/

section DoubleCover

/-- The fibre of the double cover `x ↦ 2 • x` of `ℝ ⧸ ℤ` over `0`. -/
local notation "Fib" =>
  {e : AddCircle (1 : ℝ) // addCircleDoubleCover e = ((0 : ℝ) : AddCircle (1 : ℝ))}

/-- The point $`0` of the fibre. -/
private def fibZero : Fib := ⟨_, addCircleDoubleCover_zero⟩

/-- The point $`1 / 2` of the fibre. -/
private def fibHalf : Fib := ⟨_, addCircleDoubleCover_half⟩

/-- A vector supported at $`0` vanishes at $`1 / 2`. -/
@[simp]
private theorem single_fibZero_apply_fibHalf {R : Type*} [AddCommMonoid R] (a : R) :
    Finsupp.single fibZero a fibHalf = 0 :=
  Finsupp.single_eq_of_ne' addCircleDoubleCover_zero_ne_half

/-- A vector supported at $`1 / 2` vanishes at $`0`. -/
@[simp]
private theorem single_fibHalf_apply_fibZero {R : Type*} [AddCommMonoid R] (a : R) :
    Finsupp.single fibHalf a fibZero = 0 :=
  Finsupp.single_eq_of_ne addCircleDoubleCover_zero_ne_half

/-- A coefficient vector on the fibre is determined by its values at $`0` and $`1 / 2`. -/
private theorem eq_single_fibZero_add_single_fibHalf {R : Type*} [AddCommMonoid R] (w : Fib →₀ R) :
    w = Finsupp.single fibZero (w fibZero) + Finsupp.single fibHalf (w fibHalf) := by
  ext q
  obtain rfl | rfl : q = fibZero ∨ q = fibHalf := addCircleDoubleCover_fiber_eq_zero_or_eq_half q
  all_goals simp

/-- A coefficient vector on the fibre is a pair of coefficients, at $`0` and at $`1 / 2`. -/
private def fibPairEquiv {R : Type*} [CommRing R] : (R × R) ≃ₗ[R] (Fib →₀ R) where
  toFun p := Finsupp.single fibZero p.1 + Finsupp.single fibHalf p.2
  invFun w := (w fibZero, w fibHalf)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Finsupp.single_add, add_add_add_comm]
  map_smul' c p := by simp
  left_inv p := by simp
  right_inv w := (eq_single_fibZero_add_single_fibHalf w).symm

private theorem fibPairEquiv_apply {R : Type*} [CommRing R] (a b : R) :
    fibPairEquiv (a, b) = Finsupp.single fibZero a + Finsupp.single fibHalf b :=
  rfl

variable {R : Type} [CommRing R]
  (Φ : MooreLiftingFunction addCircleDoubleCover)
  {γ : MooreLoopSpace (AddCircle (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ))}

/-- *The twisted homology of the circle with coefficients in its double cover is the homology of the
circle.* Let {lean}`γ` be a Moore loop at $`0` whose class is the generator $`[t \mapsto t]` of the
fundamental group of $`\mathbb{R} / \mathbb{Z}`, the class of {lean}`AddCircle.zsmulLoop 1 0 1`.
(This is the loop for which {lean}`TauCeti.loopCellCocycle R γ` is expected to be Brown's resolution
over the chains on the loops; that is motivation only, proved for the complex unit circle and
{name}`Circle.expLoop`, and not used here.) With coefficients in the DG local system of the double
cover $`x \mapsto 2 \cdot x`, which is $`R^2` with the generator swapping the two coordinates, the
twisted complex has homology {lean}`R` in degrees $`0` and $`-1`: the coinvariants and the
invariants of the swap. Through the grading bridge $`C^{-q} = C_q` this is the homology of the total
space $`S^1` of the cover, and not $`R^2`, the homology of $`S^1 \sqcup S^1` that the trivial action
would give ({name}`TauCeti.nonempty_loopCellCocycle_homology_iso_of_forall_op_smul_eq`). The
homology in all other degrees vanishes
({name}`TauCeti.isZero_loopCellCocycle_coefficientCochainComplex_homology`). -/
theorem nonempty_loopCellCocycle_homology_iso_addCircleDoubleCover
    (hγ : MooreLoopSpace.fundamentalGroupHom _ γ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1))) :
    letI := (isCoveringMap_addCircleDoubleCover.isTransitive Φ).mulAction
      ((0 : ℝ) : AddCircle (1 : ℝ))
    letI := (isCoveringMap_addCircleDoubleCover.isTransitive Φ).continuousSMul
      ((0 : ℝ) : AddCircle (1 : ℝ))
    Nonempty (((loopCellCocycle R γ).coefficientCochainComplex
          (liftingLocalSystem (R := R) (isCoveringMap_addCircleDoubleCover.isTransitive Φ)
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology 0 ≅ ModuleCat.of R R) ∧
      Nonempty (((loopCellCocycle R γ).coefficientCochainComplex
          (liftingLocalSystem (R := R) (isCoveringMap_addCircleDoubleCover.isTransitive Φ)
            ((0 : ℝ) : AddCircle (1 : ℝ))).isDGRightModule).homology (-1) ≅
        ModuleCat.of R R) := by
  set h𝓕 := isCoveringMap_addCircleDoubleCover.isConcentratedInDegreeZero_liftingLocalSystem R Φ
    (B := TopCat.of (AddCircle (1 : ℝ))) ((0 : ℝ) : AddCircle (1 : ℝ))
  set e := isCoveringMap_addCircleDoubleCover.liftingLocalSystemEquiv R Φ
    (B := TopCat.of (AddCircle (1 : ℝ))) ((0 : ℝ) : AddCircle (1 : ℝ))
  set T := h𝓕.representation (MooreLoopSpace.fundamentalGroupHom _ γ)⁻¹ with hT_def
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop 1 0 1))
  -- The point chain of `γ` acts as the inverse of the generator `g`, which swaps the two sheets.
  have hswap := representation_liftingLocalSystemEquiv_addCircleDoubleCover (R := R) Φ
  have hinv (x) : T (h𝓕.representation g x) = x := by
    rw [hT_def, hγ, Representation.inv_self_apply]
  have hT₀ (r : R) : T (e (Finsupp.single fibZero r)) = e (Finsupp.single fibHalf r) := by
    have h : h𝓕.representation g (e (Finsupp.single fibHalf r)) =
        e (Finsupp.single fibZero r) := (hswap r).2
    rw [← h, hinv]
  have hT₁ (r : R) : T (e (Finsupp.single fibHalf r)) = e (Finsupp.single fibZero r) := by
    have h : h𝓕.representation g (e (Finsupp.single fibZero r)) =
        e (Finsupp.single fibHalf r) := (hswap r).1
    rw [← h, hinv]
  -- Read through `e' : R² ≃ 𝓕`, the point chain of `γ` exchanges the two coordinates.
  set e' := fibPairEquiv.trans e
  have hT (a b : R) : T (e' (a, b)) = e' (b, a) := by
    simp [e', fibPairEquiv_apply, hT₀, hT₁, add_comm]
  exact ⟨⟨loopCellCocycleHomologyZeroIso h𝓕 γ ≪≫
      ((Submodule.quotEquivOfEq _ _ (LinearMap.range_sub_one_eq_ker_of_swap hT)).trans
        (LinearMap.quotKerEquivOfSurjective _
          e'.surjective_fst_add_snd_comp_symm)).toModuleIso⟩,
    ⟨loopCellCocycleHomologyNegOneIso h𝓕 γ ≪≫
      ((LinearEquiv.ofEq _ _ (LinearMap.ker_sub_one_eq_range_of_swap hT)).trans
        (LinearEquiv.ofInjective _ e'.injective_comp_id_prod_id).symm).toModuleIso⟩⟩

end DoubleCover

end TauCeti
