/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Basic
public import TauCeti.Algebra.Lie.Loop.HahnModule
public import TauCeti.RingTheory.HahnSeries.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension of a Lie algebra to Hahn series

For a Lie algebra $`L` over a commutative ring $`R`, the scalar extension
$`\operatorname{HahnSeries}(\Gamma, R) \otimes_{R} L` carries Mathlib's scalar-extension bracket
$`[f \otimes x, g \otimes y] = f g \otimes [x, y]`, while the $`L`-valued Hahn series
$`\operatorname{HahnModule}(\Gamma, R, L)` carry the coefficient convolution bracket. The canonical
comparison map, sending $`f \otimes x` to $`f` times the constant series $`x`, intertwines the two
brackets, so it is a morphism of Lie algebras over $`\operatorname{HahnSeries}(\Gamma, R)`. When
$`L` is finite free over $`R` it is bijective, hence a Lie algebra equivalence over
{forward_lean}`HahnSeries Γ R`.

For $`\Gamma = \mathbb{Z}` and a finite-dimensional Lie algebra $`L` over a field $`K`, this
identifies the formal currents $`K((t)) \otimes_{K} L` ({name}`TauCeti.currentAlgebra` applied to
$`K` and $`L`) with the formal loop algebra $`L((t))` as Lie algebras over $`K((t))`. The comparison
preserves coefficients, and it restricts to the embedding
{name}`LieAlgebra.LoopAlgebra.toHahnModule` of polynomial loops $`L[t, t^{-1}]`.

## Main definitions and results

* {forward}`HahnModule.tensorProductLieHom`: the comparison map preserves brackets, so it is a
  morphism of Lie algebras over $`\operatorname{HahnSeries}(\Gamma, R)`, for an arbitrary
  coefficient Lie algebra.
* {forward}`HahnModule.tensorProductLieEquiv`: for finite free $`L`, the equivalence of Lie
  algebras over $`\operatorname{HahnSeries}(\Gamma, R)`
  $`\operatorname{HahnSeries}(\Gamma, R) \otimes_{R} L \simeq \operatorname{HahnModule}(\Gamma, R, L)`.
* {forward}`LieHom.hahnModuleMap_tensorProductLieHom`: the comparison map is natural in the Lie
  algebra.
* {forward}`HahnModule.tensorProductToHahnModule_ofLoop`: on polynomial loops, the comparison is
  {name}`LieAlgebra.LoopAlgebra.toHahnModule`.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, §1.2.
-/

public section

noncomputable section

open TensorProduct HahnSeries

namespace HahnModule

variable {Γ R L : Type*} [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R] [LieRing L] [LieAlgebra R L]

variable (Γ R L) in
/-- The scalar-extension map to Lie-valued Hahn series, as a morphism of Lie algebras over
{lean}`HahnSeries Γ R`. It sends $`f \otimes x` to $`f` times the constant series $`x`, and
intertwines the scalar-extension bracket with the coefficient convolution bracket. -/
def tensorProductLieHom : HahnSeries Γ R ⊗[R] L →ₗ⁅HahnSeries Γ R⁆ HahnModule Γ R L where
  __ := tensorProductToHahnModule Γ R L
  map_lie' {z w} := by
    simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom]
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp [hz, hz']
    | tmul f x =>
      induction w using TensorProduct.inductionOn with
      | add w w' hw hw' => simp [hw, hw']
      | tmul g y => simp [single_lie_single, mul_smul, smul_comm f g]

/-- The Lie algebra morphism is the scalar-extension map. -/
@[simp]
theorem tensorProductLieHom_apply (z : HahnSeries Γ R ⊗[R] L) :
    tensorProductLieHom Γ R L z = tensorProductToHahnModule Γ R L z :=
  (rfl)

/-- The underlying linear map of the Lie algebra morphism is the scalar-extension map. -/
@[simp]
theorem toLinearMap_tensorProductLieHom :
    (tensorProductLieHom Γ R L : HahnSeries Γ R ⊗[R] L →ₗ[HahnSeries Γ R] HahnModule Γ R L) =
      tensorProductToHahnModule Γ R L :=
  (rfl)

variable (Γ R L) in
/-- For a finite free Lie algebra {lean}`L` over {lean}`R`, the scalar extension
{lean}`HahnSeries Γ R ⊗[R] L` and the {lean}`L`-valued Hahn series are isomorphic as Lie algebras
over {lean}`HahnSeries Γ R`. For a finite-dimensional Lie algebra over a field $`K`, this is
$`K((t)) \otimes_{K} L \simeq L((t))`. -/
def tensorProductLieEquiv [Module.Free R L] [Module.Finite R L] :
    HahnSeries Γ R ⊗[R] L ≃ₗ⁅HahnSeries Γ R⁆ HahnModule Γ R L :=
  LieEquiv.ofBijective (tensorProductLieHom Γ R L)
    (tensorProductToHahnModule_bijective_of_basis (Module.Free.chooseBasis R L))

/-- The Lie algebra equivalence is the scalar-extension map. -/
@[simp]
theorem tensorProductLieEquiv_apply [Module.Free R L] [Module.Finite R L]
    (z : HahnSeries Γ R ⊗[R] L) :
    tensorProductLieEquiv Γ R L z = tensorProductToHahnModule Γ R L z :=
  (rfl)

/-- The underlying linear equivalence of the Lie algebra equivalence is
{name}`HahnModule.tensorProductEquiv`. -/
@[simp]
theorem toLinearEquiv_tensorProductLieEquiv [Module.Free R L] [Module.Finite R L] :
    (tensorProductLieEquiv Γ R L).toLinearEquiv = tensorProductEquiv Γ R L :=
  LinearEquiv.ext fun z ↦ by
    rw [LieEquiv.coe_toLinearEquiv, tensorProductLieEquiv_apply, tensorProductEquiv_apply]

/-- The inverse Lie algebra equivalence is the inverse of {name}`HahnModule.tensorProductEquiv`. -/
@[simp]
theorem tensorProductLieEquiv_symm_apply [Module.Free R L] [Module.Finite R L]
    (x : HahnModule Γ R L) :
    (tensorProductLieEquiv Γ R L).symm x = (tensorProductEquiv Γ R L).symm x := by
  rw [LieEquiv.symm_apply_eq, tensorProductLieEquiv_apply, ← tensorProductEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- The scalar-extension map is natural in the Lie algebra: applying a morphism $`f : L \to L'` to
the coefficients of the image of {lean}`z` gives the image of {lean}`z` transformed by {lean}`f`. -/
theorem _root_.LieHom.hahnModuleMap_tensorProductLieHom {L' : Type*} [LieRing L']
    [LieAlgebra R L'] (f : L →ₗ⁅R⁆ L') (z : HahnSeries Γ R ⊗[R] L) :
    f.hahnModuleMap Γ (tensorProductLieHom Γ R L z) =
      tensorProductLieHom Γ R L'
        (LieAlgebra.ExtendScalars.map (AlgHom.id R (HahnSeries Γ R)) f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul g x =>
    ext a
    simp
  | add z w hz hw => simp only [map_add, hz, hw]

/-! # Formal currents and polynomial loops -/

section Current

open scoped LaurentSeries

-- Match the coefficientwise scalar action used to define formal currents.
attribute [local instance 1100] HahnSeries.instAlgebra

/-- On polynomial loops, the comparison of formal currents with {lean}`L`-valued Laurent series is
the embedding {name}`LieAlgebra.LoopAlgebra.toHahnModule`. -/
@[simp]
theorem tensorProductToHahnModule_ofLoop (p : LieAlgebra.loopAlgebra R ℤ L) :
    tensorProductToHahnModule ℤ R L (TauCeti.CurrentAlgebra.ofLoop R L p) =
      LieAlgebra.LoopAlgebra.toHahnModule R ℤ L p := by
  ext n
  rw [coeff_tensorProductToHahnModule, TauCeti.CurrentAlgebra.coeff_ofLoop,
    LieAlgebra.LoopAlgebra.coeff_toHahnModule]

end Current

end HahnModule
