/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Geometry.Lie.Exponential.OneParameter
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix exponential lines in the symplectic group

This file identifies the matrices over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` whose whole real
exponential line lies in the symplectic matrix group: they are exactly the elements of the
symplectic Lie algebra {name}`LieAlgebra.Symplectic.sp` over $`\mathbb{k}`.
It is the symplectic companion of the orthogonal characterization in
{module -checked}`TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal`. Over $`\mathbb{R}`
this is the Lie algebra of the real symplectic group $`\operatorname{Sp}(2n, \mathbb{R})`; over
$`\mathbb{C}` it is the real Lie algebra underlying $`\operatorname{Sp}(2n, \mathbb{C})`, whose
intersection with the skew-Hermitian matrices is the Lie algebra of the compact symplectic group.

Both directions run through the conjugated form $`A^T = J \cdot (-A) \cdot J^{-1}` of
skew-adjointness, since that is the shape the exponential transports: it becomes
$`(\exp A)^T = J \cdot (\exp A)^{-1} \cdot J^{-1}`, which is the symplectic condition. Conversely
the symplectic condition holds along the whole line, so the exponential lines of $`A^T` and of
$`J \cdot (-A) \cdot J^{-1}` coincide and their generators agree.

Because a symplectic matrix has determinant one (Mathlib's {name}`SymplecticGroup.det_eq_one`), the
exponential of an element of {name}`LieAlgebra.Symplectic.sp` lands in the special linear group as
well.

## Main results

* {forward}`Matrix.exp_mem_symplecticGroup_of_mem_sp`: the exponential of an element of the
  symplectic Lie algebra is symplectic.
* {forward}`Matrix.det_exp_eq_one_of_mem_sp`: that exponential has determinant one.
* {forward}`Matrix.forall_exp_smul_mem_symplecticGroup_iff_mem_sp`: a matrix generates a
  one-parameter subgroup of the symplectic group exactly when it lies in the symplectic Lie algebra.
* {forward}`Matrix.IsHermitian.exp_mem_symplecticGroup_iff`: a Hermitian matrix has symplectic
  exponential exactly when it lies in the symplectic Lie algebra.
-/

public section

open NormedSpace
open scoped Matrix Matrix.Norms.Operator

noncomputable section

namespace Matrix

variable {l : Type*} [DecidableEq l] [Fintype l] {𝕜 : Type*} [RCLike 𝕜]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The matrix exponential of an element of the symplectic Lie algebra is symplectic. -/
theorem exp_mem_symplecticGroup_of_mem_sp (A : Matrix (l ⊕ l) (l ⊕ l) 𝕜)
    (hA : A ∈ LieAlgebra.Symplectic.sp l 𝕜) :
    exp A ∈ symplecticGroup l 𝕜 := by
  rw [SymplecticGroup.mem_iff']
  have hT : (exp A)ᵀ * J l 𝕜 = J l 𝕜 * exp (-A) := by
    rw [← eq_J_conj_iff_mul_J_eq, ← exp_transpose,
      (LieAlgebra.Symplectic.mem_sp_iff_transpose_eq_J_conj_neg A).mp hA,
      exp_conj _ _ (isUnit_J l 𝕜)]
  have hinv : exp (-A) * exp A = 1 := by
    rw [← exp_add_of_commute _ _ ((Commute.refl A).neg_left), neg_add_cancel, NormedSpace.exp_zero]
  rw [hT, mul_assoc, hinv, mul_one]

/-- The exponential of an element of the symplectic Lie algebra has determinant one. -/
theorem det_exp_eq_one_of_mem_sp (A : Matrix (l ⊕ l) (l ⊕ l) 𝕜)
    (hA : A ∈ LieAlgebra.Symplectic.sp l 𝕜) : (exp A).det = 1 :=
  SymplecticGroup.det_eq_one (exp_mem_symplecticGroup_of_mem_sp A hA)

/-- A matrix generates a one-parameter subgroup of the symplectic group exactly when it is
skew-adjoint for the canonical skew-symmetric matrix, that is, exactly when it lies in the
symplectic Lie algebra. The one-parameter subgroup is real, $`t \mapsto \exp (t \cdot A)` with
$`t : \mathbb{R}`, also when $`\mathbb{k} = \mathbb{C}`. -/
@[simp]
theorem forall_exp_smul_mem_symplecticGroup_iff_mem_sp (A : Matrix (l ⊕ l) (l ⊕ l) 𝕜) :
    (∀ t : ℝ, exp (t • A) ∈ symplecticGroup l 𝕜) ↔ A ∈ LieAlgebra.Symplectic.sp l 𝕜 := by
  constructor
  · intro h
    rw [LieAlgebra.Symplectic.mem_sp_iff_transpose_eq_J_conj_neg]
    refine TauCeti.eq_of_forall_exp_smul_eq fun s => ?_
    calc exp (s • Aᵀ)
        = (exp (s • A))ᵀ := by rw [← Matrix.transpose_smul, exp_transpose]
      _ = J l 𝕜 * (exp (s • A))⁻¹ * (J l 𝕜)⁻¹ :=
          SymplecticGroup.transpose_eq_J_conj_inv (h s)
      _ = J l 𝕜 * exp (s • (-A)) * (J l 𝕜)⁻¹ := by rw [smul_neg, exp_neg]
      _ = exp (s • (J l 𝕜 * (-A) * (J l 𝕜)⁻¹)) := by
          rw [← exp_conj _ _ (isUnit_J l 𝕜)]
          congr 1
          simp only [smul_mul_assoc, mul_smul_comm]
  · intro hA t
    exact exp_mem_symplecticGroup_of_mem_sp (t • A)
      (((LieAlgebra.Symplectic.sp l 𝕜).toSubmodule.restrictScalars ℝ).smul_mem t hA)

/-- *A Hermitian matrix has symplectic exponential exactly when it lies in the symplectic Lie
algebra*: by injectivity of the exponential on Hermitian matrices, the symplectic condition
$`\exp X^T = (\exp X)^T = J (\exp X)^{-1} J^{-1} = \exp (J (-X) J^{-1})` forces
$`X^T = J (-X) J^{-1}`. Over $`\mathbb{R}` this says a symmetric matrix has exponential in
$`\operatorname{Sp}(2n, \mathbb{R})` exactly when it lies in $`\mathfrak{sp}(2n, \mathbb{R})`. -/
theorem IsHermitian.exp_mem_symplecticGroup_iff {X : Matrix (l ⊕ l) (l ⊕ l) 𝕜}
    (hX : X.IsHermitian) :
    NormedSpace.exp X ∈ symplecticGroup l 𝕜 ↔ X ∈ LieAlgebra.Symplectic.sp l 𝕜 := by
  refine ⟨fun h ↦ ?_, exp_mem_symplecticGroup_of_mem_sp X⟩
  -- `J (-X) J⁻¹ = J (-X) Jᴴ` is Hermitian, as `J` is unitary.
  have hJX : (J l 𝕜 * (-X) * (J l 𝕜)⁻¹).IsHermitian := by
    have h := isHermitian_mul_mul_conjTranspose (J l 𝕜) hX.neg
    rwa [← star_eq_conjTranspose, star_J, ← J_inv] at h
  rw [LieAlgebra.Symplectic.mem_sp_iff_transpose_eq_J_conj_neg, ← hX.transpose.exp_eq_exp_iff hJX]
  calc NormedSpace.exp Xᵀ = (NormedSpace.exp X)ᵀ := exp_transpose X
    _ = J l 𝕜 * (NormedSpace.exp X)⁻¹ * (J l 𝕜)⁻¹ := SymplecticGroup.transpose_eq_J_conj_inv h
    _ = NormedSpace.exp (J l 𝕜 * (-X) * (J l 𝕜)⁻¹) := by rw [exp_conj _ _ (isUnit_J l 𝕜), exp_neg]

end Matrix
