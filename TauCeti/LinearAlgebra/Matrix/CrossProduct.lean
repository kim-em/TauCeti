/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.UnitaryGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# How a matrix interacts with the cross product

A $`3 \times 3` matrix $`M` acts on $`R^3`, and the cross product is a bilinear map
$`R^3 \times R^3 \to R^3`, so one may ask how the two compose. The answer is the Cauchy--Binet
identity $`(M u) \times (M w) = \operatorname{adj}(M)^T (u \times w)`. For an orthogonal matrix
$`\operatorname{adj}(M) = \det M \cdot M^T`, so rotations preserve the cross product and reflections
reverse it. Replacing $`M` by $`1 + \varepsilon M` and reading off the linear term in $`\varepsilon`
gives the infinitesimal form

$`(M u) \times w + u \times (M w) = \operatorname{tr}(M) \cdot (u \times w) - M^T (u \times w)`.

So the cross product is _not_ preserved by an arbitrary matrix, but a trace-zero matrix acts on it
as a derivation with $`-M^T` in the target slot, which is the form the identity is used in.

The *hat map* $`u \mapsto \hat{u}` ({forward}`TauCeti.crossProductMatrix`) sends $`u` to the matrix
of the linear map $`v \mapsto u \times v`. The matrix {forward_lean}`û` is skew-symmetric, and the
commutator of two such matrices is the matrix of the cross product of their vectors:
$`[\hat{u}, \hat{v}] = (u \times v)^\wedge`.

## Main definitions

* {forward}`TauCeti.crossProductMatrix` applied to $`R`: the hat map $`u \mapsto \hat{u}`, the
  matrix of $`v \mapsto u \times v`.

## Main results

* {forward}`Matrix.mulVec_cross_mulVec`: the Cauchy--Binet identity.
* {forward}`Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup`: orthogonal matrices preserve the
  cross product up to their determinant.
* {forward}`Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup`: rotations preserve the cross
  product.
* {forward}`Matrix.mulVec_cross_add_cross_mulVec`: its infinitesimal form.
* {forward}`Matrix.mulVec_cross_add_cross_mulVec_of_trace_eq_zero`: its trace-zero case.
* {forward}`Matrix.det_eq_one_of_mulVec_cross`: a matrix preserving the cross product with unit
  determinant has determinant one.
* {forward}`TauCeti.transpose_crossProductMatrix`: the matrix {forward_lean}`û` is skew-symmetric.
* {forward}`TauCeti.mul_crossProductMatrix_mul_transpose_of_mem_orthogonalGroup`:
  $`M \hat{u} M^T = \det M \cdot (M u)^\wedge` for an orthogonal matrix $`M`.
* {forward}`TauCeti.crossProductMatrix_cross`:
  $`(u \times v)^\wedge = \hat{u} \hat{v} - \hat{v} \hat{u}`.
* {forward}`TauCeti.mul_crossProductMatrix_mul_transpose`: a rotation $`M` conjugates
  {forward_lean}`û` to $`(M u)^\wedge`.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- *The Cauchy--Binet identity for the cross product.* A matrix {lean}`M` sends the cross product
of {lean}`u` and {lean}`w` to the cross product of their images up to the transposed adjugate of
{lean}`M`: $`(M u) \times (M w) = \operatorname{adj}(M)^T (u \times w)`. -/
theorem _root_.Matrix.mulVec_cross_mulVec (M : Matrix (Fin 3) (Fin 3) R) (u w : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ w) = M.adjugateᵀ *ᵥ (u ⨯₃ w) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, vec3_dotProduct, Matrix.adjugate_fin_three,
      Matrix.vecHead, Matrix.vecTail] <;>
    ring

/-- *Orthogonal matrices preserve the cross product up to their determinant*:
$`(M u) \times (M w) = \det M \cdot M (u \times w)` for $`M \in O(3)`. The adjugate of an orthogonal
matrix is its determinant times its transpose. A reflection, of determinant $`-1`, reverses the
cross product. -/
theorem _root_.Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup
    {M : Matrix (Fin 3) (Fin 3) R} (hM : M ∈ orthogonalGroup (Fin 3) R) (u w : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ w) = M.det • M *ᵥ (u ⨯₃ w) := by
  rw [Matrix.mulVec_cross_mulVec,
    adjugate_eq_det_smul_of_mul_eq_one ((mem_orthogonalGroup_iff _ _).1 hM), transpose_smul,
    transpose_transpose, smul_mulVec]

/-- *Rotations preserve the cross product*: $`(M u) \times (M w) = M (u \times w)` for
$`M \in \operatorname{SO}(3)`, the case {lean}`det M = 1` of
{name}`Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup`. The converse direction is
{forward}`Matrix.det_eq_one_of_mulVec_cross`. -/
theorem _root_.Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup
    {M : Matrix (Fin 3) (Fin 3) R} (hM : M ∈ specialOrthogonalGroup (Fin 3) R) (u w : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ w) = M *ᵥ (u ⨯₃ w) := by
  rw [Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup (mem_specialOrthogonalGroup_iff.1 hM).1,
    (mem_specialOrthogonalGroup_iff.1 hM).2, one_smul]

/-- *A matrix acting on a cross product.* Applying {lean}`M` to one factor at a time and adding
gives the trace of {lean}`M` times the cross product, corrected by $`-M^T` applied to it. This is
the derivative at the identity of the Cauchy--Binet identity
$`(M u) \times (M w) = \operatorname{adj}(M)^T (u \times w)`.
-/
theorem _root_.Matrix.mulVec_cross_add_cross_mulVec (M : Matrix (Fin 3) (Fin 3) R)
    (u w : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ w + u ⨯₃ (M *ᵥ w) = M.trace • (u ⨯₃ w) - Mᵀ *ᵥ (u ⨯₃ w) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, vec3_dotProduct, Matrix.transpose_apply,
      Matrix.trace_fin_three, Matrix.vecHead, Matrix.vecTail] <;>
    ring

/-- *A trace-zero matrix acts on the cross product as a derivation*, with the transpose acting on
the target: $`(M u) \times w + u \times (M w) = -(M^T (u \times w))`. -/
theorem _root_.Matrix.mulVec_cross_add_cross_mulVec_of_trace_eq_zero
    (M : Matrix (Fin 3) (Fin 3) R) (hM : M.trace = 0) (u w : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ w + u ⨯₃ (M *ᵥ w) = -(Mᵀ *ᵥ (u ⨯₃ w)) := by
  rw [Matrix.mulVec_cross_add_cross_mulVec, hM, zero_smul, zero_sub]

/-- *A matrix preserving the cross product with unit determinant has determinant one*: if
$`M (x \times y) = (M x) \times (M y)` for all $`x`, $`y` and {lean}`det M` is a unit, then
{lean}`det M = 1`. The unit hypothesis cannot be dropped, since the zero matrix preserves the cross
product. Orthogonal matrices have unit determinant, so an orthogonal matrix preserving the cross
product is a rotation; this is the converse of
{name}`Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup`. -/
theorem _root_.Matrix.det_eq_one_of_mulVec_cross {M : Matrix (Fin 3) (Fin 3) R}
    (hM : IsUnit M.det) (h : ∀ x y, M *ᵥ (x ⨯₃ y) = (M *ᵥ x) ⨯₃ (M *ᵥ y)) : M.det = 1 := by
  -- By Cauchy--Binet, `M` agrees with `(adj M)ᵀ` on cross products, and each basis vector is a
  -- cross product of basis vectors, so `M = (adj M)ᵀ`. Taking determinants gives
  -- `det M = (det M)²`, and cancelling the unit `det M` gives `det M = 1`.
  have hadj : M = M.adjugateᵀ := by
    refine ext_of_mulVec_single fun i ↦ ?_
    have hi : Pi.single i 1 = Pi.single (i + 1) 1 ⨯₃ Pi.single (i + 2) (1 : R) := by
      fin_cases i <;> ext j <;> fin_cases j <;> simp [cross_apply]
    rw [hi, h, mulVec_cross_mulVec]
  refine hM.mul_eq_left.mp ?_
  conv_rhs => rw [hadj, det_transpose, det_adjugate]
  simp [sq]

/-! ### The hat map -/

variable (R) in
/-- The *hat map* $`u \mapsto \hat{u}`, sending $`u` to the matrix of the linear map
$`v \mapsto u \times v` ({forward}`TauCeti.crossProductMatrix_mulVec`). -/
def crossProductMatrix : (Fin 3 → R) →ₗ[R] Matrix (Fin 3) (Fin 3) R :=
  LinearMap.toMatrix'.toLinearMap ∘ₗ crossProduct

/-- The matrix {forward_lean}`û` acts on vectors by the cross product with {lean}`u`. -/
@[simp]
theorem crossProductMatrix_mulVec (u v : Fin 3 → R) :
    crossProductMatrix R u *ᵥ v = u ⨯₃ v :=
  LinearMap.toMatrix'_mulVec _ v

/-- The entries of {forward_lean}`û`. -/
theorem crossProductMatrix_apply (u : Fin 3 → R) :
    crossProductMatrix R u = !![0, -u 2, u 1; u 2, 0, -u 0; -u 1, u 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossProductMatrix, LinearMap.toMatrix'_apply, cross_apply]

/-- The matrix {forward_lean}`û` is skew-symmetric. -/
@[simp]
theorem transpose_crossProductMatrix (u : Fin 3 → R) :
    (crossProductMatrix R u)ᵀ = -crossProductMatrix R u := by
  rw [crossProductMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- *Conjugating the hat matrix by an orthogonal matrix*:
$`M \hat{u} M^T = \det M \cdot (M u)^\wedge` for $`M \in O(3)`, since {lean}`M` preserves the cross
product up to its determinant ({name}`Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup`) and
{lean}`det M ^ 2 = 1`. -/
theorem mul_crossProductMatrix_mul_transpose_of_mem_orthogonalGroup
    {M : Matrix (Fin 3) (Fin 3) R} (hM : M ∈ orthogonalGroup (Fin 3) R) (u : Fin 3 → R) :
    M * crossProductMatrix R u * Mᵀ = M.det • crossProductMatrix R (M *ᵥ u) := by
  have hMMt : M * Mᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hM
  have hdet : M.det * M.det = 1 := by
    simpa [det_transpose] using congrArg det hMMt
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  have h := Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup hM u (Mᵀ *ᵥ v)
  rw [mulVec_mulVec, hMMt, one_mulVec] at h
  simp only [toLin'_apply', mulVecLin_apply, ← mulVec_mulVec, crossProductMatrix_mulVec,
    smul_mulVec, h, smul_smul, hdet, one_smul]

/-- *The hat map is a Lie algebra homomorphism.* The matrix of {lean}`u ⨯₃ v` is the commutator of
the matrices of {lean}`u` and {lean}`v`; this is the Jacobi identity of the cross product. -/
theorem crossProductMatrix_cross (u v : Fin 3 → R) :
    crossProductMatrix R (u ⨯₃ v) = crossProductMatrix R u * crossProductMatrix R v -
      crossProductMatrix R v * crossProductMatrix R u := by
  refine Matrix.toLin'.injective (LinearMap.ext fun w ↦ ?_)
  simp only [toLin'_apply', mulVecLin_apply, sub_mulVec, ← mulVec_mulVec, crossProductMatrix_mulVec,
    cross_cross]

/-- *Rotations act on hat matrices by rotating the vector*: $`M \hat{u} M^T = (M u)^\wedge` for
$`M \in \operatorname{SO}(3)`. This is the adjoint action of $`\operatorname{SO}(3)` on
$`\operatorname{so}(3)` in the coordinates of the hat map. -/
theorem mul_crossProductMatrix_mul_transpose {M : Matrix (Fin 3) (Fin 3) R}
    (hM : M ∈ specialOrthogonalGroup (Fin 3) R) (u : Fin 3 → R) :
    M * crossProductMatrix R u * Mᵀ = crossProductMatrix R (M *ᵥ u) := by
  refine ext_of_mulVec_single fun i ↦ ?_
  have hMMt : M * Mᵀ = 1 := (mem_orthogonalGroup_iff _ _).1 hM.1
  simp only [← mulVec_mulVec, crossProductMatrix_mulVec]
  rw [← mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hM]
  simp only [mulVec_mulVec, hMMt, one_mulVec]

end TauCeti
