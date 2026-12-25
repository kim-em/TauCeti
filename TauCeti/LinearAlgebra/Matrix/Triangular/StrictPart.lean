/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# The strictly lower and upper triangular parts of a matrix

For a square matrix $`A` with ordered indices, {forward}`Matrix.strictLowerPart` of $`A` keeps the
entries $`A(i, j)` with $`j < i` and {forward}`Matrix.strictUpperPart` of $`A` keeps the entries
with $`i < j`; all other entries are $`0`. With $`D` the matrix {name}`Matrix.diagonal` of
{name}`Matrix.diag` of $`A`, $`L = \operatorname{strictLowerPart}(A)` and
$`U = \operatorname{strictUpperPart}(A)`, a square matrix splits as $`A = D + L + U`. This splitting
is the base of the Jacobi and the successive over-relaxation iterations.

## Main declarations

* {forward}`Matrix.strictLowerPart` of $`A`, {forward}`Matrix.strictUpperPart` of $`A`: the strictly
  lower and upper triangular parts of $`A`.
* {forward}`Matrix.isLowerTriangular_strictLowerPart`,
  {forward}`Matrix.isUpperTriangular_strictUpperPart`: the two parts are triangular.
* {forward}`Matrix.conjTranspose_strictLowerPart`, {forward}`Matrix.conjTranspose_strictUpperPart`:
  conjugate transposition exchanges the two parts, so $`L^{\mathsf{H}} = U` for a Hermitian matrix.
* {forward}`Matrix.diagonal_diag_add_strictLowerPart_add_strictUpperPart`: $`D + L + U = A`.
-/

public section

namespace Matrix

variable {ι R : Type*}

section Parts

variable [Zero R] [LT ι] [DecidableLT ι]

/-- The strictly lower triangular part of a square matrix: the entries $`A(i, j)` with $`j < i`, and
$`0` elsewhere. -/
def strictLowerPart (A : Matrix ι ι R) : Matrix ι ι R :=
  of fun i j ↦ if j < i then A i j else 0

/-- The strictly upper triangular part of a square matrix: the entries $`A(i, j)` with $`i < j`, and
$`0` elsewhere. -/
def strictUpperPart (A : Matrix ι ι R) : Matrix ι ι R :=
  of fun i j ↦ if i < j then A i j else 0

/-- The entries of the strictly lower triangular part. -/
@[simp]
theorem strictLowerPart_apply (A : Matrix ι ι R) (i j : ι) :
    strictLowerPart A i j = if j < i then A i j else 0 :=
  (rfl)

/-- The entries of the strictly upper triangular part. -/
@[simp]
theorem strictUpperPart_apply (A : Matrix ι ι R) (i j : ι) :
    strictUpperPart A i j = if i < j then A i j else 0 :=
  (rfl)

end Parts

section ConjTranspose

variable [LT ι] [DecidableLT ι] [AddMonoid R] [StarAddMonoid R]

/-- The conjugate transpose of the strictly lower triangular part of {lean}`A` is the strictly upper
triangular part of {lean}`Aᴴ`. -/
@[simp]
theorem conjTranspose_strictLowerPart (A : Matrix ι ι R) :
    (strictLowerPart A)ᴴ = strictUpperPart Aᴴ := by
  ext i j
  simp only [conjTranspose_apply, strictLowerPart_apply, strictUpperPart_apply]
  split_ifs <;> simp

/-- The conjugate transpose of the strictly upper triangular part of {lean}`A` is the strictly lower
triangular part of {lean}`Aᴴ`. -/
@[simp]
theorem conjTranspose_strictUpperPart (A : Matrix ι ι R) :
    (strictUpperPart A)ᴴ = strictLowerPart Aᴴ := by
  ext i j
  simp only [conjTranspose_apply, strictLowerPart_apply, strictUpperPart_apply]
  split_ifs <;> simp

end ConjTranspose

section Triangular

variable [Preorder ι] [DecidableLT ι]

/-- The strictly lower triangular part of a matrix is lower triangular. -/
theorem isLowerTriangular_strictLowerPart [Zero R] (A : Matrix ι ι R) :
    (strictLowerPart A).IsLowerTriangular := fun i j hij ↦ by
  have hij : i < j := OrderDual.toDual_lt_toDual.mp hij
  simp [hij.not_gt]

/-- The strictly upper triangular part of a matrix is upper triangular. -/
theorem isUpperTriangular_strictUpperPart [Zero R] (A : Matrix ι ι R) :
    (strictUpperPart A).IsUpperTriangular := fun i j hij ↦ by
  -- `IsUpperTriangular` unfolds to `BlockTriangular id`, so `hij : id j < id i` is `j < i`.
  have hij : j < i := hij
  simp [hij.not_gt]

end Triangular

section LinearOrder

variable [LinearOrder ι]

/-- A square matrix is the sum of its diagonal part, its strictly lower triangular part and its
strictly upper triangular part. -/
theorem diagonal_diag_add_strictLowerPart_add_strictUpperPart [AddZeroClass R]
    (A : Matrix ι ι R) :
    diagonal A.diag + strictLowerPart A + strictUpperPart A = A := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [diagonal_apply_ne _ h.ne, h, h.not_gt]
  · simp
  · simp [diagonal_apply_ne _ h.ne', h, h.not_gt]

end LinearOrder

end Matrix
