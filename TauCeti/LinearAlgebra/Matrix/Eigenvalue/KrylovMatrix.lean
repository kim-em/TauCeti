/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic
public import TauCeti.LinearAlgebra.Matrix.Krylov
import scripts.DocRoles

set_option doc.verso true

/-!
# Krylov matrices of a Hessenberg reduction

The Krylov matrix {forward}`Matrix.krylovMatrix` $`A` $`x` of a square matrix $`A` of order $`n` and
a vector $`x` has the columns $`x, A x, \ldots, A^{n - 1} x`. Its columns span the Krylov space
{forward}`Matrix.krylov` $`A` $`x` $`n`.

If $`H` is upper Hessenberg, the Krylov matrix of $`H` at the first standard basis vector $`e_0` is
upper triangular, and its $`j`-th diagonal entry is the product $`h_{10} h_{21} \cdots h_{j, j-1}`
of the first $`j` subdiagonal entries of $`H`. Hence a reduction $`H = Q^H A Q` of $`A` to upper
Hessenberg form, with $`Q` unitary with first column $`q_0`, gives the factorization
$`K(A, q_0) = Q K(H, e_0)` of the Krylov matrix of $`A` at $`q_0` into a unitary and an upper
triangular factor. Nothing is claimed about the signs or the vanishing of the diagonal entries.

## Main results

* {forward}`Matrix.IsUpperHessenberg.isUpperTriangular_krylovMatrix`,
  {forward}`Matrix.IsUpperHessenberg.krylovMatrix_apply_self`: $`K(H, e_0)` is upper triangular,
  with the diagonal described above.
* {forward}`Matrix.conjTranspose_mul_krylovMatrix`,
  {forward}`Matrix.krylovMatrix_eq_mul_krylovMatrix`: the Krylov form
  $`Q^H K(A, q_0) = K(Q^H A Q, e_0)` of a unitary reduction to Hessenberg form.

## References

* L. N. Trefethen and D. Bau, _Numerical Linear Algebra_, SIAM, 1997, (33.6)–(33.7), p. 253.
-/

public section

namespace Matrix

variable {R : Type*} {n : ℕ}

section Hessenberg

/-- The Krylov matrix of an upper Hessenberg matrix at the first standard basis vector is upper
triangular. -/
theorem IsUpperHessenberg.isUpperTriangular_krylovMatrix [Semiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) :
    (krylovMatrix H (Pi.single 0 1)).IsUpperTriangular := fun i j hij ↦ by
  rw [krylovMatrix_apply, mulVec_single_one, col_apply,
    hH.pow_apply_eq_zero (by simpa using hij)]

/-- The {lean}`j`-th diagonal entry of the Krylov matrix of an upper Hessenberg matrix at the first
standard basis vector is the product $`h_{10} h_{21} \cdots h_{j, j-1}` of the first {lean}`j`
subdiagonal entries. -/
theorem IsUpperHessenberg.krylovMatrix_apply_self [CommSemiring R]
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hH : H.IsUpperHessenberg) (j : Fin (n + 1)) :
    krylovMatrix H (Pi.single 0 1) j j =
      ∏ i : Fin (n + 1) with i.val < j.val, H (i + 1) i := by
  rw [krylovMatrix_apply, mulVec_single_one, col_apply, hH.pow_apply_zero]

end Hessenberg

section Unitary

variable {A Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R}

/-- A unitary similarity with matrix {lean}`Q` transforms the Krylov matrix at the first column
$`q_0` of {lean}`Q` into the one at the first standard basis vector:
$`K(A, q_0) = Q K(Q^H A Q, e_0)`.
-/
theorem krylovMatrix_eq_mul_krylovMatrix [Semiring R] [StarRing R]
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R)) :
    krylovMatrix A (fun i ↦ Q i 0) = Q * krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) := by
  have h : Q * (Qᴴ * A * Q) = A * Q := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hQ, Matrix.one_mul]
  rw [mul_krylovMatrix h, mulVec_single_one]
  exact congrArg (krylovMatrix A) (funext fun i ↦ (col_apply Q 0 i).symm)

/-- *Krylov form of a reduction to Hessenberg form.* If $`H = Q^H A Q` is upper Hessenberg for a
unitary {lean}`Q` with first column $`q_0`, then $`Q^H K(A, q_0) = K(H, e_0)`, which is upper
triangular with $`j`-th diagonal entry $`h_{10} h_{21} \cdots h_{j, j-1}`. -/
theorem conjTranspose_mul_krylovMatrix [CommSemiring R] [StarRing R]
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R))
    (hH : (Qᴴ * A * Q).IsUpperHessenberg) :
    Qᴴ * krylovMatrix A (fun i ↦ Q i 0) = krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) ∧
      (krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1)).IsUpperTriangular ∧
      ∀ j, krylovMatrix (Qᴴ * A * Q) (Pi.single 0 1) j j =
        ∏ i : Fin (n + 1) with i.val < j.val, (Qᴴ * A * Q) (i + 1) i := by
  refine ⟨?_, hH.isUpperTriangular_krylovMatrix, hH.krylovMatrix_apply_self⟩
  rw [krylovMatrix_eq_mul_krylovMatrix hQ, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem hQ, Matrix.one_mul]

end Unitary

end Matrix
