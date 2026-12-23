/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.HermitianDilation
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.LinearAlgebra.Charpoly.CyclicBlock
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectrum of the Hermitian dilation of a matrix

For a matrix $`A`, the Hermitian dilation is the block matrix
$`\begin{pmatrix} 0 & A^H \\ A & 0 \end{pmatrix}`. Its eigenvalues are the singular values of $`A`
and their negatives, and a singular value decomposition of $`A` gives an orthonormal eigenbasis of
the dilation. This is how singular value problems are turned into Hermitian eigenvalue problems.

For an $`m \times n` matrix $`A` with singular values $`\sigma_i`, the characteristic polynomial of
the dilation satisfies $`X^n \chi(X) = X^m \prod (X - \sigma_i)(X + \sigma_i)`, the product over
$`i < n`. For a square matrix the powers of $`X` cancel, and the decreasing eigenvalues of the
dilation of order $`2n` are $`\sigma_0, \ldots, \sigma_{n-1}, -\sigma_{n-1}, \ldots, -\sigma_0`.

If $`A V = U \Sigma` and $`A^H U = V \Sigma`, as for a singular value decomposition
$`U^H A V = \Sigma` with a real diagonal $`\Sigma`, then
$`\begin{pmatrix} 0 & A^H \\ A & 0 \end{pmatrix} W = W \operatorname{diag}(\Sigma, -\Sigma)` for
$`W = [[V, V], [U, -U]]`. When $`U` and $`V` have orthonormal columns, so has $`W / \sqrt{2}`.

The operator form of these eigenvector relations, for
{name (scope := "TauCeti.Analysis.InnerProductSpace.HermitianDilation.Basic")}`LinearMap.hermitianDilation`,
is in {module -checked}`TauCeti.Analysis.InnerProductSpace.HermitianDilation.Spectrum`, and the
empirical spectral measure of the dilation is
{name (scope := "TauCeti.Analysis.Matrix.SpectralMeasure.HermitianDilation")}`Matrix.spectralMeasure_fromBlocks_zero_conjTranspose`.

## Main statements

* {forward}`Matrix.X_pow_mul_charpoly_fromBlocks_zero_conjTranspose`: the characteristic polynomial
  of the dilation of a rectangular matrix.
* {forward}`Matrix.charpoly_fromBlocks_zero_conjTranspose`: the characteristic polynomial of the
  dilation of a square matrix is $`\prod (X - \sigma_i)(X + \sigma_i)`.
* {forward}`Matrix.eigenvalues₀_fromBlocks_zero_conjTranspose`: the decreasing eigenvalues of the
  dilation of a square matrix.
* {forward}`Matrix.fromBlocks_zero_conjTranspose_mul_fromBlocks_self_self_neg`: the block
  eigenvector equation.
* {forward}`Matrix.fromBlocks_zero_conjTranspose_mul_fromBlocks_self_self_neg_of_unitary`: the block
  eigenvector equation from a unitary singular value decomposition $`U^H A V = \Sigma`.
* {forward}`Matrix.inv_sqrt_two_smul_fromBlocks_self_self_neg_mem_unitary`: the eigenvector matrix,
  scaled by $`1 / \sqrt{2}`, is unitary.

## References

* L. N. Trefethen and D. Bau, _Numerical Linear Algebra_, SIAM (1997), Lecture 31,
  equations (31.2)–(31.3).
* R. A. Horn and C. R. Johnson, _Matrix Analysis_, second edition, Cambridge University Press
  (2013), Theorem 7.3.3.
-/

public section

noncomputable section

open Polynomial

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-! ### The characteristic polynomial -/

section Charpoly

variable [DecidableEq m] [DecidableEq n]

/-- *The characteristic polynomial of the Hermitian dilation*, rectangular form: for an
$`m \times n` matrix {lean}`A` with singular values $`\sigma_i`, the characteristic polynomial
$`\chi` of $`\begin{pmatrix} 0 & A^H \\ A & 0 \end{pmatrix}` satisfies
$`X^n \chi = X^m \prod (X - \sigma_i)(X + \sigma_i)`, the product over $`i < n`.
-/
theorem X_pow_mul_charpoly_fromBlocks_zero_conjTranspose (A : Matrix m n 𝕜) :
    X ^ Fintype.card n * (fromBlocks 0 Aᴴ A 0).charpoly =
      X ^ Fintype.card m * ∏ i : Fin (Fintype.card n),
        (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
          (X + C (A.toEuclideanLin.singularValues i : 𝕜)) := by
  rw [X_pow_mul_charpoly_fromBlocks_zero₁₁_zero₂₂, charpoly_conjTranspose_mul_self, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_sub, expand_X, expand_C, C_pow]
  ring

/-- *The characteristic polynomial of the Hermitian dilation* of a square matrix {lean}`A` with
singular values $`\sigma_i` is $`\prod (X - \sigma_i)(X + \sigma_i)`: the eigenvalues of
{lean}`[[0, Aᴴ], [A, 0]]` are the $`\pm\sigma_i`, with multiplicity. -/
theorem charpoly_fromBlocks_zero_conjTranspose (A : Matrix n n 𝕜) :
    (fromBlocks 0 Aᴴ A 0).charpoly =
      ∏ i : Fin (Fintype.card n), (X - C (A.toEuclideanLin.singularValues i : 𝕜)) *
        (X + C (A.toEuclideanLin.singularValues i : 𝕜)) :=
  mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) (X_pow_mul_charpoly_fromBlocks_zero_conjTranspose A)

/-- *The eigenvalues of the Hermitian dilation.* For a square matrix {lean}`A` of order $`N` with
singular values $`\sigma_i`, the decreasing eigenvalues of {lean}`[[0, Aᴴ], [A, 0]]` are
$`\sigma_0, \ldots, \sigma_{N-1}, -\sigma_{N-1}, \ldots, -\sigma_0`: the {lean}`k`th one is
$`\sigma_k` for $`k < N` and $`-\sigma_{2N-1-k}` for $`N \le k`. -/
theorem eigenvalues₀_fromBlocks_zero_conjTranspose (A : Matrix n n 𝕜)
    (k : Fin (Fintype.card (n ⊕ n))) :
    (isHermitian_fromBlocks_zero_conjTranspose A).eigenvalues₀ k =
      if (k : ℕ) < Fintype.card n then A.toEuclideanLin.singularValues k
      else -A.toEuclideanLin.singularValues (2 * Fintype.card n - 1 - k) := by
  set σ := A.toEuclideanLin.singularValues
  set N := Fintype.card n
  set μ : Fin (Fintype.card (n ⊕ n)) → ℝ := fun k ↦
    if (k : ℕ) < N then σ k else -σ (2 * N - 1 - k)
  have hμ : Antitone μ := by
    intro a b hab
    have hab' : (a : ℕ) ≤ b := hab
    simp only [μ]
    split_ifs with hb ha ha
    · exact LinearMap.singularValues_antitone _ hab'
    · omega
    · linarith [LinearMap.singularValues_nonneg A.toEuclideanLin a,
        LinearMap.singularValues_nonneg A.toEuclideanLin (2 * N - 1 - b)]
    · exact neg_le_neg (LinearMap.singularValues_antitone _ (by omega))
  refine congrFun ((isHermitian_fromBlocks_zero_conjTranspose A).eigenvalues₀_eq_of_charpoly_eq
    hμ ?_) k
  have hcard : N + N = Fintype.card (n ⊕ n) := (Fintype.card_sum ..).symm
  rw [charpoly_fromBlocks_zero_conjTranspose, Finset.prod_mul_distrib,
    ← (finCongr hcard).prod_comp, Fin.prod_univ_add,
    ← Equiv.prod_comp Fin.revPerm fun i : Fin N ↦ X + C (σ i : 𝕜)]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · simp [μ, σ]
  · have h : 2 * N - 1 - (i + N) = N - (i + 1) := by omega
    simp [μ, σ, h, Fin.val_rev, sub_eq_add_neg]

end Charpoly

/-! ### Eigenvectors -/

section Eigenvectors

variable {α l : Type*}

/-- *Eigenvectors of the Hermitian dilation.* If $`A V = U \Sigma` and $`A^H U = V \Sigma`, then
$`W = [[V, V], [U, -U]]` satisfies
$`\begin{pmatrix} 0 & A^H \\ A & 0 \end{pmatrix} W = W \operatorname{diag}(\Sigma, -\Sigma)`. For a
diagonal $`\Sigma` the columns $`(v_i, u_i)` and $`(v_i, -u_i)` of $`W` satisfy the eigenvalue
equations of the dilation for $`\Sigma_{ii}` and $`-\Sigma_{ii}`, so they are eigenvectors whenever
they are nonzero (for instance when {lean}`U` or {lean}`V` has orthonormal columns). -/
theorem fromBlocks_zero_conjTranspose_mul_fromBlocks_self_self_neg [Fintype l]
    [NonUnitalNonAssocRing α] [Star α]
    {A : Matrix m n α} {U : Matrix m l α} {V : Matrix n l α} {S : Matrix l l α}
    (hV : A * V = U * S) (hU : Aᴴ * U = V * S) :
    fromBlocks 0 Aᴴ A 0 * fromBlocks V V U (-U) =
      fromBlocks V V U (-U) * fromBlocks S 0 0 (-S) := by
  simp [fromBlocks_multiply, hV, hU]

/-- If {lean}`U` and {lean}`V` have orthonormal columns, then so has $`[[V, V], [U, -U]]` up to the
factor $`\sqrt{2}`: its Gram matrix is $`2`. -/
theorem conjTranspose_fromBlocks_self_self_neg_mul_self [DecidableEq l] [Ring α] [StarRing α]
    {U : Matrix m l α} {V : Matrix n l α} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (fromBlocks V V U (-U))ᴴ * fromBlocks V V U (-U) = 2 := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [hU, hV, conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_neg_cancel]
  rw [← one_add_one_eq_two, ← fromBlocks_one, fromBlocks_add, add_zero]

/-- If {lean}`U` and {lean}`V` are unitary, then so is $`[[V, V], [U, -U]] / \sqrt{2}`. -/
theorem inv_sqrt_two_smul_fromBlocks_self_self_neg_mem_unitary [DecidableEq n]
    {U V : Matrix n n 𝕜} (hU : U ∈ unitary (Matrix n n 𝕜)) (hV : V ∈ unitary (Matrix n n 𝕜)) :
    (√2)⁻¹ • fromBlocks V V U (-U) ∈ unitary (Matrix (n ⊕ n) (n ⊕ n) 𝕜) := by
  refine mem_unitaryGroup_iff'.mpr ?_
  rw [star_eq_conjTranspose, conjTranspose_smul, smul_mul_smul_comm,
    conjTranspose_fromBlocks_self_self_neg_mul_self (Unitary.star_mul_self_of_mem hU)
      (Unitary.star_mul_self_of_mem hV)]
  simp [← mul_inv, inv_smul_eq_iff₀, two_smul, one_add_one_eq_two]

/-- *Eigenvectors of the Hermitian dilation from a singular value decomposition.* If
$`U^H A V = \Sigma` with {lean}`U`, {lean}`V` unitary and $`\Sigma` Hermitian, such as the real
diagonal of the singular values of {lean}`A`, then
$`\begin{pmatrix} 0 & A^H \\ A & 0 \end{pmatrix} W = W \operatorname{diag}(\Sigma, -\Sigma)` for
$`W = [[V, V], [U, -U]]`. -/
theorem fromBlocks_zero_conjTranspose_mul_fromBlocks_self_self_neg_of_unitary [DecidableEq n]
    [Ring α] [StarRing α] {A U V S : Matrix n n α} (hU : U ∈ unitary (Matrix n n α))
    (hV : V ∈ unitary (Matrix n n α)) (hS : Uᴴ * A * V = S) (hSh : S.IsHermitian) :
    fromBlocks 0 Aᴴ A 0 * fromBlocks V V U (-U) =
      fromBlocks V V U (-U) * fromBlocks S 0 0 (-S) := by
  have hU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  have hV' : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hV
  refine fromBlocks_zero_conjTranspose_mul_fromBlocks_self_self_neg ?_ ?_
  · rw [← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  · rw [← hSh.eq, ← hS, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul]

end Eigenvectors

end Matrix
