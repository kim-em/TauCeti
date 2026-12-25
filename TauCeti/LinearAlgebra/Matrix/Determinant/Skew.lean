/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinants of skew-symmetric matrices and of even symmetric matrices

The determinant of a skew-symmetric matrix $`M` ($`M^T = -M`) with zero diagonal over a commutative
ring is a square: by Cayley's identity $`\det M = \operatorname{Pf}(M)^2`
({name}`Matrix.pfaffian_sq`). When zero is the only element that doubles to zero, as over
$`\mathbb{Z}`, the diagonal vanishes automatically. In size two the Pfaffian is the single entry
$`S(0, 1)`, and congruence multiplies it by the determinant: $`M S M^T = \det M \cdot S`.

A symmetric integer matrix $`A` with even diagonal, of size $`2k`, splits as $`A = S + S^T`. The
polynomial $`q(X) = \det (X \cdot S^T + S)` has degree at most $`2k` and is its own reflection at
$`2k`, because reflecting the entries transposes the matrix; its coefficients are therefore
palindromic. Comparing $`q(1) = \det (S + S^T)` with $`q(-1) = \det (S - S^T)` through the
palindromic coefficients shows that $`(-1)^k \det (S + S^T) \equiv \det (S - S^T)` modulo $`4`, over
any commutative ring. Since $`S - S^T` is skew-symmetric its determinant is a square, so
$`(-1)^k \det A \equiv 0` or $`1` modulo $`4`: the signed determinant of an even symmetric integer
matrix of even size is a discriminant. For the Gram matrix
$`\begin{pmatrix} 2a & b \\ b & 2c \end{pmatrix}` of a binary form this is
$`b^2 - 4ac \equiv b^2(\operatorname{mod}(4))`.

## Main results

* {forward}`Matrix.isSquare_det_of_transpose_eq_neg_of_diag_eq_zero`: a skew-symmetric matrix with
  zero diagonal over a commutative ring has square determinant.
* {forward}`Matrix.isSquare_det_of_transpose_eq_neg`: a skew-symmetric matrix has square determinant
  when zero is the only element that doubles to zero, for instance over $`\mathbb{Z}`.
* {forward}`Matrix.mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero`: for a
  $`2 \times 2` skew-symmetric matrix $`S` with zero diagonal, $`M S M^T = \det M \cdot S`.
* {forward}`Matrix.four_dvd_neg_one_pow_mul_det_add_transpose_sub_det_sub_transpose`: in dimension
  $`2k`, $`(-1)^k \det (S + S^T) \equiv \det (S - S^T)` modulo $`4`.
* {forward}`Matrix.IsSymm.neg_one_pow_mul_det_modEq_zero_or_one`: for a symmetric integer matrix
  $`A` of size $`2k` with even diagonal, $`(-1)^k \det A \equiv 0` or $`1` modulo $`4`.
-/

public section

open Polynomial

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Skew-symmetric matrices -/

/-- *The determinant of a skew-symmetric matrix with zero diagonal is a square.* Over any
commutative ring it is the square of the Pfaffian ({name}`Matrix.pfaffian_sq`). -/
theorem isSquare_det_of_transpose_eq_neg_of_diag_eq_zero {R : Type*} [CommRing R]
    {M : Matrix ι ι R} (hM : Mᵀ = -M) (hd : ∀ i, M i i = 0) : IsSquare M.det := by
  let e := Fintype.equivFin ι
  rw [← det_submatrix_equiv_self e.symm M]
  have hpf := pfaffian_sq (M.submatrix e.symm e.symm)
    (transpose_submatrix_of_transpose_eq_neg hM _) fun i ↦ hd _
  exact ⟨_, hpf.symm.trans (sq _)⟩

/-- *The determinant of a skew-symmetric matrix is a square* over a commutative ring in which
zero is the only element that doubles to zero, such as $`\mathbb{Z}`: the diagonal then vanishes. -/
theorem isSquare_det_of_transpose_eq_neg {R : Type*} [CommRing R] {M : Matrix ι ι R}
    (hM : Mᵀ = -M) (h2 : ∀ x : R, x + x = 0 → x = 0) : IsSquare M.det :=
  isSquare_det_of_transpose_eq_neg_of_diag_eq_zero hM (diag_eq_zero_of_transpose_eq_neg hM h2)

/-- *Congruence of a $`2 \times 2` skew-symmetric matrix multiplies it by the determinant.* For a
skew-symmetric matrix {lean}`S` with zero diagonal and any {lean}`M`, $`M S M^T = \det M \cdot S`:
{lean}`S` is a multiple of the standard alternating form {lean}`TauCeti.JFin 1 R`, for which this is
{name}`Matrix.mul_JFin_one_mul_transpose_eq_det_smul`. -/
theorem mul_mul_transpose_eq_det_smul_of_transpose_eq_neg_of_diag_eq_zero {R : Type*}
    [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) {S : Matrix (Fin 2) (Fin 2) R} (hS : Sᵀ = -S)
    (hd : ∀ i, S i i = 0) : M * S * Mᵀ = M.det • S := by
  have hJ : S = S 1 0 • TauCeti.JFin 1 R := by
    have h01 : S 0 1 = -S 1 0 := by simpa using congrFun (congrFun hS 1) 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.JFin_one_eq, hd, h01]
  rw [hJ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_JFin_one_mul_transpose_eq_det_smul, smul_comm]

/-! ### The determinant of $`S + S^T` modulo $`4` -/

section Reflect

variable {R : Type*} [CommRing R]

/-- *{lean}`det (S + Sᵀ)` modulo $`4`.* For a square matrix {lean}`S` of size $`2k` over a
commutative ring, $`(-1)^k \det (S + S^T) \equiv \det (S - S^T)` modulo $`4`. -/
theorem four_dvd_neg_one_pow_mul_det_add_transpose_sub_det_sub_transpose {k : ℕ}
    (hk : Fintype.card ι = 2 * k) (S : Matrix ι ι R) :
    4 ∣ (-1) ^ k * (S + Sᵀ).det - (S - Sᵀ).det := by
  -- The coefficients of `q = det (X • Sᵀ + S)` are palindromic, and `q(±1) = det (S ± Sᵀ)`.
  let q := det ((X : R[X]) • Sᵀ.map C + S.map C)
  have hdeg : q.natDegree < 2 * k + 1 := Nat.lt_succ_of_le (hk ▸ natDegree_det_X_add_C_le _ _)
  have hrefl : reflect (Fintype.card ι) q = q := reflect_det_X_smul_transpose_add S
  have hc (i : ℕ) (hi : i ≤ 2 * k) : q.coeff (2 * k - i) = q.coeff i := by
    conv_rhs => rw [← hrefl]
    rw [coeff_reflect, hk, revAt_le hi]
  have heval (r : R) : q.eval r = (r • Sᵀ + S).det := eval_det_X_add_C Sᵀ S r
  have hq : (-1) ^ k * q.eval 1 - q.eval (-1) =
      (-1) ^ k * ∑ i ∈ Finset.range (2 * k + 1), q.coeff i * (1 - (-1) ^ (k + i)) := by
    rw [eval_eq_sum_range' hdeg, eval_eq_sum_range' hdeg, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : ((-1 : R) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [pow_add]
    linear_combination (q.coeff i * (-1) ^ i) * this
  rw [heval, heval, one_smul, neg_one_smul, add_comm, neg_add_eq_sub] at hq
  rw [hq]
  refine dvd_mul_of_dvd_right
    (Finset.four_dvd_sum_range_two_mul_add_one k _ (fun i hi ↦ ?_) ?_ fun i _ ↦ ?_) _
  · rw [hc i hi, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := k + i)]
    congr 3
    omega
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, sub_self, mul_zero]
  · rcases neg_one_pow_eq_or R (k + i) with hi | hi
    · simp [hi]
    · exact ⟨q.coeff i, by rw [hi]; ring⟩

end Reflect

/-! ### Even symmetric integer matrices -/

/-- *The signed determinant of an even symmetric integer matrix is a discriminant.* If {lean}`A` is
a symmetric integer matrix of size $`2k` with even diagonal entries, then $`(-1)^k \det A` is
congruent to $`0` or $`1` modulo $`4`. -/
theorem IsSymm.neg_one_pow_mul_det_modEq_zero_or_one {A : Matrix ι ι ℤ} (hA : A.IsSymm)
    (hd : ∀ i, Even (A i i)) {k : ℕ} (hk : Fintype.card ι = 2 * k) :
    (-1) ^ k * A.det ≡ 0 [ZMOD 4] ∨ (-1) ^ k * A.det ≡ 1 [ZMOD 4] := by
  -- Split `A = S + Sᵀ` along an ordering of the indices, halving the diagonal.
  let e := Fintype.equivFin ι
  let S : Matrix ι ι ℤ := of fun i j ↦ if e i < e j then A i j else if i = j then A i i / 2 else 0
  have hS : S + Sᵀ = A := by
    ext i j
    have hji : A j i = A i j := hA.apply i j
    obtain ⟨m, hm⟩ := hd i
    simp only [S, Matrix.add_apply, transpose_apply, of_apply]
    rcases lt_trichotomy (e i) (e j) with h | h | h
    · simp [h, h.not_gt, e.injective.ne_iff.1 h.ne']
    · obtain rfl := e.injective h
      simp only [lt_irrefl, ite_false, ite_true]
      omega
    · simp [h, h.not_gt, e.injective.ne_iff.1 h.ne', hji]
  -- `det (S - Sᵀ)` is a square `x²`, and `x² ≡ 0` or `1` modulo `4`.
  obtain ⟨x, hx⟩ := isSquare_det_of_transpose_eq_neg (M := S - Sᵀ) (by simp)
    fun x hx ↦ by omega
  have h4 := four_dvd_neg_one_pow_mul_det_add_transpose_sub_det_sub_transpose hk S
  rw [hS, hx] at h4
  unfold Int.ModEq
  rw [← Int.modEq_iff_dvd.2 h4, ← sq, Int.sq_emod_four]
  omega

end Matrix
