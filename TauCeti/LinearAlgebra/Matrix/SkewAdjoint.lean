/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrices skew-adjoint for a bilinear form

For a square matrix $`J`, Mathlib's {name}`Matrix.IsSkewAdjoint` of $`J` and $`A` is the condition
$`A^T \cdot J = J \cdot -A`: the matrix $`A` is skew-adjoint for the bilinear form
$`B(u, v) = u \cdot J v`. This file records basic facts about such matrices, independent of any Lie
theory.

When $`J` is invertible, skew-adjointness makes $`A^T` conjugate to $`-A`: it says exactly that
$`J^{-1} \cdot A^T \cdot J = -A`. Even without an inverse, $`J` intertwines $`A^T` with $`-A`, so
$`A` has trace zero as soon as $`\det J` and $`2` are non-zero-divisors. The linear operator
{forward}`Matrix.transposeConj` of $`J`, $`Z \mapsto J^{-1} \cdot Z^T \cdot J`, is an involution
when $`J^T = \varepsilon \cdot J`, and the file
computes the trace of its composites with left and right multiplications. When $`J` is symmetric,
every pair of vectors $`u`, $`v` gives a skew-adjoint matrix, the matrix
$`v \, (u^T J) - u \, (v^T J)` sending $`x` to $`B(u, x) v - B(v, x) u`.

The file also records the matrices preserving $`J` by congruence, $`M \cdot J \cdot M^T = J`: a
square-zero matrix $`Y` with $`Y \cdot J + J \cdot Y^T = 0`, that is, with $`Y^T` skew-adjoint for
$`J`, gives the form-preserving unipotents $`1 + t \cdot Y`; a diagonal matrix preserves $`J`
exactly when it does so entrywise; when $`J \cdot J = -1`, the row and column conventions agree for
matrices with a left inverse; and a scalar matrix $`c \cdot 1` preserves a left-regular $`J` exactly
when $`c^2 = 1`.

## Main results

* {forward}`Matrix.isSkewAdjoint_iff_inv_mul_transpose_mul_eq_neg`: for invertible $`J`, a matrix
  $`A` is skew-adjoint for $`J` exactly when $`J^{-1} \cdot A^T \cdot J = -A`.
* {forward}`Matrix.transposeConj_mul`: for invertible $`J`, the operator
  {forward}`Matrix.transposeConj` of $`J` reverses products.
* {forward}`Matrix.transposeConj_transposeConj`: for invertible $`J` with
  $`J^T = \varepsilon \cdot J`, the operator {forward}`Matrix.transposeConj` of $`J` is an
  involution.
* {forward}`Matrix.trace_transposeConj_comp_mulLeft_comp_mulRight`: the trace of
  $`Z \mapsto J^{-1} (A Z B)^T J` is $`\operatorname{trace}(J^{-1} \cdot B^T \cdot J^T \cdot A)`.
* {forward}`Matrix.IsSkewAdjoint.trace_eq_zero`: a matrix skew-adjoint for a matrix whose
  determinant is a non-zero-divisor has trace zero when $`2` is a non-zero-divisor.
* {forward}`Matrix.isSkewAdjoint_vecMulVec_sub_vecMulVec`: for symmetric $`J`, the matrix
  $`v \, (u^T J) - u \, (v^T J)` is skew-adjoint for $`J`.
* {forward}`Matrix.vecMulVec_sub_vecMulVec_mulVec`: that matrix sends $`x` to
  $`(u \cdot J x) \, v - (v \cdot J x) \, u`.
* {forward}`Matrix.one_add_smul_mul_mul_transpose`: a square-zero matrix $`Y` with
  $`Y \cdot J + J \cdot Y^T = 0` gives form-preserving unipotents.
* {forward}`Matrix.diagonal_mul_mul_transpose_diagonal_eq_self_iff`: a diagonal matrix preserves
  $`J` exactly when it does so entrywise.
* {forward}`Matrix.transpose_mul_mul_eq_of_mul_mul_transpose_eq`: for $`J \cdot J = -1`, a matrix
  with a left inverse preserving $`J` in the row convention preserves it in the column convention
  over any ring.
* {forward}`Matrix.smul_one_mul_mul_transpose_eq_self_iff`: for left-regular $`J` over a nonempty
  index type and a commutative semiring, a scalar matrix preserves $`J` exactly when its scalar has
  square one.
-/

public section

open scoped nonZeroDivisors

namespace Matrix

variable {n R : Type*} [Fintype n]

section

variable [CommRing R]

/-- For an invertible {lean}`J`, a matrix {lean}`A` is skew-adjoint for {lean}`J` exactly when its
transpose is conjugate to $`-A`: $`J^{-1} \cdot A^T \cdot J = -A`. -/
theorem isSkewAdjoint_iff_inv_mul_transpose_mul_eq_neg [DecidableEq n] {J A : Matrix n n R}
    (hJ : IsUnit J) : J.IsSkewAdjoint A ↔ J⁻¹ * Aᵀ * J = -A := by
  have := hJ.invertible
  rw [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_assoc,
    inv_mul_eq_iff_eq_mul_of_invertible]

section TransposeConj

variable [DecidableEq n]

/-- The operator $`Z \mapsto J^{-1} Z^T J` of the square matrices. For an invertible {lean}`J`, the
matrices skew-adjoint for {lean}`J` are those it sends to their negatives
({forward}`Matrix.isSkewAdjoint_iff_transposeConj_eq_neg`). -/
noncomputable def transposeConj (J : Matrix n n R) : Matrix n n R →ₗ[R] Matrix n n R :=
  LinearMap.mulLeft R J⁻¹ ∘ₗ LinearMap.mulRight R J ∘ₗ
    (transposeLinearEquiv n n R R).toLinearMap

theorem transposeConj_apply (J Z : Matrix n n R) : J.transposeConj Z = J⁻¹ * Zᵀ * J := by
  simp [transposeConj, mul_assoc]

/-- For an invertible {lean}`J`, a matrix {lean}`A` is skew-adjoint for {lean}`J` exactly when
{lean}`J.transposeConj A = -A`. -/
theorem isSkewAdjoint_iff_transposeConj_eq_neg {J A : Matrix n n R} (hJ : IsUnit J) :
    J.IsSkewAdjoint A ↔ J.transposeConj A = -A := by
  rw [transposeConj_apply, isSkewAdjoint_iff_inv_mul_transpose_mul_eq_neg hJ]

/-- For an invertible {lean}`J`, the operator $`Z \mapsto J^{-1} Z^T J` reverses products. -/
theorem transposeConj_mul {J : Matrix n n R} (hJu : IsUnit J) (A B : Matrix n n R) :
    J.transposeConj (A * B) = J.transposeConj B * J.transposeConj A := by
  rw [transposeConj_apply, transposeConj_apply, transposeConj_apply, transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J J⁻¹, mul_nonsing_inv _ ((isUnit_iff_isUnit_det J).mp hJu),
    Matrix.one_mul]

/-- *The operator $`Z \mapsto J^{-1} Z^T J` is an involution* for an invertible {lean}`J` with
$`J^T = \varepsilon \cdot J`. -/
theorem transposeConj_transposeConj {J : Matrix n n R} {ε : R} (hJ : Jᵀ = ε • J)
    (hJu : IsUnit J) (Z : Matrix n n R) : J.transposeConj (J.transposeConj Z) = Z := by
  have hd := (isUnit_iff_isUnit_det J).mp hJu
  -- Transposing `Jᵀ = ε • J` gives `J = ε • Jᵀ = (ε * ε) • J`, so `ε * ε = 1` on matrices.
  have hJ' : J = ε • Jᵀ := by simpa using congrArg transpose hJ
  have hε : (ε * ε) • (1 : Matrix n n R) = 1 := by
    have h : (ε * ε) • J = J := by rw [mul_smul, ← hJ, ← hJ']
    rw [← mul_nonsing_inv _ hd, ← Matrix.smul_mul, h]
  have h1 : J⁻¹ * Jᵀ = ε • 1 := by
    rw [hJ, Matrix.mul_smul, nonsing_inv_mul _ hd]
  have h2 : (Jᵀ)⁻¹ * J = ε • 1 := calc
    (Jᵀ)⁻¹ * J = (Jᵀ)⁻¹ * (ε • Jᵀ) := congrArg _ hJ'
    _ = ε • 1 := by rw [Matrix.mul_smul, nonsing_inv_mul _ (isUnit_det_transpose J hd)]
  rw [transposeConj_apply, transposeConj_apply, transpose_mul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv]
  calc J⁻¹ * (Jᵀ * (Z * (Jᵀ)⁻¹)) * J = (J⁻¹ * Jᵀ) * Z * ((Jᵀ)⁻¹ * J) := by
        simp only [Matrix.mul_assoc]
    _ = ((ε * ε) • (1 : Matrix n n R)) * Z := by
        simp [h1, h2, smul_smul]
    _ = Z := by rw [hε, Matrix.one_mul]

/-- The trace of $`Z \mapsto J^{-1} (A Z B)^T J` on the square matrices is
{lean}`trace (J⁻¹ * Bᵀ * Jᵀ * A)`.
-/
theorem trace_transposeConj_comp_mulLeft_comp_mulRight (J A B : Matrix n n R) :
    LinearMap.trace R _ (J.transposeConj ∘ₗ LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B) =
      (J⁻¹ * Bᵀ * Jᵀ * A).trace := by
  have h : J.transposeConj ∘ₗ LinearMap.mulLeft R A ∘ₗ LinearMap.mulRight R B =
      LinearMap.mulLeft R (J⁻¹ * Bᵀ) ∘ₗ LinearMap.mulRight R (Aᵀ * J) ∘ₗ
        (transposeLinearEquiv n n R R).toLinearMap := by
    ext1 Z
    simp [transposeConj_apply, transpose_mul, mul_assoc]
  rw [h, trace_mulLeft_comp_mulRight_comp_transpose, transpose_mul, transpose_transpose]
  simp only [mul_assoc]

end TransposeConj

/-- *A matrix skew-adjoint for a matrix of non-zero-divisor determinant has trace zero* when $`2`
is a non-zero-divisor: if $`A^T \cdot J = J \cdot -A`, then {lean}`trace A = 0`. -/
theorem IsSkewAdjoint.trace_eq_zero [DecidableEq n] {J A : Matrix n n R} (hJ : J.det ∈ R⁰)
    (h2 : (2 : R) ∈ R⁰) (hA : J.IsSkewAdjoint A) : A.trace = 0 := by
  rw [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hA
  -- `J` intertwines `Aᵀ` with `-A`, so the two have the same trace.
  have h : A.trace = -A.trace := by
    simpa only [trace_transpose, trace_neg] using trace_eq_of_mul_eq_mul hJ hA
  rw [← mul_left_mem_nonZeroDivisors_eq_zero_iff h2, two_mul, ← eq_neg_iff_add_eq_zero]
  exact h

/-- For a symmetric matrix {lean}`J`, the matrix sending $`x` to
$`(u \cdot J x) \, v - (v \cdot J x) \, u` is skew-adjoint for {lean}`J`. -/
theorem isSkewAdjoint_vecMulVec_sub_vecMulVec {J : Matrix n n R} (hJ : J.IsSymm) (u v : n → R) :
    J.IsSkewAdjoint (vecMulVec v (u ᵥ* J) - vecMulVec u (v ᵥ* J)) := by
  have h (w : n → R) : J *ᵥ w = w ᵥ* J := by rw [← vecMul_transpose, hJ.eq]
  rw [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  simp only [transpose_sub, transpose_vecMulVec, Matrix.sub_mul, vecMulVec_mul, Matrix.mul_sub,
    mul_vecMulVec, h, neg_sub]

/-- The matrix {lean}`vecMulVec v (u ᵥ* J) - vecMulVec u (v ᵥ* J)` sends {lean}`x` to
{lean}`(u ⬝ᵥ J *ᵥ x) • v - (v ⬝ᵥ J *ᵥ x) • u`. -/
theorem vecMulVec_sub_vecMulVec_mulVec (J : Matrix n n R) (u v x : n → R) :
    (vecMulVec v (u ᵥ* J) - vecMulVec u (v ᵥ* J)) *ᵥ x =
      (u ⬝ᵥ J *ᵥ x) • v - (v ⬝ᵥ J *ᵥ x) • u := by
  simp [sub_mulVec, vecMulVec_mulVec, dotProduct_mulVec]

/-! ### Matrices preserving a form -/

variable [DecidableEq n]

/-- *A square-zero matrix {lean}`Y` with $`Y \cdot J + J \cdot Y^T = 0` gives form-preserving
unipotents*: $`(1 + t \cdot Y) \cdot J \cdot (1 + t \cdot Y)^T = J` for every scalar {lean}`t`. -/
theorem one_add_smul_mul_mul_transpose (J Y : Matrix n n R) (t : R)
    (hskew : Y * J + J * Yᵀ = 0) (hsq : Y * Y = 0) :
    (1 + t • Y) * J * (1 + t • Y)ᵀ = J := by
  have hYJ : Y * J = -(J * Yᵀ) := eq_neg_iff_add_eq_zero.mpr hskew
  have hcube : Y * J * Yᵀ = 0 := by
    rw [hYJ, neg_mul, mul_assoc, ← transpose_mul, hsq, transpose_zero, mul_zero, neg_zero]
  simp only [transpose_add, transpose_one, transpose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, smul_mul, Matrix.mul_smul]
  rw [hcube, smul_zero, add_zero, hYJ, smul_neg]
  abel

end

variable [DecidableEq n]

/-- A diagonal matrix preserves a form {lean}`J` exactly when it does so entrywise:
$`d(i) \cdot J(i, j) \cdot d(j) = J(i, j)` for all $`i` and $`j`. -/
theorem diagonal_mul_mul_transpose_diagonal_eq_self_iff [NonUnitalNonAssocSemiring R]
    {d : n → R} {J : Matrix n n R} :
    diagonal d * J * (diagonal d)ᵀ = J ↔ ∀ i j, d i * J i j * d j = J i j := by
  simp only [← Matrix.ext_iff, diagonal_transpose, mul_diagonal, diagonal_mul]

/-- *For a form {lean}`J` with $`J \cdot J = -1`, the row and column conventions agree*: a matrix
{lean}`M` with a left inverse and $`M \cdot J \cdot M^T = J` satisfies $`M^T \cdot J \cdot M = J`,
over any ring. -/
theorem transpose_mul_mul_eq_of_mul_mul_transpose_eq [Ring R] {J M N : Matrix n n R}
    (hJ : J * J = -1) (hNM : N * M = 1) (h : M * J * Mᵀ = J) : Mᵀ * J * M = J := by
  have hleft : J * Mᵀ = N * J := by
    calc J * Mᵀ = N * M * J * Mᵀ := by rw [hNM, Matrix.one_mul]
      _ = N * (M * J * Mᵀ) := by simp only [Matrix.mul_assoc]
      _ = N * J := by rw [h]
  calc Mᵀ * J * M = -(J * J) * Mᵀ * J * M := by rw [hJ, neg_neg, Matrix.one_mul]
    _ = -(J * (J * Mᵀ) * J * M) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(J * (N * J) * J * M) := by rw [hleft]
    _ = -(J * N * (J * J) * M) := by simp only [Matrix.mul_assoc]
    _ = J * N * M := by rw [hJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, neg_neg]
    _ = J := by rw [Matrix.mul_assoc, hNM, Matrix.mul_one]

/-- *A scalar matrix preserves a left-regular form {lean}`J` exactly when its scalar has square
one*, over a nonempty index type and a commutative semiring. -/
theorem smul_one_mul_mul_transpose_eq_self_iff [CommSemiring R] [Nonempty n] {J : Matrix n n R}
    (hJ : IsLeftRegular J) {c : R} : (c • 1) * J * (c • 1)ᵀ = J ↔ c ^ 2 = 1 := by
  have h : (c • 1) * J * (c • 1)ᵀ = J * scalar n (c ^ 2) := by
    simp only [scalar_apply, ← smul_one_eq_diagonal, transpose_smul, transpose_one, smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, pow_two]
  rw [h, hJ.mul_left_eq_self_iff, ← map_one (scalar n : R →+* Matrix n n R), scalar_inj]

end Matrix
