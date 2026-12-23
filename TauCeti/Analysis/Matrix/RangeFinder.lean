/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EckartYoung
public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The deterministic error bound of the randomized range finder

The randomized range finder approximates a matrix $`A` by $`P A`, where
$`P = \operatorname{rangeProj}(A \cdot \Omega)` is the orthogonal projector onto the range of the
sketch $`A \cdot \Omega` of $`A` by a test matrix $`\Omega`. This file proves the deterministic
bound on its residual $`A - P A`, valid for every test matrix: for every $`R` with
$`A_k \cdot \Omega \cdot R = A_k`, where $`A_k = \operatorname{truncSVD}(A, k)` is the truncated
singular value expansion, $`\|A - P A\|^2 \le \|A - A_k\|^2 + \|(A - A_k) \cdot \Omega \cdot R\|^2`
in the spectral norm, and
$`\|A - P A\|_F^2 \le \sum_{i \ge k} \sigma_i^2 + \|(A - A_k) \cdot \Omega \cdot R\|_F^2` in the
Frobenius norm. When the first $`k` right singular coordinates $`\Omega_1 = V_1^{\mathsf{H}} \Omega`
of $`\Omega` have full row rank, $`R = \Omega_1^\dagger V_1^{\mathsf{H}}` is admissible and
$`(A - A_k) \cdot \Omega \cdot R` has the norm of the classical term
$`\Sigma_2 \Omega_2 \Omega_1^\dagger`. The bound isolates the only random quantity in the error of
the range finder with a random test matrix.

The bounds hold for any $`B` in place of $`A_k` whose rows are orthogonal to those of $`A - B`
($`(A - B) \cdot B^{\mathsf{H}} = 0`). The argument has two steps. First, $`P A` is at least as
close to $`A` as any matrix $`A \cdot \Omega \cdot R'` with columns in the range of
$`A \cdot \Omega`. Second, for $`R' = R \cdot Q`, with $`Q` the projector onto the row space of
$`B`, the difference $`A - A \cdot \Omega \cdot R'` is
$`(A - B) - (A - B) \cdot \Omega \cdot R \cdot Q`, a sum of two matrices with orthogonal rows.

## Main results

* {forward}`Matrix.l2_opNorm_sub_rangeProj_mul_le`,
  {forward}`Matrix.frobenius_norm_sub_rangeProj_mul_le`:
  $`\|A - \operatorname{rangeProj}(Y) \cdot A\| \le \|A - Y \cdot R\|` for every $`R`.
* {forward}`Matrix.rangeFinder_error_le_of_mul_conjTranspose_eq_zero` and
  {forward}`Matrix.rangeFinder_error_le_frobenius_of_mul_conjTranspose_eq_zero`: the bounds for any
  $`B` with $`(A - B) \cdot B^{\mathsf{H}} = 0`.
* {forward}`Matrix.rangeFinder_error_le`: the deterministic range-finder bound in the spectral norm,
  $`\|A - P A\|^2 \le \|A - A_k\|^2 + \|(A - A_k) \cdot \Omega \cdot R\|^2`.
* {forward}`Matrix.rangeFinder_error_le_add`: its unsquared form
  $`\|A - P A\| \le \sigma_k + \|(A - A_k) \cdot \Omega \cdot R\|`.
* {forward}`Matrix.rangeFinder_error_le_frobenius`: the Frobenius form,
  $`\|A - P A\|_F^2 \le \sum_{i \ge k} \sigma_i^2 + \|(A - A_k) \cdot \Omega \cdot R\|_F^2`.

## References

* N. Halko, P.-G. Martinsson, J. A. Tropp, _Finding structure with randomness_, SIAM Review 53
  (2011): Theorem 9.1.
* P.-G. Martinsson, J. A. Tropp, *Randomized numerical linear algebra: foundations and
  algorithms*, Acta Numerica 29 (2020): §11.1.1, p. 467, and Theorem 11.4, (11.2), p. 472.
-/

public section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n l : Type*}

/-- The residual $`A - P A` of the projection onto the range of {lean}`Y` is the residual
$`A - Y \cdot R` of any matrix with columns in that range, projected onto the orthogonal complement.
-/
private theorem sub_rangeProj_mul_eq [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (A : Matrix m n 𝕜) (Y : Matrix m l 𝕜) (R : Matrix l n 𝕜) :
    A - rangeProj Y * A = (1 - rangeProj Y) * (A - Y * R) := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, rangeProj_mul_self]
  abel

section Orthogonal

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- For {lean}`B` with rows orthogonal to those of $`A - B`, and {lean}`R` with
$`B \cdot \Omega \cdot R = B`, the matrix $`A \cdot \Omega \cdot (R \cdot Q)`, with $`Q` the
projector onto the row space of {lean}`B`, differs from {lean}`A` by
$`(A - B) - (A - B) \cdot \Omega \cdot R \cdot Q`. -/
private theorem sub_mul_mul_rangeProj_eq [Fintype l] {A B : Matrix m n 𝕜} {Ω : Matrix n l 𝕜}
    {R : Matrix l n 𝕜} (hR : B * Ω * R = B) :
    A - A * Ω * (R * rangeProj Bᴴ) = (A - B) - (A - B) * Ω * R * rangeProj Bᴴ := by
  have hA : A * Ω * (R * rangeProj Bᴴ) = B + (A - B) * Ω * R * rangeProj Bᴴ := by
    conv_lhs => rw [← add_sub_cancel B A]
    simp only [Matrix.add_mul, ← Matrix.mul_assoc, hR, mul_rangeProj_conjTranspose]
  rw [hA]
  abel

/-- If the rows of $`A - B` are orthogonal to those of {lean}`B`, they are orthogonal to those of
every $`-(F \cdot Q)`, with $`Q` the projector onto the row space of {lean}`B`. -/
private theorem sub_mul_conjTranspose_neg_mul_rangeProj {A B : Matrix m n 𝕜}
    (hB : (A - B) * Bᴴ = 0) (F : Matrix m n 𝕜) : (A - B) * (-(F * rangeProj Bᴴ))ᴴ = 0 := by
  rw [conjTranspose_neg, conjTranspose_mul, conjTranspose_rangeProj, Matrix.mul_neg,
    ← Matrix.mul_assoc, (mul_rangeProj_eq_zero_iff _ _).2 hB, Matrix.zero_mul, neg_zero]

end Orthogonal

variable [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq l]

section L2

open scoped Matrix.Norms.L2Operator

variable [DecidableEq n]

/-- In the spectral norm, {lean}`rangeProj Y * A` is at least as close to {lean}`A` as any matrix
$`Y \cdot R` with columns in the range of {lean}`Y`. -/
theorem l2_opNorm_sub_rangeProj_mul_le (A : Matrix m n 𝕜) (Y : Matrix m l 𝕜)
    (R : Matrix l n 𝕜) : ‖A - rangeProj Y * A‖ ≤ ‖A - Y * R‖ := by
  rw [sub_rangeProj_mul_eq A Y R]
  exact (isStarProjection_rangeProj Y).one_sub.l2_opNorm_mul_le_left _

/-- *The deterministic range-finder bound*, spectral norm, for any {lean}`B` whose rows are
orthogonal to those of $`A - B`: if $`B \cdot \Omega \cdot R = B`, then the projector $`P` onto the
range of $`A \cdot \Omega` satisfies
$`\|A - P A\|^2 \le \|A - B\|^2 + \|(A - B) \cdot \Omega \cdot R\|^2`. -/
theorem rangeFinder_error_le_of_mul_conjTranspose_eq_zero {A B : Matrix m n 𝕜}
    (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜) (hB : (A - B) * Bᴴ = 0) (hR : B * Ω * R = B) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
  have h := l2_opNorm_sub_rangeProj_mul_le A (A * Ω) (R * rangeProj Bᴴ)
  rw [sub_mul_mul_rangeProj_eq hR] at h
  calc ‖A - rangeProj (A * Ω) * A‖ ^ 2
      ≤ ‖A - B - (A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by gcongr
    _ ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by
      rw [sub_eq_add_neg (A - B)]
      simpa only [norm_neg] using l2_opNorm_add_sq_le_of_mul_conjTranspose_eq_zero
        (sub_mul_conjTranspose_neg_mul_rangeProj hB _)
    _ ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
      gcongr
      exact (isStarProjection_rangeProj _).l2_opNorm_mul_le_right _

/-- *The deterministic range-finder bound* in the spectral norm. For a test matrix {lean}`Ω` and any
{lean}`R` with $`A_k \cdot \Omega \cdot R = A_k`, where $`A_k = \operatorname{truncSVD}(A, k)`, the
projector $`P` onto the range of $`A \cdot \Omega` satisfies
$`\|A - P A\|^2 \le \|A - A_k\|^2 + \|(A - A_k) \cdot \Omega \cdot R\|^2`. -/
theorem rangeFinder_error_le (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜)
    (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤
      ‖A - truncSVD A k‖ ^ 2 + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 :=
  rangeFinder_error_le_of_mul_conjTranspose_eq_zero Ω R
    (sub_truncSVD_mul_conjTranspose_truncSVD A k) hR

/-- *The deterministic range-finder bound*, unsquared: under the hypothesis of
{name}`Matrix.rangeFinder_error_le`,
$`\|A - P A\| \le \sigma_k + \|(A - A_k) \cdot \Omega \cdot R\|`, with $`\sigma_k` the singular
value of {lean}`A` of index {lean}`k`, counted from zero. -/
theorem rangeFinder_error_le_add (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ≤
      (toEuclideanLin A).singularValues k + ‖(A - truncSVD A k) * Ω * R‖ := by
  have h := rangeFinder_error_le A k Ω R hR
  rw [l2_opNorm_sub_truncSVD] at h
  nlinarith [norm_nonneg (A - rangeProj (A * Ω) * A), norm_nonneg ((A - truncSVD A k) * Ω * R),
    (toEuclideanLin A).singularValues_nonneg k]

end L2

section Frobenius

open scoped Matrix.Norms.Frobenius

/-- In the Frobenius norm, {lean}`rangeProj Y * A` is at least as close to {lean}`A` as any matrix
$`Y \cdot R` with columns in the range of {lean}`Y`. -/
theorem frobenius_norm_sub_rangeProj_mul_le (A : Matrix m n 𝕜) (Y : Matrix m l 𝕜)
    (R : Matrix l n 𝕜) : ‖A - rangeProj Y * A‖ ≤ ‖A - Y * R‖ := by
  rw [sub_rangeProj_mul_eq A Y R]
  exact (isStarProjection_rangeProj Y).one_sub.frobenius_norm_mul_le_left _

/-- *The deterministic range-finder bound*, Frobenius norm, for any {lean}`B` whose rows are
orthogonal to those of $`A - B`: if $`B \cdot \Omega \cdot R = B`, then the projector $`P` onto the
range of $`A \cdot \Omega` satisfies
$`\|A - P A\|_F^2 \le \|A - B\|_F^2 + \|(A - B) \cdot \Omega \cdot R\|_F^2`. -/
theorem rangeFinder_error_le_frobenius_of_mul_conjTranspose_eq_zero {A B : Matrix m n 𝕜}
    (Ω : Matrix n l 𝕜) (R : Matrix l n 𝕜) (hB : (A - B) * Bᴴ = 0) (hR : B * Ω * R = B) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
  classical
  have h := frobenius_norm_sub_rangeProj_mul_le A (A * Ω) (R * rangeProj Bᴴ)
  rw [sub_mul_mul_rangeProj_eq hR] at h
  calc ‖A - rangeProj (A * Ω) * A‖ ^ 2
      ≤ ‖A - B - (A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by gcongr
    _ = ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R * rangeProj Bᴴ‖ ^ 2 := by
      rw [sub_eq_add_neg (A - B)]
      simpa only [norm_neg] using frobenius_norm_add_sq_of_mul_conjTranspose_eq_zero
        (sub_mul_conjTranspose_neg_mul_rangeProj hB _)
    _ ≤ ‖A - B‖ ^ 2 + ‖(A - B) * Ω * R‖ ^ 2 := by
      gcongr
      exact (isStarProjection_rangeProj _).frobenius_norm_mul_le_right _

/-- *The deterministic range-finder bound* in the Frobenius norm. For a test matrix {lean}`Ω` and
any {lean}`R` with $`A_k \cdot \Omega \cdot R = A_k`, where $`A_k = \operatorname{truncSVD}(A, k)`,
the projector $`P` onto the range of $`A \cdot \Omega` satisfies
$`\|A - P A\|_F^2 \le \sum_{i \ge k} \sigma_i^2 + \|(A - A_k) \cdot \Omega \cdot R\|_F^2`. -/
theorem rangeFinder_error_le_frobenius [DecidableEq n] (A : Matrix m n 𝕜) (k : ℕ) (Ω : Matrix n l 𝕜)
    (R : Matrix l n 𝕜) (hR : truncSVD A k * Ω * R = truncSVD A k) :
    ‖A - rangeProj (A * Ω) * A‖ ^ 2 ≤ tailSq A k + ‖(A - truncSVD A k) * Ω * R‖ ^ 2 := by
  rw [← frobenius_norm_sub_truncSVD_sq]
  exact rangeFinder_error_le_frobenius_of_mul_conjTranspose_eq_zero Ω R
    (sub_truncSVD_mul_conjTranspose_truncSVD A k) hR

end Frobenius

end Matrix
