/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.SpectralMeasure.Support
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
import TauCeti.Algebra.Polynomial.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial moments of the scalar spectral measure of a Hermitian matrix

Let $`A` be a Hermitian matrix, $`b` a vector and $`\mu = \operatorname{vectorSpectralMeasure}_A(b)`
the scalar spectral measure of $`A` at $`b`. The map $`p \mapsto p(A) b` from real polynomials to
vectors carries the pairing $`\langle p, q\rangle_{\mu} = \int p q \, d\mu` of
{name}`TauCeti.OrthogonalPolynomials.pairing` to the inner product of vectors:
$`(p(A) b)^* (q(A) b) = \langle p, q\rangle_{\mu}`. This turns statements about the vectors
$`b, A b, A^2 b, \ldots` (Krylov spaces, Lanczos vectors, conjugate gradient residuals) into
statements about the orthogonal polynomials of $`\mu`.

Since $`\mu` is carried by its finite support, a polynomial with $`|p| \le M` on that support has
$`\|p(A) b\| \le M \|b\|`, and, when $`A` is positive semidefinite, the same bound holds for the
energy seminorm $`v \mapsto \sqrt{\operatorname{Re}(v^* A v)}`. Through these bounds a polynomial
that is small on the relevant eigenvalues controls the error of a polynomial iterative method.

## Main results

* {forward}`Matrix.IsHermitian.pairing_vectorSpectralMeasure`:
  $`(p(A) b)^* (q(A) b) = \int p q \, d\mu`.
* {forward}`Matrix.IsHermitian.norm_sq_aeval_mulVec`: $`\|p(A) b\|^2 = \int p^2 \, d\mu`.
* {forward}`Matrix.IsHermitian.norm_aeval_mulVec_le`: if $`|p| \le M` on the support of $`\mu`, then
  $`\|p(A) b\| \le M \|b\|`.
* {forward}`Matrix.PosSemidef.sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le`: for positive
  semidefinite $`A`, the same bound for the energy seminorm.

## References

* J. Liesen, Z. Strakoš, _Krylov Subspace Methods: Principles and Analysis_, Oxford University
  Press, 2013, Chapters 3 and 5.
* Y. Saad, _Iterative Methods for Sparse Linear Systems_, 2nd ed., SIAM, 2003, §6.6.2.
-/

public section

open MeasureTheory Polynomial TauCeti.OrthogonalPolynomials
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

namespace IsHermitian

/-- The inner product of $`p(A) b` and $`q(A) b`, for real polynomials {lean}`p` and {lean}`q`, is
their pairing $`\int p q \, d\mu` against the scalar spectral measure $`\mu` of {lean}`A` at
{lean}`b`. -/
theorem pairing_vectorSpectralMeasure (hA : A.IsHermitian) (b : ι → 𝕜) (p q : ℝ[X]) :
    ((pairing (hA.vectorSpectralMeasure b) p q : ℝ) : 𝕜) =
      star (aeval A p *ᵥ b) ⬝ᵥ (aeval A q *ᵥ b) := by
  have hp : (aeval A p)ᴴ = aeval A p := (hA.isSelfAdjoint.aeval p).isHermitian.eq
  rw [star_mulVec, ← dotProduct_mulVec, hp, mulVec_mulVec, ← map_mul,
    ← hA.integral_eval_vectorSpectralMeasure, pairing_def]
  simp only [eval_mul]

/-- The squared Euclidean norm of $`p(A) b` is $`\int p^2 \, d\mu`, for the scalar spectral measure
$`\mu` of {lean}`A` at {lean}`b`. -/
theorem norm_sq_aeval_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) (p : ℝ[X]) :
    ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ ^ 2 = pairing (hA.vectorSpectralMeasure b) p p := by
  rw [← RCLike.ofReal_re (K := 𝕜) (pairing _ p p), hA.pairing_vectorSpectralMeasure,
    norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

/-- The estimate behind both spectral bounds: for a weight $`w \ge 0` on the support of the scalar
spectral measure $`\mu` and a polynomial with $`|p| \le M` there,
$`\sqrt{\int w p^2 \, d\mu} \le M \sqrt{\int w \, d\mu}`. -/
private theorem sqrt_integral_mul_sq_le (hA : A.IsHermitian) (b : ι → 𝕜) {p : ℝ[X]} {M : ℝ}
    (hM : ∀ t ∈ (hA.vectorSpectralMeasure b).support, |p.eval t| ≤ M) {w : ℝ → ℝ}
    (hw : ∀ t ∈ (hA.vectorSpectralMeasure b).support, 0 ≤ w t) :
    √(∫ t, w t * p.eval t ^ 2 ∂hA.vectorSpectralMeasure b) ≤
      M * √(∫ t, w t ∂hA.vectorSpectralMeasure b) := by
  set μ := hA.vectorSpectralMeasure b
  rcases μ.support.eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · simp [Measure.support_eq_empty_iff.mp h]
  have hle : ∫ t, w t * p.eval t ^ 2 ∂μ ≤ M ^ 2 * ∫ t, w t ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hA.integrable_vectorSpectralMeasure b _)
      (hA.integrable_vectorSpectralMeasure b _) ?_
    filter_upwards [Measure.support_mem_ae (μ := μ)] with t ht
    rw [mul_comm (M ^ 2), ← sq_abs (p.eval t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM t ht) 2) (hw t ht)
  calc √(∫ t, w t * p.eval t ^ 2 ∂μ) ≤ √(M ^ 2 * ∫ t, w t ∂μ) := Real.sqrt_le_sqrt hle
    _ = M * √(∫ t, w t ∂μ) := by
      rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq ((abs_nonneg _).trans (hM t₀ ht₀))]

/-- *Spectral bound.* If a real polynomial satisfies $`|p| \le M` on the support of the scalar
spectral measure of {lean}`A` at {lean}`b`, that is, on the eigenvalues of {lean}`A` whose
eigenspaces are not orthogonal to {lean}`b`, then $`\|p(A) b\| \le M \|b\|` in the Euclidean norm.
-/
theorem norm_aeval_mulVec_le (hA : A.IsHermitian) (b : ι → 𝕜) {p : ℝ[X]} {M : ℝ}
    (hM : ∀ t ∈ (hA.vectorSpectralMeasure b).support, |p.eval t| ≤ M) :
    ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ ≤ M * ‖WithLp.toLp 2 b‖ := by
  have h := hA.sqrt_integral_mul_sq_le b hM (w := 1) fun _ _ ↦ zero_le_one
  have hv : ∫ t, p.eval t ^ 2 ∂hA.vectorSpectralMeasure b =
      ‖WithLp.toLp 2 (aeval A p *ᵥ b)‖ ^ 2 := by
    rw [hA.norm_sq_aeval_mulVec, pairing_def]
    simp only [sq]
  simpa only [Pi.one_apply, one_mul, integral_const, smul_eq_mul, mul_one,
    vectorSpectralMeasure_real_univ, hv, Real.sqrt_sq (norm_nonneg _)] using h

end IsHermitian

namespace PosSemidef

/-- *Spectral bound in the energy seminorm.* For positive semidefinite {lean}`A`, if a real
polynomial satisfies $`|p| \le M` on the support of the scalar spectral measure of {lean}`A` at
{lean}`b`, then the energy seminorm $`v \mapsto \sqrt{\operatorname{Re}(v^* A v)}` of $`p(A) b` is
at most {lean}`M` times that of {lean}`b`. -/
theorem sqrt_re_star_dotProduct_mulVec_aeval_mulVec_le (hA : A.PosSemidef) (b : ι → 𝕜)
    {p : ℝ[X]} {M : ℝ}
    (hM : ∀ t ∈ (hA.isHermitian.vectorSpectralMeasure b).support, |p.eval t| ≤ M) :
    √(RCLike.re (star (aeval A p *ᵥ b) ⬝ᵥ (A *ᵥ (aeval A p *ᵥ b)))) ≤
      M * √(RCLike.re (star b ⬝ᵥ (A *ᵥ b))) := by
  set μ := hA.isHermitian.vectorSpectralMeasure b
  have hv : RCLike.re (star (aeval A p *ᵥ b) ⬝ᵥ (A *ᵥ (aeval A p *ᵥ b))) =
      ∫ t, t * p.eval t ^ 2 ∂μ := by
    have hX : A * aeval A p = aeval A (X * p) := by rw [map_mul, aeval_X]
    rw [mulVec_mulVec, hX, ← hA.isHermitian.pairing_vectorSpectralMeasure, RCLike.ofReal_re,
      pairing_def]
    simp only [eval_mul, eval_X]
    exact integral_congr_ae (.of_forall fun t ↦ by ring)
  have hb : RCLike.re (star b ⬝ᵥ (A *ᵥ b)) = ∫ t, t ∂μ := by
    have := hA.isHermitian.integral_eval_vectorSpectralMeasure b X
    simp only [eval_X, aeval_X] at this
    rw [← this, RCLike.ofReal_re]
  rw [hv, hb]
  -- The weight `t ↦ t` is nonnegative on the support, which consists of eigenvalues of `A`.
  exact hA.isHermitian.sqrt_integral_mul_sq_le b hM (w := fun t ↦ t) fun _ ht ↦
    hA.isHermitian.support_vectorSpectralMeasure_subset (s := Set.Ici 0) hA.eigenvalues_nonneg b ht

end PosSemidef

end Matrix
