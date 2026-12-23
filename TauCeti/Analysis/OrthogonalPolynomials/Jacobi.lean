/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi polynomials as an orthogonal system

For $`-1 < \alpha` and $`-1 < \beta` the Jacobi measure $`(1 - x)^{\alpha} (1 + x)^{\beta} dx` on
$`(-1, 1)` is an orthogonality measure, and the Jacobi polynomials $`P_n^{(\alpha,\beta)}` are an
orthogonal system for it with squared norms {forward_lean}`Polynomial.jacobiNormSq α β n` (DLMF
18.2.1 with Table 18.3.1). This places them in the general theory of the
TauCeti.OrthogonalPolynomials namespace: for instance the Christoffel–Darboux identity
{name (scope := "TauCeti.Analysis.OrthogonalPolynomials.ChristoffelDarboux")}`TauCeti.OrthogonalPolynomials.cdKernel_eq`
applies to them.

## Main results

* {forward}`TauCeti.OrthogonalPolynomials.isOrthogonalityMeasure_jacobiMeasure`: the Jacobi measure
  is an orthogonality measure.
* {forward}`TauCeti.OrthogonalPolynomials.isOrthogonal_jacobi`: the Jacobi polynomials are an
  orthogonal system for it.
* {forward}`TauCeti.OrthogonalPolynomials.normSq_jacobi`: their squared norms are
  {forward_lean}`Polynomial.jacobiNormSq α β n`.
* {forward}`TauCeti.OrthogonalPolynomials.monic_jacobiMeasure`: the monic orthogonal polynomials
  $`p_n^{\alpha,\beta} = \operatorname{monic}(\operatorname{jacobiMeasure}(\alpha, \beta), n)` are
  $`C(\operatorname{leadingCoeff}(P_n^{(\alpha,\beta)})^{-1}) \cdot P_n^{(\alpha,\beta)}`.
* {forward}`TauCeti.OrthogonalPolynomials.normSq_monic_jacobiMeasure`: their squared norms are
  $`h_n / k_n^2`, with {forward_lean}`hₙ = Polynomial.jacobiNormSq α β n` and $`k_n` the leading
  coefficient of $`P_n^{(\alpha,\beta)}`.
* {forward}`TauCeti.OrthogonalPolynomials.pairing_jacobiMeasure_zero_zero`: for
  $`\alpha = \beta = 0` the pairing is $`\int p q` over $`[-1, 1]`.
* {forward}`TauCeti.OrthogonalPolynomials.derivative_monic_jacobiMeasure`:
  $`(p_{n+1}^{\alpha,\beta})' = (n + 1) p_n^{\alpha+1,\beta+1}`.
* {forward}`TauCeti.OrthogonalPolynomials.pairing_derivative_monic_jacobiMeasure`: the norms of the
  derivatives,
  $`\int ((p_n^{\alpha,\beta})')^2 \, d\mu^{\alpha+1,\beta+1} = n (n + \alpha + \beta + 1) \int (p_n^{\alpha,\beta})^2 \, d\mu^{\alpha,\beta}`
  with $`\mu^{\alpha,\beta} = \operatorname{jacobiMeasure}(\alpha, \beta)`. The factor
  $`n (n + \alpha + \beta + 1)` is the eigenvalue of the Jacobi differential operator at degree
  $`n`.

The hypotheses $`-1 < \alpha` and $`-1 < \beta` cannot be dropped from the last two: for
$`\alpha = -3/2` and $`\beta = 1` the measure is infinite, the Gram–Schmidt pairings are junk values
of non-integrable integrands, $`p_1^{\alpha,\beta} = X` and $`p_2^{\alpha,\beta} = X^2`, and both
identities fail at degree $`1`.

## References

* _NIST Digital Library of Mathematical Functions_, 18.2.1, 18.9.15 and Table 18.3.1.
* J. Shen, T. Tang and L.-L. Wang, _Spectral Methods: Algorithms, Analysis and Applications_,
  Springer Series in Computational Mathematics 41, Springer, 2011, §3.2: (3.98)–(3.100), p. 72,
  for the derivative relation, and Corollary 3.5, (3.97), p. 71, with the eigenvalue (3.91) of
  Theorem 3.16, p. 70, for the norms of the derivatives.
-/

public section

open MeasureTheory Polynomial Real Set

namespace TauCeti.OrthogonalPolynomials

variable {α β : ℝ}

/-- For $`-1 < \alpha` and $`-1 < \beta` the Jacobi measure $`(1 - x)^{\alpha} (1 + x)^{\beta} dx`
on $`(-1, 1)` is an orthogonality measure. -/
theorem isOrthogonalityMeasure_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonalityMeasure (jacobiMeasure α β) := by
  have hmass := integral_jacobiMeasure (α := α) (β := β) fun _ ↦ (1 : ℝ)
  simp only [integral_const, smul_eq_mul, mul_one, jacobiMeasure_real_univ hα hβ,
    ← jacobiNormSq_zero] at hmass
  rw [jacobiMeasure_def]
  refine isOrthogonalityMeasure_withDensity (hmass ▸ jacobiNormSq_pos hα hβ 0) fun k ↦ ?_
  have h := integrable_jacobiMeasure_iff.mp (integrable_eval_jacobiMeasure hα hβ (X ^ k)).abs
  simpa [abs_pow, mul_comm] using h

/-- For $`-1 < \alpha` and $`-1 < \beta` the Jacobi polynomials $`P_n^{(\alpha,\beta)}` are an
orthogonal system for the Jacobi measure. -/
theorem isOrthogonal_jacobi (hα : -1 < α) (hβ : -1 < β) :
    IsOrthogonal (jacobiMeasure α β) (jacobi α β) where
  natDegree_eq n :=
    natDegree_jacobi α β n (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
  ne_zero n h :=
    coeff_jacobi_self_ne_zero (α := α) (β := β)
      (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add (by linarith) n)
      (by rw [h, coeff_zero])
  pairing_eq_zero m n hmn := by
    rw [pairing_def, integral_jacobi_mul_jacobi_jacobiMeasure hα hβ, ite_eq_right hmn]

/-- For $`-1 < \alpha` and $`-1 < \beta` the squared norm of $`P_n^{(\alpha,\beta)}` for the Jacobi
measure is {lean}`Polynomial.jacobiNormSq α β n`. -/
theorem normSq_jacobi (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    normSq (jacobiMeasure α β) (jacobi α β) n = jacobiNormSq α β n := by
  rw [normSq_def, pairing_def, integral_jacobi_mul_jacobi_jacobiMeasure hα hβ, ite_eq_left rfl]

/-- *The monic Jacobi polynomials.* For $`-1 < \alpha` and $`-1 < \beta`, the monic orthogonal
polynomials of the Jacobi measure are the Jacobi polynomials divided by their leading coefficients,
$`\operatorname{monic}(\operatorname{jacobiMeasure}(\alpha, \beta), n) = C(\operatorname{leadingCoeff}(P_n^{(\alpha,\beta)})^{-1}) \cdot P_n^{(\alpha,\beta)}`.
-/
theorem monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    monic (jacobiMeasure α β) n = C (jacobi α β n).leadingCoeff⁻¹ * jacobi α β n := by
  have hμ := isOrthogonalityMeasure_jacobiMeasure hα hβ
  have hlc := leadingCoeff_jacobi_ne_zero_real (by linarith : -2 < α + β) n
  nth_rw 2 [(isOrthogonal_jacobi hα hβ).eq_C_leadingCoeff_mul_monic hμ.integrable_pow
    (hμ.natCast_le_encard_support n)]
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, one_mul]

/-- *The norms of the monic Jacobi polynomials.* For $`-1 < \alpha` and $`-1 < \beta`, the squared
norm of $`p_n^{\alpha,\beta}` in $`L^2(\operatorname{jacobiMeasure}(\alpha, \beta))` is
$`h_n / k_n^2`, where {forward_lean}`hₙ = Polynomial.jacobiNormSq α β n` is the squared norm of
$`P_n^{(\alpha,\beta)}` and $`k_n` its leading coefficient. -/
theorem normSq_monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    normSq (jacobiMeasure α β) (monic (jacobiMeasure α β)) n =
      jacobiNormSq α β n / (jacobi α β n).leadingCoeff ^ 2 := by
  rw [normSq_def, monic_jacobiMeasure hα hβ, pairing_C_mul_left, pairing_C_mul_right,
    ← normSq_def, normSq_jacobi hα hβ]
  field_simp

/-- The derivative of $`p_{n+1}^{\alpha,\beta}` as a multiple of $`P_n^{(\alpha+1,\beta+1)}`, from
the derivative relation of the Jacobi polynomials. -/
private theorem derivative_monic_jacobiMeasure_eq (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((jacobi α β (n + 1)).leadingCoeff⁻¹ * (2⁻¹ * ((n : ℝ) + α + β + 2))) *
        jacobi (α + 1) (β + 1) n := by
  rw [monic_jacobiMeasure hα hβ, derivative_C_mul, derivative_jacobi, Algebra.smul_def,
    Polynomial.algebraMap_apply]
  simp only [← mul_assoc, ← C_mul]
  norm_num

/-- *The derivative relation for the monic Jacobi polynomials.* For $`-1 < \alpha` and
$`-1 < \beta`, $`(p_{n+1}^{\alpha,\beta})' = (n + 1) p_n^{\alpha+1,\beta+1}`, where
$`p_n^{\alpha,\beta} = \operatorname{monic}(\operatorname{jacobiMeasure}(\alpha, \beta), n)`
(Shen–Tang–Wang, (3.98)–(3.100)). -/
@[simp]
theorem derivative_monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((n : ℝ) + 1) * monic (jacobiMeasure (α + 1) (β + 1)) n := by
  have hlc := leadingCoeff_jacobi_ne_zero_real (by linarith : -2 < α + 1 + (β + 1)) n
  -- Both sides are multiples of `pₙ^{α+1,β+1}`; the coefficients of `Xⁿ` identify the scalar.
  have h : derivative (monic (jacobiMeasure α β) (n + 1)) =
      C ((jacobi α β (n + 1)).leadingCoeff⁻¹ * (2⁻¹ * ((n : ℝ) + α + β + 2)) *
        (jacobi (α + 1) (β + 1) n).leadingCoeff) * monic (jacobiMeasure (α + 1) (β + 1)) n := by
    rw [derivative_monic_jacobiMeasure_eq hα hβ, monic_jacobiMeasure (by linarith) (by linarith),
      ← mul_assoc (C _) (C _), ← C_mul, mul_inv_cancel_right₀ hlc]
  have hc := congrArg (fun p => p.coeff n) h
  have h1 := (monic_monic (jacobiMeasure α β) (n + 1)).coeff_natDegree
  have h2 := (monic_monic (jacobiMeasure (α + 1) (β + 1)) n).coeff_natDegree
  rw [natDegree_monic] at h1 h2
  simp only [coeff_derivative, coeff_C_mul, h1, h2, one_mul, mul_one] at hc
  rw [h, ← hc]

/-- *The norms of the derivatives of the monic Jacobi polynomials.* For $`-1 < \alpha` and
$`-1 < \beta`,
$`\int ((p_n^{\alpha,\beta})')^2 \, d\mu^{\alpha+1,\beta+1} = n (n + \alpha + \beta + 1) \int (p_n^{\alpha,\beta})^2 \, d\mu^{\alpha,\beta}`,
where $`\mu^{\alpha,\beta} = \operatorname{jacobiMeasure}(\alpha, \beta)` (Shen–Tang–Wang, Corollary
3.5, (3.97)). At $`n = 0` both sides are $`0`. -/
theorem pairing_derivative_monic_jacobiMeasure (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    pairing (jacobiMeasure (α + 1) (β + 1)) (derivative (monic (jacobiMeasure α β) n))
        (derivative (monic (jacobiMeasure α β) n)) =
      n * (n + α + β + 1) * pairing (jacobiMeasure α β) (monic (jacobiMeasure α β) n)
        (monic (jacobiMeasure α β) n) := by
  rcases n with _ | m
  · simp
  have hN := mul_jacobiNormSq_add_one_add_one (α := α) (β := β) (n := m)
    (by linarith [m.cast_nonneg (α := ℝ)])
  have hL := leadingCoeff_jacobi_ne_zero_real (by linarith : -2 < α + β) (m + 1)
  rw [derivative_monic_jacobiMeasure_eq hα hβ, pairing_C_mul_left, pairing_C_mul_right,
    ← normSq_def, normSq_jacobi (by linarith) (by linarith), ← normSq_def,
    normSq_monic_jacobiMeasure hα hβ]
  push_cast
  field_simp
  linear_combination ((m : ℝ) + α + β + 2) * hN

/-- The pairing of the Jacobi measure with $`\alpha = \beta = 0`, the Legendre case, is the integral
of the product over $`[-1, 1]`. -/
theorem pairing_jacobiMeasure_zero_zero (p q : ℝ[X]) :
    pairing (jacobiMeasure 0 0) p q = ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x := by
  rw [pairing_def, jacobiMeasure_zero_zero, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

end TauCeti.OrthogonalPolynomials
