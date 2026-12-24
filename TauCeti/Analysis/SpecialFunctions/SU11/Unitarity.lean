/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import TauCeti.Analysis.Complex.Poisson.InverseSquare
import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Symmetry
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitarity relations of the matrix elements $`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))`

The functions $`\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))`, $`k \in \mathbb{Z}`, are the
Fourier coefficients of $`\theta \mapsto A_t(-\theta)^{\tau+n} A_t(\theta)^{\tau-n}`
({name}`TauCeti.SU11.fourierCoeffOn_boostFactor_cpow_mul`), where
$`A_t(\theta) = \operatorname{cosh}(t/2) + \operatorname{sinh}(t/2) e^{i\theta}`. The modulus of
that function is $`|A_t(\theta)|^{2 \operatorname{Re} \tau}`, so Parseval's identity computes the
row sums of squares for every degree:
$`\sum_k |\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))|^2 = \operatorname{Re} \mathfrak{P}^{2 \operatorname{Re} \tau}_{00}(\operatorname{cosh}(t))`.
On the line $`\operatorname{Re} \tau = -1/2` of the principal series the right side is
$`\mathfrak{P}^{-1}_{00}(\operatorname{cosh}(t)) = 1`, the mean over the circle of the Poisson
kernel $`1 / |A_t(\theta)|^2 = 1 / (\operatorname{cosh}(t) + \operatorname{sinh}(t) \cos(\theta))`.
This gives the unitarity relation of the rows of the principal series, and the bound
$`|\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))| \le 1` on $`\operatorname{Re} \tau = -1/2`;
at $`n = k = 0` that is the bound $`|P_{-1/2+i\rho}(\operatorname{cosh}(t))| \le 1` of the conical
functions. The weight $`n` is any real number, not only a weight $`n \in -e/2 + \mathbb{Z}` of the
principal series.

The reflection $`\mathfrak{P}^{-\tau-1}_{n+k,n} = (-1)^k \mathfrak{P}^{\tau}_{n,n+k}`
({name}`TauCeti.SU11.boostMatrixElement_reflect_swap`) turns the columns of degree $`\tau` into the
rows of degree $`-\tau-1`, so the column sums are row sums:
$`\sum_k |\mathfrak{P}^{\tau}_{n,n+k}(\operatorname{cosh}(t))|^2 = \operatorname{Re} \mathfrak{P}^{-2 \operatorname{Re} \tau - 2}_{00}(\operatorname{cosh}(t))`,
which is $`1` on $`\operatorname{Re} \tau = -1/2`.

## Main declarations

* {forward}`TauCeti.SU11.boostMatrixElement_neg_one_zero_zero`:
  $`\mathfrak{P}^{-1}_{00}(\operatorname{cosh}(t)) = 1`.
* {forward}`TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_row_re_zero_zero`: for every
  $`\tau \in \mathbb{C}`,
  $`\sum_k |\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))|^2 = \operatorname{Re} \mathfrak{P}^{2 \operatorname{Re} \tau}_{00}(\operatorname{cosh}(t))`.
* {forward}`TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_row`:
  $`\sum_k |\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))|^2 = 1` for
  $`\operatorname{Re} \tau = -1/2`.
* {forward}`TauCeti.SU11.norm_boostMatrixElement_le_one`:
  $`|\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))| \le 1` for
  $`\operatorname{Re} \tau = -1/2`.
* {forward}`TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_column_re_zero_zero`: for every
  $`\tau \in \mathbb{C}`,
  $`\sum_k |\mathfrak{P}^{\tau}_{n,n+k}(\operatorname{cosh}(t))|^2 = \operatorname{Re} \mathfrak{P}^{-2 \operatorname{Re} \tau - 2}_{00}(\operatorname{cosh}(t))`.
* {forward}`TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_column`:
  $`\sum_k |\mathfrak{P}^{\tau}_{n,n+k}(\operatorname{cosh}(t))|^2 = 1` for
  $`\operatorname{Re} \tau = -1/2`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §6.5.1 (8).
* W. Miller, _Lie Theory and Special Functions_, Academic Press, 1968, (5.161), (5.168)–(5.170).
-/

public section

noncomputable section

open Complex MeasureTheory Set intervalIntegral
open scoped Real ComplexConjugate

namespace TauCeti.SU11

/-- $`\mathfrak{P}^{-1}_{00}(\operatorname{cosh}(t)) = 1`: the integrand is
$`1 / |A_t(\theta)|^2 = 1 / (\operatorname{cosh}(t) + \operatorname{sinh}(t) \cos(\theta))`, and
$`A_t(\theta)` runs over the circle of radius $`\operatorname{sinh}(t/2)` about
$`\operatorname{cosh}(t/2)`, which avoids $`0`, so the mean of $`1 / |A_t(\theta)|^2` is
$`1 / (\operatorname{cosh}^2(t/2) - \operatorname{sinh}^2(t/2)) = 1`. -/
theorem boostMatrixElement_neg_one_zero_zero (t : ℝ) : boostMatrixElement (-1) 0 0 t = 1 := by
  have hw : (0 : ℂ) ∉ Metric.closedBall (Real.cosh (t / 2) : ℂ) |Real.sinh (t / 2)| := by
    simp only [Metric.mem_closedBall, dist_zero_left, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos _), not_le]
    exact abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq_sub_sinh_sq (t / 2)])
      (Real.cosh_pos _).le
  have h := circleAverage_inv_norm_sub_sq_of_notMem_closedBall hw
  -- The mean of `1 / |z|²` over that circle is `1 / (cosh²(t/2) - sinh²(t/2)) = 1`.
  simp only [zero_sub, norm_neg, norm_real, Real.norm_eq_abs, sq_abs, Real.cosh_sq_sub_sinh_sq,
    inv_one] at h
  rw [Real.circleAverage_def, smul_eq_mul] at h
  -- On that circle, `|A_t(θ)|² = A_t(θ) A_t(-θ)`.
  have hA (θ : ℝ) : ((‖circleMap (Real.cosh (t / 2) : ℂ) (Real.sinh (t / 2)) θ‖ ^ 2 : ℝ) : ℂ) =
      boostFactor t θ * boostFactor t (-θ) := by
    rw [ofReal_pow, ← mul_conj', ← conj_boostFactor, boostFactor_def, circleMap]
  refine Eq.trans ?_ ((congrArg ofReal h).trans ofReal_one)
  rw [ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal,
    boostMatrixElement_zero_zero_eq_integral]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [ofReal_inv, sub_zero, hA, cpow_neg_one, mul_inv]

/-- $`|A_t(-\theta)^{\tau+n} A_t(\theta)^{\tau-n}|^2` equals
$`A_t(\theta)^{2 \operatorname{Re} \tau} A_t(-\theta)^{2 \operatorname{Re} \tau}`:
the imaginary parts of the exponents cancel against the reflected angle. -/
private theorem norm_sq_boostFactor_cpow_mul (τ : ℂ) (n t θ : ℝ) :
    ((‖boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)‖ ^ 2 : ℝ) : ℂ) =
      boostFactor t θ ^ ((2 * τ.re : ℝ) : ℂ) * boostFactor t (-θ) ^ ((2 * τ.re : ℝ) : ℂ) := by
  -- Conjugation swaps the two bases and conjugates the exponents.
  have hconj : conj (boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)) =
      boostFactor t θ ^ (conj τ + n) * boostFactor t (-θ) ^ (conj τ - n) := by
    simp [conj_boostFactor_cpow]
  rw [ofReal_pow, ← mul_conj', hconj]
  -- Group the two powers of each base, whose exponents add up to `τ + conj τ = 2 Re τ`.
  calc _ = boostFactor t θ ^ (τ - n) * boostFactor t θ ^ (conj τ + n) *
        (boostFactor t (-θ) ^ (τ + n) * boostFactor t (-θ) ^ (conj τ - n)) := by ring
    _ = _ := by
      rw [← cpow_add _ _ (boostFactor_ne_zero t θ), ← cpow_add _ _ (boostFactor_ne_zero t (-θ)),
        ← add_conj]
      congr 2 <;> ring

/-- *Row sums of squares.* For every degree {lean}`τ`, real {lean}`n` and {lean}`t`,
$`\sum_{k \in \mathbb{Z}} |\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))|^2 = \operatorname{Re} \mathfrak{P}^{2 \operatorname{Re} \tau}_{00}(\operatorname{cosh}(t))`.
This is Parseval's identity for $`\theta \mapsto A_t(-\theta)^{\tau+n} A_t(\theta)^{\tau-n}`, whose
Fourier coefficients are the $`\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))` and whose
squared modulus is
$`A_t(\theta)^{2 \operatorname{Re} \tau} A_t(-\theta)^{2 \operatorname{Re} \tau}`. -/
theorem hasSum_norm_sq_boostMatrixElement_row_re_zero_zero (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ (n + k) n t‖ ^ 2)
      (boostMatrixElement (2 * τ.re : ℝ) 0 0 t).re := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos
    ((contDiff_boostFactor_cpow_mul τ n t (k := 0)).continuous.memLp_restrict_Ioc 2)
  simp only [fourierCoeffOn_boostFactor_cpow_mul] at h
  have hval : (((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      ‖boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)‖ ^ 2 : ℝ) : ℂ) =
        boostMatrixElement (2 * τ.re : ℝ) 0 0 t := by
    rw [ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal,
      boostMatrixElement_zero_zero_eq_integral]
    congr 1
    exact integral_congr fun θ _ => norm_sq_boostFactor_cpow_mul τ n t θ
  rwa [sub_zero, smul_eq_mul, ← ofReal_re (_ * _), hval] at h

/-- *Unitarity relation of the rows of the principal series.* For $`\operatorname{Re} \tau = -1/2`
and real {lean}`n`,
$`\sum_{k \in \mathbb{Z}} |\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))|^2 = 1`. -/
theorem hasSum_norm_sq_boostMatrixElement_row {τ : ℂ} (hτ : τ.re = -1 / 2) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ (n + k) n t‖ ^ 2) 1 := by
  have h := hasSum_norm_sq_boostMatrixElement_row_re_zero_zero τ n t
  rwa [hτ, show ((2 * (-1 / 2) : ℝ) : ℂ) = -1 by norm_num, boostMatrixElement_neg_one_zero_zero,
    one_re] at h

/-- *Bound on the principal series.* $`|\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))| \le 1`
for $`\operatorname{Re} \tau = -1/2`, real {lean}`n` and $`k \in \mathbb{Z}`. At $`n = k = 0` this
bounds the conical function
$`\mathfrak{P}^{-1/2+i\rho}_{00}(\operatorname{cosh}(t)) = P_{-1/2+i\rho}(\operatorname{cosh}(t))`
by $`1`. -/
theorem norm_boostMatrixElement_le_one {τ : ℂ} (hτ : τ.re = -1 / 2) (n : ℝ) (k : ℤ) (t : ℝ) :
    ‖boostMatrixElement τ (n + k) n t‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).mp <|
    le_hasSum (hasSum_norm_sq_boostMatrixElement_row hτ n t) k fun _ _ => by positivity

/-- *Column sums of squares.* For every degree {lean}`τ`, real {lean}`n` and {lean}`t`,
$`\sum_{k \in \mathbb{Z}} |\mathfrak{P}^{\tau}_{n,n+k}(\operatorname{cosh}(t))|^2 = \operatorname{Re} \mathfrak{P}^{-2 \operatorname{Re} \tau - 2}_{00}(\operatorname{cosh}(t))`:
by the reflection $`\mathfrak{P}^{-\tau-1}_{n+k,n} = (-1)^k \mathfrak{P}^{\tau}_{n,n+k}` the column
of degree {lean}`τ` has the moduli of the row of degree $`-\tau-1`. -/
theorem hasSum_norm_sq_boostMatrixElement_column_re_zero_zero (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ n (n + k) t‖ ^ 2)
      (boostMatrixElement (-2 * τ.re - 2 : ℝ) 0 0 t).re := by
  have h := hasSum_norm_sq_boostMatrixElement_row_re_zero_zero (-τ - 1) n t
  have hre : 2 * (-τ - 1).re = -2 * τ.re - 2 := by
    simp only [sub_re, neg_re, one_re]
    ring
  rw [hre] at h
  have hk (k : ℤ) : ‖boostMatrixElement τ n (n + k) t‖ ^ 2 =
      ‖boostMatrixElement (-τ - 1) (n + k) n t‖ ^ 2 := by
    rw [boostMatrixElement_reflect_swap, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul]
  simpa only [hk] using h

/-- *Unitarity relation of the columns of the principal series.* For
$`\operatorname{Re} \tau = -1/2` and real {lean}`n`,
$`\sum_{k \in \mathbb{Z}} |\mathfrak{P}^{\tau}_{n,n+k}(\operatorname{cosh}(t))|^2 = 1`. -/
theorem hasSum_norm_sq_boostMatrixElement_column {τ : ℂ} (hτ : τ.re = -1 / 2) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ n (n + k) t‖ ^ 2) 1 := by
  have h := hasSum_norm_sq_boostMatrixElement_column_re_zero_zero τ n t
  rwa [hτ, show ((-2 * (-1 / 2) - 2 : ℝ) : ℂ) = -1 by norm_num,
    boostMatrixElement_neg_one_zero_zero, one_re] at h

end TauCeti.SU11
