/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.Analysis.SpecialFunctions.Hermite.FourierIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero-dimensional quartic integral and its perturbation series

The quartic integral
$`Z(j, g) = \int \exp(-\varphi^2 / 2 - g \varphi^4 / 24 + j \varphi) \, d\varphi` over $`\mathbb{R}`
({forward}`TauCeti.quarticIntegral`) is the partition function of the $`\varphi^4` interaction in
zero spacetime dimensions, with source $`j` and coupling $`g`. It is the standard model in which
perturbation theory can be checked against an exact answer.

The integrand is integrable exactly when $`0 \le re g`
({forward}`TauCeti.integrable_cexp_quartic_iff`), whatever $`j`, and at $`g = 0` the integral is the
Gaussian $`\sqrt{2\pi} \exp(j^2 / 2)` ({forward}`TauCeti.quarticIntegral_zero_right`). Expanding
$`\exp(-g \varphi^4 / 24)` and integrating term by term against the Gaussian gives the perturbative
coefficients
$`a_n(j) = \frac{(-1)^n}{24^n n!} \int \varphi^{4n} \exp(-\varphi^2 / 2 + j \varphi) \, d\varphi`
({forward}`TauCeti.quarticCoefficient`). The main result,
{forward}`TauCeti.norm_quarticIntegral_sub_sum_le`, is that on the closed half-plane $`0 \le re g`
the partial sums of $`\sum a_n(j) g^n` approximate $`Z(j, g)` with the explicit remainder
$`\frac{|g|^N}{24^N N!} \int \varphi^{4N} \exp(-\varphi^2 / 2 + \operatorname{re}(j) \varphi) \, d\varphi`.
Since $`re(g \varphi^4 / 24) \ge 0`, this follows pointwise from
$`|e^{-x} - \sum_{n < N} (-x)^n / n!| \le |x|^N / N!` for $`0 \le re x`
({name}`Complex.norm_exp_sub_sum_range_le_of_re_nonpos`).

At $`j = 0` the coefficients are $`a_n(0) = \frac{(-1)^n \sqrt{2\pi} \, (4n - 1)!!}{24^n n!}`
({forward}`TauCeti.quarticCoefficient_zero_right`), so the remainder after $`N` terms is at most
$`\frac{\sqrt{2\pi} \, (4N - 1)!!}{24^N N!} |g|^N`
({forward}`TauCeti.norm_quarticIntegral_zero_sub_sum_le`). The ratio of consecutive coefficients is
$`(4n + 1)(4n + 3) / (24(n + 1))`, which tends to infinity, so the series $`\sum a_n(0) g^n`
diverges for every $`g \ne 0` ({forward}`TauCeti.not_summable_quarticCoefficient_zero_mul_pow`): the
perturbation series is asymptotic and has radius of convergence zero.

## References

* R. E. Borcherds and A. Barnard, _Lectures on quantum field theory_, arXiv:math-ph/0204014,
  §5 (pp. 25–27).
-/

public section

noncomputable section

open MeasureTheory Complex Filter Finset
open scoped Nat

namespace TauCeti

/-- The zero-dimensional quartic integral
$`Z(j, g) = \int \exp(-\varphi^2 / 2 - g \varphi^4 / 24 + j \varphi) \, d\varphi` with source
{lean}`j` and coupling {lean}`g`. It converges absolutely exactly when {lean}`0 ≤ re g`
({forward}`TauCeti.integrable_cexp_quartic_iff`), and is $`0` by convention otherwise. -/
def quarticIntegral (j g : ℂ) : ℂ :=
  ∫ t : ℝ, cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t)

/-- The coefficient
$`a_n(j) = \frac{(-1)^n}{24^n n!} \int \varphi^{4n} \exp(-\varphi^2 / 2 + j \varphi) \, d\varphi` of
$`g^n` in the perturbation series of the quartic integral {name}`TauCeti.quarticIntegral`. -/
def quarticCoefficient (n : ℕ) (j : ℂ) : ℂ :=
  (-1) ^ n / (24 ^ n * (n ! : ℂ)) *
    ∫ t : ℝ, (t : ℂ) ^ (4 * n) * cexp (-(t : ℂ) ^ 2 / 2 + j * t)

theorem quarticIntegral_def (j g : ℂ) :
    quarticIntegral j g = ∫ t : ℝ, cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t) :=
  (rfl)

theorem quarticCoefficient_def (n : ℕ) (j : ℂ) :
    quarticCoefficient n j = (-1) ^ n / (24 ^ n * (n ! : ℂ)) *
      ∫ t : ℝ, (t : ℂ) ^ (4 * n) * cexp (-(t : ℂ) ^ 2 / 2 + j * t) :=
  (rfl)

/-- The real part of the quartic exponent. -/
private theorem re_quartic_exponent (j g : ℂ) (t : ℝ) :
    (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t).re =
      -t ^ 2 / 2 - g.re * t ^ 4 / 24 + j.re * t := by
  simp only [← ofReal_pow, add_re, sub_re, neg_re, div_ofNat_re, re_mul_ofReal, ofReal_re]

/-- The quartic integrand is integrable for every source {lean}`j` when {lean}`0 ≤ re g`. -/
theorem integrable_cexp_quartic {g : ℂ} (hg : 0 ≤ g.re) (j : ℂ) :
    Integrable fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t) := by
  refine (integrable_pow_mul_cexp_neg_sq_div_two_add_mul 0 j).mono (by fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [pow_zero, one_mul, norm_exp, norm_exp, re_neg_sq_div_two_add_mul, re_quartic_exponent,
    Real.exp_le_exp]
  have : 0 ≤ g.re * t ^ 4 := mul_nonneg hg (by positivity)
  linarith

/-- The quartic integrand is integrable exactly when {lean}`0 ≤ re g`, whatever the source
{lean}`j`: for {lean}`re g < 0` its modulus
$`\exp(-\varphi^2 / 2 - re(g) \varphi^4 / 24 + re(j) \varphi)` tends to infinity. -/
theorem integrable_cexp_quartic_iff {g j : ℂ} :
    (Integrable fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t)) ↔
      0 ≤ g.re := by
  refine ⟨fun h ↦ ?_, fun hg ↦ integrable_cexp_quartic hg j⟩
  by_contra! hg
  set c := -g.re / 24 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set R := max 1 ((1 / 2 + |j.re|) / c)
  -- on `[R, ∞)` the exponent `-φ² / 2 + c φ⁴ + re(j) φ` is nonnegative
  have hsub : Set.Ici R ⊆
      {t : ℝ | 1 ≤ ‖cexp (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t)‖} := by
    intro t ht
    have h1 : 1 ≤ t := (le_max_left _ _).trans ht
    have h2 : 1 / 2 + |j.re| ≤ c * t := by
      rw [← div_le_iff₀' hc0]
      exact (le_max_right _ _).trans ht
    have hre : (-(t : ℂ) ^ 2 / 2 - g * (t : ℂ) ^ 4 / 24 + j * t).re =
        -t ^ 2 / 2 + c * t ^ 4 + j.re * t := by
      rw [re_quartic_exponent, hc]
      ring
    simp only [Set.mem_ofPred_eq, norm_exp, hre, Real.one_le_exp_iff]
    have h3 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
    have h4 : t ≤ t ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h5 : (1 / 2 + |j.re|) * t ^ 3 ≤ c * t ^ 4 := by
      calc (1 / 2 + |j.re|) * t ^ 3 ≤ c * t * t ^ 3 := by gcongr
        _ = c * t ^ 4 := by ring
    nlinarith [neg_abs_le j.re, abs_nonneg j.re]
  have hfin := (measure_mono hsub).trans_lt (h.measure_norm_ge_lt_top one_pos)
  simp at hfin

/-- At zero coupling the quartic integral is the Gaussian integral $`\sqrt{2\pi} \exp(j^2 / 2)`. -/
@[simp]
theorem quarticIntegral_zero_right (j : ℂ) :
    quarticIntegral j 0 = Real.sqrt (2 * Real.pi) * cexp (j ^ 2 / 2) := by
  have h := integral_cexp_quadratic (b := -1 / 2) (by norm_num) j 0
  have hint : (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2 / 2 - 0 * (t : ℂ) ^ 4 / 24 + j * t)) =
      fun t : ℝ ↦ cexp (-1 / 2 * (t : ℂ) ^ 2 + j * t + 0) := by
    ext t
    ring_nf
  rw [quarticIntegral_def, hint, h]
  have hπ : (Real.pi : ℂ) / -(-1 / 2) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  -- write the exponent `1 / 2` as a real cast, so that `ofReal_cpow` turns the power into `√(2π)`
  rw [hπ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  congr 2
  ring

/-- The {lean}`n`-th power of $`-(g \varphi^4 / 24)` splits as $`(-g / 24)^n \varphi^{4n}`;
{tactic}`ring` does not expand an {lean}`n`-th power, so this is stated once and rewritten with. -/
private theorem neg_mul_pow_four_div_pow (g : ℂ) (t : ℝ) (n : ℕ) :
    (-(g * (t : ℂ) ^ 4 / 24)) ^ n = (-g / 24) ^ n * (t : ℂ) ^ (4 * n) := by
  rw [pow_mul, show -(g * (t : ℂ) ^ 4 / 24) = -g / 24 * (t : ℂ) ^ 4 by ring, mul_pow]

/-- The {lean}`n`-th term $`a_n(j) g^n` of the perturbation series is the integral of the
{lean}`n`-th term of the exponential series of $`\exp(-g \varphi^4 / 24)` against
$`\exp(-\varphi^2 / 2 + j \varphi)`. -/
private theorem quarticCoefficient_mul_pow (n : ℕ) (j g : ℂ) :
    quarticCoefficient n j * g ^ n = ∫ t : ℝ, (-(g * (t : ℂ) ^ 4 / 24)) ^ n / (n ! : ℂ) *
      cexp (-(t : ℂ) ^ 2 / 2 + j * t) := by
  rw [quarticCoefficient_def, mul_comm, ← mul_assoc, ← integral_const_mul]
  congr 1
  ext t
  rw [neg_mul_pow_four_div_pow, div_pow, neg_pow]
  ring

/-- The norm of the real power $`\varphi^{4N}`, viewed in $`\mathbb{C}`, is $`\varphi^{4N}`, the
exponent being even. -/
private theorem norm_ofReal_pow_four_mul (t : ℝ) (N : ℕ) : ‖(t : ℂ) ^ (4 * N)‖ = t ^ (4 * N) := by
  simp [pow_mul, Even.pow_abs ⟨2, rfl⟩]

/-- The pointwise remainder bound behind {forward}`TauCeti.norm_quarticIntegral_sub_sum_le`: for
{lean}`0 ≤ re g` the Taylor remainder of $`\exp(-g \varphi^4 / 24)` after {lean}`N` terms, times
$`\exp(-\varphi^2 / 2 + j \varphi)`, is at most
$`|g|^N / (24^N N!) \varphi^{4N} \exp(-\varphi^2 / 2 + re(j) \varphi)`. -/
private theorem norm_exp_sub_sum_mul_cexp_le {g : ℂ} (hg : 0 ≤ g.re) (j : ℂ) (N : ℕ) (t : ℝ) :
    ‖(cexp (-(g * (t : ℂ) ^ 4 / 24)) -
        ∑ n ∈ range N, (-(g * (t : ℂ) ^ 4 / 24)) ^ n / (n ! : ℂ)) *
        cexp (-(t : ℂ) ^ 2 / 2 + j * t)‖ ≤
      ‖g‖ ^ N / (24 ^ N * (N ! : ℝ)) * (t ^ (4 * N) * Real.exp (-t ^ 2 / 2 + j.re * t)) := by
  have hre : (-(g * (t : ℂ) ^ 4 / 24)).re ≤ 0 := by
    simp only [← ofReal_pow, neg_re, div_ofNat_re, re_mul_ofReal, neg_nonpos]
    positivity
  have hx : ‖-(g * (t : ℂ) ^ 4 / 24)‖ ^ N = ‖g‖ ^ N * t ^ (4 * N) / 24 ^ N := by
    rw [← norm_pow, neg_mul_pow_four_div_pow, norm_mul, norm_ofReal_pow_four_mul, norm_pow,
      norm_div, norm_neg, Complex.norm_ofNat, div_pow]
    ring
  rw [norm_mul]
  calc _ ≤ ‖-(g * (t : ℂ) ^ 4 / 24)‖ ^ N / (N ! : ℝ) * ‖cexp (-(t : ℂ) ^ 2 / 2 + j * t)‖ :=
        mul_le_mul_of_nonneg_right (Complex.norm_exp_sub_sum_range_le_of_re_nonpos _ N hre)
          (norm_nonneg _)
    _ = _ := by
      rw [hx, norm_exp, re_neg_sq_div_two_add_mul]
      field_simp

/-- *The perturbation series of the quartic integral is asymptotic* on the closed half-plane
{lean}`0 ≤ re g`, with an explicit remainder: for every source {lean}`j` and every {lean}`N`,
$`\left|Z(j, g) - \sum_{n < N} a_n(j) g^n\right| \le \frac{|g|^N}{24^N N!} \int \varphi^{4N} \exp(-\varphi^2 / 2 + \operatorname{re}(j) \varphi) \, d\varphi`
(Borcherds–Barnard, §5). -/
theorem norm_quarticIntegral_sub_sum_le (j g : ℂ) (hg : 0 ≤ g.re) (N : ℕ) :
    ‖quarticIntegral j g - ∑ n ∈ range N, quarticCoefficient n j * g ^ n‖ ≤
      ‖g‖ ^ N / (24 ^ N * (N ! : ℝ)) *
        ∫ t : ℝ, t ^ (4 * N) * Real.exp (-t ^ 2 / 2 + j.re * t) := by
  set E : ℝ → ℂ := fun t ↦ cexp (-(t : ℂ) ^ 2 / 2 + j * t)
  set x : ℝ → ℂ := fun t ↦ g * (t : ℂ) ^ 4 / 24
  have hE (k : ℕ) : Integrable fun t : ℝ ↦ (t : ℂ) ^ k * E t :=
    integrable_pow_mul_cexp_neg_sq_div_two_add_mul k j
  have hterm (n : ℕ) : Integrable fun t : ℝ ↦ (-x t) ^ n / (n ! : ℂ) * E t := by
    refine ((hE (4 * n)).const_mul ((-g / 24) ^ n / (n ! : ℂ))).congr (ae_of_all _ fun t ↦ ?_)
    simp only [x, neg_mul_pow_four_div_pow]
    ring
  -- the difference is the integral of the Taylor remainder of `exp(-x)` against `E`
  have hdiff : quarticIntegral j g - ∑ n ∈ range N, quarticCoefficient n j * g ^ n =
      ∫ t : ℝ, (cexp (-x t) - ∑ n ∈ range N, (-x t) ^ n / (n ! : ℂ)) * E t := by
    simp_rw [quarticCoefficient_mul_pow, sub_mul, Finset.sum_mul]
    rw [integral_sub ((integrable_cexp_quartic hg j).congr (ae_of_all _ fun t ↦ ?_))
      (integrable_finsetSum _ fun n _ ↦ hterm n), integral_finsetSum _ fun n _ ↦ hterm n,
      quarticIntegral_def]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [E, x, ← Complex.exp_add]
      ring_nf
    · simp only [E, x, ← Complex.exp_add]
      ring_nf
  have hint : Integrable fun t : ℝ ↦ t ^ (4 * N) * Real.exp (-t ^ 2 / 2 + j.re * t) := by
    refine (hE (4 * N)).norm.congr (ae_of_all _ fun t ↦ ?_)
    simp only [E, norm_mul, norm_ofReal_pow_four_mul, norm_exp, re_neg_sq_div_two_add_mul]
  rw [hdiff, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hint.const_mul _)
    (ae_of_all _ (norm_exp_sub_sum_mul_cexp_le hg j N))

/-- The $`4n`-th moment of the standard Gaussian weight is $`\sqrt{2\pi} \, (4n - 1)!!`. -/
private theorem integral_pow_four_mul_mul_exp_neg_sq_div_two (n : ℕ) :
    ∫ t : ℝ, t ^ (4 * n) * Real.exp (-t ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * ((4 * n - 1)‼ : ℝ) := by
  simpa [← mul_assoc] using integral_pow_two_mul_mul_exp_neg_sq_div_two (2 * n)

/-- At zero source the perturbative coefficients are
$`a_n(0) = \frac{(-1)^n \sqrt{2\pi} \, (4n - 1)!!}{24^n n!}`, the Gaussian moment
$`\int \varphi^{4n} \exp(-\varphi^2 / 2) \, d\varphi` being $`\sqrt{2\pi} \, (4n - 1)!!`. -/
@[simp]
theorem quarticCoefficient_zero_right (n : ℕ) :
    quarticCoefficient n 0 =
      (-1) ^ n * Real.sqrt (2 * Real.pi) * ((4 * n - 1)‼ : ℂ) / (24 ^ n * (n ! : ℂ)) := by
  have hint : (∫ t : ℝ, (t : ℂ) ^ (4 * n) * cexp (-(t : ℂ) ^ 2 / 2 + 0 * t)) =
      ((∫ t : ℝ, t ^ (4 * n) * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    ext t
    push_cast
    ring_nf
  rw [quarticCoefficient_def, hint, integral_pow_four_mul_mul_exp_neg_sq_div_two]
  push_cast
  ring

/-- At zero source the remainder after {lean}`N` terms of the perturbation series is at most
$`\frac{\sqrt{2\pi} \, (4N - 1)!!}{24^N N!} |g|^N` on the closed half-plane {lean}`0 ≤ re g`. -/
theorem norm_quarticIntegral_zero_sub_sum_le {g : ℂ} (hg : 0 ≤ g.re) (N : ℕ) :
    ‖quarticIntegral 0 g - ∑ n ∈ range N, quarticCoefficient n 0 * g ^ n‖ ≤
      Real.sqrt (2 * Real.pi) * ((4 * N - 1)‼ : ℝ) / (24 ^ N * (N ! : ℝ)) * ‖g‖ ^ N := by
  have h := norm_quarticIntegral_sub_sum_le 0 g hg N
  simp only [zero_re, zero_mul, add_zero, integral_pow_four_mul_mul_exp_neg_sq_div_two] at h
  refine h.trans_eq ?_
  ring

/-- The normalized coefficient $`b_n = \frac{(4n - 1)!!}{24^n n!}` grows by the factor
$`(4n + 1)(4n + 3) / (24(n + 1))`. -/
private theorem doubleFactorial_div_succ (n : ℕ) :
    ((4 * (n + 1) - 1)‼ : ℝ) / (24 ^ (n + 1) * ((n + 1)! : ℝ)) =
      ((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ)) *
        ((4 * n + 1) * (4 * n + 3) / (24 * (n + 1))) := by
  have h : (4 * (n + 1) - 1)‼ = (4 * n + 3) * ((4 * n + 1) * (4 * n - 1)‼) := by
    -- `Nat.doubleFactorial_add_two` needs the argument in the form `_ + 2`
    rw [show 4 * (n + 1) - 1 = 4 * n + 1 + 2 by omega, Nat.doubleFactorial_add_two,
      Nat.doubleFactorial_add_one]
  rw [h, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- *The perturbation series of the quartic integral diverges*: at zero source, for every nonzero
coupling {lean}`g`, the series $`\sum a_n(0) g^n` is not summable, because the ratio of consecutive
terms $`(4n + 1)(4n + 3) |g| / (24(n + 1))` tends to infinity. Its radius of convergence is zero,
although every coefficient is finite and the partial sums are asymptotic to $`Z(0, g)`
({name}`TauCeti.norm_quarticIntegral_zero_sub_sum_le`). -/
theorem not_summable_quarticCoefficient_zero_mul_pow {g : ℂ} (hg : g ≠ 0) :
    ¬Summable fun n ↦ quarticCoefficient n 0 * g ^ n := by
  have hnorm (n : ℕ) : ‖quarticCoefficient n 0 * g ^ n‖ =
      Real.sqrt (2 * Real.pi) * (((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ))) * ‖g‖ ^ n := by
    simp only [quarticCoefficient_zero_right, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat,
      Complex.norm_natCast]
    ring
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
  refine not_summable_of_ratio_norm_eventually_ge (r := 2) one_lt_two
    (Eventually.frequently (Eventually.of_forall fun n ↦ ?_)) ?_
  · rw [hnorm]
    have : (0 : ℝ) < (4 * n - 1)‼ := by exact_mod_cast Nat.doubleFactorial_pos _
    positivity
  · filter_upwards [eventually_ge_atTop ⌈3 / ‖g‖⌉₊] with n hn
    have hn' : 3 ≤ n * ‖g‖ := by
      rw [← div_le_iff₀ hg0]
      exact (Nat.ceil_le.mp hn)
    rw [hnorm, hnorm, doubleFactorial_div_succ, pow_succ]
    have hratio : 2 ≤ (4 * n + 1) * (4 * n + 3) / (24 * (n + 1)) * ‖g‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    calc 2 * (Real.sqrt (2 * Real.pi) * (((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ))) * ‖g‖ ^ n)
        ≤ ((4 * n + 1) * (4 * n + 3) / (24 * (n + 1)) * ‖g‖) *
          (Real.sqrt (2 * Real.pi) * (((4 * n - 1)‼ : ℝ) / (24 ^ n * (n ! : ℝ))) * ‖g‖ ^ n) := by
          gcongr
      _ = _ := by ring

end TauCeti
