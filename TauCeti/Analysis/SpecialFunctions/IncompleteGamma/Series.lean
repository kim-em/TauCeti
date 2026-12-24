/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Complementary
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.SpecialValues
import TauCeti.RingTheory.Binomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Series expansions of the complex incomplete Gamma functions

Series expansions of the incomplete Gamma functions from DLMF §8.7(i).

## Main results

* {forward}`Complex.hasSum_regularizedGamma`: $`P(a, z) = z^a e^{-z} \sum z^k / \Gamma(a + k + 1)`
  for every $`a` and $`z`; away from the poles $`a \in -\mathbb{N}` it is the second form of DLMF
  8.7.3 divided by $`\Gamma(a)`;
* {forward}`Complex.hasSum_lowerIncompleteGamma`:
  $`\gamma(a, z) = \sum (-1)^k z^{a+k} / (k! (a + k))` for $`a \notin -\mathbb{N}` and every $`z`;
* {forward}`Complex.hasSum_Gamma_sub_upperIncompleteGamma`,
  {forward}`Complex.hasSum_Gamma_sub_upperIncompleteGamma_cexp`: the two series of DLMF 8.7.3 for
  $`\Gamma(a) - \Gamma(a, z)`, for $`a \notin -\mathbb{N}` and $`z` in the slit plane;
* {forward}`Complex.hasSum_upperIncompleteGamma_sub_upperIncompleteGamma_add`: DLMF 8.7.2 for the
  upper function,
  $`\Gamma(a, x) - \Gamma(a, x + y) = e^{-x} x^{a-1} \sum (1 - a)_n / (-x)^n (1 - e^{-y} e_n(y))`
  for every $`a`, real $`x` and complex $`y` with $`|y| < x`;
* {forward}`Complex.hasSum_lowerIncompleteGamma_add_sub_lowerIncompleteGamma`: DLMF 8.7.2 for the
  lower function, $`\gamma(a, x + y) - \gamma(a, x)`, with the same series, for
  $`a \notin -\mathbb{N}`.

Here $`e_n(y) = \sum_{k=0}^n y^k / k!` is the truncated exponential series (DLMF 8.4.11) and
$`(b)_n = \operatorname{eval}_b(\operatorname{ascPochhammer}_{\mathbb{C}}(n))` is Pochhammer's
symbol.

## Implementation notes

The series of DLMF 8.7.3 are those of DLMF 8.7.1 for Tricomi's function $`\gamma\cdot(a, z)`
({name}`Complex.hasSum_tricomiIncompleteGamma`,
{name}`Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast`), multiplied by $`\Gamma(a) z^a`,
together with the complementary relation DLMF 8.2.3
({name}`Complex.upperIncompleteGamma_add_lowerIncompleteGamma`).

DLMF 8.7.2 is proved for real $`x`, where the segment from $`x` to $`x + y` lies in the right half
plane. There $`\Gamma(a, x) - \Gamma(a, x + y)` is the integral of $`t^{a-1} e^{-t}` along the
segment; the binomial series of $`(1 + t y / x)^{a-1}` is integrated termwise by dominated
convergence ({name}`TauCeti.hasSum_integral_mul_multichoose_mul_pow`, with exponent $`1 - a`), and
$`\int_0^y s^n e^{-s} \, ds = n! (1 - e^{-y} e_n(y))` is $`\gamma(n + 1, y)` by DLMF 8.2.1
({name}`Complex.lowerIncompleteGamma_eq_integral`) and DLMF 8.4.7
({name}`Complex.lowerIncompleteGamma_natCast_add_one`). The upper form holds at every $`a`; the
lower form excludes $`a \in -\mathbb{N}` because $`\gamma(a, \cdot)` is identically zero at those
poles (Mathlib's junk value).

## References

* NIST Digital Library of Mathematical Functions, §8.7, {url}`https://dlmf.nist.gov/8.7`.

Adapted from the source's increment-series lemma, the source's alternating-series lemma for the
upper function and the source's exponential-series lemma for the upper function of the lean-DLMF
project ({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/IncompleteGamma/SeriesRecurrences.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/IncompleteGamma/SeriesRecurrences.lean).
There 8.7.2 is stated for complex $`x` with the segment from $`x` to $`x + y` in the slit plane;
here, following DLMF, $`x` is real and positive, and the upper form is stated for every $`a`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Interval Nat NNReal ENNReal

namespace Complex

/-- *DLMF 8.7.3*, regularized: $`P(a, z) = z^a e^{-z} \sum z^k / \Gamma(a + k + 1)` for every
{lean}`a` and {lean}`z`. Away from the poles $`a \in -\mathbb{N}` this agrees with the second form
of DLMF 8.7.3 after division by $`\Gamma(a)`. -/
theorem hasSum_regularizedGamma (a z : ℂ) :
    HasSum (fun k : ℕ => z ^ a * cexp (-z) * z ^ k / Gamma (a + k + 1))
      (regularizedGamma a z) := by
  rw [regularizedGamma_def]
  exact ((hasSum_tricomiIncompleteGamma a z).mul_left (z ^ a)).congr_fun fun k => by ring

/-- The power series of the lower incomplete Gamma function:
$`\gamma(a, z) = \sum (-1)^k z^{a+k} / (k! (a + k))` for $`a \notin -\mathbb{N}` and every
{lean}`z`, with the principal power $`z^{a+k}`. -/
theorem hasSum_lowerIncompleteGamma {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * z ^ (a + k) / (k ! * (a + k)))
      (lowerIncompleteGamma a z) := by
  rw [lowerIncompleteGamma_def, regularizedGamma_def, ← mul_assoc]
  refine ((hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha z).mul_left
    (Gamma a * z ^ a)).congr_fun fun k => ?_
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero ha
  have hak : a + k ≠ 0 := fun h => ha k (by linear_combination h)
  rcases eq_or_ne z 0 with rfl | hz
  · have ha0 : a ≠ 0 := by simpa using ha 0
    simp [zero_cpow hak, zero_cpow ha0]
  · rw [cpow_add _ _ hz, cpow_natCast, neg_pow z]
    field_simp

/-- *DLMF 8.7.3*: $`\Gamma(a, z) = \Gamma(a) - \sum (-1)^k z^{a+k} / (k! (a + k))` for
$`a \notin -\mathbb{N}` and {lean}`z` in the slit plane. -/
theorem hasSum_Gamma_sub_upperIncompleteGamma {a z : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => (-1) ^ k * z ^ (a + k) / (k ! * (a + k)))
      (Gamma a - upperIncompleteGamma a z) := by
  rw [← eq_sub_of_add_eq' (upperIncompleteGamma_add_lowerIncompleteGamma ha hz)]
  exact hasSum_lowerIncompleteGamma ha z

/-- *DLMF 8.7.3*, second form:
$`\Gamma(a, z) = \Gamma(a) (1 - z^a e^{-z} \sum z^k / \Gamma(a + k + 1))` for
$`a \notin -\mathbb{N}` and {lean}`z` in the slit plane. -/
theorem hasSum_Gamma_sub_upperIncompleteGamma_cexp {a z : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => Gamma a * z ^ a * cexp (-z) * z ^ k / Gamma (a + k + 1))
      (Gamma a - upperIncompleteGamma a z) := by
  rw [← eq_sub_of_add_eq' (upperIncompleteGamma_add_lowerIncompleteGamma ha hz),
    lowerIncompleteGamma_def]
  exact ((hasSum_regularizedGamma a z).mul_left (Gamma a)).congr_fun fun k => by ring

/-- The binomial series of $`(1 + t y / x)^{a-1}` integrates termwise along the segment from
{lean}`x` to $`x + y`, for real {lean}`x` and $`|y| < x`. This is
{name}`TauCeti.hasSum_integral_mul_multichoose_mul_pow` with exponent $`1 - a`, $`v t = -t y / x`
and the weight $`y e^{-(x + t y)} x^{a-1}`. -/
private theorem hasSum_integral_binomialSeries (a : ℂ) {x : ℝ} {y : ℂ} (hy : ‖y‖ < x) :
    HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..1, y * cexp (-((x : ℂ) + t * y)) * (x : ℂ) ^ (a - 1) *
        (Ring.choose (a - 1) n * ((t : ℂ) * y / x) ^ n))
      (∫ t in (0 : ℝ)..1, y * (((x : ℂ) + t * y) ^ (a - 1) * cexp (-((x : ℂ) + t * y)))) := by
  have hx : 0 < x := (norm_nonneg y).trans_lt hy
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  -- on the segment, `−t y / x` lies in the closed disc of radius `|y| / x < 1`
  have hv (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ‖-((t : ℂ) * y / x)‖ ≤ ‖y‖ / x := by
    rw [norm_neg, norm_div, norm_real, Real.norm_of_nonneg hx.le]
    exact div_le_div_of_nonneg_right (norm_ofReal_mul_le (Ioc_subset_Icc_self ht) y) hx.le
  have h := TauCeti.hasSum_integral_mul_multichoose_mul_pow (1 - a)
    (w := fun t : ℝ => y * cexp (-((x : ℂ) + t * y)) * (x : ℂ) ^ (a - 1))
    (v := fun t : ℝ => -((t : ℂ) * y / x))
    ((by fun_prop : Continuous fun t : ℝ => y * cexp (-((x : ℂ) + t * y)) *
      (x : ℂ) ^ (a - 1)).intervalIntegrable 0 1)
    (by fun_prop) ((div_lt_one hx).mpr hy) hv
  -- `a − 1 = −(1 − a)`, so `(a − 1 choose n) = (−1)ⁿ (1 − a multichoose n)`
  have hneg : a - 1 = -(1 - a) := by ring
  convert h using 1
  · refine funext fun n => intervalIntegral.integral_congr fun t _ => ?_
    simp only [hneg, Ring.choose_neg', Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, neg_pow ((t : ℂ) * y / x)]
    ring
  · refine intervalIntegral.integral_congr fun t _ => ?_
    have hsplit : (x : ℂ) + t * y = x * (1 - -((t : ℂ) * y / x)) := by field_simp; ring
    simp only [← hneg]
    rw [hsplit, ofReal_mul_cpow hx.le, ← hsplit]
    ring

/-- The {lean}`n`-th term of the binomial series in DLMF 8.7.2, integrated along the segment from
{lean}`x` to $`x + y`: $`\int_0^1 y e^{-(x + t y)} x^{a-1} \binom{a - 1}{n} (t y / x)^n \, dt` is
$`e^{-x} x^{a-1} (1 - a)_n / (-x)^n (1 - e^{-y} e_n(y))`, for every real {lean}`x` (at $`x = 0` both
sides use Lean's convention $`x / 0 = 0`). -/
private theorem integral_binomialSeries_term (a y : ℂ) (x : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..1, y * cexp (-((x : ℂ) + t * y)) * (x : ℂ) ^ (a - 1) *
        (Ring.choose (a - 1) n * ((t : ℂ) * y / x) ^ n) =
      cexp (-x) * (x : ℂ) ^ (a - 1) * (ascPochhammer ℂ n).eval (1 - a) / (-(x : ℂ)) ^ n *
        (1 - cexp (-y) * ∑ k ∈ range (n + 1), y ^ k / k !) := by
  -- `y^{n+1} ∫₀¹ tⁿ e^{−y t} dt = γ(n + 1, y) = n! (1 − e^{−y} eₙ(y))` (DLMF 8.2.1, 8.4.7)
  have hγ := lowerIncompleteGamma_eq_integral (a := (n : ℂ) + 1)
    (by simp only [add_re, natCast_re, one_re]; positivity) y
  rw [lowerIncompleteGamma_natCast_add_one, add_sub_cancel_right] at hγ
  simp only [cpow_natCast] at hγ
  rw [← Nat.cast_add_one, cpow_natCast] at hγ
  -- `n! (a − 1 choose n) (−1)ⁿ = (1 − a)ₙ`
  have hc : (n ! : ℂ) * Ring.choose (a - 1) n * (-1) ^ n = (ascPochhammer ℂ n).eval (1 - a) := by
    rw [TauCeti.Ring.factorial_mul_choose_mul_neg_one_pow, neg_sub]
  have hF : (fun t : ℝ => y * cexp (-((x : ℂ) + t * y)) * (x : ℂ) ^ (a - 1) *
      (Ring.choose (a - 1) n * ((t : ℂ) * y / x) ^ n)) = fun t : ℝ =>
      cexp (-x) * (x : ℂ) ^ (a - 1) * Ring.choose (a - 1) n / x ^ n *
        (y ^ (n + 1) * ((t : ℂ) ^ n * cexp (-(y * t)))) := by
    funext t
    rw [neg_add, Complex.exp_add, div_pow, mul_pow, mul_comm (t : ℂ) y]
    ring
  rw [hF, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hγ,
    neg_pow, ← hc]
  field_simp

/-- *DLMF 8.7.2* for the upper function: for every {lean}`a`, real {lean}`x` and complex {lean}`y`
with $`|y| < x`,
$`\Gamma(a, x) - \Gamma(a, x + y) = e^{-x} x^{a-1} \sum (1 - a)_n / (-x)^n (1 - e^{-y} e_n(y))`,
where $`e_n(y) = \sum_{k=0}^n y^k / k!`. -/
theorem hasSum_upperIncompleteGamma_sub_upperIncompleteGamma_add (a : ℂ) {x : ℝ} {y : ℂ}
    (hy : ‖y‖ < x) :
    HasSum (fun n : ℕ => cexp (-x) * (x : ℂ) ^ (a - 1) * (ascPochhammer ℂ n).eval (1 - a) /
        (-(x : ℂ)) ^ n * (1 - cexp (-y) * ∑ k ∈ range (n + 1), y ^ k / k !))
      (upperIncompleteGamma a x - upperIncompleteGamma a (x + y)) := by
  rw [upperIncompleteGamma_sub_upperIncompleteGamma_add_eq_integral a
    fun _ ht => ofReal_add_mul_mem_slitPlane hy ht]
  exact (hasSum_integral_binomialSeries a hy).congr_fun fun n =>
    (integral_binomialSeries_term a y x n).symm

/-- *DLMF 8.7.2* for the lower function: for $`a \notin -\mathbb{N}`, real {lean}`x` and complex
{lean}`y` with $`|y| < x`,
$`\gamma(a, x + y) - \gamma(a, x) = e^{-x} x^{a-1} \sum (1 - a)_n / (-x)^n (1 - e^{-y} e_n(y))`,
where $`e_n(y) = \sum_{k=0}^n y^k / k!`. -/
theorem hasSum_lowerIncompleteGamma_add_sub_lowerIncompleteGamma {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -n) {x : ℝ} {y : ℂ} (hy : ‖y‖ < x) :
    HasSum (fun n : ℕ => cexp (-x) * (x : ℂ) ^ (a - 1) * (ascPochhammer ℂ n).eval (1 - a) /
        (-(x : ℂ)) ^ n * (1 - cexp (-y) * ∑ k ∈ range (n + 1), y ^ k / k !))
      (lowerIncompleteGamma a (x + y) - lowerIncompleteGamma a x) := by
  have hx : 0 < x := (norm_nonneg y).trans_lt hy
  have hmem : (x : ℂ) + y ∈ slitPlane := by
    simpa using ofReal_add_mul_mem_slitPlane hy (right_mem_Icc.mpr zero_le_one)
  have h1 := upperIncompleteGamma_add_lowerIncompleteGamma ha (ofReal_mem_slitPlane.mpr hx)
  have h2 := upperIncompleteGamma_add_lowerIncompleteGamma ha hmem
  convert hasSum_upperIncompleteGamma_sub_upperIncompleteGamma_add a hy using 1
  linear_combination h2 - h1

end Complex
