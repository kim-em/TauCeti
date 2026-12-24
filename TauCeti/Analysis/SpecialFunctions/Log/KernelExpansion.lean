/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import scripts.DocRoles

set_option doc.verso true

/-!
# Taylor expansion of the logarithmic kernel

The kernel $`\log |y - x|` of the one-dimensional logarithmic potential, written
{forward_lean}`Real.log (y - x)` here since Mathlib's real logarithm satisfies
$`\log (-t) = \log t`, has in the variable $`x` the Taylor expansion about $`x_0`

$`\log |y - x_0| - \sum_{l \ge 1} (x - x_0)^l / (l (y - x_0)^l)`, valid for
$`|x - x_0| < |y - x_0|`.

Each term is a product of a function of $`x` and a function of $`y`, so truncating the series
approximates the kernel by a separable one. This file bounds the error of the truncation. If $`x`
ranges over an interval $`[a, b]` with midpoint $`x_0` and $`y` stays at distance $`c - b > 0` to
the right of it, the error decays geometrically in the number $`r` of terms, at the rate
$`\eta / (2 + \eta)` with $`\eta = (b - a) / (c - b)`. This is the estimate behind low-rank
approximation of the off-diagonal blocks of the matrices of such kernels.

## Main results

* {forward}`Real.abs_log_sub_sub_taylor_le`: if $`|x - x_0| \le \rho |y - x_0|` with
  $`0 \le \rho < 1` and $`r \ge 1`, the error after the terms $`l < r` is at most
  $`\rho^r / (r (1 - \rho))`.
* {forward}`Real.abs_log_sub_taylor_le`: for $`x \in [a, b]`, $`b < c \le y` and
  $`x_0 = (a + b) / 2`, the error is at most $`(2 + \eta) / (2 r) \cdot (\eta / (2 + \eta))^r`,
  where $`\eta = (b - a) / (c - b)`.

## References

* W. Hackbusch, _Hierarchical Matrices: Algorithms and Analysis_, Springer, 2015, Remark 4.13,
  (4.16a,b), pp. 63–64.
-/

public section

namespace Real

/-- *Taylor error of the logarithmic kernel.* If $`|x - x_0| \le \rho |y - x_0|` with
$`0 \le \rho < 1`, then for $`r \ge 1` the expansion of {lean}`log (y - x)` in {lean}`x` about
{lean}`x₀`, truncated to the terms of degree less than {lean}`r`, has error at most
$`\rho^r / (r (1 - \rho))`. Here {name}`log` is the logarithm of the absolute value, so {lean}`y`
may lie on either side of {lean}`x₀`. -/
theorem abs_log_sub_sub_taylor_le {x x₀ y ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (h : |x - x₀| ≤ ρ * |y - x₀|) {r : ℕ} (hr : 1 ≤ r) :
    |log (y - x) - (log (y - x₀) -
        ∑ l ∈ Finset.Ico 1 r, (x - x₀) ^ l / (l * (y - x₀) ^ l))| ≤ ρ ^ r / (r * (1 - ρ)) := by
  have : 0 < 1 - ρ := sub_pos.2 hρ
  rcases eq_or_ne y x₀ with rfl | hy
  · -- Then also `x = x₀`, and the error vanishes.
    obtain rfl : x = y := by simpa [sub_eq_zero] using h
    have hsum : ∑ l ∈ Finset.Ico 1 r, (x - x) ^ l / (l * (x - x) ^ l) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        simp [zero_pow (Nat.one_le_iff_ne_zero.1 (Finset.mem_Ico.1 hl).1)]
    rw [hsum, sub_zero, sub_self, abs_zero]
    positivity
  have hy₀ : y - x₀ ≠ 0 := sub_ne_zero.2 hy
  set q := (x - x₀) / (y - x₀) with hq
  have hqρ : |q| ≤ ρ := by
    rw [hq, abs_div]
    exact div_le_of_le_mul₀ (abs_nonneg _) hρ₀ h
  have hq1 : |q| < 1 := hqρ.trans_lt hρ
  -- `y - x = (y - x₀) (1 - q)`, so the error is that of the series of `log (1 - q)`.
  have hlog : log (y - x) = log (y - x₀) + log (1 - q) := by
    rw [← log_mul hy₀ (sub_pos.2 (abs_lt.1 hq1).2).ne', mul_one_sub, hq, mul_div_cancel₀ _ hy₀,
      sub_sub_sub_cancel_right]
  have hsum : ∑ l ∈ Finset.Ico 1 r, (x - x₀) ^ l / (l * (y - x₀) ^ l) =
      ∑ l ∈ Finset.Ico 1 r, q ^ l / (l : ℝ) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hq, div_pow, div_div, mul_comm]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have hbound := abs_neg_log_one_sub_sub_sum_Icc_le_div hq1 n
  rw [hlog, hsum, Finset.Ico_add_one_right_eq_Icc, ← abs_neg]
  calc |-(log (y - x₀) + log (1 - q) - (log (y - x₀) - ∑ l ∈ Finset.Icc 1 n, q ^ l / (l : ℝ)))|
      = |-log (1 - q) - ∑ l ∈ Finset.Icc 1 n, q ^ l / (l : ℝ)| := by congr 1; ring
    _ ≤ |q| ^ (n + 1) / ((n + 1) * (1 - |q|)) := hbound
    _ ≤ ρ ^ (n + 1) / ((n + 1) * (1 - ρ)) := by gcongr
    _ = ρ ^ (n + 1) / ((n + 1 : ℕ) * (1 - ρ)) := by rw [Nat.cast_add_one]

/-- *The logarithmic kernel on separated intervals.* For $`x \in [a, b]` and $`y \ge c > b`, with
$`x_0 = (a + b) / 2`, $`\eta = (b - a) / (c - b)` and $`r \ge 1`, the Taylor expansion of
{lean}`log (y - x)` in {lean}`x` about $`x_0`, truncated to the terms of degree less than {lean}`r`,
has error at most $`(2 + \eta) / (2 r) \cdot (\eta / (2 + \eta))^r`. -/
theorem abs_log_sub_taylor_le {a b c : ℝ} (hbc : b < c) {r : ℕ} (hr : 1 ≤ r) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : c ≤ y) :
    |log (y - x) - (log (y - (a + b) / 2) -
        ∑ l ∈ Finset.Ico 1 r, (x - (a + b) / 2) ^ l / (l * (y - (a + b) / 2) ^ l))| ≤
      (2 + (b - a) / (c - b)) / (2 * r) * ((b - a) / (c - b) / (2 + (b - a) / (c - b))) ^ r := by
  have hab : a ≤ b := hx.1.trans hx.2
  have hcb : 0 < c - b := sub_pos.2 hbc
  have hη : 0 ≤ (b - a) / (c - b) := div_nonneg (sub_nonneg.2 hab) hcb.le
  have hηba : (b - a) / (c - b) * (c - b) = b - a := div_mul_cancel₀ _ hcb.ne'
  generalize (b - a) / (c - b) = η at hη hηba ⊢
  have h2η : 0 < 2 + η := by linarith
  have hxy : |x - (a + b) / 2| ≤ η / (2 + η) * |y - (a + b) / 2| := by
    have hx' : |x - (a + b) / 2| ≤ (b - a) / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine hx'.trans ?_
    rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, le_div_iff₀ h2η]
    -- Since `b - a = η (c - b)`, the left side is `η (c - x₀)`.
    nlinarith [mul_le_mul_of_nonneg_left hy hη]
  refine (abs_log_sub_sub_taylor_le (by positivity) ((div_lt_one h2η).2 (by linarith)) hxy hr).trans
    (le_of_eq ?_)
  have hr₀ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hr)
  have h1 : 1 - η / (2 + η) = 2 / (2 + η) := by rw [one_sub_div h2η.ne', add_sub_cancel_right]
  rw [h1]
  field_simp

end Real
