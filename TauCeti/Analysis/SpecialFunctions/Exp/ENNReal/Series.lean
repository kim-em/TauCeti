/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential series in $`\mathbb{R}\ge0\infty`

{forward}`ENNReal.tsum_pow_div_factorial_lt_top_iff` transfers
{name}`Real.summable_pow_div_factorial` to finiteness of the exponential series at finite arguments
in $`\mathbb{R}\ge0\infty`. {forward}`ENNReal.tsum_ofReal_pow_div_factorial` evaluates the series:
$`\sum_n x^n / n! = \exp(x)` for real $`x \ge 0`. {forward}`Real.exp_mul_add_neg_log_factorial`
writes the terms of the series at $`\exp \eta` as the exponentials $`\exp(\eta(n) - \log n!)`, and
{forward}`Real.tsum_ofReal_exp_mul_add_neg_log_factorial` is the sum in that form.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- The exponential series $`\sum_n b^n / n!` in $`\mathbb{R}\ge0\infty` is finite exactly when
{lean}`b` is finite. -/
theorem tsum_pow_div_factorial_lt_top_iff {b : ℝ≥0∞} :
    (∑' n : ℕ, b ^ n / n.factorial) < ∞ ↔ b < ∞ := by
  constructor
  · intro h
    have h₁ : b ≤ ∑' n : ℕ, b ^ n / n.factorial := by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
        le_tsum (fun n : ℕ => b ^ n / n.factorial) 1
    exact h₁.trans_lt h
  · intro hb
    have h : (∑' n : ℕ, ((b.toNNReal ^ n / n.factorial : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
      apply tsum_coe_ne_top_iff_summable_coe.mpr
      simpa only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast] using
        Real.summable_pow_div_factorial (b.toNNReal : ℝ)
    refine lt_top_iff_ne_top.mpr ?_
    simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_toNNReal hb.ne] using h

/-- The exponential series in $`\mathbb{R}\ge0\infty`: $`\sum_n x^n / n! = \exp(x)` for a real
$`x \ge 0`. -/
theorem tsum_ofReal_pow_div_factorial {x : ℝ} (hx : 0 ≤ x) :
    ∑' n : ℕ, ENNReal.ofReal x ^ n / n.factorial = ENNReal.ofReal (Real.exp x) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs.summable]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hx, ENNReal.ofReal_natCast]

end ENNReal

namespace Real

/-- The term of index {lean}`n` of the exponential series at {lean}`exp η`, as an exponential:
$`\exp (\eta n - \log n!) = (\exp \eta)^n / n!`. -/
theorem exp_mul_add_neg_log_factorial (η : ℝ) (n : ℕ) :
    exp (η * n + -log n.factorial) = exp η ^ n / n.factorial := by
  rw [exp_add, exp_neg, exp_log (by positivity), mul_comm η, exp_natCast_mul, div_eq_mul_inv]

/-- The exponential series at {lean}`exp η` in $`\mathbb{R}\ge0\infty`, with its terms written as
exponentials: $`\sum_n \exp(\eta n - \log n!) = \exp(\exp(\eta))`. -/
theorem tsum_ofReal_exp_mul_add_neg_log_factorial (η : ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (exp (η * n + -log n.factorial)) =
      ENNReal.ofReal (exp (exp η)) := by
  rw [← ENNReal.tsum_ofReal_pow_div_factorial (exp_nonneg η)]
  refine tsum_congr fun n ↦ ?_
  rw [exp_mul_add_neg_log_factorial, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (exp_nonneg η), ENNReal.ofReal_natCast]

end Real
