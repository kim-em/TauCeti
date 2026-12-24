/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option doc.verso true

/-!
# Summability of $`r^n / \sqrt{n}!` and $`n^k (\sqrt{n} a)^n / n!`

For every real $`r` the series $`\sum_n r^n / \sqrt{n!}` converges absolutely. This is the
coefficient sequence of an exponential family $`\sum_n (t^n / \sqrt{n!}) e_n` with square-summable
coefficients over an orthonormal system $`(e_n)`, such as the generating function of the Hermite
functions, and its summability bounds the integrals of such families termwise.

The proof compares with two convergent series: by $`2ab \le a^2 + b^2` with
$`a = 2^n |r|^n / \sqrt{n!}` and $`b = 1`, each term is at most $`((2r^2)^n / n! + 2^{-n}) / 2`.

Similarly, for every $`k` and every real $`a`, the series $`\sum_n n^k (\sqrt{n} a)^n / n!`
converges. Its terms bound the Fredholm series of a bounded kernel through Hadamard's inequality
$`|\det A| \le (\sqrt{n} c)^n` for an $`n \times n` matrix with entries bounded by $`c`. Since
$`n^n / n! \le e^n`, the $`n`-th term is at most $`n^k (e |a| / \sqrt{n})^n`, eventually at most
$`n^k 2^{-n}`.
-/

public section

open scoped Nat

namespace Real

/-- For every real {lean}`r`, the series $`\sum_n r^n / \sqrt{n!}` is summable. -/
theorem summable_pow_div_sqrt_factorial (r : ℝ) :
    Summable fun n : ℕ ↦ r ^ n / Real.sqrt (n ! : ℝ) := by
  refine Summable.of_norm_bounded
    (((summable_pow_div_factorial (2 * r ^ 2)).add
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).div_const 2)
    fun n ↦ ?_
  -- `a = |r|ⁿ / √n!` satisfies `2 (2ⁿ a) ≤ (2ⁿ a)² + 1`, that is `a ≤ (2ⁿ a² + 2⁻ⁿ) / 2`.
  have hf : (0 : ℝ) < n ! := by positivity
  have hq : (0 : ℝ) < 2 ^ n := by positivity
  have ha2 : (|r| ^ n / Real.sqrt (n ! : ℝ)) ^ 2 = (r ^ 2) ^ n / n ! := by
    rw [div_pow, Real.sq_sqrt hf.le, ← pow_mul, pow_mul', sq_abs]
  have key := two_mul_le_add_sq (2 ^ n * (|r| ^ n / Real.sqrt (n ! : ℝ))) 1
  rw [mul_pow, ha2, one_pow, mul_one] at key
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    one_div_pow, le_div_iff₀ two_pos]
  have h2 : ((2 : ℝ) ^ n) ^ 2 * ((r ^ 2) ^ n / n !) = 2 ^ n * (2 ^ n * (r ^ 2) ^ n / n !) := by
    ring
  have h3 : (1 : ℝ) = 2 ^ n * (1 / 2 ^ n) := by field_simp
  rw [h2, h3, ← mul_add] at key
  nlinarith

/-- For every {lean}`k` and every real {lean}`a`, the series $`\sum_n n^k (\sqrt{n} \cdot a)^n / n!`
is summable. Since $`n^n / n! \le e^n`, the $`n`-th term has absolute value at most
$`n^k (e \cdot |a| / \sqrt{n})^n`, eventually at most $`n^k 2^{-n}`. -/
theorem summable_pow_mul_sqrt_mul_pow_div_factorial (k : ℕ) (a : ℝ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * (√(n : ℝ) * a) ^ n / n.factorial := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n)
    (summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)) ?_
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * Real.exp 1 * |a|) ^ 2)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_left hn)
  set r := √(n : ℝ) with hr
  have hrpos : 0 < r := Real.sqrt_pos.2 hnpos
  have hr2 : r ^ 2 = n := Real.sq_sqrt hnpos.le
  -- `2 e |a| ≤ √n`, so `e |a| / √n ≤ 1 / 2`.
  have hra : 2 * Real.exp 1 * |a| ≤ r := by
    rw [hr, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.exp 1 * |a|)]
    exact Real.sqrt_le_sqrt (hN.trans hNn)
  have hfact : (n : ℝ) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
    rw [Real.exp_one_pow]
    exact Real.pow_div_factorial_le_exp _ hnpos.le n
  simp only [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast, abs_of_pos hrpos,
    mul_div_assoc]
  gcongr
  have hsq : |a| / r * r ^ 2 = r * |a| := by
    field_simp
  calc (r * |a|) ^ n / n.factorial = (|a| / r) ^ n * ((n : ℝ) ^ n / n.factorial) := by
        rw [← hr2, ← mul_div_assoc, ← mul_pow, hsq]
    _ ≤ (|a| / r) ^ n * Real.exp 1 ^ n := by gcongr
    _ = (Real.exp 1 * |a| / r) ^ n := by rw [← mul_pow]; ring
    _ ≤ (1 / 2) ^ n := by
        refine pow_le_pow_left₀ (by positivity) ?_ n
        rw [div_le_iff₀ hrpos]
        linarith

end Real
