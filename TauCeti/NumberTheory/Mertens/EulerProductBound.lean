/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.Mertens.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# An explicit bound for the prime Euler product $`\prod_{p \le x} (1 + 1 / p)`

Assume {forward}`TauCeti.PrimeProductFiniteInput`, the reciprocal-prime bound
$`\sum_{p \le x} 1 / p \le \log \log x + 0.27 + 5 / \log x` on the range $`10^8 \le x < \exp 10000`.
Then $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x` for every real $`x \ge 10^8`. Without any
hypothesis the same bound holds for $`x \ge \exp 50`.

The product bound follows from $`\sum_{p \le x} 1 / p \le \log \log x + \log 2`, since
$`1 + 1 / p \le \exp (1 / p)`. For $`x \ge \exp 50` that sum bound is
{name}`TauCeti.sum_primesLE_one_div_le_log_log_add_log_two`, proved from the explicit form of
Mertens's second theorem. So the proof uses the hypothesis only on $`10^8 \le x < \exp 50`, although
the proposition covers the range up to $`\exp 10000`.

{forward (full := TauCeti.PrimeProductFiniteInput)}`PrimeProductFiniteInput` is a weaker,
range-restricted consequence of a published theorem, the upper bound
$`\sum_{p \le x} 1 / p < \log \log x + B + 1 / (2 \log^2 x)` for $`x \ge 286` of Rosser and
Schoenfeld (Theorem 5, (3.18)), where $`B = 0.2614\ldots` is the Meissel–Mertens constant. That
bound implies the input on $`10^8 \le x < \exp 10000`, since $`B < 0.27` and
$`1 / (2 \log^2 x) \le 5 / \log x` there. The input is assumed here, not proved.

## Main definitions

* {forward}`TauCeti.PrimeProductFiniteInput`: the reciprocal-prime bound
  $`\sum_{p \le x} 1 / p \le \log \log x + 0.27 + 5 / \log x` for every real
  $`10^8 \le x < \exp 10000`.

## Main results

* {forward}`TauCeti.primeProductFiniteInput_iff`: the defining condition of
  {forward (full := TauCeti.PrimeProductFiniteInput)}`PrimeProductFiniteInput`.
* {forward}`TauCeti.prod_primesLE_one_add_one_div_le_two_mul_log_of_sum_le`:
  $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x` whenever $`x > 1` and
  $`\sum_{p \le x} 1 / p \le \log \log x + \log 2`.
* {forward}`TauCeti.prod_primesLE_one_add_one_div_le_two_mul_log_of_exp_le`: for $`x \ge \exp 50`,
  $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x`, with no hypothesis.
* {forward}`TauCeti.prod_primesLE_one_add_one_div_le_two_mul_log_of_sum_le_add_div_log`:
  $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x` whenever $`x \ge 10^8` and
  $`\sum_{p \le x} 1 / p \le \log \log x + 0.27 + 5 / \log x`.
* {forward}`TauCeti.prod_primesLE_one_add_one_div_le_two_mul_log_of_primeProductFiniteInput`: under
  {forward (full := TauCeti.PrimeProductFiniteInput)}`PrimeProductFiniteInput`, for real
  $`x \ge 10^8`, $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x`.

## Proof route

Bennett and Siksek deduce $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x` for $`x \ge 10^8` from the
bound $`\prod_{p \le x} (1 + 1 / p) \le \exp(0.27 + 5 / \log x) \log x`; this file follows that
deduction on the range where it uses
{forward (full := TauCeti.PrimeProductFiniteInput)}`PrimeProductFiniteInput`. For $`x \ge \exp 50`
the reciprocal-prime bound comes from Mertens's second theorem with an explicit constant
({name}`TauCeti.LFunctions.abs_sum_primesLE_one_div_sub_log_log_sub_mertensConstant_le`), rather
than from Rosser and Schoenfeld's Theorem 5 and their zero-free-region estimates.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. 191 (2020), §5, proof of Lemma 5.1, p. 365.
* J. B. Rosser and L. Schoenfeld, _Approximate formulas for some functions of prime numbers_,
  Illinois J. Math. 6 (1962), 64–94, Theorem 5, (3.18), and Theorem 8, (3.29).
* G. Tenenbaum, _Introduction to Analytic and Probabilistic Number Theory_, Chapter I.1,
  Theorem 9.
-/

public section

open Finset Real

namespace TauCeti

/-- *The finite reciprocal-prime input.* For every real $`10^8 \le x < \exp 10000`,
$`\sum_{p \le x} 1 / p \le \log \log x + 0.27 + 5 / \log x`, the sum running over the primes in
{name}`Nat.primesLE` $`\lfloor x \rfloor`.

This proposition is a weaker, range-restricted consequence of Rosser and Schoenfeld's published
upper bound $`\sum_{p \le x} 1 / p < \log \log x + B + 1 / (2 \log^2 x)` for $`x \ge 286` (1962,
Theorem 5, (3.18)), with $`B = 0.2614\ldots`: on $`10^8 \le x < \exp 10000`, $`B < 0.27` and
$`1 / (2 \log^2 x) \le 5 / \log x`. It is assumed by the theorems that use it, and is not proved
here. -/
def PrimeProductFiniteInput : Prop :=
  ∀ x : ℝ, (10 : ℝ) ^ 8 ≤ x → x < Real.exp 10000 →
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + 0.27 + 5 / Real.log x

/-- {name}`PrimeProductFiniteInput` holds if and only if
$`\sum_{p \le x} 1 / p \le \log \log x + 0.27 + 5 / \log x` for every real
$`10^8 \le x < \exp 10000`, the sum running over the primes in {name}`Nat.primesLE`
$`\lfloor x \rfloor`. -/
theorem primeProductFiniteInput_iff :
    PrimeProductFiniteInput ↔ ∀ x : ℝ, (10 : ℝ) ^ 8 ≤ x → x < Real.exp 10000 →
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + 0.27 + 5 / Real.log x :=
  Iff.rfl

/-- If $`x > 1` and $`\sum_{p \le x} 1 / p \le \log \log x + \log 2`, then
$`\prod_{p \le x} (1 + 1 / p) \le 2 \log x`, the sum and product running over the primes in
{lean}`Nat.primesLE ⌊x⌋₊`. -/
theorem prod_primesLE_one_add_one_div_le_two_mul_log_of_sum_le {x : ℝ} (hx : 1 < x)
    (h : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + Real.log 2) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p) ≤ 2 * Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  calc ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p)
      ≤ Real.exp (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) :=
        Real.prod_one_add_le_exp_sum _ fun p ↦ by positivity
    _ ≤ Real.exp (Real.log (Real.log x) + Real.log 2) := Real.exp_le_exp.2 h
    _ = 2 * Real.log x := by
        rw [Real.exp_add, Real.exp_log hlog, Real.exp_log two_pos, mul_comm]

/-- For real {lean}`x ≥ exp 50`, $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x`, the product running
over the primes in {lean}`Nat.primesLE ⌊x⌋₊`. -/
theorem prod_primesLE_one_add_one_div_le_two_mul_log_of_exp_le {x : ℝ} (hx : Real.exp 50 ≤ x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p) ≤ 2 * Real.log x := by
  have h50 : (1 : ℝ) < Real.exp 50 := Real.one_lt_exp_iff.2 (by norm_num)
  have hx1 : 1 < x := h50.trans_le hx
  exact prod_primesLE_one_add_one_div_le_two_mul_log_of_sum_le hx1
    (sum_primesLE_one_div_le_log_log_add_log_two hx)

/-- If $`x \ge 10^8` and $`\sum_{p \le x} 1 / p \le \log \log x + 0.27 + 5 / \log x`, then
$`\prod_{p \le x} (1 + 1 / p) \le 2 \log x`, the sum and product running over the primes in
{lean}`Nat.primesLE ⌊x⌋₊`. -/
theorem prod_primesLE_one_add_one_div_le_two_mul_log_of_sum_le_add_div_log {x : ℝ}
    (hx : (10 : ℝ) ^ 8 ≤ x)
    (h : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p ≤ Real.log (Real.log x) + 0.27 + 5 / Real.log x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p) ≤ 2 * Real.log x := by
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num) hx
  refine prod_primesLE_one_add_one_div_le_two_mul_log_of_sum_le hx1 ?_
  -- `log x > 18` because `exp 18 < 10 ^ 8`, so `0.27 + 5 / log x < log 2`.
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp18 : Real.exp 18 < 10 ^ 8 :=
    calc Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < 2.7182818286 ^ 18 := by gcongr
      _ < 10 ^ 8 := by norm_num
  have hlog : 18 < Real.log x :=
    (Real.lt_log_iff_exp_lt (by linarith)).2 (hexp18.trans_le hx)
  have hfive : 5 / Real.log x ≤ 5 / 18 := by gcongr
  have hl2 := Real.log_two_gt_d9
  linarith

/-- *The explicit prime Euler-product bound.* Assume {name}`PrimeProductFiniteInput`. For real
$`x \ge 10^8`, $`\prod_{p \le x} (1 + 1 / p) \le 2 \log x`, the product running over the primes in
{lean}`Nat.primesLE ⌊x⌋₊`. -/
theorem prod_primesLE_one_add_one_div_le_two_mul_log_of_primeProductFiniteInput
    (h : PrimeProductFiniteInput) {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 + (1 : ℝ) / p) ≤ 2 * Real.log x := by
  rcases le_or_gt (Real.exp 50) x with hbig | hsmall
  · exact prod_primesLE_one_add_one_div_le_two_mul_log_of_exp_le hbig
  · exact prod_primesLE_one_add_one_div_le_two_mul_log_of_sum_le_add_div_log hx
      (primeProductFiniteInput_iff.1 h x hx (hsmall.trans (Real.exp_lt_exp.2 (by norm_num))))

end TauCeti
