/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ZetaValues
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bernoulli functions of orders three and four, and unit steps

Mathlib evaluates the real Bernoulli functions {forward_lean}`bernoulliFun k` explicitly for
$`k \le 2`; this file adds $`B_3` and $`B_4`, the two that enter Balazard's smoothing of MacLeod's
functions.

Mathlib's {name}`Polynomial.bernoulli_comp_one_add_X` is the polynomial identity
$`B_k(1 + X) = B_k(X) + k X^{k-1}`. Evaluated at a real number it says that the real Bernoulli
function {forward_lean}`bernoulliFun k` has unit steps $`B_k(x + 1) - B_k(x) = k x^{k-1}`.
Telescoping these steps gives Faulhaber's formula at a real base point:
$`\sum_{n=1}^N k (x - n)^{k-1} = B_k(x) - B_k(x - N)`.

With $`N = \lfloor x\rfloor` and $`x - \lfloor x\rfloor = \{x\}` the fractional part, the right side
is $`B_k(x) - B_k(\{x\})`, the numerator of MacLeod's functions, through which smooth sums
$`\sum_{n \le x} k (1 - n / x)^{k-1}` are written in closed form.

## Main results

* {forward}`TauCeti.bernoulliFun_three`, {forward}`TauCeti.bernoulliFun_four`:
  $`B_3(x) = x^3 - (3/2) x^2 + x/2` and $`B_4(x) = x^4 - 2x^3 + x^2 - 1/30`.
* {forward}`TauCeti.bernoulliFun_eval_add_one`: $`B_k(x + 1) = B_k(x) + k x^{k-1}`.
* {forward}`TauCeti.sum_Icc_mul_sub_pow_eq_bernoulliFun_sub`:
  $`\sum_{n=1}^N k (x - n)^{k-1} = B_k(x) - B_k(x - N)`.
-/

public section

open Finset

namespace TauCeti

/-- The third Bernoulli function is $`B_3(x) = x^3 - (3/2) x^2 + x/2`. -/
@[simp]
theorem bernoulliFun_three (x : ℝ) : bernoulliFun 3 x = x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x := by
  simp [bernoulliFun, Polynomial.bernoulli_def, sum_range_succ]
  norm_num [Nat.choose]
  ring

/-- The fourth Bernoulli function is $`B_4(x) = x^4 - 2x^3 + x^2 - 1/30`. -/
@[simp]
theorem bernoulliFun_four (x : ℝ) : bernoulliFun 4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 30⁻¹ := by
  simp [bernoulliFun, Polynomial.bernoulli_def, sum_range_succ]
  norm_num [Nat.choose]
  ring

/-- The real Bernoulli function has unit steps $`B_k(x + 1) = B_k(x) + k x^{k-1}`. -/
theorem bernoulliFun_eval_add_one (k : ℕ) (x : ℝ) :
    bernoulliFun k (x + 1) = bernoulliFun k x + k * x ^ (k - 1) := by
  have h := congrArg (fun p ↦ (p.map (algebraMap ℚ ℝ)).eval x)
    (Polynomial.bernoulli_comp_one_add_X k)
  simpa [bernoulliFun, Polynomial.map_comp, add_comm x 1] using h

/-- Faulhaber's formula at a real base point: telescoping the unit steps of the Bernoulli function,
$`\sum_{n=1}^N k (x - n)^{k-1} = B_k(x) - B_k(x - N)`. -/
theorem sum_Icc_mul_sub_pow_eq_bernoulliFun_sub (k N : ℕ) (x : ℝ) :
    ∑ n ∈ Icc 1 N, (k : ℝ) * (x - n) ^ (k - 1) = bernoulliFun k x - bernoulliFun k (x - N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_succ]
    have h := bernoulliFun_eval_add_one k (x - (N + 1))
    rw [show x - (N + 1) + 1 = x - N by ring] at h
    linarith

end TauCeti
