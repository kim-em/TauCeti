/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds and scaled values of {name}`InformationTheory.klFun`

Mathlib's {name}`InformationTheory.klFun`, $`\operatorname{klFun}(x) = x \log x + 1 - x`, is
nonnegative on $`[0, \infty)` and vanishes there only at $`1`
({name}`InformationTheory.klFun_nonneg`, {name}`InformationTheory.klFun_eq_zero_iff`). This file
bounds $`\operatorname{klFun}(x)` by $`(x - 1)^2` for $`0 \le x` and expands the scaled value
$`q \operatorname{klFun}(p / q)` in logarithms.

## Main results

* {forward}`TauCeti.klFun_le_sq_sub_one`: $`\operatorname{klFun}(x) \le (x - 1)^2` for $`0 \le x`.
* {forward}`TauCeti.mul_klFun_div`: for nonzero $`q`,
  $`q \operatorname{klFun}(p / q) = p \log p - p \log q - p + q`.

With $`p` the mass of a cell $`a \cap b` and $`q = P Q` the product of the masses $`P`, $`Q` of $`a`
and $`b`, splitting $`\log q = \log P + \log Q` turns the right side into the contribution of that
cell to $`H(X) + H(Y) - H((X, Y))`, so the scaled value is the per-cell gap in the subadditivity of
entropy, and Mathlib's lemmas give its sign and its equality case.

The quadratic bound is adapted from B. Braams, lean-CKSD
({url}`https://github.com/bjbraams/lean-CKSD`), file CKSD/Nonparametric/Basic.lean.
-/

public section

open Real InformationTheory

namespace TauCeti

/-- The entropy integrand is dominated by the $`\chi^2` integrand on $`[0, \infty)`:
$`\operatorname{klFun}(x) \le (x - 1)^2` for $`x \ge 0`, from {lean}`log x ≤ x - 1`. -/
theorem klFun_le_sq_sub_one {x : ℝ} (hx : 0 ≤ x) : klFun x ≤ (x - 1) ^ 2 := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  have := Real.log_le_sub_one_of_pos hpos
  nlinarith [mul_le_mul_of_nonneg_left this hpos.le]

/-- A scaled {name}`klFun` value at a ratio, expanded in logarithms: for nonzero {lean}`q`,
$`q \operatorname{klFun}(p / q) = p \log p - p \log q - p + q`. -/
theorem mul_klFun_div {p q : ℝ} (hq : q ≠ 0) :
    q * klFun (p / q) = p * log p - p * log q - p + q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [klFun_zero]
  rw [klFun_apply, log_div hp hq]
  field_simp
  ring

end TauCeti
