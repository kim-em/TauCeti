/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicative $`p`-adic valuations on $`\mathbb{Q}` and $`\mathbb{Q}_p`; $`p`-adic norms

Mathlib's multiplicative valuation {name}`Rat.padicValuation` $`p`, of type
{lean}`Valuation ℚ (WithZero (Multiplicative ℤ))`, sends a nonzero rational number $`x` to
{forward_lean}`WithZero.exp (-padicValRat p x)`. This file records that formula and the resulting
comparison of the two valuations: on nonzero rational numbers,
{name}`Rat.padicValuation` $`p` reverses the order of {forward_lean}`padicValRat p`. On
$`\mathbb{Q}_p`, Mathlib's multiplicative valuation {name}`Padic.mulValuation` induces the same
non-strict order as the norm, complementing Mathlib's comparisons of strict inequalities. It also
records, for $`x \in \mathbb{Q}_p`, when $`p^N x` lies in $`\mathbb{Z}_p` in terms of the norm of
$`x`.

## Main results

* {forward}`Rat.padicValuation_of_ne_zero`:
  {name}`Rat.padicValuation` $`p` sends $`x \ne 0` to
  {forward_lean}`WithZero.exp (-padicValRat p x)`.
* {forward}`Rat.padicValuation_le_padicValuation_iff`,
  {forward}`Rat.padicValuation_lt_padicValuation_iff`: for nonzero $`x` and $`y`,
  the value of {name}`Rat.padicValuation` $`p` at $`x` is at most its value at $`y` exactly when
  {forward_lean}`padicValRat p y ≤ padicValRat p x`, and likewise for the strict order.
* {forward}`Padic.norm_le_zpow_iff_mulValuation_le_exp`: $`\|x\| \le p^m` exactly when
  the value of {name}`Padic.mulValuation` at $`x` is at most {forward_lean}`WithZero.exp (m : ℤ)`,
  with the bound-one case {forward}`Padic.mulValuation_le_one_iff`.
* {forward}`Padic.norm_le_norm_iff_mulValuation_le`: $`\|x\| \le \|y\|` exactly when
  the value of {name}`Padic.mulValuation` at $`x` is at most its value at $`y`.
* {forward}`Padic.norm_p_zpow_mul_le_one_iff`: $`p^N x \in \mathbb{Z}_p` exactly when
  $`\|x\| \le p^N`.
-/

public section

namespace Rat

variable {p : ℕ} [Fact p.Prime] {x y : ℚ}

/-- The multiplicative {lean}`p`-adic valuation of a nonzero rational number {lean}`x` is
{lean}`WithZero.exp (-padicValRat p x)`. -/
theorem padicValuation_of_ne_zero (hx : x ≠ 0) :
    padicValuation p x = WithZero.exp (-padicValRat p x) := by
  simp [padicValuation, hx]

/-- On nonzero rational numbers, the multiplicative {lean}`p`-adic valuation reverses the order of
{lean}`padicValRat p`. -/
theorem padicValuation_le_padicValuation_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValuation p x ≤ padicValuation p y ↔ padicValRat p y ≤ padicValRat p x := by
  rw [padicValuation_of_ne_zero hx, padicValuation_of_ne_zero hy, WithZero.exp_le_exp,
    neg_le_neg_iff]

/-- On nonzero rational numbers, the multiplicative {lean}`p`-adic valuation reverses the strict
order of {lean}`padicValRat p`. -/
theorem padicValuation_lt_padicValuation_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValuation p x < padicValuation p y ↔ padicValRat p y < padicValRat p x := by
  rw [padicValuation_of_ne_zero hx, padicValuation_of_ne_zero hy, WithZero.exp_lt_exp,
    neg_lt_neg_iff]

end Rat

namespace Padic

open WithZero

variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}

/-- A {lean}`p`-adic number has norm at most $`p^m` exactly when its multiplicative valuation is at
most {lean}`exp m`; the non-strict companion of {name}`Padic.norm_lt_zpow_iff_mulValuation_lt_exp`.
-/
theorem norm_le_zpow_iff_mulValuation_le_exp {m : ℤ} :
    ‖x‖ ≤ (p : ℝ) ^ m ↔ mulValuation x ≤ exp m := by
  have h1p : (1 : ℝ) < p := mod_cast hp.out.one_lt
  by_cases hx : x = 0
  · simpa [hx] using (zpow_pos (by positivity : (0 : ℝ) < p) m).le
  · rw [norm_eq_zpow_neg_valuation hx, zpow_le_zpow_iff_right₀ h1p, mulValuation_toFun,
      ite_eq_right hx, exp_le_exp]

/-- A {lean}`p`-adic number has multiplicative valuation at most one exactly when its norm is at
most one. -/
theorem mulValuation_le_one_iff : mulValuation x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  simpa only [zpow_zero, exp_zero] using (norm_le_zpow_iff_mulValuation_le_exp (m := 0)).symm

/-- The norm and the multiplicative {lean}`p`-adic valuation induce the same non-strict order on
$`\mathbb{Q}_p`; the non-strict companion of {name}`Padic.norm_lt_norm_iff_mulValuation_lt`. -/
theorem norm_le_norm_iff_mulValuation_le : ‖x‖ ≤ ‖y‖ ↔ mulValuation x ≤ mulValuation y :=
  le_iff_le_iff_lt_iff_lt.2 norm_lt_norm_iff_mulValuation_lt

/-- $`p^N x` lies in $`\mathbb{Z}_p` exactly when $`\|x\| \le p^N`. -/
theorem norm_p_zpow_mul_le_one_iff {N : ℤ} :
    ‖(p : ℚ_[p]) ^ N * x‖ ≤ 1 ↔ ‖x‖ ≤ (p : ℝ) ^ N := by
  rw [norm_mul, norm_p_zpow, zpow_neg,
    inv_mul_le_iff₀ (zpow_pos (Nat.cast_pos.2 hp.out.pos) N), mul_one]

end Padic
