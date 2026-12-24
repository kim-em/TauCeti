/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing positive and negative parts of integers

The positive part of an integer $`a` is {forward_lean}`(a : Int).toNat` and its negative part is
{forward_lean}`(-a).toNat`. The integer $`a` lies between $`0` and $`b`, in the sense that
$`0 \le a \cdot b` and $`|a| \le |b|`, exactly when both parts of $`a` are at most the corresponding
parts of $`b`. This is the coordinatewise form of the conformal order on integer vectors used for
Graver bases.

## Main statements

* {forward}`Int.mul_nonneg_and_abs_le_abs_iff_toNat_le`: $`0 \le a \cdot b \land |a| \le |b|`
  exactly when {forward_lean}`(a : Int).toNat ≤ (b : Int).toNat` and
  {forward_lean}`(-a).toNat ≤ (-b).toNat`.
-/

public section

namespace Int

/-- Two integers {lean}`a`, {lean}`b` satisfy $`0 \le a \cdot b` and $`|a| \le |b|` exactly when the
positive and negative parts of {lean}`a` are at most those of {lean}`b`. -/
theorem mul_nonneg_and_abs_le_abs_iff_toNat_le (a b : ℤ) :
    0 ≤ a * b ∧ |a| ≤ |b| ↔ a.toNat ≤ b.toNat ∧ (-a).toNat ≤ (-b).toNat := by
  rw [mul_nonneg_iff]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb, true_and, and_true, true_or, or_true] <;>
    omega

end Int
