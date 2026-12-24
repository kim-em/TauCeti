/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower bounds by a negated quotient

For $`0 < b`, the integers $`c` with $`0 \le b \cdot c + a` are those with $`-(a / b) \le c`, where
$`a / b` is the floor quotient. The same holds for $`c` in {lean}`WithTop ℤ`, where $`c = \top`
satisfies both sides. This is how a bound on orders after a pullback that multiplies orders by $`b`
descends: the order $`c` of a meromorphic function becomes $`b \cdot c`, and a correction $`a` is
added.

## Main results

* {forward}`Int.neg_ediv_le_iff_mul_add_nonneg`:
  $`-(a / b) \le c \leftrightarrow 0 \le b \cdot c + a` for $`0 < b`.
* {forward}`WithTop.coe_neg_ediv_le_iff_mul_add_nonneg`: the same for
  {forward_lean (ns := WithTop)}`(c : WithTop ℤ)`.
-/

public section

/-- For $`0 < b`, the integers {lean}`c` with $`0 \le b \cdot c + a` are those with
$`-(a / b) \le c`. -/
theorem Int.neg_ediv_le_iff_mul_add_nonneg {a b c : ℤ} (hb : 0 < b) :
    -(a / b) ≤ c ↔ 0 ≤ b * c + a := by
  rw [neg_le, Int.le_ediv_iff_mul_le hb]
  constructor <;> intro h <;> linarith

/-- For $`0 < b`, the elements {lean}`c` of {lean}`WithTop ℤ` with $`0 \le b \cdot c + a` are those
with $`-(a / b) \le c`. -/
theorem WithTop.coe_neg_ediv_le_iff_mul_add_nonneg {a b : ℤ} {c : WithTop ℤ} (hb : 0 < b) :
    ((-(a / b) : ℤ) : WithTop ℤ) ≤ c ↔ 0 ≤ (b : WithTop ℤ) * c + a := by
  induction c with
  | top => simp [WithTop.mul_top (WithTop.coe_ne_zero.mpr hb.ne')]
  | coe c => exact_mod_cast Int.neg_ediv_le_iff_mul_add_nonneg hb
