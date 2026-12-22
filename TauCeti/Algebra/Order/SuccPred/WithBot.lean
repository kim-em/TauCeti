/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Algebra.Order.SuccPred
import scripts.DocRoles

set_option doc.verso true

/-!
# Adding one in {forward_lean}`WithBot α`

Let $`\alpha` be a linear order in which the successor is $`x \mapsto x + 1` ({name}`SuccAddOrder`),
such as $`\mathbb{Z}`. Adjoining a bottom element $`\bot` with $`\bot + 1 = \bot`, the successor
description survives in the form $`c < a + 1 \to c \le a`, and every finite element is still
strictly below its successor. Neither {forward_lean}`WithBot α` nor {lean}`WithBot ℤ` is a
{name}`SuccAddOrder`, so Mathlib's {name}`Order.le_of_lt_add_one` does not apply directly.

These facts are used for string functions with values in $`\mathbb{Z} \cup \{-\infty\}`, such as
those of Kashiwara crystals.

## Main results

* {forward}`WithBot.le_of_lt_add_one`: $`c < a + 1 \to c \le a`.
* {forward}`WithBot.lt_add_one`: $`a < a + 1` for $`a \ne \bot`.
-/

public section

namespace WithBot

variable {α : Type*} [LinearOrder α] [Add α] [One α] [SuccAddOrder α]

/-- In {lean}`WithBot α`, with {lean}`α` a {name}`SuccAddOrder`, $`c < a + 1` forces $`c \le a`. -/
theorem le_of_lt_add_one {a c : WithBot α} (h : c < a + 1) : c ≤ a := by
  induction a with
  | bot => exact absurd h (by simp)
  | coe a =>
    induction c with
    | bot => exact bot_le
    | coe c => exact coe_le_coe.2 (Order.le_of_lt_add_one (by exact_mod_cast h))

/-- In {lean}`WithBot α`, with {lean}`α` a {name}`SuccAddOrder` without maximal elements, every
finite element is strictly below its successor. -/
theorem lt_add_one [NoMaxOrder α] {a : WithBot α} (ha : a ≠ ⊥) : a < a + 1 := by
  induction a with
  | bot => exact absurd rfl ha
  | coe a => exact_mod_cast Order.lt_add_one_iff.2 le_rfl

end WithBot
