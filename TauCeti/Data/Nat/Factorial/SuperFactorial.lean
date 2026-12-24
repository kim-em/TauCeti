/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Factorial.SuperFactorial
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of the superfactorial

{name}`Nat.superFactorial` $`n = 0! \cdot 1! \cdots n!` is Mathlib's superfactorial, and
{name}`Nat.prod_range_succ_factorial` is its expansion as a product of factorials.  Mathlib does not
record the immediate consequence that the value is positive, which is what lets the superfactorial
be cancelled from an identity over $`\mathbb{N}`.

## Main results

* {forward}`Nat.superFactorial_pos`: the superfactorial is positive.
-/

public section

namespace Nat

/-- *The superfactorial is positive*, being a product of factorials. -/
theorem superFactorial_pos (n : ℕ) : 0 < n.superFactorial := by
  rw [← Nat.prod_range_succ_factorial n]
  exact Nat.prod_factorial_pos _ id

end Nat
