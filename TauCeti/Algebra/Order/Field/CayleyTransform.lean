/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Order bounds for the Cayley transform $`x \mapsto (x - 1) / (x + 1)`

In a linearly ordered field, $`x \ge 1` gives $`0 \le (x - 1) / (x + 1)`
({forward}`TauCeti.sub_one_div_add_one_nonneg`) and $`x > -1` gives $`(x - 1) / (x + 1) < 1`
({forward}`TauCeti.sub_one_div_add_one_lt_one`); conversely $`0 \le k < 1` gives
$`1 \le (1 + k) / (1 - k)` ({forward}`TauCeti.one_le_one_add_div_one_sub`). The algebraic inverse
identity $`(1 + k) / (1 - k) = x \leftrightarrow k = (x - 1) / (x + 1)` is
{name (scope := "TauCeti.Algebra.Field.LinearFractional")}`TauCeti.one_add_div_one_sub_eq_iff`, in
{module -checked}`TauCeti.Algebra.Field.LinearFractional`.

This is the conversion between a distortion constant $`K \ge 1` of a planar quasiregular map and the
bound $`k = (K - 1) / (K + 1) \in [0, 1)` on its Beltrami coefficient, with
$`K = (1 + k) / (1 - k)`.
-/

public section

namespace TauCeti

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] {x : α}

/-- For $`1 \le x`, $`(x - 1) / (x + 1)` is nonnegative. -/
theorem sub_one_div_add_one_nonneg (hx : 1 ≤ x) : 0 ≤ (x - 1) / (x + 1) :=
  div_nonneg (by linarith) (by linarith)

/-- For $`-1 < x`, $`(x - 1) / (x + 1)` is less than $`1`. -/
theorem sub_one_div_add_one_lt_one (hx : -1 < x) : (x - 1) / (x + 1) < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

/-- For $`0 \le k < 1`, $`(1 + k) / (1 - k)` is at least $`1`. -/
theorem one_le_one_add_div_one_sub {k : α} (hk₀ : 0 ≤ k) (hk₁ : k < 1) : 1 ≤ (1 + k) / (1 - k) :=
  (one_le_div (by linarith)).2 (by linarith)

end TauCeti
