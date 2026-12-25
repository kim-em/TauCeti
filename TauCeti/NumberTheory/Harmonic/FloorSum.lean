/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import TauCeti.NumberTheory.Harmonic.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Floor sums and harmonic numbers

For $`x` in a linearly ordered field with a floor function and the $`M`-th harmonic number $`H_M`,
the floor sum $`\sum_{0 < a \le M} \lfloor x / a\rfloor` lies between $`x \cdot H_M - M` and, for
$`x \ge 0`, $`x \cdot H_M`: each term $`\lfloor x / a\rfloor = \lfloor\lfloor x\rfloor / a\rfloor`
is within one of $`x / a`. This is the comparison used to evaluate the sum in Dirichlet's hyperbola
method.

## Main results

* {forward}`TauCeti.sum_Ioc_natFloor_div_le_mul_harmonic`:
  $`\sum_{0 < a \le M} \lfloor x\rfloor_+ / a \le x \cdot H_M` for $`x \ge 0`.
* {forward}`TauCeti.mul_harmonic_sub_le_sum_Ioc_natFloor_div`:
  $`x \cdot H_M - M \le \sum_{0 < a \le M} \lfloor x\rfloor_+ / a`.
-/

public section

open Finset

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]

/-- For $`x \ge 0`, the floor sum $`\sum_{0 < a \le M} \lfloor x\rfloor_+ / a` (natural division,
which equals $`\lfloor x / a\rfloor_+`) is at most $`x \cdot H_M`, where $`H_M` is the {lean}`M`-th
harmonic number. -/
theorem sum_Ioc_natFloor_div_le_mul_harmonic {x : K} (hx : 0 ≤ x) (M : ℕ) :
    ∑ a ∈ Ioc 0 M, ((⌊x⌋₊ / a : ℕ) : K) ≤ x * harmonic M := by
  rw [cast_harmonic_eq_sum_Ioc, mul_sum]
  refine sum_le_sum fun a _ ↦ Nat.cast_div_le.trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (Nat.floor_le hx) (Nat.cast_nonneg a)

/-- The floor sum $`\sum_{0 < a \le M} \lfloor x\rfloor_+ / a` (natural division, which equals
$`\lfloor x / a\rfloor_+`) is at least $`x \cdot H_M - M`, where $`H_M` is the {lean}`M`-th harmonic
number. -/
theorem mul_harmonic_sub_le_sum_Ioc_natFloor_div (x : K) (M : ℕ) :
    x * harmonic M - M ≤ ∑ a ∈ Ioc 0 M, ((⌊x⌋₊ / a : ℕ) : K) := by
  have hcard : (M : K) = ∑ _a ∈ Ioc 0 M, (1 : K) := by simp
  rw [cast_harmonic_eq_sum_Ioc, mul_sum, hcard, ← sum_sub_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← Nat.floor_div_natCast, ← div_eq_mul_inv]
  linarith [Nat.lt_floor_add_one (x / a)]

end TauCeti
