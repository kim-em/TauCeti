/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Units of ordered monoids with least element $`1`

In a partially ordered monoid whose least element is $`1` and whose left multiplications are
monotone, the only unit is $`1`. Mathlib has this for canonically ordered monoids
({name (scope := "Mathlib.Algebra.Order.Monoid.Canonical.Defs")}`CanonicallyOrderedCommMonoid.toUniqueUnits`),
where moreover $`a \le b` forces $`a` to divide $`b`. The version here also applies, for instance,
to lexicographically ordered $`\mathbb{N}`-valued finitely supported functions, which are not
canonically ordered.

## Main results

* {forward}`Units.subsingleton_of_isBotOneClass`,
  {forward}`AddUnits.subsingleton_of_isBotZeroClass`: a partially ordered monoid with least element
  $`1` (resp. $`0`) and monotone left multiplication (resp. addition) has no unit (resp. additive
  unit) other than the identity.
-/

public section

/-- A partially ordered monoid with least element $`1` and monotone left multiplication has no unit
other than $`1`. -/
@[to_additive
/-- A partially ordered additive monoid with least element `0` and monotone left addition has no
additive unit other than `0`. -/]
theorem Units.subsingleton_of_isBotOneClass (M : Type*) [Monoid M] [PartialOrder M]
    [IsBotOneClass M] [MulLeftMono M] : Subsingleton Mˣ :=
  -- Multiplying `1 ≤ u⁻¹` by `u` on the left gives `u ≤ 1`.
  subsingleton_of_forall_eq 1 fun u ↦ Units.ext <| eq_one_of_le_one <| by
    simpa using mul_le_mul_right (one_le (a := (↑u⁻¹ : M))) (u : M)
