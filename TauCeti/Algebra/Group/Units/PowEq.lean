/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The roots of a unit

In a monoid $`M`, for $`n \ne 0`, every root of $`x^n = u` with $`u` a unit is a unit, by Mathlib's
{name}`isUnit_pow_iff`. Thus the roots of $`x^n = u` in $`M` are the roots of $`y^n = u` in the unit
group $`M^x`, and the two sets have the same cardinality. This reduces a count of roots in a monoid
with zero, such as a finite field, to a count in its unit group, where group theory applies.
Likewise a unit is an $`n`-th root of unity in $`M` exactly when it is one in $`M^x`.

## Main results

* {forward}`Units.natCard_pow_eq_val`:
  $`\operatorname{card}\{x \in M \mid x^n = u\} = \operatorname{card}\{y \in M^\times \mid y^n = u\}`
  for $`n \ne 0`.
* {forward}`Units.val_pow_eq_one`: $`(u : M)^n = 1 \leftrightarrow u^n = 1` for a unit $`u` and
  every $`n`.
-/

public section

/-- *The roots of a unit are units.* In a monoid {lean}`M`, for $`n \ne 0`, every root of $`x^n = u`
with {lean}`u` a unit is a unit (Mathlib's {name}`isUnit_pow_iff`). Thus the roots of $`x^n = u` in
{lean}`M` are as many as the roots of $`y^n = u` in $`M^x`. -/
theorem Units.natCard_pow_eq_val {M : Type*} [Monoid M] {n : ℕ} (hn : n ≠ 0) (u : Mˣ) :
    Nat.card {x : M // x ^ n = u} = Nat.card {y : Mˣ // y ^ n = u} :=
  Nat.card_congr <| .symm <| .ofBijective
    (fun y => ⟨(y.val : M), by rw [← val_pow_eq_pow_val, y.property]⟩)
    ⟨fun _ _ h => Subtype.ext <| Units.ext <| congrArg Subtype.val h, fun x =>
      have hx : IsUnit x.val := (isUnit_pow_iff hn).mp (by rw [x.property]; exact u.isUnit)
      ⟨⟨hx.unit, Units.ext <| by rw [val_pow_eq_pow_val, IsUnit.unit_spec, x.property]⟩,
        Subtype.ext hx.unit_spec⟩⟩

/-- *A unit is an {lean}`n`-th root of unity in {lean}`M` exactly when it is one in $`M^x`*: the
value of $`u^n` is $`(u : M)^n`, and only the unit $`1` has value $`1`. -/
@[to_additive /-- An additive unit {lean}`u` has $`n \cdot (u : M) = 0` exactly when
$`n \cdot u = 0` in the additive units of {lean}`M`. -/]
theorem Units.val_pow_eq_one {M : Type*} [Monoid M] {u : Mˣ} {n : ℕ} :
    (u : M) ^ n = 1 ↔ u ^ n = 1 := by
  rw [← val_pow_eq_pow_val, val_eq_one]
