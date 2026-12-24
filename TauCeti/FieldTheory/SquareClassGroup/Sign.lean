/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Units
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign of a multiplicative square class

Over a linearly ordered field $`K` the sign of a square class ({name}`Units.squareClassSign`) is
read off any representative. This file states that for the canonical quotient map
$`\operatorname{squareClassHom}`, a monoid homomorphism from $`K^\times` to
$`K^\times / (K^\times)^2`, so that {tactic}`simp` evaluates the sign of
$`\operatorname{squareClassHom}(u)` from the sign of $`u`.

## Main results

* {forward}`Units.squareClassSign_squareClassHom`: the sign of $`\operatorname{squareClassHom}(u)`
  is {name}`Units.signEquiv` of the class of $`u` modulo positive units.
* {forward}`Units.squareClassSign_squareClassHom_eq_one_iff` and
  {forward}`Units.squareClassSign_squareClassHom_eq_neg_one_iff`: the sign of the square class
  $`\operatorname{squareClassHom}(u)` of a unit $`u` is $`1` exactly when $`0 < u`, and $`-1`
  exactly when $`u < 0`.
-/

public section

namespace Units

open TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sign of the square class {lean}`squareClassHom u` of a unit is its sign, the image under
{name}`Units.signEquiv` of its class modulo positive units. -/
theorem squareClassSign_squareClassHom (u : Kˣ) :
    squareClassSign K (squareClassHom u) = signEquiv K (QuotientGroup.mk u) := by
  rw [squareClassHom_apply, squareClassSign_mk]

/-- The sign of the square class {lean}`squareClassHom u` is $`1` exactly when the unit is positive.
-/
@[simp] theorem squareClassSign_squareClassHom_eq_one_iff (u : Kˣ) :
    squareClassSign K (squareClassHom u) = 1 ↔ (0 : K) < u := by
  rw [squareClassHom_apply, squareClassSign_mk_eq_one_iff]

/-- The sign of the square class {lean}`squareClassHom u` is $`-1` exactly when the unit is
negative. -/
@[simp] theorem squareClassSign_squareClassHom_eq_neg_one_iff (u : Kˣ) :
    squareClassSign K (squareClassHom u) = -1 ↔ (u : K) < 0 := by
  rw [squareClassHom_apply, squareClassSign_mk_eq_neg_one_iff]

end Units
