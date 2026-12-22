/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Divisibility
import scripts.DocRoles

set_option doc.verso true

/-!
# {name}`NeZero` passes to divisors

Mathlib's {name}`ne_zero_of_dvd_ne_zero` says that, in a monoid with zero, a divisor of a nonzero
element is nonzero, as the proposition $`p \ne 0`. Instance resolution needs the same fact as the
class {name}`NeZero` $`p`, and a caller holding an instance {name}`NeZero` $`q` together with
$`p \mid q` has to repackage the conclusion by hand; Mathlib does exactly that inline in
{module -checked}`Mathlib.GroupTheory.Index` and {module -checked}`Mathlib.GroupTheory.Schreier`.
This file names the repackaging once, in any semigroup with zero, so that a divisibility hypothesis
can discharge a {name}`NeZero` side condition in one term.

## Main results

* {forward}`NeZero.of_dvd`: a divisor of an element carrying {name}`NeZero` carries {name}`NeZero`.
* {forward}`NeZero.of_not_dvd_right`: if $`\neg p \mid q`, then $`q` carries {name}`NeZero`.
-/

public section

namespace NeZero

/-- *{name}`NeZero` passes to divisors.* If {lean}`q` carries {name}`NeZero` and $`p \mid q`, then
so does {lean}`p`. This is {name}`ne_zero_of_dvd_ne_zero` with the conclusion packaged as an
instance instead of as $`p \ne 0`, and it holds in any semigroup with zero, with no unit required.
Composed with {name}`dvd_of_mul_right_dvd` and {name}`dvd_of_mul_left_dvd` it discharges both side
conditions carried by a hypothesis of the shape $`d \cdot M \mid N`. -/
theorem of_dvd {α : Type*} [SemigroupWithZero α] {p q : α} [NeZero q] (h : p ∣ q) : NeZero p :=
  ⟨fun hp ↦ NeZero.ne q <| zero_dvd_iff.mp <| hp ▸ h⟩

/-- *{name}`NeZero` from non-divisibility.* Since every element divides $`0`, if $`\neg p \mid q` in
a semigroup with zero then {lean}`q` carries {name}`NeZero`. The {lit}`_right` suffix distinguishes
this from {name (scope := "Mathlib.Algebra.CharP.Defs")}`NeZero.of_not_dvd`, which concludes
{name}`NeZero` for the cast $`(n : R)` from {name (scope := "Mathlib.Algebra.CharP.Defs")}`CharP`
(characteristic $`p` of $`R`) and $`\neg p \mid n`.
-/
theorem of_not_dvd_right {α : Type*} [SemigroupWithZero α] {p q : α} (h : ¬ p ∣ q) : NeZero q :=
  ⟨fun hq ↦ h (hq ▸ dvd_zero p)⟩

end NeZero
