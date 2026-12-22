/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Countable.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The units of a countable monoid are countable

Mathlib provides $`\operatorname{Finite}(\alpha^\times)` for a finite monoid
({module -checked}`Mathlib.Algebra.GroupWithZero.Units.Fintype`) but no countable analogue, so
$`\operatorname{Countable}(M^\times)` does not synthesize even when $`M` is countable. This file
supplies it, together with the additive version for {name}`AddUnits`.

## Main results

* {forward}`Units.instCountable`: $`M^x` is countable whenever $`M` is.
* {forward}`AddUnits.instCountable`: {name}`AddUnits` $`M` is countable whenever $`M` is.
-/

public section

variable {M : Type*} [Monoid M]

/-- The units of a countable monoid form a countable type.

This is the countable analogue of Mathlib's $`\operatorname{Finite}(\alpha^\times)`. Since
$`\operatorname{GL}(n, R)` is by definition $`\operatorname{Matrix}(n, n, R)^\times`, it gives
$`\operatorname{Countable}(\operatorname{GL}(n, R))` whenever the matrix ring is countable.
-/
@[to_additive /-- The additive units of a countable additive monoid form a countable type. -/]
instance Units.instCountable [Countable M] : Countable Mˣ :=
  Units.val_injective.countable
