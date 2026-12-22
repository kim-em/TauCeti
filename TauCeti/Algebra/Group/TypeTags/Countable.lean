/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Countable.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# {name}`Countable` is preserved by {name}`Additive` and {name}`Multiplicative`

Mathlib provides {forward_lean}`Finite (Additive α)` and {forward_lean}`Finite (Multiplicative α)`
in {module -checked}`Mathlib.Algebra.Group.TypeTags.Finite`, but no {name}`Countable` counterparts.
This file supplies those instances.

## Main results

* {forward}`Additive.instCountable`: {forward_lean}`Additive α` is countable whenever $`\alpha` is.
* {forward}`Multiplicative.instCountable`: {forward_lean}`Multiplicative α` is countable whenever
  $`\alpha` is.
-/

public section

/-- {name}`Additive` preserves countability. -/
instance Additive.instCountable {α : Type*} [Countable α] : Countable (Additive α) :=
  Additive.toMul.injective.countable

/-- {name}`Multiplicative` preserves countability. -/
instance Multiplicative.instCountable {α : Type*} [Countable α] : Countable (Multiplicative α) :=
  Multiplicative.toAdd.injective.countable

end
