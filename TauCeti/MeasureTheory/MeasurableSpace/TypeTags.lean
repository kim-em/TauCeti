/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Measurable singletons on the {name}`Additive` and {name}`Multiplicative` type tags

{module}`Mathlib.MeasureTheory.MeasurableSpace.Constructions` equips the type tags
{forward_lean}`Additive α` and {forward_lean}`Multiplicative α` with the σ-algebra of $`\alpha`
(mapped along {name}`Additive.ofMul` and {name}`Multiplicative.ofAdd`), so every subset has the same
measurability on the type tag as on $`\alpha`. However, Mathlib does not register
{name}`MeasurableSingletonClass` on either type tag, so typeclass search does not find
{lean}`∀ (α : Type*) [MeasurableSpace α], MeasurableSingletonClass (Additive α)` or
{lean}`∀ (α : Type*) [MeasurableSpace α], MeasurableSingletonClass (Multiplicative α)` from an
instance of {name}`MeasurableSingletonClass` on {forward_lean}`α`.

This file supplies both definitional transport instances at the measurable-space level, depending
only on {module}`Mathlib.MeasureTheory.MeasurableSpace.Constructions` without pulling in group or
Haar-measure theory.

## Main definitions

* {forward}`Additive.instMeasurableSingletonClass`: {forward_lean}`Additive α` inherits measurable
  singletons from $`\alpha`.
* {forward}`Multiplicative.instMeasurableSingletonClass`: {forward_lean}`Multiplicative α` inherits
  measurable singletons from $`\alpha`.
-/

public section

namespace Additive

/-- {lean}`Additive α` inherits measurable singletons from {lean}`α`. -/
instance instMeasurableSingletonClass {α : Type*} [MeasurableSpace α]
    [h : MeasurableSingletonClass α] : MeasurableSingletonClass (Additive α) := h

end Additive

namespace Multiplicative

/-- {lean}`Multiplicative α` inherits measurable singletons from {lean}`α`. -/
instance instMeasurableSingletonClass {α : Type*} [MeasurableSpace α]
    [h : MeasurableSingletonClass α] : MeasurableSingletonClass (Multiplicative α) := h

end Multiplicative
