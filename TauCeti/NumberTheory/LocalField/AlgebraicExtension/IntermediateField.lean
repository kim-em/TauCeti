/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuative extensions through algebraic intermediate fields

If a valuative relation on an ambient field extends that of a nonarchimedean local field $`K`,
then it also extends any compatible valuative relation on an algebraic intermediate field.
This follows from uniqueness of the valuation class on algebraic extensions of $`K`.

## Main results

* {forward}`IntermediateField.valuativeExtension`: the ambient field is a valuative extension of a
  compatible algebraic intermediate field.
-/

public section

namespace IntermediateField

variable {K Ω : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω]

/-- If the valuative relations on an ambient field {lean}`Ω` and an algebraic intermediate field
{lean}`E` both extend that of the nonarchimedean local field {lean}`K`, then {lean}`Ω` is a
valuative extension of {lean}`E`. The extension $`\Omega / K` need not be algebraic. -/
theorem valuativeExtension [ValuativeRel Ω] [ValuativeExtension K Ω]
    (E : IntermediateField K Ω) [Algebra.IsAlgebraic K E] [ValuativeRel E]
    [ValuativeExtension K E] : ValuativeExtension E Ω := by
  have h := E.val.valuativeExtension
  exact ⟨fun {a b} ↦ h.vle_iff_vle (a := a) (b := b)⟩

end IntermediateField
