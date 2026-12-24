/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import scripts.DocRoles

set_option doc.verso true

/-!
# Injectivity and surjectivity criteria for {name}`Finsupp.mapRange`

For a nonempty index type $`\alpha`, the map
$`\operatorname{Finsupp.mapRange}(f, \mathit{hf}) : (\alpha \to_0 M) \to (\alpha \to_0 N)` is
injective (respectively surjective) if and only if $`f` is
({forward}`Finsupp.mapRange_injective_iff`, {forward}`Finsupp.mapRange_surjective_iff`).
-/

public section

namespace Finsupp

variable {α M N : Type*} [Zero M] [Zero N] [Nonempty α]

/-- Over a nonempty index type, {lean}`Finsupp.mapRange f hf` is injective iff {lean}`f` is
injective. -/
theorem mapRange_injective_iff {f : M → N} (hf : f 0 = 0) :
    Function.Injective (mapRange (α := α) f hf) ↔ Function.Injective f := by
  refine ⟨fun h x y hxy ↦ ?_, mapRange_injective f hf⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  exact single_injective a (h (by simp [mapRange_single, hxy]))

/-- Over a nonempty index type, {lean}`Finsupp.mapRange f hf` is surjective iff {lean}`f` is
surjective. -/
theorem mapRange_surjective_iff {f : M → N} (hf : f 0 = 0) :
    Function.Surjective (mapRange (α := α) f hf) ↔ Function.Surjective f := by
  refine ⟨fun h y ↦ ?_, mapRange_surjective f hf⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨x, hx⟩ := h (single a y)
  exact ⟨x a, by simpa using congrArg (fun g ↦ g a) hx⟩

end Finsupp
