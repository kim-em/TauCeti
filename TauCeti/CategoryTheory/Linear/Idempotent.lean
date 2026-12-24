/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.CategoryTheory.Linear.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Left multiples of idempotent endomorphisms

In an $`R`-linear category, the left multiples $`\{e \gg g\}` of an endomorphism
$`e : X \longrightarrow X` form an $`R`-submodule of $`X \longrightarrow X`, the range of the
$`R`-linear map {name}`CategoryTheory.Linear.leftComp` at $`e`. For an idempotent $`f` and an
endomorphism $`e` with $`e \gg f = f` and $`f \gg e = f`, for instance an
idempotent $`f` below an idempotent $`e`, the submodule of $`f` lies in the one of $`e`, and
strictly exactly when $`f \ne e` ({forward}`TauCeti.range_leftComp_lt_range_leftComp_iff`). When
$`X \longrightarrow X` is an Artinian $`R`-module, this bounds how often an idempotent can be split
into smaller ones, as in the existence half of the Krull-Schmidt theorem.
-/

public section

namespace TauCeti

open CategoryTheory

variable (R : Type*) [Semiring R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]

/-- *Left multiples of a smaller idempotent form a smaller submodule.* If {lean}`f` is an idempotent
endomorphism of {lean}`X` and {lean}`e` an endomorphism of {lean}`X` with $`e \gg f = f` and
$`f \gg e = f`, then the left multiples of {lean}`f` form a proper submodule of the left multiples
of {lean}`e` exactly when $`f \ne e`. -/
theorem range_leftComp_lt_range_leftComp_iff {X : C} {e f : X ⟶ X} (hf : f ≫ f = f)
    (hef : e ≫ f = f) (hfe : f ≫ e = f) :
    LinearMap.range (Linear.leftComp R X f) < LinearMap.range (Linear.leftComp R X e) ↔
      f ≠ e := by
  refine ⟨by rintro h rfl; exact h.false, fun hne ↦ lt_of_le_of_ne ?_ fun h ↦ hne ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨f ≫ g, by simp [reassoc_of% hef]⟩
  · -- If `e = f ≫ g`, then `f = f ≫ e = f ≫ f ≫ g = f ≫ g = e`.
    obtain ⟨g, hg⟩ : e ∈ LinearMap.range (Linear.leftComp R X f) := h ▸ ⟨𝟙 X, by simp⟩
    simp only [Linear.leftComp_apply] at hg
    rw [← hfe, ← hg, reassoc_of% hf]

end TauCeti
