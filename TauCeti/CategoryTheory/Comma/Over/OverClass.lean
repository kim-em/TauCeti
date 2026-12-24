/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.OverClass
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensionality for {name (full := CategoryTheory.OverClass)}`OverClass`

Two {name (full := CategoryTheory.OverClass)}`OverClass` instances on the same pair of objects agree
whenever their structure morphisms $`X \searrow S` are equal. A morphism $`h` with $`h \gg p = f`,
where $`p` and $`f` are morphisms over $`S`, is itself a morphism over $`S`
({forward}`CategoryTheory.homIsOver_of_comp_eq`).
-/

public section

namespace CategoryTheory.OverClass

/-- Two {name}`OverClass` instances on the same objects are equal when their structure morphisms
agree. -/
@[ext]
theorem ext {C : Type*} [Category* C] {X S : C} {h₁ h₂ : OverClass X S}
    (h : @over C _ X S h₁ = @over C _ X S h₂) : h₁ = h₂ := by
  cases h₁
  cases h₂
  cases h
  rfl

end CategoryTheory.OverClass

namespace CategoryTheory

/-- A factorization of a morphism over {lean}`S` through a morphism over {lean}`S` is a morphism
over {lean}`S`: if $`h \gg p = f` with {lean}`p` and {lean}`f` over {lean}`S`, then {lean}`h` is
over {lean}`S`. -/
theorem homIsOver_of_comp_eq {C : Type*} [Category* C] {X Y Y' S : C} [OverClass X S]
    [OverClass Y S] [OverClass Y' S] (p : Y' ⟶ Y) [HomIsOver p S] {f : X ⟶ Y} [HomIsOver f S]
    {h : X ⟶ Y'} (e : h ≫ p = f) : HomIsOver h S :=
  ⟨by rw [← comp_over (f := p) (S := S), reassoc_of% e, comp_over]⟩

end CategoryTheory
