/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import scripts.DocRoles

set_option doc.verso true

/-!
# Short-complex variants of the three and four lemmas

This file complements {module}`Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four` with isomorphism
variants directly for morphisms of {name}`CategoryTheory.ShortComplex` in an abelian category.

In contrast to {name}`CategoryTheory.Abelian.isIso_of_epi_of_isIso` (which is stated for
{name}`CategoryTheory.ComposableArrows` and assumes exactness of both rows),
{forward}`CategoryTheory.ShortComplex.isIso_τ₃_of_epi_of_isIso` deduces
{lean}`∀ {C : Type} [CategoryTheory.Category C] [CategoryTheory.Limits.HasZeroMorphisms C] {R₁ R₂ : CategoryTheory.ShortComplex C} (φ : R₁ ⟶ R₂), CategoryTheory.IsIso φ.τ₃`
from {name}`CategoryTheory.ShortComplex.mono_of_epi_of_epi_of_mono` without requiring exactness of
the source short complex $`R_1`.
-/

public section

namespace CategoryTheory.ShortComplex

open CategoryTheory Limits

/-- In a morphism $`\varphi : R_1 \longrightarrow R_2` of short complexes in an abelian category
with {lean}`R₁.g` and {lean}`R₂.g` epimorphisms and {lean}`R₂` exact, if {lean}`φ.τ₁` is an
epimorphism and {lean}`φ.τ₂` is an isomorphism, then {lean}`φ.τ₃` is an isomorphism. -/
theorem isIso_τ₃_of_epi_of_isIso {C : Type*} [Category* C] [Abelian C]
    {R₁ R₂ : ShortComplex C} (φ : R₁ ⟶ R₂) (hR₂ : R₂.Exact)
    [Epi R₁.g] [Epi R₂.g] [Epi φ.τ₁] [IsIso φ.τ₂] : IsIso φ.τ₃ := by
  have : Mono φ.τ₃ :=
    ShortComplex.mono_of_epi_of_epi_of_mono φ hR₂ inferInstance inferInstance inferInstance
  have : Epi (R₁.g ≫ φ.τ₃) := by
    rw [← φ.comm₂₃]
    exact epi_comp φ.τ₂ R₂.g
  have : Epi φ.τ₃ := epi_of_epi R₁.g φ.τ₃
  exact isIso_of_mono_of_epi φ.τ₃

end CategoryTheory.ShortComplex
