/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending a morphism to a morphism of short complexes with injective middle term

In a balanced preadditive category, let $`S` be a short exact sequence and $`T` a short complex
whose middle object is injective. A morphism $`f` from {name}`CategoryTheory.ShortComplex.X₁` of
$`S` to {name}`CategoryTheory.ShortComplex.X₁` of $`T` extends to a morphism of short complexes
$`S \longrightarrow T` ({forward}`CategoryTheory.ShortComplex.ShortExact.homOfInjective`): its
middle component extends $`f` composed with {name}`CategoryTheory.ShortComplex.f` of $`T` along the
monomorphism {name}`CategoryTheory.ShortComplex.f` of $`S`, and its last component is induced on
{name}`CategoryTheory.ShortComplex.X₃` of $`S`, the cokernel of
{name}`CategoryTheory.ShortComplex.f` of $`S`. The extension is a choice, not unique.
-/

public section

namespace CategoryTheory.ShortComplex.ShortExact

open Limits

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C] {S T : ShortComplex C}

/-- In a balanced preadditive category, a morphism {lean}`f : S.X₁ ⟶ T.X₁` from the first object of
a short exact sequence {lean}`S` to the first object of a short complex {lean}`T` with injective
middle object extends to a morphism $`S \longrightarrow T`. Its middle component extends
{lean}`f ≫ T.f` along the monomorphism {lean}`S.f`; its last component is the induced map on the
cokernel {lean}`S.X₃` of {lean}`S.f`. The extension is a choice, not unique. -/
noncomputable def homOfInjective (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    S ⟶ T :=
  have := hS.mono_f
  have := hS.epi_g
  have hg : S.f ≫ Injective.factorThru (f ≫ T.f) S.f ≫ T.g = 0 := by
    simp
  { τ₁ := f
    τ₂ := Injective.factorThru (f ≫ T.f) S.f
    τ₃ := hS.exact.desc (Injective.factorThru (f ≫ T.f) S.f ≫ T.g) hg
    comm₁₂ := (Injective.comp_factorThru _ _).symm
    comm₂₃ := (hS.exact.g_desc _ hg).symm }

/-- The first component of {lean}`homOfInjective hS f` is {name}`f`. -/
@[simp]
lemma homOfInjective_τ₁ (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    (hS.homOfInjective f).τ₁ = f :=
  (rfl)

/-- The middle component of {lean}`homOfInjective hS f` extends {lean}`f ≫ T.f` along {lean}`S.f`.
-/
@[reassoc (attr := simp)]
lemma f_homOfInjective_τ₂ (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    S.f ≫ (hS.homOfInjective f).τ₂ = f ≫ T.f :=
  by simpa only [homOfInjective_τ₁] using (hS.homOfInjective f).comm₁₂.symm

/-- The last component of {lean}`homOfInjective hS f` is induced by its middle component on the
cokernel {lean}`S.X₃` of {lean}`S.f`. -/
@[reassoc (attr := simp)]
lemma g_homOfInjective_τ₃ (hS : S.ShortExact) [Injective T.X₂] (f : S.X₁ ⟶ T.X₁) :
    S.g ≫ (hS.homOfInjective f).τ₃ = (hS.homOfInjective f).τ₂ ≫ T.g :=
  (hS.homOfInjective f).comm₂₃.symm

end CategoryTheory.ShortComplex.ShortExact
