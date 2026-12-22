/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The counit of extension of scalars and the coherence isomorphisms

For a morphism of commutative rings $`f` from $`R` to $`S`, the monoidal counit
$`\eta(\operatorname{extendScalars}(f)) : S \otimes_R R \longrightarrow S` sends $`s \otimes r` to
$`f(r) \cdot s` ({forward}`ModuleCat.extendScalars_η_tmul`). Along a ring morphism
$`f_{13} = f_{23} \circ f_{12}`, this counit is the composite of the counits of the two extensions
of scalars through {name}`ModuleCat.extendScalarsComp'`
({forward}`ModuleCat.extendScalars_η_eq_comp`), by the monoidality of
{name (full := ModuleCat.extendScalarsComp')}`extendScalarsComp'`.

The components of {name}`ModuleCat.extendScalarsComp'` and {name}`ModuleCat.extendScalarsId'` are
those of Mathlib's {name}`ModuleCat.extendScalarsComp` and {name}`ModuleCat.extendScalarsId` after
transport along the equality of ring morphisms ({forward}`ModuleCat.extendScalarsComp'_hom_app`,
{forward}`ModuleCat.extendScalarsId'_hom_app`).
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ChangeOfRings

universe u

namespace ModuleCat

section Counit

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- The monoidal counit {lean}`Functor.OplaxMonoidal.η (extendScalars f)` sends
{lean}`s ⊗ₜ[R, f] (r : 𝟙_ (ModuleCat.{u} R))` to {lean}`f r * s`. -/
@[simp]
theorem extendScalars_η_tmul (s : S) (r : R) :
    η (extendScalars.{u, u, u} f) (s ⊗ₜ[R, f] (r : 𝟙_ (ModuleCat.{u} R))) = f r * s :=
  letI := f.toAlgebra
  (ConcreteCategory.congr_hom (extendScalars_η f) _).trans
    (TensorProduct.AlgebraTensorModule.rid_tmul S r s)

end Counit

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
  (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₁₃ : R₁ →+* R₃) (h : f₁₃ = f₂₃.comp f₁₂)

/-- A component of {name}`extendScalarsComp'` is a component of {name}`extendScalarsComp`, after
transport along the equality of ring morphisms. -/
theorem extendScalarsComp'_hom_app (M : ModuleCat.{u} R₁) :
    (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app M =
      eqToHom (by rw [h]) ≫ (extendScalarsComp f₁₂ f₂₃).hom.app M := by
  subst h
  simp

/-- A component of {name}`extendScalarsId'` is a component of {name}`extendScalarsId`, after
transport along the equality of ring morphisms. -/
theorem extendScalarsId'_hom_app {f₂₂ : R₂ →+* R₂} (hf₂₂ : f₂₂ = RingHom.id R₂)
    (M : ModuleCat.{u} R₂) :
    (extendScalarsId' hf₂₂).hom.app M =
      eqToHom (by rw [hf₂₂]) ≫ (extendScalarsId R₂).hom.app M := by
  subst hf₂₂
  simp

/-- The counit $`S \otimes_R R \longrightarrow S` of extension of scalars along
{lean}`f₁₃ = f₂₃.comp f₁₂` is the composite of the counits of the two extensions of scalars, through
{name}`extendScalarsComp'`. -/
theorem extendScalars_η_eq_comp :
    η (extendScalars f₁₃) = (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom.app (𝟙_ _) ≫
      (extendScalars f₂₃).map (η (extendScalars f₁₂)) ≫ η (extendScalars f₂₃) := by
  have hε := NatTrans.IsMonoidal.unit (τ := (extendScalarsComp' f₁₂ f₂₃ f₁₃ h).hom)
  rw [Functor.LaxMonoidal.comp_ε] at hε
  rw [← cancel_epi (ε (extendScalars f₁₃)), Functor.Monoidal.ε_η, reassoc_of% hε]
  simp

end ModuleCat
