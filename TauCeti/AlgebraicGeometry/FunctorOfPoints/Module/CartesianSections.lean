/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.StrongTrans
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.BasedMapEquivalence
public import TauCeti.CategoryTheory.FiberedCategory.Elements
public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

/-!
# Modules over a functor as cartesian sections

Let `F : (CommAlgCat R)ᵒᵖᵒᵖ ⥤ Type u` be a presheaf on the algebraic affine site. The category of
elements of `F`, projecting to `(CommAlgCat R)ᵒᵖ`, is the Grothendieck construction of `F` viewed
as a pseudofunctor to discrete categories (`elementsToCoGrothendieck`,
`coGrothendieckToElements`, mutually inverse on the nose). Composing `moduleEquivStrongTrans`
with `Pseudofunctor.CoGrothendieck.basedMapEquivalence` identifies modules over `F` with the
cartesian functors over `(CommAlgCat R)ᵒᵖ` from the category of elements of `F` to the
Grothendieck construction of the module pseudofunctor `CommAlgCat.moduleFamily R`: these are the
cartesian sections of the module fibred category pulled back to the category of elements
(`Module.moduleEquivCartesianSections`).

## Main declarations

* `TauCeti.FunctorOfPoints.elementsToCoGrothendieck`,
  `TauCeti.FunctorOfPoints.coGrothendieckToElements`: the category of elements of `F` and the
  Grothendieck construction of `Pseudofunctor.ofPresheaf F` are isomorphic over
  `(CommAlgCat R)ᵒᵖ`.
* `TauCeti.FunctorOfPoints.cartesianFunctorsElementsEquivalence`: hence their cartesian functors
  to any based category agree.
* `TauCeti.FunctorOfPoints.Module.moduleEquivCartesianSections`.
-/

@[expose] public section

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck Pseudofunctor.StrongTrans

universe u

namespace TauCeti

variable {R : Type u} [CommRing R]

namespace FunctorOfPoints

attribute [local instance] uliftCategory

variable (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)

/-- The category of elements of `F`, over the affine test category, as a based category. -/
abbrev elementsBasedCategory : BasedCategory.{u, u + 1} (CommAlgCat.{u} R)ᵒᵖ :=
  Functor.Elements.basedCategory F

/-- The category of elements of `F` maps to the Grothendieck construction of
`Pseudofunctor.ofPresheaf F`. -/
@[simps!]
noncomputable def elementsToCoGrothendieck :
    elementsBasedCategory F ⥤ᵇ basedCategory (Pseudofunctor.ofPresheaf.{u + 1} F) where
  obj e := ⟨e.unop.obj.unop, ULift.up (Discrete.mk e.unop.val)⟩
  map f := ⟨f.unop.hom.unop, Discrete.Hom.mk f.unop.map_val.symm⟩
  map_id _ := Hom.ext _ _ rfl (Subsingleton.elim _ _)
  map_comp _ _ := Hom.ext _ _ rfl (Subsingleton.elim _ _)
  w := rfl

/-- The Grothendieck construction of `Pseudofunctor.ofPresheaf F` maps to the category of elements
of `F`. -/
@[simps!]
noncomputable def coGrothendieckToElements :
    basedCategory (Pseudofunctor.ofPresheaf.{u + 1} F) ⥤ᵇ elementsBasedCategory F where
  obj a := op (F.elementsMk (op a.base) a.fiber.down.as)
  map f := op ⟨f.base.op, (congrArg (fun z ↦ z.down.as) (IsDiscrete.eq_of_hom f.fiber)).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

lemma elementsToCoGrothendieck_comp_coGrothendieckToElements :
    (elementsToCoGrothendieck F).comp (coGrothendieckToElements F) = BasedFunctor.id _ :=
  rfl

lemma coGrothendieckToElements_comp_elementsToCoGrothendieck :
    (coGrothendieckToElements F).comp (elementsToCoGrothendieck F) = BasedFunctor.id _ :=
  rfl

variable {F} in
/-- Precomposition identifies the cartesian functors out of the Grothendieck construction of
`Pseudofunctor.ofPresheaf F` with the cartesian functors out of the category of elements of `F`. -/
noncomputable def cartesianFunctorsElementsEquivalence (𝒴 : BasedCategory.{u, u + 1}
    (CommAlgCat.{u} R)ᵒᵖ) :
    CartesianFunctors (basedCategory (Pseudofunctor.ofPresheaf.{u + 1} F)) 𝒴 ≌
      CartesianFunctors (elementsBasedCategory F) 𝒴 :=
  .mk { obj Φ := ⟨(elementsToCoGrothendieck F).comp Φ.obj, inferInstance⟩
        map θ := ObjectProperty.homMk (BasedCategory.whiskerLeft _ θ.hom) }
    { obj Φ := ⟨(coGrothendieckToElements F).comp Φ.obj, inferInstance⟩
      map θ := ObjectProperty.homMk (BasedCategory.whiskerLeft _ θ.hom) }
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **Modules over a functor as cartesian sections.** Modules over `F` are equivalent to the
cartesian functors over `(CommAlgCat R)ᵒᵖ` from the category of elements of `F` to the Grothendieck
construction of the module pseudofunctor: the cartesian sections of the module fibred category
pulled back to the category of elements of `F`. -/
noncomputable def Module.moduleEquivCartesianSections :
    Module F ≌ CartesianFunctors (elementsBasedCategory F)
      (basedCategory (CommAlgCat.moduleFamily R)) :=
  (Module.moduleEquivStrongTrans F).trans
    ((basedMapEquivalence.{u, u, u + 1, u + 1} _ _).trans
      (cartesianFunctorsElementsEquivalence _))

end FunctorOfPoints

end TauCeti
