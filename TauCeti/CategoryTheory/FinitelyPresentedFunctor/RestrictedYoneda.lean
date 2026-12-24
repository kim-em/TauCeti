/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Preadditive.Projective.FiniteProducts
public import TauCeti.CategoryTheory.Preadditive.RestrictedYoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# Finitely presented functors on a subcategory of projective objects

Let $`C` be an abelian category and let $`P` be a property of objects of $`C` satisfied only by
projective objects. Restricting representable functors along the inclusion of the full subcategory
of $`P` gives the functor $`X \mapsto (-, X)|_P`,
{name (full := CategoryTheory.ObjectProperty.restrictedPreadditiveYoneda)}`restrictedPreadditiveYoneda`
of $`P`, of type $`C \to P.\mathrm{FullSubcategory}^{\mathrm{op}} \to \mathrm{AddCommGrpCat}`. It
sends a presentation
$`A \longrightarrow B \longrightarrow X \longrightarrow 0` of $`X` by objects of $`P` to a
presentation $`(-, A) \longrightarrow (-, B) \longrightarrow (-, X)|_P \longrightarrow 0` of a
functor by representables, so the objects with such a presentation,
{name}`CategoryTheory.ObjectProperty.presented` of $`P`, go to finitely presented functors. When the
full subcategory of $`P` has finite biproducts, so that finitely presented functors on it are
presented by single representable functors, this is an equivalence between
{name}`CategoryTheory.ObjectProperty.presented` of $`P` and $`\operatorname{mod}(P)`, the Yoneda
description of the finitely presented functors on a category of projectives.

If moreover every object of $`C` is a quotient of an object of $`P`, every object of $`C` is
$`P`-presented and $`C \simeq \operatorname{mod}(P)`. In particular, an abelian category with enough
projectives is recovered from its projective objects as
$`\operatorname{mod}(\operatorname{proj}(C))`.

## Main declarations

* {forward}`CategoryTheory.ObjectProperty.isFinitelyPresentedFunctor_restrictedPreadditiveYoneda_obj`:
  the restriction $`(-, X)|_P` of a $`P`-presented object $`X` is a finitely presented functor on
  $`P`.
* {forward}`CategoryTheory.ObjectProperty.exists_iso_restrictedPreadditiveYoneda_obj`: every
  finitely presented functor on $`P` is $`(-, X)|_P` for a $`P`-presented object $`X`.
* {forward}`CategoryTheory.ObjectProperty.equivalenceMod`: the equivalence between
  {name}`CategoryTheory.ObjectProperty.presented` of $`P` and $`\operatorname{mod}(P)`.
* {forward}`CategoryTheory.ObjectProperty.equivalenceModOfExistsEpi`: the equivalence
  $`C \simeq \operatorname{mod}(P)` when every object is a quotient of an object of $`P`, and
  {forward}`TauCeti.equivalenceModProjectives`, the case
  $`C \simeq \operatorname{mod}(\operatorname{proj}(C))` of an abelian category with enough
  projectives.

## References

* M. Auslander, _Coherent functors_, Proceedings of the Conference on Categorical Algebra
  (La Jolla, 1965), Springer, 1966, 189-231.
-/

public section

universe v u

open CategoryTheory Limits Opposite TauCeti

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace ObjectProperty

variable [Abelian C] {P : ObjectProperty C}

/-- The restriction $`(-, X)|_P` of a {lean}`P`-presented object is a finitely presented functor on
{lean}`P`. -/
theorem isFinitelyPresentedFunctor_restrictedPreadditiveYoneda_obj (hP : P ≤ isProjective C)
    {X : C} (hX : P.presented X) :
    IsFinitelyPresentedFunctor (P.restrictedPreadditiveYoneda.obj X) := by
  obtain ⟨f, c, hc, hA, hB⟩ := hX
  let g : (⟨_, hA⟩ : P.FullSubcategory) ⟶ ⟨_, hB⟩ := P.homMk f
  have hc' : IsColimit (CokernelCofork.ofπ (f := g.hom) c.π c.condition) :=
    IsColimit.ofIsoColimit hc (Cofork.ext (Iso.refl _))
  exact IsFinitelyPresentedFunctor.of_isColimit_cokernelCofork
    (isColimitRestrictedPreadditiveYoneda hP g hc')
    (isFinitelyGeneratedFunctor_preadditiveYoneda_obj _)
    (isFinitelyPresentedFunctor_preadditiveYoneda_obj _)

/-- If the full subcategory of {lean}`P` has finite biproducts, every finitely presented functor on
{lean}`P` is $`(-, X)|_P` for a {lean}`P`-presented object $`X`: the cokernel of $`(-, f)` is
$`(-, X)|_P` for $`X` the cokernel of $`f`. -/
theorem exists_iso_restrictedPreadditiveYoneda_obj [HasFiniteBiproducts P.FullSubcategory]
    (hP : P ≤ isProjective C) {F : P.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{v}}
    (hF : IsFinitelyPresentedFunctor F) :
    ∃ X, P.presented X ∧ Nonempty (P.restrictedPreadditiveYoneda.obj X ≅ F) := by
  obtain ⟨A, B, f, p, h, hp, hS⟩ := (isFinitelyPresentedFunctor_iff_exists_single _).1 hF
  have hX := isColimitRestrictedPreadditiveYoneda hP f (w := cokernel.condition f.hom)
    (cokernelIsCokernel f.hom)
  have hf : MorphismProperty.ofObjectProperty P P f.hom := ⟨A.property, B.property⟩
  exact ⟨cokernel f.hom, (MorphismProperty.cokernels.of_isColimit f.hom _ (cokernelIsCokernel f.hom)
    hf :), ⟨hX.coconePointUniqueUpToIso hS.gIsCokernel⟩⟩

variable (P) in
/-- The functor $`X \mapsto (-, X)|_P` from a full subcategory {lean}`Q` of {lean}`P`-presented
objects to $`\operatorname{mod}(P)`. It is exposed so that
{forward}`restrictedPreadditiveYonedaToMod_map_hom` has homogeneous types. -/
@[expose] def restrictedPreadditiveYonedaToMod (hP : P ≤ isProjective C) {Q : ObjectProperty C}
    (hQ : Q ≤ P.presented) :
    Q.FullSubcategory ⥤ (isFinitelyPresentedFunctor P.FullSubcategory).FullSubcategory :=
  ObjectProperty.lift _ (Q.ι ⋙ P.restrictedPreadditiveYoneda) fun X ↦
    isFinitelyPresentedFunctor_restrictedPreadditiveYoneda_obj hP (hQ _ X.property)

/-- The functor {name}`restrictedPreadditiveYonedaToMod` sends {lean}`X` to $`(-, X)|_P`. -/
@[simp]
theorem restrictedPreadditiveYonedaToMod_obj_obj (hP : P ≤ isProjective C) {Q : ObjectProperty C}
    (hQ : Q ≤ P.presented) (X : Q.FullSubcategory) :
    ((P.restrictedPreadditiveYonedaToMod hP hQ).obj X).obj =
      P.restrictedPreadditiveYoneda.obj X.obj :=
  rfl

/-- The functor {name}`restrictedPreadditiveYonedaToMod` sends {lean}`f` to $`(-, f)|_P`. -/
@[simp]
theorem restrictedPreadditiveYonedaToMod_map_hom (hP : P ≤ isProjective C) {Q : ObjectProperty C}
    (hQ : Q ≤ P.presented) {X Y : Q.FullSubcategory} (f : X ⟶ Y) :
    ((P.restrictedPreadditiveYonedaToMod hP hQ).map f).hom =
      P.restrictedPreadditiveYoneda.map f.hom :=
  rfl

instance (hP : P ≤ isProjective C) {Q : ObjectProperty C} (hQ : Q ≤ P.presented) :
    (P.restrictedPreadditiveYonedaToMod hP hQ).Faithful where
  map_injective {X Y f g} h := by
    refine ObjectProperty.hom_ext _ ((bijective_restrictedPreadditiveYoneda_map hP
      (hQ _ X.property) Y.obj).1 ?_)
    simpa using congr($(h).hom)

instance (hP : P ≤ isProjective C) {Q : ObjectProperty C} (hQ : Q ≤ P.presented) :
    (P.restrictedPreadditiveYonedaToMod hP hQ).Full where
  map_surjective {X Y} θ := by
    obtain ⟨g, hg⟩ := (bijective_restrictedPreadditiveYoneda_map hP
      (hQ _ X.property) Y.obj).2 θ.hom
    exact ⟨Q.homMk g, ObjectProperty.hom_ext _ (by simpa using hg)⟩

/-- If the full subcategory of {lean}`P` has finite biproducts, the essential image of
$`X \mapsto (-, X)|_P` is all of $`\operatorname{mod}(P)`. -/
theorem essSurj_restrictedPreadditiveYonedaToMod [HasFiniteBiproducts P.FullSubcategory]
    (hP : P ≤ isProjective C) {Q : ObjectProperty C}
    (hQ : Q = P.presented) : (P.restrictedPreadditiveYonedaToMod hP hQ.le).EssSurj where
  mem_essImage F := by
    obtain ⟨X, hX, ⟨e⟩⟩ := exists_iso_restrictedPreadditiveYoneda_obj hP F.property
    exact ⟨⟨X, hQ ▸ hX⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

/-- *The Yoneda description of $`\operatorname{mod}(P)`.* For a full subcategory {lean}`P` of
projective objects of an abelian category, with finite biproducts, the functor
$`X \mapsto (-, X)|_P` is an equivalence from the objects with a presentation by objects of
{lean}`P`, given here as a property {lean}`Q` equal to {lean}`P.presented`, to the finitely
presented functors on {lean}`P`. -/
noncomputable def equivalenceMod [HasFiniteBiproducts P.FullSubcategory]
    (hP : P ≤ isProjective C) {Q : ObjectProperty C}
    (hQ : Q = P.presented) :
    Q.FullSubcategory ≌ (isFinitelyPresentedFunctor P.FullSubcategory).FullSubcategory :=
  have := essSurj_restrictedPreadditiveYonedaToMod hP hQ
  have : (P.restrictedPreadditiveYonedaToMod hP hQ.le).IsEquivalence := { }
  (P.restrictedPreadditiveYonedaToMod hP hQ.le).asEquivalence

/-- The functor of {name}`equivalenceMod` is $`X \mapsto (-, X)|_P`. -/
noncomputable def equivalenceModCompιIso [HasFiniteBiproducts P.FullSubcategory]
    (hP : P ≤ isProjective C) {Q : ObjectProperty C}
    (hQ : Q = P.presented) :
    (equivalenceMod hP hQ).functor ⋙ (isFinitelyPresentedFunctor _).ι ≅
      Q.ι ⋙ P.restrictedPreadditiveYoneda :=
  Iso.refl _

/-- If {lean}`P` consists of projective objects, its full subcategory has finite biproducts, and
every object of the abelian category {lean}`C` is a quotient of an object of {lean}`P`, then
$`X \mapsto (-, X)|_P` is an equivalence from {lean}`C` to the finitely presented functors on
{lean}`P`. -/
noncomputable def equivalenceModOfExistsEpi [HasFiniteBiproducts P.FullSubcategory]
    (hP : P ≤ isProjective C)
    (hgen : ∀ X : C, ∃ (Q : C) (π : Q ⟶ X), P Q ∧ Epi π) :
    C ≌ (isFinitelyPresentedFunctor P.FullSubcategory).FullSubcategory :=
  (topEquivalence C).symm.trans (equivalenceMod hP (presented_eq_top hgen).symm)

/-- The functor of {name}`equivalenceModOfExistsEpi` is $`X \mapsto (-, X)|_P`. -/
noncomputable def equivalenceModOfExistsEpiCompιIso [HasFiniteBiproducts P.FullSubcategory]
    (hP : P ≤ isProjective C)
    (hgen : ∀ X : C, ∃ (Q : C) (π : Q ⟶ X), P Q ∧ Epi π) :
    (equivalenceModOfExistsEpi hP hgen).functor ⋙ (isFinitelyPresentedFunctor _).ι ≅
      P.restrictedPreadditiveYoneda :=
  Iso.refl _

end ObjectProperty

end CategoryTheory

namespace TauCeti

variable (C : Type u) [Category.{v} C] [Abelian C] [EnoughProjectives C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An abelian category with enough projectives is equivalent to
$`\operatorname{mod}(\operatorname{proj}(C))`, the finitely presented functors on its full
subcategory of projective objects, by $`X \mapsto (-, X)|_{\operatorname{proj}(C)}`. -/
noncomputable def equivalenceModProjectives :
    C ≌ (isFinitelyPresentedFunctor (isProjective C).FullSubcategory).FullSubcategory :=
  ObjectProperty.equivalenceModOfExistsEpi le_rfl fun X ↦
    ⟨Projective.over X, Projective.π X, Projective.projective_over X, Projective.π_epi X⟩

/-- The functor of {name}`equivalenceModProjectives` is
$`X \mapsto (-, X)|_{\operatorname{proj}(C)}`. -/
noncomputable def equivalenceModProjectivesCompιIso :
    (equivalenceModProjectives C).functor ⋙ (isFinitelyPresentedFunctor _).ι ≅
      (isProjective C).restrictedPreadditiveYoneda :=
  ObjectProperty.equivalenceModOfExistsEpiCompιIso _ _

end TauCeti
