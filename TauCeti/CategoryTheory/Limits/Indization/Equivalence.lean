/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import scripts.DocRoles

set_option doc.verso true

/-!
# Ind-objects along an equivalence that enlarges the universe of morphisms

The ind-category $`\operatorname{Ind} C` of a category $`C` with morphisms in {forward_lean}`Type v`
consists of the presheaves $`C^{\mathrm{op}} \to \operatorname{Type} v` that are colimits of
representable presheaves indexed by small filtered categories in {forward_lean}`Type v`. An
equivalence $`e : C \simeq C'` with a category $`C'` whose morphisms lie in the larger universe
{forward_lean}`Type (max v w)` induces a functor
$`\operatorname{Ind} C \to \operatorname{Ind} C'`, {forward}`CategoryTheory.Equivalence.mapInd` of
$`e`: a presheaf on $`C` is precomposed with {name}`CategoryTheory.Equivalence.inverse` of $`e`
and its values are lifted to {forward_lean}`Type (max v w)`
({forward}`CategoryTheory.Equivalence.mapIndCompInclusionIso`). A
presentation of an ind-object of $`C` over a filtered category $`I` in {forward_lean}`Type v`
becomes a presentation over {name}`CategoryTheory.AsSmall` of $`I`, so the result is again an
ind-object.

The main application is to the identity-on-objects equivalence
$`\operatorname{ULiftHom}_{w}(C) \simeq \operatorname{ULiftHom}_{\max(w, w')}(C)`: ind-objects
indexed in one universe embed among ind-objects indexed in a larger universe. The functor
{forward}`CategoryTheory.Equivalence.mapInd` of $`e` is fully faithful
({forward}`CategoryTheory.Equivalence.fullyFaithfulMapInd`), sends the ind-object represented by
$`X` to the one represented by the image of $`X` under the functor
{name}`CategoryTheory.Equivalence.functor` of $`e`
({forward}`CategoryTheory.Equivalence.yonedaCompMapIndIso`), and preserves colimits indexed by small
filtered categories in {forward_lean}`Type v`. It is not essentially surjective in general, since
$`\operatorname{Ind} C'` also contains filtered colimits indexed in the larger universe.

## Main definitions

* {forward}`CategoryTheory.Equivalence.mapInd` $`e`: the functor
  $`\operatorname{Ind} C \to \operatorname{Ind} C'` induced by $`e : C \simeq C'`.
* {forward}`CategoryTheory.Equivalence.mapIndCompInclusionIso` $`e`: the underlying presheaf of
  the image of an ind-object $`X` under {forward}`CategoryTheory.Equivalence.mapInd` of $`e`.
* {forward}`CategoryTheory.Equivalence.yonedaCompCongrLeftULiftIso` $`e` and
  {forward}`CategoryTheory.Equivalence.isIndObject_congrLeft_ulift` $`e`: precomposing with
  {name}`CategoryTheory.Equivalence.inverse` of $`e` and lifting the values to
  {forward_lean}`Type (max v w)` preserves representable presheaves and ind-objects.
* {forward}`CategoryTheory.Equivalence.yonedaCompMapIndIso` $`e`: compatibility with representable
  ind-objects.
* {forward}`CategoryTheory.Equivalence.fullyFaithfulMapInd` $`e`:
  {forward}`CategoryTheory.Equivalence.mapInd` of $`e` is fully faithful.

## References

* M. Kashiwara and P. Schapira, _Categories and Sheaves_, §6.1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u u'

namespace CategoryTheory.Equivalence

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{max v w} C'] (e : C ≌ C')

/-- The functor on presheaves underlying {lean}`e.mapInd`: precomposition with {lean}`e.inverse`,
followed by lifting the values to the universe $`\max(v, w)`. -/
private abbrev presheafMap : (Cᵒᵖ ⥤ Type v) ⥤ (C'ᵒᵖ ⥤ Type (max v w)) :=
  e.op.congrLeft.functor ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w}

private def presheafMapFullyFaithful : (presheafMap e).FullyFaithful :=
  e.op.congrLeft.fullyFaithfulFunctor.comp (fullyFaithfulULiftFunctor.whiskeringRight _)

/-- Precomposing with {lean}`e.inverse` and lifting the values to {lean}`Type (max v w)` sends the
presheaf represented by $`X` to the presheaf represented by the image of $`X` under the functor
{name}`CategoryTheory.Equivalence.functor` of $`e`, naturally in $`X`, by the adjunction
{lean}`e.inverse ⊣ e.functor`. -/
def yonedaCompCongrLeftULiftIso :
    yoneda ⋙ e.op.congrLeft.functor ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w} ≅
      e.functor ⋙ yoneda :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun Y ↦ (Equiv.ulift.trans (e.symm.toAdjunction.homEquiv Y.unop X)).toIso)
      (fun {Y Y'} f ↦ by
        ext ⟨g⟩
        exact e.symm.toAdjunction.homEquiv_naturality_left f.unop g))
    (fun {X X'} f ↦ by
      ext Y ⟨g⟩
      exact e.symm.toAdjunction.homEquiv_naturality_right g f)

/-- An ind-object of {lean}`C` stays an ind-object of {lean}`C'` after precomposing with
{lean}`e.inverse` and lifting the values to {lean}`Type (max v w)`: a presentation over a filtered
category $`I` in {forward_lean}`Type v` becomes a presentation over {name}`CategoryTheory.AsSmall`
of $`I`. -/
theorem isIndObject_congrLeft_ulift {P : Cᵒᵖ ⥤ Type v} (hP : IsIndObject P) :
    IsIndObject ((e.op.congrLeft.functor ⋙
      (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w}).obj P) := by
  let Q := hP.presentation
  have hc : IsColimit ((presheafMap e).mapCocone Q.cocone) :=
    isColimitOfPreserves _ Q.coconeIsColimit
  let iso : (Q.F ⋙ yoneda) ⋙ presheafMap e ≅ (Q.F ⋙ e.functor) ⋙ yoneda :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Q.F (yonedaCompCongrLeftULiftIso e) ≪≫
      (Functor.associator _ _ _).symm
  have hc' := ((IsColimit.precomposeInvEquiv iso _).symm hc).whiskerEquivalence
    (AsSmall.equiv : Q.I ≌ AsSmall.{max v w} Q.I).symm
  exact ⟨⟨IndObjectPresentation.ofCocone (F := AsSmall.down ⋙ Q.F ⋙ e.functor) _ hc'⟩⟩

/-- The functor {lean}`Ind C ⥤ Ind C'` induced by an equivalence {lean}`e : C ≌ C'`, where the
morphisms of {lean}`C'` lie in the universe $`\max(v, w)`. The underlying presheaf of
the image of an ind-object $`X` under this functor is that of $`X` precomposed with
{lean}`e.inverse` and lifted to {lean}`Type (max v w)`
({forward}`CategoryTheory.Equivalence.mapIndCompInclusionIso`). -/
def mapInd : Ind C ⥤ Ind C' :=
  ObjectProperty.lift _ (Ind.inclusion C ⋙ presheafMap e)
      (fun X ↦ isIndObject_congrLeft_ulift e (Ind.isIndObject_inclusion_obj X)) ⋙
    (Ind.equivalence C').inverse

/-- The underlying presheaf of the image of an ind-object $`X` under {lean}`e.mapInd` is the
presheaf of $`X` precomposed with {lean}`e.inverse` and lifted to {lean}`Type (max v w)`. -/
def mapIndCompInclusionIso :
    e.mapInd ⋙ Ind.inclusion C' ≅
      Ind.inclusion C ⋙ e.op.congrLeft.functor ⋙
        (Functor.whiskeringRight _ _ _).obj uliftFunctor.{w} :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Ind.equivalence C').counitIso _ ≪≫ Functor.leftUnitor _) ≪≫
    ObjectProperty.liftCompιIso _ _ _

/-- The functor {lean}`e.mapInd` is fully faithful. -/
def fullyFaithfulMapInd : e.mapInd.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (G := Ind.inclusion C')
    ((Ind.inclusion.fullyFaithful.comp (presheafMapFullyFaithful e)).ofIso
      (mapIndCompInclusionIso e).symm)

instance : e.mapInd.Full := (fullyFaithfulMapInd e).full

instance : e.mapInd.Faithful := (fullyFaithfulMapInd e).faithful

/-- The functor {lean}`e.mapInd` sends the ind-object represented by $`X` to the ind-object
represented by the image of $`X` under the functor {name}`CategoryTheory.Equivalence.functor` of
$`e`, naturally in $`X`. -/
def yonedaCompMapIndIso : Ind.yoneda ⋙ e.mapInd ≅ e.functor ⋙ Ind.yoneda :=
  (Ind.inclusion.fullyFaithful.whiskeringRight C).preimageIso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ind.yoneda (mapIndCompInclusionIso e) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Ind.yonedaCompInclusion (presheafMap e) ≪≫
      yonedaCompCongrLeftULiftIso e ≪≫
      Functor.isoWhiskerLeft e.functor Ind.yonedaCompInclusion.symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The functor {lean}`e.mapInd` preserves colimits indexed by small filtered categories. -/
instance (J : Type v) [SmallCategory J] [IsFiltered J] : PreservesColimitsOfShape J e.mapInd := by
  have : PreservesColimitsOfShape J (e.mapInd ⋙ Ind.inclusion C') :=
    preservesColimitsOfShape_of_natIso (mapIndCompInclusionIso e).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves e.mapInd (Ind.inclusion C')

end CategoryTheory.Equivalence
