/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.QConstruction.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# The Q-construction of exact equivalences

The Q-functors of conflation-exact functors ({name}`TauCeti.ExactStructure.QConstruction.map`)
respect identities and composition up to natural isomorphism. A natural isomorphism $`F \cong 𝟭 C`
induces a natural isomorphism from the Q-functor of $`F` to the identity
({forward}`TauCeti.ExactStructure.QConstruction.mapIdIso`), and a natural isomorphism
$`F \ggg G \cong H` induces one from the composite of the Q-functors of $`F` and $`G` to the
Q-functor of $`H` ({forward}`TauCeti.ExactStructure.QConstruction.mapCompIso`). Both have the
Q-isomorphisms of the given isomorphisms as components.

An exact equivalence $`h` between exact structures $`E` and $`E'` ({name}`TauCeti.ExactEquiv`)
therefore induces an equivalence $`Q(E) \simeq Q(E')` ({forward}`TauCeti.ExactEquiv.qEquivalence`)
whose functor and inverse are the Q-functors of the functor and the inverse of $`h`. For categories
in the same universes, the classifying spaces of $`Q(E)` and $`Q(E')` are then homotopy equivalent
by
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy")}`CategoryTheory.Equivalence.classifyingSpaceHomotopyEquiv`.

## Transport along exact equivalences

Exact equivalences $`e : E \simeq E_1` and $`f : E' \simeq E_1'` transport a conflation-exact
functor $`F` from $`E` to $`E'` to the conflation-exact functor
$`e^{-1} \ggg F \ggg f` from $`E_1` to $`E_1'`; its Q-functor is
{forward}`TauCeti.ExactEquiv.qMap` of $`e`, $`f` and $`hF` ({forward}`TauCeti.ExactEquiv.qMap`).
This is how Q-functors are computed on small exact models
({name (scope := "TauCeti.CategoryTheory.Exact.SmallModel")}`TauCeti.SmallExactModel`), through
their exact equivalences. Up to natural isomorphism, these Q-functors respect identities
({forward}`TauCeti.ExactEquiv.qMapIdIso`), natural isomorphisms of functors
({forward}`TauCeti.ExactEquiv.qMapNatIso`), composition ({forward}`TauCeti.ExactEquiv.qMapCompIso`)
and squares that commute up to a natural isomorphism ({forward}`TauCeti.ExactEquiv.qMapSquareIso`).

For two exact equivalences $`e : E \simeq E_1` and $`e' : E \simeq E_1'` out of the same exact
structure, the exact equivalence {name}`TauCeti.ExactEquiv.trans` of the inverse
{name}`TauCeti.ExactEquiv.symm` of $`e` with $`e'` compares their targets, and its Q-equivalence
$`Q(E_1) \simeq Q(E_1')` has, up to unfolding, the Q-functor {forward}`TauCeti.ExactEquiv.qMap` of
$`e`, $`e'` and {name}`TauCeti.ExactStructure.IsConflationExact.id` (the identity transported from
$`e` to $`e'`) as its functor. These transported identities satisfy the
identity law ({forward}`TauCeti.ExactEquiv.qMapIdIso`) and, through
{forward}`TauCeti.ExactEquiv.qMapCompIso` for identity functors, the cocycle law for three exact
equivalences, and they identify the Q-functors of a conflation-exact functor transported along
different exact equivalences ({forward}`TauCeti.ExactEquiv.qCompareQMapIso`). For two small exact
models in the same universe, the classifying spaces of their Q-constructions are therefore homotopy
equivalent.

Each of these natural isomorphisms, and the counit of {forward}`TauCeti.ExactEquiv.qEquivalence`,
has {tactic}`simp` lemmas computing its components at objects
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` as Q-morphisms of inflations.

## Main definitions

* {forward}`TauCeti.ExactStructure.QConstruction.mapIdIso` and
  {forward}`TauCeti.ExactStructure.QConstruction.mapCompIso`: the natural isomorphisms of Q-functors
  induced by natural isomorphisms $`F \cong 𝟭 C` and $`F \ggg G \cong H` of conflation-exact
  functors.
* {forward}`TauCeti.ExactEquiv.qEquivalence`: the equivalence $`Q(E) \simeq Q(E')` induced by an
  exact equivalence.
* {forward}`TauCeti.ExactEquiv.qMap`: the Q-functor of a conflation-exact functor transported along
  exact equivalences.

## References

* D. Quillen, _Higher algebraic K-theory: I_, Lecture Notes in Math. 341 (1973), §2.
* C. A. Weibel, _The K-book_, Grad. Stud. Math. 145 (2013), Chapter IV, Definition 6.3.1 and the
  surrounding remark, p. IV.55.
-/

public section

open CategoryTheory Limits

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

namespace TauCeti

variable {C : Type u₁} {D : Type u₂} {K : Type u₃}
  [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  [Category.{v₃} K] [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]

namespace ExactStructure.QConstruction

variable {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}

section MapIdIso

variable {F : C ⥤ C} [F.Additive] (hF : E.IsConflationExact E F) (α : F ≅ 𝟭 C)

/-- *Q-identities.* A natural isomorphism $`\alpha : F \cong 𝟭 C` from a conflation-exact
endofunctor induces a natural isomorphism from the Q-functor of {lean}`F` to the identity, whose
component at $`X` is the Q-isomorphism
{name (full := TauCeti.ExactStructure.QConstruction.ofIso)}`ofIso` of the component {lean}`α.app` at
$`X`. -/
noncomputable def mapIdIso : map hF ≅ 𝟭 E.QConstruction :=
  mkNatIso (fun X => ofIso (α.app X))
    -- Each square is first proved between the objects `mk E (F.obj X)` and `mk E X`, to which
    -- those of `map hF` and `𝟭 E.QConstruction` reduce only by unfolding.
    (fun X Y i hi => by
      have h : ofInflation (F.map i) (hF.map_isInflation hi) ≫ (ofIso (α.app Y)).hom =
          (ofIso (α.app X)).hom ≫ ofInflation ((𝟭 C).map i) hi := by
        simp only [ofIso_hom, Iso.app_hom, ← ofInflation_comp, NatTrans.naturality]
      rw [map_map_ofInflation]
      exact h)
    fun X Y p hp => by
      have h : ofDeflation (F.map p) (hF.map_isDeflation hp) ≫ (ofIso (α.app X)).hom =
          (ofIso (α.app Y)).hom ≫ ofDeflation ((𝟭 C).map p) hp := by
        simp only [← ofDeflation_inv, Iso.app_inv, ← ofDeflation_comp, NatTrans.naturality]
      rw [map_map_ofDeflation]
      exact h

/-- The component of {lean}`mapIdIso hF α` at {lean}`mk E X` is the Q-morphism of the inflation
{lean}`α.hom.app X`. -/
@[simp]
theorem mapIdIso_hom_app_mk (X : C) :
    (mapIdIso hF α).hom.app (mk E X) = ofInflation (α.hom.app X) (E.inflations.of_isIso _) :=
  ofIso_hom _

/-- The inverse component of {lean}`mapIdIso hF α` at {lean}`mk E X` is the Q-morphism of the
inflation {lean}`α.inv.app X`. -/
@[simp]
theorem mapIdIso_inv_app_mk (X : C) :
    (mapIdIso hF α).inv.app (mk E X) = ofInflation (α.inv.app X) (E.inflations.of_isIso _) :=
  ofIso_inv _

end MapIdIso

section MapCompIso

variable {F : C ⥤ D} {G : D ⥤ K} {H : C ⥤ K} [F.Additive] [G.Additive] [H.Additive]
  (hF : E.IsConflationExact E' F) (hG : E'.IsConflationExact E'' G)
  (hH : E.IsConflationExact E'' H) (α : F ⋙ G ≅ H)

/-- *Q-triangles.* A natural isomorphism {lean}`α : F ⋙ G ≅ H` of conflation-exact functors induces
a natural isomorphism from the composite of the Q-functors of {lean}`F` and {lean}`G` to the
Q-functor of {lean}`H`, whose component at $`X` is the Q-isomorphism
{name (full := TauCeti.ExactStructure.QConstruction.ofIso)}`ofIso` of the component {lean}`α.app` at
$`X`. -/
noncomputable def mapCompIso : map hF ⋙ map hG ≅ map hH :=
  mkNatIso (fun X => ofIso (α.app X))
    -- As for `mapIdIso`, each square is first proved between the objects to which those of the
    -- two functors reduce by unfolding; the objects of the composite are normalised first, so
    -- that the outer Q-functor applies to a Q-morphism between objects of the form `mk`.
    (fun X Y i hi => by
      have h : ofInflation ((F ⋙ G).map i) ((hF.comp hG).map_isInflation hi) ≫
          (ofIso (α.app Y)).hom =
            (ofIso (α.app X)).hom ≫ ofInflation (H.map i) (hH.map_isInflation hi) := by
        simp only [ofIso_hom, Iso.app_hom, ← ofInflation_comp, NatTrans.naturality]
      dsimp only [Functor.comp_obj, Functor.comp_map, map_obj_mk]
      rw [map_map_ofInflation, map_map_ofInflation, map_map_ofInflation]
      exact h)
    fun X Y p hp => by
      have h : ofDeflation ((F ⋙ G).map p) ((hF.comp hG).map_isDeflation hp) ≫
          (ofIso (α.app X)).hom =
            (ofIso (α.app Y)).hom ≫ ofDeflation (H.map p) (hH.map_isDeflation hp) := by
        simp only [← ofDeflation_inv, Iso.app_inv, ← ofDeflation_comp, NatTrans.naturality]
      dsimp only [Functor.comp_obj, Functor.comp_map, map_obj_mk]
      rw [map_map_ofDeflation, map_map_ofDeflation, map_map_ofDeflation]
      exact h

/-- The component of {lean}`mapCompIso hF hG hH α` at {lean}`mk E X` is the Q-morphism of the
inflation {lean}`α.hom.app X`. -/
@[simp]
theorem mapCompIso_hom_app_mk (X : C) :
    (mapCompIso hF hG hH α).hom.app (mk E X) =
      ofInflation (α.hom.app X) (E''.inflations.of_isIso _) :=
  ofIso_hom _

/-- The inverse component of {lean}`mapCompIso hF hG hH α` at {lean}`mk E X` is the Q-morphism of
the inflation {lean}`α.inv.app X`. -/
@[simp]
theorem mapCompIso_inv_app_mk (X : C) :
    (mapCompIso hF hG hH α).inv.app (mk E X) =
      ofInflation (α.inv.app X) (E''.inflations.of_isIso _) :=
  ofIso_inv _

end MapCompIso

end ExactStructure.QConstruction

namespace ExactEquiv

open ExactStructure

section QEquivalence

variable {E : ExactStructure C} {E' : ExactStructure D}

/-- *The Q-equivalence of an exact equivalence.* An exact equivalence {lean}`h` induces an
equivalence $`Q(E) \simeq Q(E')` whose functor and inverse are the Q-functors of the functor and the
inverse of {lean}`h`. Its counit has the Q-isomorphisms of the counit of {lean}`h` as components
({forward}`TauCeti.ExactEquiv.qEquivalence_counit_app_mk`), and so does its unit with the unit of
{lean}`h`, up to the adjustment that {name}`CategoryTheory.Equivalence.mk` makes to obtain the
triangle identities. -/
@[expose, simps! functor inverse]
noncomputable def qEquivalence (h : ExactEquiv E E') : E.QConstruction ≌ E'.QConstruction :=
  .mk (QConstruction.map h.isConflationExact) (QConstruction.map h.inverse_isConflationExact)
    ((QConstruction.mapIdIso (h.isConflationExact.comp h.inverse_isConflationExact)
        h.equiv.unitIso.symm).symm ≪≫
      (QConstruction.mapCompIso h.isConflationExact h.inverse_isConflationExact
        (h.isConflationExact.comp h.inverse_isConflationExact) (Iso.refl _)).symm)
    (QConstruction.mapCompIso h.inverse_isConflationExact h.isConflationExact
        (h.inverse_isConflationExact.comp h.isConflationExact) (Iso.refl _) ≪≫
      QConstruction.mapIdIso (h.inverse_isConflationExact.comp h.isConflationExact)
        h.equiv.counitIso)

/-- The component of the counit of {lean}`h.qEquivalence` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the counit of
{lean}`h` at {lean}`X`. -/
@[simp]
theorem qEquivalence_counit_app_mk (h : ExactEquiv E E') (X : D) :
    h.qEquivalence.counit.app (QConstruction.mk E' X) =
      QConstruction.ofInflation (h.equiv.counit.app X) (E'.inflations.of_isIso _) := by
  simp [qEquivalence, Equivalence.mk.eq_1]

/-- The component of the inverse of the counit of {lean}`h.qEquivalence` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the inverse
of the counit of {lean}`h` at {lean}`X`. -/
@[simp]
theorem qEquivalence_counitInv_app_mk (h : ExactEquiv E E') (X : D) :
    h.qEquivalence.counitInv.app (QConstruction.mk E' X) =
      QConstruction.ofInflation (h.equiv.counitInv.app X) (E'.inflations.of_isIso _) := by
  simp [qEquivalence, Equivalence.mk.eq_1]

end QEquivalence

section Transport

variable {C₁ : Type u₄} {D₁ : Type u₅} {K₁ : Type u₆}
  [Category.{v₄} C₁] [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
  [Category.{v₅} D₁] [Preadditive D₁] [HasZeroObject D₁] [HasBinaryBiproducts D₁]
  [Category.{v₆} K₁] [Preadditive K₁] [HasZeroObject K₁] [HasBinaryBiproducts K₁]
  {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}
  {E₁ : ExactStructure C₁} {E₁' : ExactStructure D₁} {E₁'' : ExactStructure K₁}
  {F G : C ⥤ D} {H : D ⥤ K} [F.Additive] [G.Additive] [H.Additive]

/-- *The Q-functor transported along exact equivalences.* For exact equivalences $`e : E \simeq E_1`
and $`f : E' \simeq E_1'` and a conflation-exact functor {lean}`F` from {lean}`E` to {lean}`E'`, the
Q-functor $`Q(E_1) \to Q(E_1')` of the conflation-exact functor
{lean}`e.equiv.inverse ⋙ F ⋙ f.equiv.functor`. -/
@[expose] noncomputable def qMap (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) : E₁.QConstruction ⥤ E₁'.QConstruction :=
  QConstruction.map (e.isConflationExact_conj f hF)

/-- The transported Q-functor {lean}`e.qMap f hF` sends
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` to {name}`mk` of the image of
{lean}`X` under the transported functor. -/
@[simp]
theorem qMap_obj_mk (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (X : C₁) :
    (e.qMap f hF).obj (QConstruction.mk E₁ X) =
      QConstruction.mk E₁' (f.equiv.functor.obj (F.obj (e.equiv.inverse.obj X))) := by
  simp [qMap]

/-- The transported Q-functor {lean}`e.qMap f hF` sends the Q-morphism of an inflation {lean}`i` to
the Q-morphism of the image of {lean}`i` under the transported functor. -/
@[simp]
theorem qMap_map_ofInflation (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) {X Y : C₁} (i : X ⟶ Y) (hi : E₁.IsInflation i) :
    (e.qMap f hF).map (QConstruction.ofInflation i hi) =
      QConstruction.ofInflation (f.equiv.functor.map (F.map (e.equiv.inverse.map i)))
        ((e.isConflationExact_conj f hF).map_isInflation hi) :=
  QConstruction.map_map_ofInflation _ i hi

/-- The transported Q-functor {lean}`e.qMap f hF` sends the reversed Q-morphism of a deflation
{lean}`p` to that of the image of {lean}`p` under the transported functor. -/
@[simp]
theorem qMap_map_ofDeflation (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) {X Y : C₁} (p : X ⟶ Y) (hp : E₁.IsDeflation p) :
    (e.qMap f hF).map (QConstruction.ofDeflation p hp) =
      QConstruction.ofDeflation (f.equiv.functor.map (F.map (e.equiv.inverse.map p)))
        ((e.isConflationExact_conj f hF).map_isDeflation hp) :=
  QConstruction.map_map_ofDeflation _ p hp

/-- *The identity law.* The Q-functor of the identity transported along an exact equivalence
{lean}`e` and itself is isomorphic to the identity functor, through the counit of {lean}`e`. -/
noncomputable def qMapIdIso (e : ExactEquiv E E₁) :
    e.qMap e (IsConflationExact.id (E := E)) ≅ 𝟭 E₁.QConstruction :=
  QConstruction.mapIdIso (e.isConflationExact_conj e IsConflationExact.id) e.equiv.counitIso

/-- The component of {lean}`qMapIdIso e` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the counit of
{lean}`e` at {lean}`X`. -/
@[simp]
theorem qMapIdIso_hom_app_mk (e : ExactEquiv E E₁) (X : C₁) :
    e.qMapIdIso.hom.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation (e.equiv.counit.app X) (E₁.inflations.of_isIso _) :=
  QConstruction.mapIdIso_hom_app_mk _ _ X

/-- The inverse component of {lean}`qMapIdIso e` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the inverse
of the counit of {lean}`e` at {lean}`X`. -/
@[simp]
theorem qMapIdIso_inv_app_mk (e : ExactEquiv E E₁) (X : C₁) :
    e.qMapIdIso.inv.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation (e.equiv.counitInv.app X) (E₁.inflations.of_isIso _) :=
  QConstruction.mapIdIso_inv_app_mk _ _ X

/-- A natural isomorphism $`\alpha : F \cong G` of conflation-exact functors induces a natural
isomorphism between their transported Q-functors. -/
noncomputable def qMapNatIso (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G) :
    e.qMap f hF ≅ e.qMap f hG :=
  QConstruction.mapNatIso (e.isConflationExact_conj f hF) (e.isConflationExact_conj f hG)
    (Functor.isoWhiskerLeft e.equiv.inverse (Functor.isoWhiskerRight α f.equiv.functor))

/-- The component of {lean}`qMapNatIso e f hF hG α` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the image
under {lean}`f` of {lean}`α` at the image of {lean}`X` under the inverse of {lean}`e`. -/
@[simp]
theorem qMapNatIso_hom_app_mk (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G) (X : C₁) :
    (qMapNatIso e f hF hG α).hom.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation (f.equiv.functor.map (α.hom.app (e.equiv.inverse.obj X)))
        (E₁'.inflations.of_isIso _) :=
  QConstruction.mapNatIso_hom_app_mk _ _ _ X

/-- The inverse component of {lean}`qMapNatIso e f hF hG α` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the image
under {lean}`f` of the inverse of {lean}`α` at the image of {lean}`X` under the inverse of
{lean}`e`. -/
@[simp]
theorem qMapNatIso_inv_app_mk (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (hF : E.IsConflationExact E' F) (hG : E.IsConflationExact E' G) (α : F ≅ G) (X : C₁) :
    (qMapNatIso e f hF hG α).inv.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation (f.equiv.functor.map (α.inv.app (e.equiv.inverse.obj X)))
        (E₁'.inflations.of_isIso _) :=
  QConstruction.mapNatIso_inv_app_mk _ _ _ X

/-- *Composition.* The transported Q-functors of two composable conflation-exact functors
compose, up to the natural isomorphism given by the unit of the middle exact equivalence, to the
transported Q-functor of the composite. -/
noncomputable def qMapCompIso (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H) :
    e.qMap f hF ⋙ f.qMap g hH ≅ e.qMap g (hF.comp hH) :=
  QConstruction.mapCompIso (e.isConflationExact_conj f hF) (f.isConflationExact_conj g hH)
    (e.isConflationExact_conj g (hF.comp hH))
    (Functor.isoWhiskerLeft (e.equiv.inverse ⋙ F)
      (Functor.isoWhiskerRight f.equiv.unitIso.symm (H ⋙ g.equiv.functor)))

/-- The component of {lean}`qMapCompIso e f g hF hH` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the image of
the inverse of the unit of {lean}`f`. -/
@[simp]
theorem qMapCompIso_hom_app_mk (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H)
    (X : C₁) :
    (qMapCompIso e f g hF hH).hom.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation
        (g.equiv.functor.map (H.map (f.equiv.unitInv.app (F.obj (e.equiv.inverse.obj X)))))
        (E₁''.inflations.of_isIso _) :=
  QConstruction.mapCompIso_hom_app_mk _ _ _ _ X

/-- The inverse component of {lean}`qMapCompIso e f g hF hH` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the Q-morphism of the image of
the unit of {lean}`f`. -/
@[simp]
theorem qMapCompIso_inv_app_mk (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F) (hH : E'.IsConflationExact E'' H)
    (X : C₁) :
    (qMapCompIso e f g hF hH).inv.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation
        (g.equiv.functor.map (H.map (f.equiv.unit.app (F.obj (e.equiv.inverse.obj X)))))
        (E₁''.inflations.of_isIso _) :=
  QConstruction.mapCompIso_inv_app_mk _ _ _ _ X

section Square

variable {D' : Type*} {D₁' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D']
  [HasBinaryBiproducts D'] [Category D₁'] [Preadditive D₁'] [HasZeroObject D₁']
  [HasBinaryBiproducts D₁'] {E₃ : ExactStructure D'} {E₃' : ExactStructure D₁'} {F' : C ⥤ D'}
  {H' : D' ⥤ K} [F'.Additive] [H'.Additive]

/-- *Q-squares.* A square of conflation-exact functors that commutes up to a natural isomorphism
{lean}`α : F ⋙ H ≅ F' ⋙ H'` induces a square of transported Q-functors that commutes up to a natural
isomorphism: the composite of {name}`qMapCompIso`, {name}`qMapNatIso` for {lean}`α` and the inverse
of {name}`qMapCompIso`. -/
noncomputable def qMapSquareIso (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (f' : ExactEquiv E₃ E₃') (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F)
    (hH : E'.IsConflationExact E'' H) (hF' : E.IsConflationExact E₃ F')
    (hH' : E₃.IsConflationExact E'' H') (α : F ⋙ H ≅ F' ⋙ H') :
    e.qMap f hF ⋙ f.qMap g hH ≅ e.qMap f' hF' ⋙ f'.qMap g hH' :=
  qMapCompIso e f g hF hH ≪≫ qMapNatIso e g (hF.comp hH) (hF'.comp hH') α ≪≫
    (qMapCompIso e f' g hF' hH').symm

/-- The component of {lean}`qMapSquareIso e f f' g hF hH hF' hH' α` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the composite of the components
of its three factors: the Q-morphisms of the images under {lean}`g` of the inverse of the unit of
{lean}`f`, of {lean}`α`, and of the unit of {lean}`f'`. -/
@[simp]
theorem qMapSquareIso_hom_app_mk (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (f' : ExactEquiv E₃ E₃') (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F)
    (hH : E'.IsConflationExact E'' H) (hF' : E.IsConflationExact E₃ F')
    (hH' : E₃.IsConflationExact E'' H') (α : F ⋙ H ≅ F' ⋙ H') (X : C₁) :
    (qMapSquareIso e f f' g hF hH hF' hH' α).hom.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation
          (g.equiv.functor.map (H.map (f.equiv.unitInv.app (F.obj (e.equiv.inverse.obj X)))))
          (E₁''.inflations.of_isIso _) ≫
        QConstruction.ofInflation (g.equiv.functor.map (α.hom.app (e.equiv.inverse.obj X)))
          (E₁''.inflations.of_isIso _) ≫
        QConstruction.ofInflation
          (g.equiv.functor.map (H'.map (f'.equiv.unit.app (F'.obj (e.equiv.inverse.obj X)))))
          (E₁''.inflations.of_isIso _) :=
  congrArg₂ (· ≫ ·) (qMapCompIso_hom_app_mk e f g hF hH X)
    (congrArg₂ (· ≫ ·) (qMapNatIso_hom_app_mk e g (hF.comp hH) (hF'.comp hH') α X)
      (qMapCompIso_inv_app_mk e f' g hF' hH' X))

/-- The inverse component of {lean}`qMapSquareIso e f f' g hF hH hF' hH' α` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the composite of the
Q-morphisms of the images under {lean}`g` of the inverse of the unit of {lean}`f'`, of the inverse
of {lean}`α`, and of the unit of {lean}`f`. -/
@[simp]
theorem qMapSquareIso_inv_app_mk (e : ExactEquiv E E₁) (f : ExactEquiv E' E₁')
    (f' : ExactEquiv E₃ E₃') (g : ExactEquiv E'' E₁'') (hF : E.IsConflationExact E' F)
    (hH : E'.IsConflationExact E'' H) (hF' : E.IsConflationExact E₃ F')
    (hH' : E₃.IsConflationExact E'' H') (α : F ⋙ H ≅ F' ⋙ H') (X : C₁) :
    (qMapSquareIso e f f' g hF hH hF' hH' α).inv.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation
          (g.equiv.functor.map (H'.map (f'.equiv.unitInv.app (F'.obj (e.equiv.inverse.obj X)))))
          (E₁''.inflations.of_isIso _) ≫
        QConstruction.ofInflation (g.equiv.functor.map (α.inv.app (e.equiv.inverse.obj X)))
          (E₁''.inflations.of_isIso _) ≫
        QConstruction.ofInflation
          (g.equiv.functor.map (H.map (f.equiv.unit.app (F.obj (e.equiv.inverse.obj X)))))
          (E₁''.inflations.of_isIso _) :=
  (congrArg₂ (· ≫ ·)
    (congrArg₂ (· ≫ ·) (qMapCompIso_hom_app_mk e f' g hF' hH' X)
      (qMapNatIso_inv_app_mk e g (hF.comp hH) (hF'.comp hH') α X))
    (qMapCompIso_inv_app_mk e f g hF hH X)).trans (Category.assoc _ _ _)

end Square

section Compare

variable {C₂ : Type*} {D₂ : Type*} [Category C₂] [Preadditive C₂] [HasZeroObject C₂]
  [HasBinaryBiproducts C₂] [Category D₂] [Preadditive D₂] [HasZeroObject D₂]
  [HasBinaryBiproducts D₂] {E₂ : ExactStructure C₂} {E₂' : ExactStructure D₂}

/-- *The comparisons identify the transported Q-functors.* Changing the exact equivalences {lean}`e`
out of {lean}`E` and {lean}`f` out of {lean}`E'` to {lean}`e'` and {lean}`f'` conjugates the
transported Q-functor {lean}`e.qMap f hF` into {lean}`e'.qMap f' hF` by the transported identities
{lean}`e.qMap e' IsConflationExact.id` and {lean}`f.qMap f' IsConflationExact.id`, up to natural
isomorphism. Both composites are compared with {lean}`e.qMap f' hF` by {name}`qMapCompIso`. -/
noncomputable def qCompareQMapIso (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂)
    (f : ExactEquiv E' E₁') (f' : ExactEquiv E' E₂') (hF : E.IsConflationExact E' F) :
    e.qMap e' IsConflationExact.id ⋙ e'.qMap f' hF ≅
      e.qMap f hF ⋙ f.qMap f' (IsConflationExact.id (E := E')) :=
  qMapCompIso e e' f' IsConflationExact.id hF ≪≫
    (qMapCompIso e f f' hF IsConflationExact.id).symm

/-- The component of {lean}`qCompareQMapIso e e' f f' hF` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the composite of the
Q-morphisms of the images under {lean}`f'` of the image under {lean}`F` of the inverse of the unit
of {lean}`e'`, and of the unit of {lean}`f`. -/
@[simp]
theorem qCompareQMapIso_hom_app_mk (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂)
    (f : ExactEquiv E' E₁') (f' : ExactEquiv E' E₂') (hF : E.IsConflationExact E' F) (X : C₁) :
    (qCompareQMapIso e e' f f' hF).hom.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation
          (f'.equiv.functor.map (F.map (e'.equiv.unitInv.app (e.equiv.inverse.obj X))))
          (E₂'.inflations.of_isIso _) ≫
        QConstruction.ofInflation
          (f'.equiv.functor.map (f.equiv.unit.app (F.obj (e.equiv.inverse.obj X))))
          (E₂'.inflations.of_isIso _) :=
  congrArg₂ (· ≫ ·) (qMapCompIso_hom_app_mk e e' f' IsConflationExact.id hF X)
    (qMapCompIso_inv_app_mk e f f' hF IsConflationExact.id X)

/-- The inverse component of {lean}`qCompareQMapIso e e' f f' hF` at
{name (full := TauCeti.ExactStructure.QConstruction.mk)}`mk` $`X` is the composite of the
Q-morphisms of the images under {lean}`f'` of the inverse of the unit of {lean}`f`, and of the image
under {lean}`F` of the unit of {lean}`e'`. -/
@[simp]
theorem qCompareQMapIso_inv_app_mk (e : ExactEquiv E E₁) (e' : ExactEquiv E E₂)
    (f : ExactEquiv E' E₁') (f' : ExactEquiv E' E₂') (hF : E.IsConflationExact E' F) (X : C₁) :
    (qCompareQMapIso e e' f f' hF).inv.app (QConstruction.mk E₁ X) =
      QConstruction.ofInflation
          (f'.equiv.functor.map (f.equiv.unitInv.app (F.obj (e.equiv.inverse.obj X))))
          (E₂'.inflations.of_isIso _) ≫
        QConstruction.ofInflation
          (f'.equiv.functor.map (F.map (e'.equiv.unit.app (e.equiv.inverse.obj X))))
          (E₂'.inflations.of_isIso _) :=
  congrArg₂ (· ≫ ·) (qMapCompIso_hom_app_mk e f f' hF IsConflationExact.id X)
    (qMapCompIso_inv_app_mk e e' f' IsConflationExact.id hF X)

end Compare

end Transport

end ExactEquiv

end TauCeti
