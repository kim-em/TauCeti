/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.HomGroupoid
public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Action

set_option doc.verso true

/-!
# Restriction of fibre isomorphisms along arrows of the site

Let $`b_G` be an $`A`-banding of a pseudofunctor $`G` from {name}`CategoryTheory.LocallyDiscrete`
$`C^{\mathrm{op}}` to {name}`CategoryTheory.Cat`, and $`f : V \to U` an arrow of $`C`. For a
strong transformation $`X : F \to G`, the restriction comparison
{forward}`BandedMorphism.restrictionIso` applied to $`f`, $`X` and $`x`, an isomorphism
$`G(f)(X_U(x)) \cong X_V(F(f)(x))`, is the inverse of the naturality isomorphism of $`X` along
$`f` at $`x`. It is compatible with modifications
({forward}`BandedMorphism.restrictionIso_hom_modification`,
{forward}`BandedMorphism.restrictionIso_modification`) and natural in $`x`
({forward}`BandedMorphism.restrictionIso_naturality`); along the identity it is assembled from the
unit isomorphisms of $`F` and $`G` ({forward}`BandedMorphism.restrictionIso_id`), and along a
composite from the composition isomorphisms and the comparisons along the two factors
({forward}`BandedMorphism.restrictionIso_comp`). Pulling back an isomorphism $`p : y \cong X_U(x)`
along $`f` ({name}`CategoryTheory.Pseudofunctor.AbelianBanding.restrictActionHom`) and composing
with the restriction comparison gives the restriction of fibre isomorphisms
{forward}`BandedMorphism.fiberIsomRestriction` applied to $`f`, $`b_G`, $`X`, $`x` and $`y`, a map
$`(y \cong X_U(x)) \to (G(f)(y) \cong X_V(F(f)(x)))` of $`A(U)`-sets for the action of $`A(U)` on
the target through the restriction $`A(U) \to A(V)` (Olsson, Definitions 31.1 and Remarks 31.2,
31.5; Groechenig, Wyss and Ziegler, Definition 2.6 and §2.2.1).

## Main declarations

* {forward}`CategoryTheory.Pseudofunctor.BandedMorphism.restrictionIso`, with
  {forward}`BandedMorphism.restrictionIso_hom`, {forward}`BandedMorphism.restrictionIso_inv`,
  {forward}`BandedMorphism.restrictionIso_hom_modification`,
  {forward}`BandedMorphism.restrictionIso_modification`,
  {forward}`BandedMorphism.restrictionIso_naturality`, {forward}`BandedMorphism.restrictionIso_id`,
  {forward}`BandedMorphism.restrictionIso_comp` and
  {forward}`BandedMorphism.restrictionIso_comp_hom_comp_map_mapComp'_hom`.
* {forward}`CategoryTheory.Pseudofunctor.BandedMorphism.fiberIsomRestriction`, with
  {forward}`BandedMorphism.fiberIsomRestriction_hom_apply`,
  {forward}`BandedMorphism.fiberIsomRestriction_id` and
  {forward}`BandedMorphism.fiberIsomRestriction_comp`.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Definition 31.1, Remark 31.2, Lemma
  31.3 and Remark 31.5
* [Michael Groechenig, Dimitri Wyss and Paul Ziegler, _Mirror symmetry for moduli of Higgs
  bundles via p-adic integration_](https://doi.org/10.1007/s00222-020-00957-8),
  Definition 2.6 and §2.2.1
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {U V : C} (f : V ⟶ U)

namespace BandedMorphism

variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- *The restriction comparison* of a strong transformation $`X : F \longrightarrow G` along
$`f : V \longrightarrow U` at {lean}`x`: the isomorphism $`G(f) (X_U x) \cong X_V (F(f) x)`, the
inverse of the naturality isomorphism of {lean}`X` along {lean}`f` at {lean}`x`. -/
noncomputable def restrictionIso (X : F ⟶ G) (x : F.obj (.mk (op U))) :
    (G.map f.op.toLoc).toFunctor.obj ((X.app (.mk (op U))).toFunctor.obj x) ≅
      (X.app (.mk (op V))).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x) :=
  (X.naturalityObjIso f.op.toLoc x).symm

@[simp]
theorem restrictionIso_hom (X : F ⟶ G) (x : F.obj (.mk (op U))) :
    (restrictionIso f X x).hom = (X.naturality f.op.toLoc).inv.toNatTrans.app x := by
  rw [restrictionIso, Iso.symm_hom, StrongTrans.naturalityObjIso_inv]

@[simp]
theorem restrictionIso_inv (X : F ⟶ G) (x : F.obj (.mk (op U))) :
    (restrictionIso f X x).inv = (X.naturality f.op.toLoc).hom.toNatTrans.app x := by
  rw [restrictionIso, Iso.symm_inv, StrongTrans.naturalityObjIso_hom]

/-- *The restriction comparison along the identity* is the unit isomorphism of {lean}`G` at $`X_U x`
followed by the image under $`X_U` of the inverse unit isomorphism of {lean}`F` at {lean}`x`. -/
theorem restrictionIso_id (X : F ⟶ G) (x : F.obj (.mk (op U))) :
    (restrictionIso (𝟙 U) X x).hom =
      (G.mapId (.mk (op U))).hom.toNatTrans.app ((X.app (.mk (op U))).toFunctor.obj x) ≫
        (X.app (.mk (op U))).toFunctor.map ((F.mapId (.mk (op U))).inv.toNatTrans.app x) := by
  rw [restrictionIso_hom]
  exact (StrongTrans.naturality_id_inv_app X (.mk (op U)) x).trans (by simp)

/-- *Naturality of the restriction comparison* in the object: for $`\varphi : x \longrightarrow x'`,
pulling back $`X_U \varphi` along {lean}`f` and comparing at {lean}`x'` is comparing at {lean}`x`
and then applying $`X_V` to the pullback of {lean}`φ`. -/
@[reassoc]
theorem restrictionIso_hom_naturality (X : F ⟶ G) {x x' : F.obj (.mk (op U))} (φ : x ⟶ x') :
    (G.map f.op.toLoc).toFunctor.map ((X.app (.mk (op U))).toFunctor.map φ) ≫
        (restrictionIso f X x').hom =
      (restrictionIso f X x).hom ≫
        (X.app (.mk (op V))).toFunctor.map ((F.map f.op.toLoc).toFunctor.map φ) := by
  rw [restrictionIso, restrictionIso, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
    StrongTrans.naturalityObjIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- *Naturality of the restriction comparison* for an isomorphism $`e : x \cong x'`: pulling back
$`X_U e` along {lean}`f` and comparing at {lean}`x'` is comparing at {lean}`x` and then applying
$`X_V` to the pullback of {lean}`e`. -/
theorem restrictionIso_naturality (X : F ⟶ G) {x x' : F.obj (.mk (op U))} (e : x ≅ x') :
    (G.map f.op.toLoc).toFunctor.mapIso ((X.app (.mk (op U))).toFunctor.mapIso e) ≪≫
        restrictionIso f X x' =
      restrictionIso f X x ≪≫
        (X.app (.mk (op V))).toFunctor.mapIso ((F.map f.op.toLoc).toFunctor.mapIso e) :=
  Iso.ext (restrictionIso_hom_naturality f X e.hom)

/-- *The restriction comparison along a composite* $`g \gg f`, for $`g : W \longrightarrow V`: it is
the composition isomorphism of {lean}`G` at $`X_U x`, then the pullback along {lean}`g` of the
comparison along {lean}`f`, then the comparison along {lean}`g` at $`F(f)(x)`, then the image under
$`X_W` of the inverse composition isomorphism of {lean}`F` at {lean}`x`. -/
theorem restrictionIso_comp {W : C} (g : W ⟶ V) (X : F ⟶ G) (x : F.obj (.mk (op U))) :
    (restrictionIso (g ≫ f) X x).hom =
      (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.app
          ((X.app (.mk (op U))).toFunctor.obj x) ≫
        (G.map g.op.toLoc).toFunctor.map (restrictionIso f X x).hom ≫
          (restrictionIso g X ((F.map f.op.toLoc).toFunctor.obj x)).hom ≫
            (X.app (.mk (op W))).toFunctor.map
              ((F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).inv.toNatTrans.app x) := by
  rw [restrictionIso, Iso.symm_hom]
  refine Iso.inv_ext ?_
  rw [StrongTrans.naturalityObjIso_hom_comp' X f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc rfl x]
  simp [restrictionIso, ← Functor.map_comp, ← Functor.map_comp_assoc]

/-- *The restriction comparison along a composite*, with the composition isomorphism of {lean}`F`
moved to the left: the comparison along $`g \gg f` followed by the image under $`X_W` of the
composition isomorphism of {lean}`F` at {lean}`x` is the composition isomorphism of {lean}`G` at
$`X_U x`, then the pullback along {lean}`g` of the comparison along {lean}`f`, then the comparison
along {lean}`g` at $`F(f)(x)`. -/
@[reassoc]
theorem restrictionIso_comp_hom_comp_map_mapComp'_hom {W : C} (g : W ⟶ V) (X : F ⟶ G)
    (x : F.obj (.mk (op U))) :
    (restrictionIso (g ≫ f) X x).hom ≫ (X.app (.mk (op W))).toFunctor.map
        ((F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.app x) =
      (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.app
          ((X.app (.mk (op U))).toFunctor.obj x) ≫
        (G.map g.op.toLoc).toFunctor.map (restrictionIso f X x).hom ≫
          (restrictionIso g X ((F.map f.op.toLoc).toFunctor.obj x)).hom := by
  rw [restrictionIso_comp f g X x]
  simp only [Category.assoc, ← Functor.map_comp, Cat.Hom.comp_toFunctor]
  simp

/-- *Modifications commute with the restriction comparisons*, on morphisms: for a modification
$`\Gamma : X \longrightarrow Y` of strong transformations, pulling back the component of {lean}`Γ`
at {lean}`x` along {lean}`f` and comparing with {lean}`Y` is comparing with {lean}`X` and then
taking the component of {lean}`Γ` at $`F(f)(x)`. -/
@[reassoc]
theorem restrictionIso_hom_modification {X Y : F ⟶ G} (Γ : X ⟶ Y) (x : F.obj (.mk (op U))) :
    (G.map f.op.toLoc).toFunctor.map ((Γ.as.app (.mk (op U))).toNatTrans.app x) ≫
        (restrictionIso f Y x).hom =
      (restrictionIso f X x).hom ≫
        (Γ.as.app (.mk (op V))).toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj x) := by
  -- Evaluate the naturality of `Γ` along `f` at `x` and move the comparisons across.
  have h := congrArg (fun φ ↦ φ.toNatTrans.app x) (Γ.as.naturality f.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at h
  rw [← cancel_epi ((X.naturality f.op.toLoc).hom.toNatTrans.app x)]
  simp [← reassoc_of% h]

variable {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}

/-- *Modifications commute with the restriction comparisons*: for $`m : X \longrightarrow Y`,
pulling back the component of {lean}`m` at {lean}`x` along {lean}`f` and comparing with {lean}`Y` is
comparing with {lean}`X` and then taking the component of {lean}`m` at $`F(f)(x)`. -/
theorem restrictionIso_modification [∀ U : C, IsGroupoid (G.obj (.mk (op U)))]
    {X Y : HomCategory bF bG} (m : X ⟶ Y)
    (x : F.obj (.mk (op U))) :
    (G.map f.op.toLoc).toFunctor.mapIso (componentIso m U x) ≪≫ restrictionIso f Y.obj x =
      restrictionIso f X.obj x ≪≫ componentIso m V ((F.map f.op.toLoc).toFunctor.obj x) :=
  Iso.ext (by simpa only [Iso.trans_hom, Functor.mapIso_hom, componentIso_hom] using
    restrictionIso_hom_modification f m.hom x)

variable (bG)

/-- *Restriction of fibre isomorphisms* for a strong transformation $`X : F \longrightarrow G` along
$`f : V \longrightarrow U`: the map of $`A(U)`-sets from $`y \cong X_U x` to
$`G(f) y \cong X_V (F(f) x)`, with $`A(U)` acting on the target through the restriction
$`A(U) \to A(V)`, that pulls back $`p` along {lean}`f` and composes with the restriction comparison
{lean}`restrictionIso f X x`. -/
noncomputable def fiberIsomRestriction (X : F ⟶ G) (x : F.obj (.mk (op U)))
    (y : G.obj (.mk (op U))) :
    bG.fiberAction y ((X.app (.mk (op U))).toFunctor.obj x) ⟶
      (Action.res _ (AddMonoidHom.toMultiplicative (A.obj.map f.op).hom)).obj
        (bG.fiberAction ((G.map f.op.toLoc).toFunctor.obj y)
          ((X.app (.mk (op V))).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))) :=
  bG.restrictActionHom f y _ ≫
    (Action.res _ (AddMonoidHom.toMultiplicative (A.obj.map f.op).hom)).map
      (bG.postcomposeActionIso (restrictionIso f X x)).hom

/-- {name}`fiberIsomRestriction` sends {lean}`p` to its pullback along {lean}`f` followed by the
restriction comparison. -/
@[simp]
theorem fiberIsomRestriction_hom_apply (X : F ⟶ G) (x : F.obj (.mk (op U)))
    {y : G.obj (.mk (op U))} (p : y ≅ (X.app (.mk (op U))).toFunctor.obj x) :
    (fiberIsomRestriction f bG X x y).hom p =
      (G.map f.op.toLoc).toFunctor.mapIso p ≪≫ restrictionIso f X x :=
  -- By the definitions of composition of `Action.Hom`s and of `Action.res` on morphisms, the
  -- forward map is that of `restrictActionHom` followed by that of `postcomposeActionIso`.
  (congrArg (fun q ↦ (bG.postcomposeActionIso (restrictionIso f X x)).hom.hom q)
    (bG.restrictActionHom_hom_apply f p)).trans (bG.postcomposeActionIso_hom_hom _ _)

/-- *Restriction of fibre isomorphisms along the identity*: {lean}`p` goes to the unit isomorphism
of {lean}`G` at {lean}`y`, then {lean}`p`, then the image under $`X_U` of the inverse unit
isomorphism of {lean}`F` at {lean}`x`. -/
theorem fiberIsomRestriction_id (X : F ⟶ G) (x : F.obj (.mk (op U)))
    {y : G.obj (.mk (op U))} (p : y ≅ (X.app (.mk (op U))).toFunctor.obj x) :
    ((fiberIsomRestriction (𝟙 U) bG X x y).hom p).hom =
      (G.mapId (.mk (op U))).hom.toNatTrans.app y ≫ p.hom ≫
        (X.app (.mk (op U))).toFunctor.map ((F.mapId (.mk (op U))).inv.toNatTrans.app x) := by
  rw [fiberIsomRestriction_hom_apply, Iso.trans_hom, restrictionIso_id, Functor.mapIso_hom]
  -- Move the unit isomorphism of `G` past `p` by its naturality.
  exact (G.mapId (.mk (op U))).hom.toNatTrans.naturality_assoc p.hom _

/-- *Restriction of fibre isomorphisms along a composite* $`g \gg f`, for
$`g : W \longrightarrow V`: {lean}`p` goes to the composition isomorphism of {lean}`G` at {lean}`y`,
then the restriction along {lean}`g` of the restriction of {lean}`p` along {lean}`f`, then the image
under $`X_W` of the inverse composition isomorphism of {lean}`F` at {lean}`x`. -/
theorem fiberIsomRestriction_comp {W : C} (g : W ⟶ V) (X : F ⟶ G) (x : F.obj (.mk (op U)))
    {y : G.obj (.mk (op U))} (p : y ≅ (X.app (.mk (op U))).toFunctor.obj x) :
    ((fiberIsomRestriction (g ≫ f) bG X x y).hom p).hom =
      (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.app y ≫
        ((fiberIsomRestriction g bG X ((F.map f.op.toLoc).toFunctor.obj x)
            ((G.map f.op.toLoc).toFunctor.obj y)).hom
          ((fiberIsomRestriction f bG X x y).hom p)).hom ≫
          (X.app (.mk (op W))).toFunctor.map
            ((F.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).inv.toNatTrans.app x) := by
  simp only [fiberIsomRestriction_hom_apply, Iso.trans_hom, Functor.mapIso_hom, restrictionIso_comp,
    Functor.map_comp, Category.assoc]
  -- Move the composition isomorphism of `G` past the pullback of `p` by its naturality.
  exact (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.naturality_assoc
    p.hom _

end BandedMorphism

end CategoryTheory.Pseudofunctor
