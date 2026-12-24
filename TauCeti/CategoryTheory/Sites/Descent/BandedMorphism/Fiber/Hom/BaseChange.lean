/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Action
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.Sheaf
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.Transport
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Restriction
public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the fibre morphism sheaves

Let pseudofunctors $`F, G` from $`\operatorname{LocallyDiscrete}(C^{\mathrm{op}})` to
$`\operatorname{Cat}` carry $`A`-bandings $`bF`, $`bG`, let $`G` be a prestack, and let
$`X : F \longrightarrow G` be a band-preserving transformation. For $`x` in the fibre of $`F` and
$`y` in the fibre of $`G` over $`U`, write
$`H_U(x, y; X) = \operatorname{sheafHom}(G, J, y, X_U(x))` on
$`(\operatorname{Over}(U), \operatorname{over}(J, U))`
({name (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomSheafFunctor)}`BandedMorphism.fiberHomSheafFunctor`).
Along $`f : V \longrightarrow U`, the restriction of $`H_U(x, y; X)` to $`\operatorname{Over}(V)` is
$`H_V(F(f)(x), G(f)(y); X)`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso)}`BandedMorphism.fiberHomBaseChangeIso`):
Mathlib's
{name (full := CategoryTheory.Pseudofunctor.overMapCompPresheafHomIso)}`Pseudofunctor.overMapCompPresheafHomIso`
identifies the restriction with the sheaf of local morphisms from $`G(f)(y)` to $`G(f) (X_U x)`, and
the restriction comparison
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.restrictionIso)}`BandedMorphism.restrictionIso`
$`(f, X, x) : G(f)(X_U(x)) \cong X_V(F(f)(x))` identifies the target. On a section $`p` over
$`t \gg f` the comparison is
$`k(y)^{-1} \gg p \gg k(X_U(x)) \gg G(t)(\operatorname{restrictionIso}(f, X, x))`, where $`k` is the
composition isomorphism $`G(t \gg f) \cong G(t) \circ G(f)`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_hom_app)}`BandedMorphism.fiberHomBaseChangeIso_hom_app`,
with the inverse in
{forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_inv_app)}`BandedMorphism.fiberHomBaseChangeIso_inv_app`).
It commutes with modifications
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_modification)}`BandedMorphism.fiberHomBaseChangeIso_modification`,
from the tail formula
{forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.mapComp'_hom_restrictionIso_hom_modification)}`BandedMorphism.mapComp'_hom_restrictionIso_hom_modification`),
giving a natural isomorphism of functors of $`X`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeNatIso)}`BandedMorphism.fiberHomBaseChangeNatIso`),
and with the action of the band on sections
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_equivariant)}`BandedMorphism.fiberHomBaseChangeIso_equivariant`)
(Olsson, Remark 31.5).

When the fibres of $`G` are groupoids, sections are isomorphisms
({name (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomTransportIsoEquiv)}`BandedMorphism.fiberHomTransportIsoEquiv`),
and the comparison sends the isomorphism $`q : G(t \gg f) y \cong X_T (F(t \gg f) x)` of a section
over $`t \gg f` to $`c_G(y)^{-1} \ll\gg q \ll\gg X_T (c_F(x))`, where $`c_F`, $`c_G` are the
composition isomorphisms $`F(t \gg f) \cong F(t) \circ F(f)` and $`G(t \gg f) \cong G(t) \circ G(f)`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_transport)}`BandedMorphism.fiberHomBaseChangeIso_transport`).
For $`F = G` this is the fibre transport
{name (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfTransportActionIso)}`BandedMorphism.selfTransportActionIso`
along $`c_F(x)`
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomBaseChangeIso_transport)}`BandedMorphism.selfHomBaseChangeIso_transport`),
and any isomorphism $`F(t \gg f) x \cong F(t) (F(f) x)` may replace $`c_F(x)` there
({forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomBaseChangeIso_transport_of_iso)}`BandedMorphism.selfHomBaseChangeIso_transport_of_iso`).

## Main declarations

In the namespace CategoryTheory.Pseudofunctor.BandedMorphism:

* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.mapComp'_hom_restrictionIso_hom_modification)}`mapComp'_hom_restrictionIso_hom_modification`:
  modifications of strong transformations commute with the comparison
  $`k(X_U(x)) \gg G(t)(\operatorname{restrictionIso}(f, X, x))` after $`p`.
* {forward}`CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso` applied to
  $`f, x, y, X`, with
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_hom_app)}`fiberHomBaseChangeIso_hom_app`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_inv_app)}`fiberHomBaseChangeIso_inv_app`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_modification)}`fiberHomBaseChangeIso_modification`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_equivariant)}`fiberHomBaseChangeIso_equivariant`.
* {forward}`CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeNatIso` applied to
  $`f, x, y`, with
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeNatIso_app)}`fiberHomBaseChangeNatIso_app`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeNatIso_hom_app)}`fiberHomBaseChangeNatIso_hom_app`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeNatIso_inv_app)}`fiberHomBaseChangeNatIso_inv_app`.
* {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.fiberHomBaseChangeIso_transport)}`fiberHomBaseChangeIso_transport`,
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomBaseChangeIso_transport)}`selfHomBaseChangeIso_transport`
  and
  {forward (full := CategoryTheory.Pseudofunctor.BandedMorphism.selfHomBaseChangeIso_transport_of_iso)}`selfHomBaseChangeIso_transport_of_iso`,
  for groupoid fibres.

## References

* [Martin Olsson, _Stacks_ (lecture notes, notes by A. Geraschenko et
  al.)](https://stacky.net/files/written/Stacks/Stacks.pdf), Remark 31.5
-/

public section

universe w v u v' u'

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}
  {U V : C} (f : V ⟶ U) (x : F.obj (.mk (op U))) (y : G.obj (.mk (op U)))

/-- *Modifications commute with the comparison after a section*: for a modification
$`\Gamma : X \longrightarrow Y` of strong transformations and $`t : W \longrightarrow V`, pulling
back $`\Gamma_U x` along $`t \gg f` and then applying $`k(Y_U x)` and $`G(t)` applied to
{lean}`restrictionIso f Y x` is applying $`k(X_U x)` and $`G(t)` applied to
{lean}`restrictionIso f X x` and then pulling back $`\Gamma_V (F(f) x)` along {lean}`t`, where $`k`
is the composition isomorphism $`G(t \gg f) \cong G(t) \circ G(f)`. -/
@[reassoc]
theorem mapComp'_hom_restrictionIso_hom_modification {W : C} (t : W ⟶ V) {X Y : F ⟶ G}
    (Γ : X ⟶ Y) :
    (G.map (t ≫ f).op.toLoc).toFunctor.map ((Γ.as.app (.mk (op U))).toNatTrans.app x) ≫
        (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
          ((Y.app (.mk (op U))).toFunctor.obj x) ≫
        (G.map t.op.toLoc).toFunctor.map (restrictionIso f Y x).hom =
      (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.app
          ((X.app (.mk (op U))).toFunctor.obj x) ≫
        (G.map t.op.toLoc).toFunctor.map (restrictionIso f X x).hom ≫
        (G.map t.op.toLoc).toFunctor.map
          ((Γ.as.app (.mk (op V))).toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj x)) := by
  rw [reassoc_of% (G.mapComp' f.op.toLoc t.op.toLoc (t ≫ f).op.toLoc).hom.toNatTrans.naturality]
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, ← Functor.map_comp,
    restrictionIso_hom_modification]

variable [G.IsPrestack J]

/-- *Base change of the fibre morphism sheaf* along $`f : V \longrightarrow U`: the restriction of
$`H_U(x, y; X) = \operatorname{sheafHom}(G, J, y, X_U(x))` to {lean}`Over V` is
$`H_V(F(f)(x), G(f)(y); X)`, by Mathlib's {name}`overMapCompPresheafHomIso` followed by
postcomposition with the restriction comparison $`\operatorname{restrictionIso}(f, X, x)`. -/
noncomputable def fiberHomBaseChangeIso (X : HomCategory bF bG) :
    (J.overMapPullback (Type v') f).obj ((fiberHomSheafFunctor bF bG J U x y).obj X) ≅
      (fiberHomSheafFunctor bF bG J V ((F.map f.op.toLoc).toFunctor.obj x)
        ((G.map f.op.toLoc).toFunctor.obj y)).obj X :=
  (fullyFaithfulSheafToPresheaf (J.over V) (Type v')).preimageIso
    (Y := G.sheafHom J ((G.map f.op.toLoc).toFunctor.obj y)
      ((G.map f.op.toLoc).toFunctor.obj ((X.obj.app (.mk (op U))).toFunctor.obj x)))
    (G.overMapCompPresheafHomIso y ((X.obj.app (.mk (op U))).toFunctor.obj x) f) ≪≫
    (G.sheafHomFunctor J ((G.map f.op.toLoc).toFunctor.obj y)).mapIso (restrictionIso f X.obj x)

/-- *The section formula of the base change*: a section {lean}`p` over $`t \gg f` goes to
$`k(y)^{-1} \gg p \gg k(X_U(x)) \gg G(t)(\operatorname{restrictionIso}(f, X, x))`, where $`k` is the
composition isomorphism $`G(t \gg f) \cong G(t) \circ G(f)`. -/
theorem fiberHomBaseChangeIso_hom_app (X : HomCategory bF bG) (T : (Over V)ᵒᵖ)
    (p : ((fiberHomSheafFunctor bF bG J U x y).obj X).obj.obj (op ((Over.map f).obj T.unop))) :
    (fiberHomBaseChangeIso f x y X).hom.hom.app T p =
      (G.mapComp' f.op.toLoc T.unop.hom.op.toLoc
          ((Over.map f).obj T.unop).hom.op.toLoc).inv.toNatTrans.app y ≫ p ≫
        (G.mapComp' f.op.toLoc T.unop.hom.op.toLoc
          ((Over.map f).obj T.unop).hom.op.toLoc).hom.toNatTrans.app
            ((X.obj.app (.mk (op U))).toFunctor.obj x) ≫
        (G.map T.unop.hom.op.toLoc).toFunctor.map (restrictionIso f X.obj x).hom := by
  -- The source of `overMapCompPresheafHomIso` is the restricted sheaf only up to unfolding
  -- `overMapPullback`, so `Iso.trans_hom` and `preimageIso_hom` do not rewrite the sheaf
  -- morphism; `change` states its presheaf components.
  change (G.presheafHomPostcomp _ (restrictionIso f X.obj x).hom).app T
    ((G.overMapCompPresheafHomIso y _ f).hom.app T p) = _
  rw [presheafHomPostcomp_app_apply]
  -- `p` is a morphism in the fibre over `((Over.map f).obj T.unop).left`, which is the fibre over
  -- `T.unop.left` only up to unfolding `Over.map`. So neither `rw`/`simp only` with
  -- `overMapCompPresheafHomIso_hom_app` and `Category.assoc` matches, and `erw` unfolds
  -- `mapComp'`; the rewrite and the associativity steps are given as terms.
  exact (congrArg (· ≫ _) (G.overMapCompPresheafHomIso_hom_app y _ f T p)).trans <|
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- *The section formula of the inverse base change*: a section {lean}`q` over $`t` goes to
$`k(y) \gg q \gg G(t)(\operatorname{restrictionIso}(f, X, x))^{-1} \gg k(X_U(x))^{-1}`, where $`k`
is the composition isomorphism $`G(t \gg f) \cong G(t) \circ G(f)`. -/
theorem fiberHomBaseChangeIso_inv_app (X : HomCategory bF bG) (T : (Over V)ᵒᵖ)
    (q : ((fiberHomSheafFunctor bF bG J V ((F.map f.op.toLoc).toFunctor.obj x)
        ((G.map f.op.toLoc).toFunctor.obj y)).obj X).obj.obj T) :
    (fiberHomBaseChangeIso f x y X).inv.hom.app T q =
      (G.mapComp' f.op.toLoc T.unop.hom.op.toLoc
          ((Over.map f).obj T.unop).hom.op.toLoc).hom.toNatTrans.app y ≫ q ≫
        (G.map T.unop.hom.op.toLoc).toFunctor.map (restrictionIso f X.obj x).inv ≫
        (G.mapComp' f.op.toLoc T.unop.hom.op.toLoc
          ((Over.map f).obj T.unop).hom.op.toLoc).inv.toNatTrans.app
            ((X.obj.app (.mk (op U))).toFunctor.obj x) := by
  -- As in `fiberHomBaseChangeIso_hom_app`, `change` states the presheaf components.
  change (G.overMapCompPresheafHomIso y _ f).inv.app T
    ((G.presheafHomPostcomp _ (restrictionIso f X.obj x).inv).app T q) = _
  rw [overMapCompPresheafHomIso_inv_app]
  -- As in `fiberHomBaseChangeIso_hom_app`, `presheafHomPostcomp_app_apply` and `Category.assoc`
  -- do not rewrite, because the fibre containing `q` matches only up to unfolding `Over.map`.
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (G.presheafHomPostcomp_app_apply _ _ T q)).trans
    (Category.assoc _ _ _))

/-- *Base change commutes with modifications*: for $`m : X \longrightarrow Y`, restricting the
action of {lean}`m` on $`H_U` and comparing with {lean}`Y` is comparing with {lean}`X` and then
acting by {lean}`m` on $`H_V`. -/
@[reassoc]
theorem fiberHomBaseChangeIso_modification {X Y : HomCategory bF bG} (m : X ⟶ Y) :
    (J.overMapPullback (Type v') f).map ((fiberHomSheafFunctor bF bG J U x y).map m) ≫
        (fiberHomBaseChangeIso f x y Y).hom =
      (fiberHomBaseChangeIso f x y X).hom ≫
        (fiberHomSheafFunctor bF bG J V ((F.map f.op.toLoc).toFunctor.obj x)
          ((G.map f.op.toLoc).toFunctor.obj y)).map m := by
  apply Sheaf.hom_ext
  ext T p
  -- A composite of sheaf morphisms applied to a section is the nested application by definition;
  -- the `Sheaf` and `Type` composition lemmas do not rewrite here, because the sections are hom
  -- types only up to unfolding.
  change (fiberHomBaseChangeIso f x y Y).hom.hom.app T
      (((fiberHomSheafFunctor bF bG J U x y).map m).hom.app _ p) =
    ((fiberHomSheafFunctor bF bG J V _ _).map m).hom.app T
      ((fiberHomBaseChangeIso f x y X).hom.hom.app T p)
  refine (fiberHomBaseChangeIso_hom_app f x y Y T _).trans (Eq.trans ?_
    (fiberHomSheafFunctor_map_hom_app _ _ m T _).symm)
  -- `erw`: the sections of the fibre morphism sheaves are hom types only up to unfolding.
  erw [fiberHomSheafFunctor_map_hom_app, fiberHomBaseChangeIso_hom_app]
  -- Both sides are `k(y)⁻¹ ≫ p ≫ _`; compare the tails after `p`. As in
  -- `fiberHomBaseChangeIso_hom_app`, `Category.assoc` and the `_assoc` form of the tail lemma
  -- do not rewrite around `p`, whose fibre matches only up to unfolding `Over.map`.
  exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans <|
    (congrArg (p ≫ ·) (mapComp'_hom_restrictionIso_hom_modification f x T.unop.hom m.hom)).trans <|
      (congrArg (p ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)).trans
    (Category.assoc _ _ _).symm

/-- *Base change commutes with the action of the band*: for a section {lean}`p` over $`t \gg f` and
$`a \in A(T)`, the comparison carries {lean}`p` acted on by {lean}`a` to its image acted on by the
same {lean}`a`. -/
theorem fiberHomBaseChangeIso_equivariant (X : HomCategory bF bG) (T : (Over V)ᵒᵖ)
    (p : (G.presheafHom y ((componentFunctor bF bG U x).obj X)).obj
      (op ((Over.map f).obj T.unop)))
    (a : Multiplicative (A.obj.obj (op T.unop.left))) :
    (fiberHomBaseChangeIso f x y X).hom.hom.app T (bG.homAct p a) =
      bG.homAct ((fiberHomBaseChangeIso f x y X).hom.hom.app T p) a := by
  -- As in `fiberHomBaseChangeIso_hom_app`, `change` states the presheaf components.
  change (G.presheafHomPostcomp _ (restrictionIso f X.obj x).hom).app T
      ((G.overMapCompPresheafHomIso y _ f).hom.app T (bG.homAct p a)) =
    bG.homAct ((G.presheafHomPostcomp _ (restrictionIso f X.obj x).hom).app T
      ((G.overMapCompPresheafHomIso y _ f).hom.app T p)) a
  rw [presheafHomPostcomp_app_apply, presheafHomPostcomp_app_apply]
  exact (congrArg (· ≫ _) (bG.overMapCompPresheafHomIso_hom_app_homAct f T p a)).trans
    (bG.homAct_comp_hom _
      ((G.map T.unop.hom.op.toLoc).toFunctor.mapIso (restrictionIso f X.obj x)) a)

/-- *The base change comparisons form a natural isomorphism* between the functors
$`X \mapsto f^* H_U(x, y; X)` and $`X \mapsto H_V(F(f)(x), G(f)(y); X)` of the band-preserving
transformation. -/
noncomputable def fiberHomBaseChangeNatIso :
    fiberHomSheafFunctor bF bG J U x y ⋙ J.overMapPullback (Type v') f ≅
      fiberHomSheafFunctor bF bG J V ((F.map f.op.toLoc).toFunctor.obj x)
        ((G.map f.op.toLoc).toFunctor.obj y) :=
  NatIso.ofComponents (fun X ↦ fiberHomBaseChangeIso f x y X)
    (fun m ↦ fiberHomBaseChangeIso_modification f x y m)

@[simp]
theorem fiberHomBaseChangeNatIso_app (X : HomCategory bF bG) :
    (fiberHomBaseChangeNatIso (bF := bF) (bG := bG) f x y).app X = fiberHomBaseChangeIso f x y X :=
  NatIso.ofComponents.app _ _ X

@[simp]
theorem fiberHomBaseChangeNatIso_hom_app (X : HomCategory bF bG) :
    (fiberHomBaseChangeNatIso (bF := bF) (bG := bG) f x y).hom.app X =
      (fiberHomBaseChangeIso f x y X).hom := by
  rw [← Iso.app_hom, fiberHomBaseChangeNatIso_app]

@[simp]
theorem fiberHomBaseChangeNatIso_inv_app (X : HomCategory bF bG) :
    (fiberHomBaseChangeNatIso (bF := bF) (bG := bG) f x y).inv.app X =
      (fiberHomBaseChangeIso f x y X).inv := by
  rw [← Iso.app_inv, fiberHomBaseChangeNatIso_app]

section Transport

variable [∀ U : C, IsGroupoid (G.obj (.mk (op U)))]

/-- *Base change of transported isomorphisms*: over $`t : T \longrightarrow V`, the isomorphism of
the image of a section {lean}`p` over $`t \gg f` is $`c_G(y)^{-1} \ll\gg q \ll\gg X_T (c_F(x))`,
where $`q` is the isomorphism of {lean}`p` and $`c_F`, $`c_G` are the composition isomorphisms of
{lean}`F` and {lean}`G` along {lean}`f` and $`t`. -/
theorem fiberHomBaseChangeIso_transport (X : HomCategory bF bG) (T : Over V)
    (p : ((fiberHomSheafFunctor bF bG J U x y).obj X).obj.obj (op ((Over.map f).obj T))) :
    fiberHomTransportIsoEquiv ((F.map f.op.toLoc).toFunctor.obj x)
        ((G.map f.op.toLoc).toFunctor.obj y) X T
        ((fiberHomBaseChangeIso f x y X).hom.hom.app (op T) p) =
      ((Cat.Hom.toNatIso (G.mapComp' f.op.toLoc T.hom.op.toLoc
          ((Over.map f).obj T).hom.op.toLoc)).app y).symm ≪≫
        fiberHomTransportIsoEquiv x y X ((Over.map f).obj T) p ≪≫
        (X.obj.app (.mk (op T.left))).toFunctor.mapIso
          ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc T.hom.op.toLoc
            ((Over.map f).obj T).hom.op.toLoc)).app x) := by
  ext
  rw [fiberHomTransportIsoEquiv_apply_hom, Iso.trans_hom, Iso.trans_hom,
    fiberHomTransportIsoEquiv_apply_hom, fiberHomBaseChangeIso_hom_app]
  simp only [Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
    Cat.Hom.toNatIso_inv]
  have h := restrictionIso_comp_hom_comp_map_mapComp'_hom f T.hom X.obj x
  -- Term mode: `p` is a morphism only after unfolding `presheafHom`, so `rw` cannot reassociate
  -- around it.
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (p ≫ ·) ((Category.assoc _ _ _).trans h.symm)).trans
      (Category.assoc _ _ _).symm)))

end Transport

section Self

variable {b : F.AbelianBanding J A} [F.IsPrestack J] [∀ U : C, IsGroupoid (F.obj (.mk (op U)))]

/-- *Base change of transported self-isomorphisms*: for $`F = G`, the isomorphism of the image
of a section {lean}`p` over $`t \gg f` is the fibre transport along the composition isomorphism
$`c_F(x) : F(t \gg f) x \cong F(t) (F(f) x)` of the isomorphism of {lean}`p`. -/
theorem selfHomBaseChangeIso_transport (X : HomCategory b b) (T : Over V)
    (p : ((fiberHomSheafFunctor b b J U x x).obj X).obj.obj (op ((Over.map f).obj T))) :
    fiberHomTransportIsoEquiv ((F.map f.op.toLoc).toFunctor.obj x)
        ((F.map f.op.toLoc).toFunctor.obj x) X T
        ((fiberHomBaseChangeIso f x x X).hom.hom.app (op T) p) =
      (selfTransportActionIso X ((Cat.Hom.toNatIso (F.mapComp' f.op.toLoc T.hom.op.toLoc
          ((Over.map f).obj T).hom.op.toLoc)).app x)).hom.hom
        (fiberHomTransportIsoEquiv x x X ((Over.map f).obj T) p) := by
  rw [fiberHomBaseChangeIso_transport, selfTransportActionIso_hom_hom]

/-- In {name}`selfHomBaseChangeIso_transport`, any isomorphism
$`e : F(t \gg f) x \cong F(t) (F(f) x)` may replace the composition isomorphism, since the fibre
transport does not depend on the isomorphism. -/
theorem selfHomBaseChangeIso_transport_of_iso (X : HomCategory b b) (T : Over V)
    (p : ((fiberHomSheafFunctor b b J U x x).obj X).obj.obj (op ((Over.map f).obj T)))
    (e : (F.map ((Over.map f).obj T).hom.op.toLoc).toFunctor.obj x ≅
      (F.map T.hom.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x)) :
    fiberHomTransportIsoEquiv ((F.map f.op.toLoc).toFunctor.obj x)
        ((F.map f.op.toLoc).toFunctor.obj x) X T
        ((fiberHomBaseChangeIso f x x X).hom.hom.app (op T) p) =
      (selfTransportActionIso X e).hom.hom
        (fiberHomTransportIsoEquiv x x X ((Over.map f).obj T) p) := by
  rw [selfHomBaseChangeIso_transport, selfTransportActionIso_independent X _ e]

end Self

end CategoryTheory.Pseudofunctor.BandedMorphism
