/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting a pseudofunctor along equivalences of its fibres

Let $`F` from {name}`CategoryTheory.LocallyDiscrete` $`B_0` to {name}`CategoryTheory.Cat` be a
pseudofunctor and, for every $`b : B_0`, let $`e(b) : F(b) \simeq P(b)` be an equivalence with a
category $`P(b)`, whose objects and morphisms may live in other universes than those of the fibres
of $`F`. Then $`b \mapsto P b` is again a pseudofunctor
{forward}`CategoryTheory.Pseudofunctor.transport` of $`F` along $`e`
({forward}`CategoryTheory.Pseudofunctor.transport`): its pullback functor along
$`f : b \longrightarrow b'` is $`e(b)^{-1} \ggg F(f) \ggg e(b')`, and its unit and composition
isomorphisms are those of $`F`, conjugated by the equivalences $`e(b)`, with the counit of $`e(b)`,
respectively the unit of $`e(b')`, to remove the composite $`e(b') \ggg e(b')^{-1}` in the middle.

This gives a pseudofunctor with prescribed fibres when a pseudofunctor with equivalent fibres is
known, for instance one with fibres in smaller universes. That
{forward}`CategoryTheory.Pseudofunctor.transport` of $`F` along $`e` is a stack exactly when $`F`
is, is
{name (scope := "TauCeti.CategoryTheory.Sites.Descent.Transport")}`CategoryTheory.Pseudofunctor.isStack_transport_iff`,
in {module -checked}`TauCeti.CategoryTheory.Sites.Descent.Transport`.

## Main declarations

* {forward}`CategoryTheory.Pseudofunctor.transport`: the pseudofunctor with fibres $`P(b)`.
* {forward}`CategoryTheory.Pseudofunctor.transport_obj`: its fibres.
* {forward}`CategoryTheory.Pseudofunctor.transport_map_toFunctor`,
  {forward}`CategoryTheory.Pseudofunctor.transport_mapId_hom_toNatTrans_app` and
  {forward}`CategoryTheory.Pseudofunctor.transport_mapComp'_hom_toNatTrans_app`: its pullback
  functors and its unit and composition isomorphisms.
-/

public section

universe v'' v' u'' u' v u

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {B₀ : Type u} [Category.{v} B₀] (F : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'})
  {P : B₀ → Type u''} [∀ b, Category.{v''} (P b)] (e : ∀ b, F.obj (.mk b) ≌ P b)

namespace transport

/-- The pullback functor of {lean}`F.transport e` along {lean}`f`: the pullback functor of
{lean}`F`, conjugated by the equivalences {lean}`e`. -/
abbrev map {b b' : B₀} (f : b ⟶ b') : P b ⥤ P b' :=
  (e b).inverse ⋙ (F.map f.toLoc).toFunctor ⋙ (e b').functor

/-- The unit isomorphism of {lean}`F.transport e`: the image under {lean}`e b` of the unit
isomorphism of {lean}`F`, followed by the counit of {lean}`e b`. -/
@[expose] def mapIdIso (b : B₀) : map F e (𝟙 b) ≅ 𝟭 (P b) :=
  NatIso.ofComponents (fun x ↦ (e b).functor.mapIso
      ((Cat.Hom.toNatIso (F.mapId' (𝟙 b).toLoc rfl)).app ((e b).inverse.obj x)) ≪≫
      (e b).counitIso.app x) fun φ ↦ by
    simp [← Functor.map_comp_assoc]

/-- The composition isomorphism of {lean}`F.transport e`, at a factorization $`f \gg g = fg`: the
image under {lean}`e b₂` of the composition isomorphism of {lean}`F`, followed by the pullback along
{lean}`g` of the unit of {lean}`e b₁`. -/
@[expose] def mapCompIso {b₀ b₁ b₂ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂)
    (h : f ≫ g = fg) : map F e fg ≅ map F e f ⋙ map F e g :=
  NatIso.ofComponents (fun x ↦ (e b₂).functor.mapIso
      ((Cat.Hom.toNatIso (F.mapComp' f.toLoc g.toLoc fg.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, h]))).app ((e b₀).inverse.obj x) ≪≫
        (F.map g.toLoc).toFunctor.mapIso ((e b₁).unitIso.app _))) fun φ ↦ by
    simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Cat.Hom.toNatIso_hom, ← Functor.map_comp, mapComp'_hom_naturality_assoc]
    simp [← Functor.map_comp]

lemma mapIdIso_hom_app (b : B₀) (x : P b) :
    (mapIdIso F e b).hom.app x = (e b).functor.map
      ((F.mapId' (𝟙 b).toLoc rfl).hom.toNatTrans.app ((e b).inverse.obj x)) ≫
        (e b).counit.app x :=
  rfl

lemma mapCompIso_hom_app {b₀ b₁ b₂ : B₀} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂)
    (h : f ≫ g = fg) (x : P b₀) :
    (mapCompIso F e f g fg h).hom.app x = (e b₂).functor.map
      ((F.mapComp' f.toLoc g.toLoc fg.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, h])).hom.toNatTrans.app ((e b₀).inverse.obj x) ≫
        (F.map g.toLoc).toFunctor.map ((e b₁).unit.app _)) :=
  rfl

end transport

open transport in
/-- *Transport of a pseudofunctor along equivalences of its fibres.* For equivalences
$`e(b) : F(b) \simeq P(b)`, the pseudofunctor with fibres $`P(b)`, whose pullback functor along
$`f : b \longrightarrow b'` is $`e(b)^{-1} \ggg F(f) \ggg e(b')` and whose unit and
composition isomorphisms are those of {lean}`F` conjugated by the equivalences {lean}`e`. -/
@[expose] def transport : LocallyDiscrete B₀ ⥤ᵖ Cat.{v'', u''} :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun b ↦ Cat.of (P b)) (fun f ↦ map F e f)
    (fun b ↦ mapIdIso F e b) (fun f g fg h ↦ mapCompIso F e f g fg h)
    (fun f g h fg gh fgh hfg hgh hfgh x ↦ by
      -- Inside the image under `e b₃`, the unit of `e b₂` passes the composition isomorphism of
      -- `F` along `f` and `g`, and the associativity of `F` applies.
      simp only [mapCompIso_hom_app, Functor.comp_map, ← Functor.map_comp]
      congr 1
      rw [Category.assoc, ← Functor.map_comp, Equivalence.unit_naturality]
      simp only [Functor.map_comp, Category.assoc,
        mapComp'_hom_app_comp_map_mapComp'_hom_app_assoc F f.toLoc g.toLoc h.toLoc fg.toLoc
          gh.toLoc fgh.toLoc (by rw [← Quiver.Hom.comp_toLoc, hfg])
          (by rw [← Quiver.Hom.comp_toLoc, hgh]) (by rw [← Quiver.Hom.comp_toLoc, hfgh])
          (by rw [← Quiver.Hom.comp_toLoc, Category.comp_eq_of_comp_eq hfg hgh hfgh])]
      exact congrArg _ (mapComp'_hom_naturality_assoc F _ _ _ _ _ _).symm)
    (fun f x ↦ by
      -- The unit of `e b₀` and the counit of `e b₀` cancel by a triangle identity, and the unit
      -- law of `F` applies.
      simp only [mapCompIso_hom_app, mapIdIso_hom_app, Functor.comp_map, ← Functor.map_comp]
      rw [Category.assoc, ← Functor.map_comp (F.map f.toLoc).toFunctor,
        Functor.map_comp (e _).inverse, Equivalence.unit_naturality_assoc]
      simp only [Cat.Hom.id_toFunctor, Functor.id_obj, Equivalence.unit_inverse_comp,
        Category.comp_id]
      -- The unit isomorphism of `F` is taken at `(𝟙 b₀).toLoc`, which is `𝟙 (.mk b₀)` only by
      -- unfolding, so the unit law of `F` is applied as a term.
      exact (congrArg (e _).functor.map
        (mapComp'_hom_app_comp_map_mapId'_hom_app F _ rfl _ _ _)).trans (Functor.map_id _ _))
    (fun f x ↦ by
      -- The unit and the counit of `e b₁` cancel by a triangle identity, and the unit law of `F`
      -- applies.
      rw [mapCompIso_hom_app, mapIdIso_hom_app, ← Category.assoc, ← Functor.map_comp,
        Category.assoc]
      -- As above, the unit isomorphism of `F` is taken at `(𝟙 b₁).toLoc`, so the naturality and
      -- the unit law of `F` are applied as terms.
      exact (congrArg (fun φ ↦ (e _).functor.map φ ≫ _)
        ((congrArg (_ ≫ ·) (mapId'_hom_naturality F _ rfl _)).trans
          (mapComp'_hom_app_comp_mapId'_hom_app_assoc F _ rfl _ _ _ _))).trans
        ((e _).functor_unit_comp _))

/-- The equivalence {lean}`e b.as` between the fibre of {lean}`F` over {lean}`b` and the fibre of
{lean}`F.transport e` over {lean}`b`. -/
abbrev transport.equivalence (b : LocallyDiscrete B₀) : F.obj b ≌ (F.transport e).obj b :=
  e b.as

variable {F e}

/-- The fibre of {lean}`F.transport e` over {lean}`b` is $`P(b)`. -/
@[simp]
lemma transport_obj (b : LocallyDiscrete B₀) : (F.transport e).obj b = Cat.of (P b.as) :=
  rfl

/-- The pullback functors of {lean}`F.transport e` are those of {lean}`F`, conjugated by the
equivalences {name}`transport.equivalence`. -/
@[simp]
lemma transport_map_toFunctor {b b' : LocallyDiscrete B₀} (f : b ⟶ b') :
    ((F.transport e).map f).toFunctor = (transport.equivalence F e b).inverse ⋙
      (F.map f).toFunctor ⋙ (transport.equivalence F e b').functor :=
  rfl

/-- The unit isomorphisms of {lean}`F.transport e` are those of {lean}`F` conjugated by the
equivalences {name}`transport.equivalence`, followed by the counit. -/
@[simp]
lemma transport_mapId_hom_toNatTrans_app (b : LocallyDiscrete B₀) (x : (F.transport e).obj b) :
    ((F.transport e).mapId b).hom.toNatTrans.app x =
      (transport.equivalence F e b).functor.map ((F.mapId b).hom.toNatTrans.app
        ((transport.equivalence F e b).inverse.obj x)) ≫
        (transport.equivalence F e b).counit.app x := by
  rw [← F.mapId'_eq_mapId]
  rfl

/-- The composition isomorphisms of {lean}`F.transport e`, at arbitrary factorizations, are those of
{lean}`F` conjugated by the equivalences {name}`transport.equivalence`, followed by the unit of the
middle equivalence. -/
@[simp]
lemma transport_mapComp'_hom_toNatTrans_app {b₀ b₁ b₂ : LocallyDiscrete B₀} (f : b₀ ⟶ b₁)
    (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂) (h : f ≫ g = fg) (x : (F.transport e).obj b₀) :
    ((F.transport e).mapComp' f g fg h).hom.toNatTrans.app x =
      (transport.equivalence F e b₂).functor.map ((F.mapComp' f g fg h).hom.toNatTrans.app
        ((transport.equivalence F e b₀).inverse.obj x) ≫
        (F.map g).toFunctor.map ((transport.equivalence F e b₁).unit.app _)) := by
  subst h
  conv_lhs => rw [mapComp'_eq_mapComp]
  exact transport.mapCompIso_hom_app F e f.as g.as _ rfl x

end CategoryTheory.Pseudofunctor
