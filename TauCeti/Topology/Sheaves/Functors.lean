/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.CategoryTheory.Sites.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushforward, pullback, and transport of sheaves on topological spaces

Mathlib's {name}`TopCat.Sheaf.pushforward_sheaf_of_sheaf` says that the pushforward of a sheaf along
a continuous map is a sheaf. Along a homeomorphism the converse holds as well, since pushing forward
along the inverse undoes the pushforward. This file records the resulting criterion: a presheaf
isomorphic to the pushforward of another along a homeomorphism is a sheaf exactly when the other is.

For {name}`TopCat.Sheaf.pushforward`, an equality of a continuous map with an identity or a
composite gives an equality on pushforward objects, and the resulting {name}`CategoryTheory.eqToHom`
transports commute with pushforward morphisms, evaluate componentwise as
{name}`CategoryTheory.eqToHom` on sections, and agree on underlying presheaves with right whiskering
along {name (full := TopologicalSpace.Opens.map)}`Opens.map`.

The inverse image functor {name}`TopCat.Sheaf.pullback` along the identity is the identity, and
inverse images compose: for $`f \gg g = h`, the inverse image along $`g` followed by the inverse
image along $`f` is the inverse image along $`h`. These are
{name}`CategoryTheory.Functor.sheafPullbackId'` and
{name}`CategoryTheory.Functor.sheafPullbackComp'` for the functors
{name (full := TopologicalSpace.Opens.map)}`Opens.map`.

It also records that the restriction maps of Mathlib's restriction of a sheaf along an open
embedding, {name}`Topology.IsOpenEmbedding.sheafPullback`, are restriction maps of the original
sheaf between the image opens.

Finally, it records that the inverse image functor $`f^{-1}` of sheaves along a continuous map $`f`
is left exact whenever both spaces have sheafification and left Kan extension of presheaves along
{forward_lean}`TopologicalSpace.Opens.map f` exists and preserves finite limits (for instance for
sheaves of abelian groups); this specializes Mathlib's
{name}`CategoryTheory.Functor.sheafPullbackConstruction.preservesFiniteLimits`. Since
{forward_lean}`TopologicalSpace.Opens.map f` is final, $`f^{-1}` carries constant sheaves to
constant sheaves ({name}`CategoryTheory.Functor.sheafPullbackConstantSheafIso`), and on global
sections this identification is the unit of $`f^{-1} \dashv f_*`. Its right exactness and additivity
hold for the pullback along any continuous functor of sites
({module}`TauCeti.CategoryTheory.Sites.Pullback`). Since constant sheaves of zero objects are zero,
the inverse image of a zero sheaf with values in a preadditive category is the constant sheaf with
value a zero object.

## Main results

* {forward}`TopCat.Presheaf.isSheaf_iff_of_iso_pushforward`: the sheaf condition transfers along an
  isomorphism with a pushforward along a homeomorphism, in both directions.
* {forward}`TopCat.Presheaf.pushforward_map_comp_pushforwardEq_hom_app`: sections of a
  pushed-forward coefficient morphism transported along an equality $`f \gg g = h`.
* {forward}`TopCat.Sheaf.pushforward_obj_of_eq_id`,
  {forward}`TopCat.Sheaf.pushforward_obj_of_eq_comp`: pushforward of a sheaf along a map equal to an
  identity or a composite.
* {forward}`TopCat.Sheaf.eqToHom_hom_app`: sections of {name}`CategoryTheory.eqToHom` between equal
  sheaves.
* {forward}`TopCat.Sheaf.eqToHom_symm_comp_pushforward_map_of_eq_id`,
  {forward}`TopCat.Sheaf.eqToHom_symm_comp_pushforward_map_of_eq_comp`: naturality of pushforward
  object transport with respect to sheaf morphisms.
* {forward}`TopCat.Sheaf.eqToHom_hom_comp_whiskerRight_of_eq_id`,
  {forward}`TopCat.Sheaf.eqToHom_hom_eq_whiskerRight_of_eq_comp`: comparison of
  {name}`CategoryTheory.eqToHom` on pushforward sheaves with right whiskering along
  {name (full := TopologicalSpace.Opens.map)}`Opens.map`.
* {forward}`TopCat.Sheaf.pullbackIdIso`, {forward}`TopCat.Sheaf.pullbackCompIsoOfEq`: the inverse
  image along the identity is the identity, and inverse images compose.
* {forward}`TopCat.Sheaf.pullbackIdIso_eq`, {forward}`TopCat.Sheaf.pullbackCompIsoOfEq_eq`: these
  are {name}`CategoryTheory.Functor.sheafPullbackId'` and
  {name}`CategoryTheory.Functor.sheafPullbackComp'`.
* {forward}`Topology.IsOpenEmbedding.sheafPullback_obj_obj_map`: the restriction maps of the
  restriction of a sheaf along an open embedding.
* {forward}`TopCat.Hom.preservesFiniteLimits_sheafPullback`: the inverse image of sheaves along a
  continuous map is left exact.
* {forward}`TopCat.Hom.final_opensMap`: {forward_lean}`TopologicalSpace.Opens.map f` is final, so
  that the inverse image of a constant sheaf is constant
  ({name}`CategoryTheory.Functor.sheafPullbackConstantSheafIso`).
* {forward}`TopCat.Hom.toSheafify_app_top_comp_sheafPullbackConstantSheafIso_inv_hom_app`: this
  identification on global sections is the unit of the adjunction $`f^{-1} \dashv f_*`.
* {forward}`TopCat.Sheaf.nonempty_pullback_iso_constantSheaf_of_isZero`: the inverse image of a zero
  sheaf is constant with value a zero object.
-/

public section

universe w v u

open CategoryTheory TopologicalSpace

namespace TopCat.Presheaf

variable {C : Type u} [Category.{v} C] {X Y : TopCat.{w}}

/-- *The sheaf condition transfers along a homeomorphism.* If {lean}`F` is isomorphic to the
pushforward of {lean}`G` along a homeomorphism {lean}`h`, then {lean}`F` is a sheaf exactly when
{lean}`G` is. -/
theorem isSheaf_iff_of_iso_pushforward (h : Y ≅ X) {F : X.Presheaf C} {G : Y.Presheaf C}
    (α : F ≅ (pushforward C h.hom).obj G) : F.IsSheaf ↔ G.IsSheaf := by
  refine ⟨fun hF ↦ ?_, fun hG ↦ isSheaf_of_iso α.symm (Sheaf.pushforward_sheaf_of_sheaf _ hG)⟩
  -- `G` is the pushforward of `F` along the inverse homeomorphism
  exact isSheaf_of_iso ((pushforward C h.inv).mapIso α ≪≫ (Pushforward.comp h.hom h.inv G).symm ≪≫
      pushforwardEq h.hom_inv_id G ≪≫ Pushforward.id G)
    (Sheaf.pushforward_sheaf_of_sheaf h.inv hF)

open Opposite in
/-- On sections over {lean}`V`, pushing a coefficient morphism $`\alpha : F \to f_* G` forward along
{lean}`g` and transporting it along $`f \gg g = h` is {lean}`α` over $`g^{-1} V` followed by a
restriction of {lean}`G`. -/
theorem pushforward_map_comp_pushforwardEq_hom_app {X' : TopCat.{w}} {f : X ⟶ X'}
    {g : X' ⟶ Y} {h : X ⟶ Y} (hfg : f ≫ g = h) {F : X'.Presheaf C} {G : X.Presheaf C}
    (α : F ⟶ (pushforward C f).obj G) (V : (Opens Y)ᵒᵖ) :
    ((pushforward C g).map α ≫ (Pushforward.comp f g G).inv ≫ (pushforwardEq hfg G).hom).app V =
      α.app (op ((Opens.map g).obj V.unop)) ≫
        G.map (eqToHom (congrArg (fun f ↦ (Opens.map f).op.obj V) hfg)) := by
  simp

end TopCat.Presheaf

namespace TopCat.Sheaf

open Opposite

variable {C : Type u} [Category.{v} C] {X Y Z : TopCat.{w}}

/-- Pushing a sheaf forward along a continuous map equal to the identity returns the sheaf
itself. -/
theorem pushforward_obj_of_eq_id {f : X ⟶ X} (hf : f = 𝟙 X) (F : X.Sheaf C) :
    (pushforward C f).obj F = F := by
  rw [hf]
  rfl

/-- Pushing a sheaf forward along a continuous map equal to a composite agrees with the iterated
pushforward. -/
theorem pushforward_obj_of_eq_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : h = f ≫ g)
    (F : X.Sheaf C) :
    (pushforward C h).obj F = (pushforward C g).obj ((pushforward C f).obj F) := by
  rw [hfg]
  rfl

/-- On sections over {lean}`U`, {name}`eqToHom` between equal sheaves is {name}`eqToHom` of the
induced equality of section objects. -/
theorem eqToHom_hom_app {F G : X.Sheaf C} (h : F = G) (U : (Opens X)ᵒᵖ) :
    (eqToHom h).hom.app U = eqToHom (congrArg (fun S ↦ S.obj.obj U) h) := by
  subst h
  rfl

/-- Transporting along {name}`pushforward_obj_of_eq_id` commutes with pushforward of a sheaf
morphism. -/
@[reassoc]
theorem eqToHom_symm_comp_pushforward_map_of_eq_id {f : X ⟶ X} (hf : f = 𝟙 X)
    {F G : X.Sheaf C} (α : F ⟶ G) :
    eqToHom (pushforward_obj_of_eq_id hf F).symm ≫ (pushforward C f).map α =
      α ≫ eqToHom (pushforward_obj_of_eq_id hf G).symm := by
  subst hf
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Transporting along {name}`pushforward_obj_of_eq_comp` intertwines pushforward of a sheaf
morphism along the composite with iterated pushforward. -/
@[reassoc]
theorem eqToHom_symm_comp_pushforward_map_of_eq_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hfg : h = f ≫ g) {F G : X.Sheaf C} (α : F ⟶ G) :
    eqToHom (pushforward_obj_of_eq_comp hfg F).symm ≫ (pushforward C h).map α =
      (pushforward C g).map ((pushforward C f).map α) ≫
        eqToHom (pushforward_obj_of_eq_comp hfg G).symm := by
  subst hfg
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- For a continuous map equal to the identity, the underlying presheaf morphism of {name}`eqToHom`
into the pushforward cancels right whiskering along {name}`Opens.map`. -/
@[reassoc]
theorem eqToHom_hom_comp_whiskerRight_of_eq_id {f : X ⟶ X} (hf : f = 𝟙 X) {F : X.Sheaf C}
    (hobj : F = (pushforward C f).obj F) (hop : (Opens.map f).op = 𝟭 (Opens X)ᵒᵖ) :
    (eqToHom hobj).hom ≫ Functor.whiskerRight (eqToHom hop) F.obj = 𝟙 F.obj := by
  subst hf
  ext U : 2
  exact (Category.id_comp _).trans (F.obj.map_id U)

/-- For a continuous map equal to a composite, the underlying presheaf morphism of {name}`eqToHom`
between the composite and iterated pushforwards is right whiskering along {name}`Opens.map`. -/
theorem eqToHom_hom_eq_whiskerRight_of_eq_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hfg : h = f ≫ g) {F : X.Sheaf C}
    (hobj : (pushforward C h).obj F = (pushforward C g).obj ((pushforward C f).obj F))
    (hop : (Opens.map h).op = (Opens.map g).op ⋙ (Opens.map f).op) :
    (eqToHom hobj).hom = Functor.whiskerRight (eqToHom hop) F.obj := by
  subst hfg
  ext U : 2
  exact (F.obj.map_id _).symm

section Pullback

open Limits

variable (A : Type*) [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The inverse image of sheaves along the identity is the identity functor. -/
noncomputable def pullbackIdIso (X : TopCat.{w}) : pullback A (𝟙 X) ≅ 𝟭 (X.Sheaf A) :=
  Functor.sheafPullbackId' (Opens.mapId X) A _

/-- {name}`pullbackIdIso` is {name}`CategoryTheory.Functor.sheafPullbackId'` for
{name}`Opens.mapId`, so the site-level API for the latter applies to it. -/
theorem pullbackIdIso_eq (X : TopCat.{w}) :
    pullbackIdIso A X = Functor.sheafPullbackId' (Opens.mapId X) A _ := (rfl)

/-- Inverse images of sheaves compose: for $`f \gg g = h`, the inverse image along {lean}`g`
followed by the inverse image along {lean}`f` is the inverse image along {lean}`h`. -/
noncomputable def pullbackCompIsoOfEq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h) :
    pullback A g ⋙ pullback A f ≅ pullback A h :=
  Functor.sheafPullbackComp' ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ hfg) A _ _ _

/-- {name}`pullbackCompIsoOfEq` is {name}`CategoryTheory.Functor.sheafPullbackComp'` for the
comparison {lean}`Opens.map h ≅ Opens.map g ⋙ Opens.map f`, so the site-level API for the latter
applies to it. -/
theorem pullbackCompIsoOfEq_eq {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h) :
    pullbackCompIsoOfEq A hfg =
      Functor.sheafPullbackComp' ((Opens.mapComp f g).symm ≪≫ Opens.mapIso _ _ hfg) A _ _ _ :=
  (rfl)

end Pullback

end TopCat.Sheaf

namespace Topology.IsOpenEmbedding

open TopCat

/-- The restriction maps of the restriction of a sheaf along an open embedding are restriction maps
of the original sheaf between the image opens. -/
theorem sheafPullback_obj_obj_map {C : Type u} [Category.{w} C] {X Y : TopCat.{w}} {f : Y ⟶ X}
    (hf : IsOpenEmbedding f) (F : Sheaf C X) {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    ((hf.sheafPullback C).obj F).obj.map i = F.obj.map (hf.functor.map i.unop).op :=
  rfl

end Topology.IsOpenEmbedding

namespace TopCat.Hom

open Limits Opposite

noncomputable section

variable {C : Type u} [Category.{v} C] {X Y : TopCat.{w}} (f : X ⟶ Y)

/-- The inverse image of sheaves along a continuous map is left exact, whenever {lean}`C`-valued
sheafification exists on both spaces and left Kan extension of presheaves along {lean}`Opens.map f`
exists and preserves finite limits (for instance for sheaves of abelian groups). This is Mathlib's
{name}`Functor.sheafPullbackConstruction.preservesFiniteLimits` for {lean}`Opens.map f`, which
instance search does not find on its own. -/
instance preservesFiniteLimits_sheafPullback [HasSheafify (Opens.grothendieckTopology X) C]
    [HasSheafify (Opens.grothendieckTopology Y) C]
    [∀ F : (Opens Y)ᵒᵖ ⥤ C, (Opens.map f).op.HasLeftKanExtension F]
    [PreservesFiniteLimits ((Opens.map f).op.lan : ((Opens Y)ᵒᵖ ⥤ C) ⥤ _)] :
    PreservesFiniteLimits ((Opens.map f).sheafPullback C (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X)) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) C _ _

/-- {lean}`Opens.map f` is final, being representably flat. This is Mathlib's
{name}`final_of_representablyFlat` applied to Mathlib's instance
{lean}`RepresentablyFlat (Opens.map f)` (in
{module}`Mathlib.Topology.Sheaves.SheafCondition.Sites`). -/
instance final_opensMap : (Opens.map f).Final :=
  final_of_representablyFlat _

variable [HasWeakSheafify (Opens.grothendieckTopology X) C]
  [HasWeakSheafify (Opens.grothendieckTopology Y) C]
  [((Opens.map f).sheafPushforwardContinuous C (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology X)).IsRightAdjoint]

/-- On global sections, the inverse of the identification $`f^{-1} A_Y \cong A_X` of
{name}`Functor.sheafPullbackConstantSheafIso` sends the constant section to the image under the unit
$`A_Y \to f_* f^{-1} A_Y` of the constant section. This is
{name}`Functor.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv` at the top open; it is
stated over {lean}`⊤ : Opens X`, which is {lean}`(Opens.map f).obj ⊤` by definition, so that
{tactic}`simp` applies it to global sections. -/
@[reassoc (attr := simp)]
lemma toSheafify_app_top_comp_sheafPullbackConstantSheafIso_inv_hom_app (A : C) :
    (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj A)).app (op ⊤) ≫
      ((Opens.map f).sheafPullbackConstantSheafIso C _ _ A).inv.hom.app (op ⊤) =
    (toSheafify (Opens.grothendieckTopology Y) ((Functor.const (Opens Y)ᵒᵖ).obj A)).app (op ⊤) ≫
      (((Opens.map f).sheafAdjunctionContinuous C (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology X)).unit.app
          ((constantSheaf (Opens.grothendieckTopology Y) C).obj A)).hom.app (op ⊤) :=
  congr_app (Functor.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv
    (Opens.map f) C (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) A) (op ⊤)

end

end TopCat.Hom

namespace TopCat.Sheaf

open Limits

variable {A : Type*} [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
variable [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
variable [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
variable [PreservesFilteredColimits (CategoryTheory.forget A)]
variable [(CategoryTheory.forget A).ReflectsIsomorphisms]

/-- The inverse image of a zero sheaf, for instance its restriction to any subset including the
empty one, is the constant sheaf with value a zero object. -/
theorem nonempty_pullback_iso_constantSheaf_of_isZero [Preadditive A] {X Y : TopCat.{w}}
    {F : X.Sheaf A} (hF : IsZero F) (f : Y ⟶ X) {Z : A} (hZ : IsZero Z) :
    Nonempty ((pullback A f).obj F ≅ (constantSheaf (Opens.grothendieckTopology Y) A).obj Z) :=
  ⟨(pullback A f).mapIso (hF.iso (Sheaf.isZero_constantSheaf_obj _ isTerminalTop hZ)) ≪≫
    (Opens.map f).sheafPullbackConstantSheafIso A _ _ _⟩

end TopCat.Sheaf
