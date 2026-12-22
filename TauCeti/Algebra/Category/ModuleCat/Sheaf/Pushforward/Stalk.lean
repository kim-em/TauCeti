/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Topology.Sheaves.Functors
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Skyscraper
import scripts.DocRoles

set_option doc.verso true

/-!
# Stalk maps of morphisms of ringed spaces and pushforwards of skyscrapers

A morphism of ringed spaces $`(f, \varphi) : (Y, \mathcal{O}_Y) \to (X, \mathcal{O}_X)` is a
continuous map $`f : Y \to X` with a morphism of sheaves of rings
$`\varphi : \mathcal{O}_X \to f_* \mathcal{O}_Y`. Following Mathlib's module pullback
and pushforward {name}`SheafOfModules.pushforward` along $`\varphi`, $`\varphi` is a morphism
from $`\operatorname{ringCatSheaf}(\mathcal{O}_X)` to the pushforward of
$`\operatorname{ringCatSheaf}(\mathcal{O}_Y)` along
{name (full := TopologicalSpace.Opens.map)}`Opens.map` of $`f`. This file constructs the stalk map
$`\mathcal{O}_{X,f(y)} \to \mathcal{O}_{Y,y}` of $`(f, \varphi)`, a morphism of commutative rings,
and computes it on germs; {forward}`TauCeti.SheafOfModules.stalkAlgebra` makes $`\mathcal{O}_{Y,y}`
an algebra over $`\mathcal{O}_{X,f(y)}` through it. Stalks of module pushforwards and pullbacks are
compared along it.

For a point $`y` of $`Y` and an $`\mathcal{O}_{Y,y}`-module $`T`, the pushforward along $`\varphi`
of the skyscraper at $`y` with value $`T` is the skyscraper at $`f(y)` with value $`T`, an
$`\mathcal{O}_{X,f(y)}`-module by restriction of scalars along the stalk map
({forward}`TauCeti.SheafOfModules.pushforwardSkyscraperIso`). Together with the adjunction between
pullback and pushforward, this computes linear maps out of the stalks of a pulled-back module.

## Main declarations

* {forward}`TauCeti.SheafOfModules.ringStalkMap`: the stalk map
  $`\mathcal{O}_{X,f(y)} \longrightarrow \mathcal{O}_{Y,y}` of $`(f, \varphi)`, computed on germs by
  {forward}`TauCeti.SheafOfModules.ringStalkMap_germ`;
* {forward}`TauCeti.SheafOfModules.pushforwardSkyscraperIso`: $`f_*(y_* T) \cong (f(y))_* T`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))

/-- The stalk map $`\mathcal{O}_{X,f(y)} \to \mathcal{O}_{Y,y}` of a morphism of ringed spaces
$`(f, \varphi)`: Mathlib's stalk map
{name (full := AlgebraicGeometry.PresheafedSpace.Hom.stalkMap)}`PresheafedSpace.Hom.stalkMap` of the
morphism of presheafed spaces given by {lean}`f` and the morphism of presheaves of commutative rings
$`\operatorname{commRingCatHom}(\varphi) : \mathcal{O}_X \longrightarrow f_* \mathcal{O}_Y`. -/
def ringStalkMap (y : Y) :
    TopCat.Presheaf.stalk 𝒪X.obj (f y) ⟶ TopCat.Presheaf.stalk 𝒪Y.obj y :=
  AlgebraicGeometry.PresheafedSpace.Hom.stalkMap
    (X := ⟨Y, 𝒪Y.obj⟩) (Y := ⟨X, 𝒪X.obj⟩) ⟨f, (commRingCatHom φ :)⟩ y

/-- The stalk map of $`(f, \varphi)` sends the germ of {lean}`r` at {lean}`f y` to the germ of
$`\varphi r` at {lean}`y`. -/
@[simp]
theorem ringStalkMap_germ (y : Y) (U : Opens X) (hy : f y ∈ U) (r : 𝒪X.obj.obj (op U)) :
    ringStalkMap φ y (TopCat.Presheaf.germ 𝒪X.obj U (f y) hy r) =
      TopCat.Presheaf.germ 𝒪Y.obj ((Opens.map f).obj U) y hy (φ.hom.app (op U) r) :=
  AlgebraicGeometry.PresheafedSpace.stalkMap_germ_apply
    (X := ⟨Y, 𝒪Y.obj⟩) (Y := ⟨X, 𝒪X.obj⟩) ⟨f, (commRingCatHom φ :)⟩ U y hy r

/-- The stalk $`\mathcal{O}_{Y,y}` as an algebra over $`\mathcal{O}_{X,f(y)}` through the stalk map
of $`(f, \varphi)`. It is not an instance, since {lean}`φ` cannot be found by instance search;
statements over it introduce it with {tactic}`letI`. -/
abbrev stalkAlgebra (y : Y) :
    Algebra ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) :=
  (ringStalkMap φ y).hom.toAlgebra

section Pushforward

variable (y : Y) (T : Type u) [AddCommGroup T] [Module ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) T]
  [Module ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) T]

/-- The pushforward along $`(f, \varphi)` of the skyscraper at {lean}`y` with value {lean}`T` is the
skyscraper at {lean}`f y` with value {lean}`T`, for any $`\mathcal{O}_{X,f(y)}`-module structure on
{lean}`T` that is restriction of scalars along the stalk map {lean}`ringStalkMap φ y`. On sections
over $`U` both sides are {lean}`T` when $`f y \in U` and $`0` otherwise. -/
def pushforwardSkyscraperIso (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T),
      a • t = ringStalkMap φ y a • t) :
    (_root_.SheafOfModules.pushforward φ).obj (skyscraper 𝒪Y y T) ≅ skyscraper 𝒪X (f y) T :=
  (_root_.SheafOfModules.fullyFaithfulForget _).preimageIso
    (_root_.PresheafOfModules.isoMk (fun U ↦ LinearEquiv.toModuleIso
      (R := (ringCatSheaf 𝒪X).obj.obj U)
      (X₁ := ((_root_.SheafOfModules.pushforward φ).obj (skyscraper 𝒪Y y T)).val.obj U)
      (m₁ := ModuleCat.isModule _)
      (X₂ := (skyscraper 𝒪X (f y) T).val.obj U) (m₂ := ModuleCat.isModule _)
      { toFun s p := s ⟨p.down⟩
        invFun s p := s ⟨p.down⟩
        map_add' _ _ := rfl
        map_smul' r s := funext fun p ↦ by
          refine (congrArg (· • s ⟨p.down⟩) (ringStalkMap_germ φ y U.unop p.down r).symm).trans ?_
          exact (hT _ _).symm
        left_inv _ := rfl
        right_inv _ := rfl }) (fun _ _ _ ↦ rfl))

/-- On sections, {name}`pushforwardSkyscraperIso` is the identity of the values at {lean}`y`. -/
@[simp]
lemma pushforwardSkyscraperIso_hom_val_app_apply
    (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T), a • t = ringStalkMap φ y a • t)
    (U : (Opens X)ᵒᵖ)
    (s : (skyscraper 𝒪Y y T).val.obj (op ((Opens.map f).obj U.unop))) (p : PLift (f y ∈ U.unop)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      skyscraper_val]
    ((pushforwardSkyscraperIso φ y T hT).hom.val.app U s p = s ⟨p.down⟩) :=
  (rfl)

/-- On sections, the inverse of {name}`pushforwardSkyscraperIso` is the identity of the values at
{lean}`y`. -/
@[simp]
lemma pushforwardSkyscraperIso_inv_val_app_apply
    (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T), a • t = ringStalkMap φ y a • t)
    (U : (Opens X)ᵒᵖ) (s : (skyscraper 𝒪X (f y) T).val.obj U)
    (p : PLift (y ∈ (Opens.map f).obj U.unop)) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      skyscraper_val]
    ((pushforwardSkyscraperIso φ y T hT).inv.val.app U s p = s ⟨p.down⟩) :=
  (rfl)

end Pushforward

end SheafOfModules

end

end TauCeti
