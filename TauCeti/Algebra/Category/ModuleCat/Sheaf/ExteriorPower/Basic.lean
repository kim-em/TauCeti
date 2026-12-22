/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic exterior powers of sheaves of modules

Given a site $`(C, J)` carrying a sheaf of commutative rings $`R` and $`n : \mathbb{N}`, the $`n`-th
exterior power of a sheaf of $`R`-modules $`M` is obtained by taking sectionwise exterior powers
$`\bigwedge^n_{R(U)} M(U)` ({name}`PresheafOfModulesOfCommRing.exteriorPower`) and sheafifying,
exactly as the tensor product {name}`TauCeti.SheafOfModules.tensorProduct` sheafifies sectionwise
tensor products. On a scheme $`X`, applying {forward}`SheafOfModules.exteriorPower` to the
structure sheaf of $`X` and $`n` gives an endofunctor of the category of $`\mathcal{O}_X`-modules:
the exterior powers of $`\mathcal{O}_x`-modules from which determinants of vector bundles are built.

## Main declarations

* {forward}`SheafOfModules.exteriorPower` $`R` $`n` is the $`n`-th exterior power, as an endofunctor
  of sheaves of $`R`-modules;
* {forward}`SheafOfModules.exteriorPowerIso` and {forward}`SheafOfModules.exteriorPower_map` are its
  defining identification with the sheafification of the sectionwise exterior power;
* {forward}`SheafOfModules.exteriorPowerAlternatingMap` bundles local wedges as alternating maps;
* {forward}`TauCeti.SheafOfModules.exteriorPowerDesc` descends restriction-compatible alternating
  maps, with evaluation on local wedges given by
  {forward (full := TauCeti.SheafOfModules.exteriorPowerDesc_mk)}`exteriorPowerDesc_mk`;
* {forward}`SheafOfModules.exteriorPower_map_val_app_mk` computes the exterior power of a morphism
  on sheafified wedges of sections;
* {forward}`TauCeti.SheafOfModules.exteriorPower_hom_ext` checks equality of maps out of an exterior
  power on sheafified wedges of local sections;
* {forward}`SheafOfModules.exteriorPowerZeroIso` identifies $`\bigwedge^0 M` with the structure
  sheaf;
* {forward}`SheafOfModules.exteriorPowerOneIso` identifies $`\bigwedge^1 M` with $`M`, and
  {forward}`SheafOfModules.unit_comp_val_exteriorPowerOneIso_hom_app` computes it on the
  sheafification map of the sectionwise first exterior power;
* {forward}`SheafOfModules.presheafPushforwardExteriorPowerIso` identifies the exterior power of the
  pushforward of a presheaf of modules with the pushforward of its exterior power;
* {forward}`SheafOfModules.pushforwardExteriorPowerIso` identifies the pushforward of
  $`\bigwedge^n M` along a continuous and cocontinuous functor with the exterior power of the
  pushforward of $`M`, and {forward}`SheafOfModules.overExteriorPowerIso` specializes it to the
  restriction $`(\bigwedge^n M)|_X \cong \bigwedge^n (M|_X)` to a slice site; both are natural in
  $`M`
  ({forward (full := SheafOfModules.pushforwardExteriorPowerIso_hom_naturality)}`pushforwardExteriorPowerIso_hom_naturality`,
  {forward (full := SheafOfModules.overExteriorPowerIso_hom_naturality)}`overExteriorPowerIso_hom_naturality`).

The restriction comparison lets local computations of exterior powers, such as those on the
charts of a locally free sheaf, be carried out on the restriction to a covering object.
-/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v₁ v₂ u₁ u₂

noncomputable section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (R : Sheaf J CommRingCat.{u})

namespace SheafOfModules

/-- The {lean}`n`-th exterior power of sheaves of {lean}`R`-modules: the sectionwise exterior power
of the underlying presheaf of modules, sheafified. -/
def exteriorPower (n : ℕ) :
    SheafOfModules.{u} (ringCatSheaf R) ⥤ SheafOfModules.{u} (ringCatSheaf R) :=
  (SheafOfModules.forget (ringCatSheaf R)).comp
    ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).comp
      (PresheafOfModules.sheafification (R₀ := (ringCatSheaf R).obj) (𝟙 _)))

variable {R}

/-- The defining identification of the exterior power of a sheaf of modules with the
sheafification of the sectionwise exterior power of its underlying presheaf of modules. -/
def exteriorPowerIso (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (exteriorPower R n).obj M ≅
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).obj
        ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val) :=
  Iso.refl _

/-- The exterior power of a morphism of sheaves of modules is the sheafification of the
sectionwise exterior power of the underlying morphism of presheaves of modules. -/
theorem exteriorPower_map (n : ℕ) {M N : SheafOfModules.{u} (ringCatSheaf R)} (φ : M ⟶ N) :
    (exteriorPower R n).map φ =
      (exteriorPowerIso n M).hom ≫ (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((PresheafOfModulesOfCommRing.exteriorPower n).map φ.val) ≫ (exteriorPowerIso n N).inv :=
  (rfl)

/-- The local wedge of a family of sections, mapped from the sectionwise exterior power
into its sheafification. -/
def exteriorPowerMk (M : SheafOfModules.{u} (ringCatSheaf R)) {n : ℕ} (U : Cᵒᵖ)
    (m : Fin n → M.val.obj U) : ((exteriorPower R n).obj M).val.obj U :=
  (exteriorPowerIso n M).inv.val.app U
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app U
        (ModuleCat.exteriorPower.mk
          (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m))

/-- A local wedge is the image of the sectionwise wedge under sheafification. -/
theorem exteriorPowerMk_def (M : SheafOfModules.{u} (ringCatSheaf R)) {n : ℕ} (U : Cᵒᵖ)
    (m : Fin n → M.val.obj U) :
    M.exteriorPowerMk (R := R) U m =
      (exteriorPowerIso n M).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app U
            (ModuleCat.exteriorPower.mk
              (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m)) :=
  (rfl)

/-- The local wedge, bundled as an alternating map over the ring of sections. -/
def exteriorPowerAlternatingMap (M : SheafOfModules.{u} (ringCatSheaf R)) (n : ℕ)
    (U : Cᵒᵖ) :
    (M.val.obj U) [⋀^Fin n]→ₗ[R.obj.obj U] ((exteriorPower R n).obj M).val.obj U :=
  (((exteriorPowerIso n M).inv.val.app U).hom.comp
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)).app U).hom).compAlternatingMap
        (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U))

/-- The alternating local wedge evaluates to {name}`exteriorPowerMk`. -/
@[simp]
theorem exteriorPowerAlternatingMap_apply (M : SheafOfModules.{u} (ringCatSheaf R)) (n : ℕ)
    (U : Cᵒᵖ) (m : Fin n → M.val.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (M.exteriorPowerAlternatingMap (R := R) n U m = M.exteriorPowerMk (R := R) U m) :=
  (rfl)

/-- Restriction of a local wedge restricts each of its factors. -/
@[simp]
theorem exteriorPower_obj_map_mk (M : SheafOfModules.{u} (ringCatSheaf R)) {n : ℕ}
    {U V : Cᵒᵖ} (f : U ⟶ V) (m : Fin n → M.val.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      Functor.comp_map, CommRingCat.forgetToRingCat_map_hom]
    (((exteriorPower R n).obj M).val.map f (M.exteriorPowerMk (R := R) U m) =
      M.exteriorPowerMk (R := R) V (fun i ↦ M.val.map f (m i))) := by
  let ε := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
      ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val) ≫
    (forget _).map (exteriorPowerIso n M).inv
  simp only [exteriorPowerMk_def]
  exact (PresheafOfModules.naturality_apply ε f _).symm.trans
    (congrArg (ε.app V) (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n M.val f m))

/-- On sections over {lean}`X`, the exterior power of a morphism {lean}`φ` sends the sheafified
wedge $`m_1 \land \cdots \land m_n` to the sheafified wedge
$`\varphi m_1 \land \cdots \land \varphi m_n`. -/
@[simp]
theorem exteriorPower_map_val_app_mk (n : ℕ) {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (φ : M ⟶ N) (X : Cᵒᵖ) (m : Fin n → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val X) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj,
      ObjectProperty.ι_obj, Functor.id_obj]
    (((exteriorPower R n).map φ).val.app X (M.exteriorPowerMk (R := R) X m) =
      N.exteriorPowerMk (R := R) X (fun i ↦ φ.val.app X (m i))) := by
  have hu := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app X)
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.naturality
      ((PresheafOfModulesOfCommRing.exteriorPower n).map φ.val)))
    (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val X) m)
  -- `exteriorPowerIso` is the identity, so this is naturality of the sheafification unit,
  -- followed by the sectionwise wedge formula.
  exact hu.symm.trans (congrArg _ (ModuleCat.exteriorPower.map_mk _ m))

variable (R) in
/-- The zeroth exterior power of a sheaf of modules is the structure sheaf, naturally. -/
def exteriorPowerZeroIso :
    exteriorPower R 0 ≅ (Functor.const _).obj (SheafOfModules.unit (ringCatSheaf R)) :=
  NatIso.ofComponents
    (fun M ↦ exteriorPowerIso 0 M ≪≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).mapIso
        ((PresheafOfModulesOfCommRing.exteriorPowerZeroIso R.obj).app M.val) ≪≫
      TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R)
        (SheafOfModules.unit (ringCatSheaf R)))
    (fun {M N} φ ↦ by
      rw [exteriorPower_map]
      simp only [Iso.trans_hom, Functor.const_obj_map, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.cancel_iso_hom_left]
      -- `erw`: the presheaf-level isomorphism lives over `PresheafOfModulesOfCommRing R.obj`, which
      -- is presheaves of modules over `(ringCatSheaf R).obj` only after unfolding `sheafCompose`
      erw [Iso.trans_hom, Iso.trans_hom, ← Functor.map_comp_assoc, Iso.app_hom,
        NatTrans.naturality, Functor.const_obj_map, Category.comp_id]
      rfl)

variable (R) in
/-- The first exterior power of a sheaf of modules is the sheaf itself, naturally. -/
def exteriorPowerOneIso : exteriorPower R 1 ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M ↦ exteriorPowerIso 1 M ≪≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).mapIso
        ((PresheafOfModulesOfCommRing.exteriorPowerOneIso R.obj).app M.val) ≪≫
      TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) M)
    (fun {M N} φ ↦ by
      rw [exteriorPower_map]
      simp only [Iso.trans_hom, Functor.id_map, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.cancel_iso_hom_left]
      -- `erw`: as in `exteriorPowerZeroIso`, the presheaf-level isomorphism lives over
      -- `PresheafOfModulesOfCommRing R.obj`, which agrees with the ambient category only up to
      -- unfolding `sheafCompose`
      erw [Functor.mapIso_hom, ← Functor.map_comp_assoc, Iso.app_hom, NatTrans.naturality]
      exact ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map_comp_assoc _ _ _).trans
        (congrArg _ (TauCeti.SheafOfModules.sheafificationIso_hom_naturality φ)))

/-- On components, {name}`exteriorPowerZeroIso` is the sheafification of the presheaf-level
identification {name}`PresheafOfModulesOfCommRing.exteriorPowerZeroIso`, followed by the
identification of the sheafified unit with the structure sheaf. -/
@[simp, reassoc]
theorem exteriorPowerZeroIso_hom_app (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (exteriorPowerZeroIso R).hom.app M =
      (exteriorPowerIso 0 M).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          ((PresheafOfModulesOfCommRing.exteriorPowerZeroIso R.obj).hom.app M.val) ≫
        (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R)
          (SheafOfModules.unit (ringCatSheaf R))).hom :=
  (rfl)

/-- The inverse zeroth-power identification is the sheafification of the sectionwise inverse,
preceded by the inverse of the sheafified-unit identification. -/
@[simp, reassoc]
theorem exteriorPowerZeroIso_inv_app (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (exteriorPowerZeroIso R).inv.app M =
      (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R)
        (SheafOfModules.unit (ringCatSheaf R))).inv ≫
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
        ((PresheafOfModulesOfCommRing.exteriorPowerZeroIso R.obj).inv.app M.val) ≫
      (exteriorPowerIso 0 M).inv :=
  (rfl)

/-- On components, {name}`exteriorPowerOneIso` is the sheafification of the presheaf-level
identification {name}`PresheafOfModulesOfCommRing.exteriorPowerOneIso`, followed by the counit
{name}`TauCeti.SheafOfModules.sheafificationIso`. -/
@[simp, reassoc]
theorem exteriorPowerOneIso_hom_app (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (exteriorPowerOneIso R).hom.app M =
      (exteriorPowerIso 1 M).hom ≫
        (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          ((PresheafOfModulesOfCommRing.exteriorPowerOneIso R.obj).hom.app M.val) ≫
        (TauCeti.SheafOfModules.sheafificationIso (ringCatSheaf R) M).hom :=
  (rfl)

/-- On the sheafification map of the sectionwise first exterior power of {lean}`M`, the
identification $`\bigwedge^1 M \cong M` is the sectionwise identification
{name}`PresheafOfModulesOfCommRing.exteriorPowerOneIso`. -/
theorem unit_comp_val_exteriorPowerOneIso_hom_app (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
        ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) 1).obj M.val) ≫
      ((exteriorPowerIso 1 M).inv ≫ (exteriorPowerOneIso R).hom.app M).val =
    (PresheafOfModulesOfCommRing.exteriorPowerOneIso R.obj).hom.app M.val := by
  have e : (exteriorPowerIso 1 M).inv ≫ (exteriorPowerOneIso R).hom.app M =
      (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
          ((PresheafOfModulesOfCommRing.exteriorPowerOneIso R.obj).hom.app M.val) ≫
        (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).counit.app M := by
    rw [exteriorPowerOneIso_hom_app, Iso.inv_hom_id_assoc,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  rw [e]
  -- Move the sectionwise map past the sheafification map, then use a triangle identity.
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).unit.naturality_assoc _ _).symm.trans
      ((congrArg ((PresheafOfModulesOfCommRing.exteriorPowerOneIso R.obj).hom.app M.val ≫ ·)
        ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (ringCatSheaf R).obj)).right_triangle_components M)).trans (Category.comp_id _))

section Pushforward

open TauCeti.SheafOfModules (pushforwardCommRing pushforwardModule pushforwardRingIso
  pushforwardSheafificationIso pushforwardSheafificationNatIso
  pushforwardSheafificationNatIso_hom_app)

variable {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.IsCocontinuous K J] [HasWeakSheafify K AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Exterior powers of presheaves of modules commute with the pushforward of presheaves of modules
underlying $`\operatorname{pushforwardModule}(F, R)`: over $`X`, both sides have sections
$`\bigwedge^n_{R(F(X))} M(F(X))` and the same restriction maps. -/
def presheafPushforwardExteriorPowerIso (n : ℕ) :
    PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n ⋙
        (PresheafOfModules.pushforward (F := F)
            (pushforwardRingIso (J := K) F (ringCatSheaf R)).inv :
          PresheafOfModules.{u} (ringCatSheaf R).obj ⥤
            PresheafOfModules.{u} (ringCatSheaf (pushforwardCommRing (J := K) F R)).obj) ≅
      (PresheafOfModules.pushforward (F := F)
          (pushforwardRingIso (J := K) F (ringCatSheaf R)).inv :
        PresheafOfModules.{u} (ringCatSheaf R).obj ⥤
          PresheafOfModules.{u} (ringCatSheaf (pushforwardCommRing (J := K) F R)).obj) ⋙
        PresheafOfModulesOfCommRing.exteriorPower (R := (pushforwardCommRing (J := K) F R).obj) n :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk (fun _ ↦ Iso.refl _) (fun X Y f ↦ by
      refine ModuleCat.exteriorPower.hom_ext (R := R.obj.obj (Opposite.op (F.obj X.unop))) ?_
      ext x
      exact (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n M (F.op.map f) x).trans
        (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n
          ((PresheafOfModules.pushforward (F := F)
            (pushforwardRingIso (J := K) F (ringCatSheaf R)).inv :
              PresheafOfModules.{u} (ringCatSheaf R).obj ⥤
                PresheafOfModules.{u} (ringCatSheaf (pushforwardCommRing (J := K) F R)).obj).obj M)
          f x).symm))
    (fun _ ↦ by
      ext X : 1
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.IsCocontinuous K J] [HasWeakSheafify K AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- On sections, {name}`presheafPushforwardExteriorPowerIso` is the identity of
$`\bigwedge^n_{R(F(X))} M(F(X))`. -/
@[simp]
theorem presheafPushforwardExteriorPowerIso_hom_app_app (n : ℕ)
    (M : PresheafOfModules.{u} (ringCatSheaf R).obj) (X : Dᵒᵖ) :
    ((presheafPushforwardExteriorPowerIso (K := K) F n).hom.app M).app X = 𝟙 _ :=
  (rfl)

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [F.IsCocontinuous K J] [HasWeakSheafify K AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- On sections, the inverse of {name}`presheafPushforwardExteriorPowerIso` is the identity of
$`\bigwedge^n_{R(F(X))} M(F(X))`. -/
@[simp]
theorem presheafPushforwardExteriorPowerIso_inv_app_app (n : ℕ)
    (M : PresheafOfModules.{u} (ringCatSheaf R).obj) (X : Dᵒᵖ) :
    ((presheafPushforwardExteriorPowerIso (K := K) F n).inv.app M).app X = 𝟙 _ :=
  (rfl)

/-- For each sheaf of modules {lean}`M`, pushforward along a continuous and cocontinuous functor
commutes with the {lean}`n`-th exterior power: $`F_*(\bigwedge^n M) \cong \bigwedge^n (F_* M)`. -/
def pushforwardExteriorPowerIso (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (pushforwardModule (J := K) F R).obj ((exteriorPower R n).obj M) ≅
      (exteriorPower (pushforwardCommRing (J := K) F R) n).obj
        ((pushforwardModule (J := K) F R).obj M) :=
  (pushforwardModule (J := K) F R).mapIso (exteriorPowerIso n M) ≪≫
    pushforwardSheafificationIso F (ringCatSheaf R)
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val) ≪≫
    (PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf (pushforwardCommRing (J := K) F R)).obj)).mapIso
        ((presheafPushforwardExteriorPowerIso (K := K) F n).app M.val) ≪≫
    (exteriorPowerIso n ((pushforwardModule (J := K) F R).obj M)).symm

/-- The forward map of {name}`pushforwardExteriorPowerIso` is the sheafification--pushforward
comparison followed by the sheafified presheaf-level comparison
{name}`presheafPushforwardExteriorPowerIso`, read through the defining identifications of the two
exterior powers. -/
@[simp]
theorem pushforwardExteriorPowerIso_hom (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (pushforwardExteriorPowerIso F n M).hom =
      (pushforwardModule (J := K) F R).map (exteriorPowerIso n M).hom ≫
        (pushforwardSheafificationIso F (ringCatSheaf R)
          ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val)).hom ≫
        (PresheafOfModules.sheafification
          (𝟙 (ringCatSheaf (pushforwardCommRing (J := K) F R)).obj)).map
            ((presheafPushforwardExteriorPowerIso (K := K) F n).hom.app M.val) ≫
        (exteriorPowerIso n ((pushforwardModule (J := K) F R).obj M)).inv :=
  -- `Iso.trans_hom` does not fire: as for `pushforwardTensorProductIso_hom`, the coefficient
  -- sheaves of the middle isomorphisms agree with the outer ones only up to unfolding
  (rfl)

/-- {name}`pushforwardExteriorPowerIso`, assembled as a natural isomorphism from the natural
sheafification--pushforward comparison and the sheafified
{name}`presheafPushforwardExteriorPowerIso`. Its components are {name}`pushforwardExteriorPowerIso`
({forward}`SheafOfModules.pushforwardExteriorPowerIso_hom_eq`). -/
private def pushforwardExteriorPowerNatIso (n : ℕ) :
    exteriorPower R n ⋙ pushforwardModule (J := K) F R ≅
      pushforwardModule (J := K) F R ⋙ exteriorPower (pushforwardCommRing (J := K) F R) n :=
  Functor.isoWhiskerLeft (SheafOfModules.forget (ringCatSheaf R) ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n)
      (pushforwardSheafificationNatIso F (ringCatSheaf R)) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (SheafOfModules.forget (ringCatSheaf R))
      (presheafPushforwardExteriorPowerIso (K := K) F n))
      (PresheafOfModules.sheafification
        (R₀ := (ringCatSheaf (pushforwardCommRing (J := K) F R)).obj)
        (R := ringCatSheaf (pushforwardCommRing (J := K) F R)) (𝟙 _))

private theorem pushforwardExteriorPowerIso_hom_eq (n : ℕ)
    (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (pushforwardExteriorPowerIso F n M).hom =
      (pushforwardExteriorPowerNatIso (K := K) F n).hom.app M :=
  -- the remaining factors agree definitionally (`exteriorPowerIso` is `Iso.refl`), so only the
  -- component of the sheafification--pushforward comparison needs its component lemma
  (congrArg (· ≫ (PresheafOfModules.sheafification
      (𝟙 (ringCatSheaf (pushforwardCommRing (J := K) F R)).obj)).map
        ((presheafPushforwardExteriorPowerIso (K := K) F n).hom.app M.val))
    (pushforwardSheafificationNatIso_hom_app F (ringCatSheaf R)
      ((PresheafOfModulesOfCommRing.exteriorPower (R := R.obj) n).obj M.val))).symm

/-- {name}`pushforwardExteriorPowerIso` is natural in the sheaf of modules. -/
@[reassoc]
theorem pushforwardExteriorPowerIso_hom_naturality (n : ℕ)
    {M N : SheafOfModules.{u} (ringCatSheaf R)} (φ : M ⟶ N) :
    (pushforwardModule (J := K) F R).map ((exteriorPower R n).map φ) ≫
        (pushforwardExteriorPowerIso F n N).hom =
      (pushforwardExteriorPowerIso F n M).hom ≫
        (exteriorPower (pushforwardCommRing (J := K) F R) n).map
          ((pushforwardModule (J := K) F R).map φ) := by
  rw [pushforwardExteriorPowerIso_hom_eq, pushforwardExteriorPowerIso_hom_eq]
  exact (pushforwardExteriorPowerNatIso (K := K) F n).hom.naturality φ

/-- For each object {lean}`X` of the site, the restriction of $`\bigwedge^n M` to the slice site
over {lean}`X` is the {lean}`n`-th exterior power of the restriction of {lean}`M`. -/
def overExteriorPowerIso (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) (X : C)
    [(J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ((exteriorPower R n).obj M).over X ≅ (exteriorPower (R.over X) n).obj (M.over X) :=
  pushforwardExteriorPowerIso (K := J.over X) (Over.forget X) n M

/-- The forward map of {name}`overExteriorPowerIso` is the slice-site instance of
{name}`pushforwardExteriorPowerIso_hom`. -/
@[simp]
theorem overExteriorPowerIso_hom (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) (X : C)
    [(J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (overExteriorPowerIso n M X).hom =
      (pushforwardExteriorPowerIso (K := J.over X) (Over.forget X) n M).hom :=
  (rfl)

/-- {name}`overExteriorPowerIso` is natural in the sheaf of modules. -/
@[reassoc]
theorem overExteriorPowerIso_hom_naturality (n : ℕ) {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (φ : M ⟶ N) (X : C)
    [(J.over X).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    ((exteriorPower R n).map φ).over X ≫ (overExteriorPowerIso n N X).hom =
      (overExteriorPowerIso n M X).hom ≫ (exteriorPower (R.over X) n).map (φ.over X) :=
  pushforwardExteriorPowerIso_hom_naturality (K := J.over X) (Over.forget X) n φ

end Pushforward

end SheafOfModules

namespace TauCeti.SheafOfModules

open _root_.SheafOfModules

variable {R}

/-- Maps from a sheaf exterior power are determined by their values on sheafified wedges of
local sections. -/
theorem exteriorPower_hom_ext (n : ℕ) (M : _root_.SheafOfModules.{u} (ringCatSheaf R))
    {N : _root_.SheafOfModules.{u} (ringCatSheaf R)}
    {f g : (exteriorPower R n).obj M ⟶ N}
    (h : ∀ (U : Cᵒᵖ) (m : Fin n → PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U),
      f.val.app U (M.exteriorPowerMk (R := R) U m) =
        g.val.app U (M.exteriorPowerMk (R := R) U m)) : f = g := by
  rw [← cancel_epi (exteriorPowerIso n M).inv]
  apply ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).homEquiv _ _).injective
  ext U : 1
  apply ModuleCat.exteriorPower.hom_ext
  ext m
  exact h U m

/-- Restriction-compatible alternating maps on local sections descend uniquely to a morphism
from the sheaf exterior power. Uniqueness follows from
{name}`TauCeti.SheafOfModules.exteriorPower_hom_ext`. -/
def exteriorPowerDesc {M N : SheafOfModules.{u} (ringCatSheaf R)} {n : ℕ}
    (a : ∀ U : Cᵒᵖ, (M.val.obj U) [⋀^Fin n]→ₗ[R.obj.obj U] N.val.obj U)
    (ha : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (m : Fin n → M.val.obj U),
      N.val.map f (a U m) = a V (fun i ↦ M.val.map f (m i))) :
    (exteriorPower R n).obj M ⟶ N :=
  (exteriorPowerIso n M).hom ≫
    (PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)).map
      (PresheafOfModulesOfCommRing.homMk
        (fun U ↦ ModuleCat.exteriorPower.desc (a U)) (fun {U V} f ↦ by
          apply ModuleCat.exteriorPower.hom_ext
          ext m
          exact ((congrArg (ModuleCat.exteriorPower.desc (a V))
            (PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk n M.val f m)).trans
              (ModuleCat.exteriorPower.desc_mk (a V) _)).trans
            ((ha f m).symm.trans (congrArg (N.val.map f)
              (ModuleCat.exteriorPower.desc_mk (a U) m).symm)))) ≫
      (TauCeti.SheafOfModules.sheafificationIso _ N).hom

/-- The descended morphism evaluates on a local wedge by the given alternating map. -/
@[simp]
theorem exteriorPowerDesc_mk {M N : SheafOfModules.{u} (ringCatSheaf R)} {n : ℕ}
    (a : ∀ U : Cᵒᵖ, (M.val.obj U) [⋀^Fin n]→ₗ[R.obj.obj U] N.val.obj U)
    (ha : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (m : Fin n → M.val.obj U),
      N.val.map f (a U m) = a V (fun i ↦ M.val.map f (m i)))
    (U : Cᵒᵖ) (m : Fin n → M.val.obj U) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((exteriorPowerDesc a ha).val.app U (M.exteriorPowerMk (R := R) U m) = a U m) := by
  unfold exteriorPowerDesc
  rw [exteriorPowerMk_def]
  -- The defining isomorphism is the identity; this exposes the sheafification unit image.
  change (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
    ((PresheafOfModulesOfCommRing.exteriorPower n).obj M.val)) ≫ _).app U
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U) m) = _
  rw [TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom]
  exact ModuleCat.exteriorPower.desc_mk (a U) m

end TauCeti.SheafOfModules

end
