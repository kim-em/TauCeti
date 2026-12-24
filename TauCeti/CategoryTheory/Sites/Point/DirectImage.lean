/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Point.Category
import scripts.DocRoles

set_option doc.verso true

/-!
# Stalks of direct images at points of a site

Let $`F \colon (C, J) \to (D, K)` be a functor, $`\Phi` a point of $`(D, K)` and $`\Psi` a point of
$`(C, J)`. A natural map of fibres
$`\eta \colon \operatorname{fiber}_\Psi \to \operatorname{fiber}_\Phi \circ F` chooses, for each
point of $`\Psi` over $`U`, a lift over $`F(U)`, naturally in $`U`. It induces a natural map from
the $`\Psi`-stalk of the restriction $`P \circ F^{\mathrm{op}}` of a presheaf $`P` on $`D` to the
$`\Phi`-stalk of $`P`
({forward (full := CategoryTheory.GrothendieckTopology.Point.presheafPushforwardCompPresheafFiber)}`Point.presheafPushforwardCompPresheafFiber`),
and, for continuous $`F`, from the $`\Psi`-stalk of the direct image $`F_* S` of a sheaf $`S` to the
$`\Phi`-stalk of $`S`
({forward (full := CategoryTheory.GrothendieckTopology.Point.sheafPushforwardCompSheafFiber)}`Point.sheafPushforwardCompSheafFiber`).
Both take the germ of a section over $`U` to its germ over $`F(U)` at the chosen lift.

## Main declarations

* {forward (full := CategoryTheory.GrothendieckTopology.Point.presheafPushforwardCompPresheafFiber)}`Point.presheafPushforwardCompPresheafFiber`,
  {forward (full := CategoryTheory.GrothendieckTopology.Point.sheafPushforwardCompSheafFiber)}`Point.sheafPushforwardCompSheafFiber`:
  the stalk maps.
* {forward (full := CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_presheafPushforwardCompPresheafFiber_app)}`Point.toPresheafFiber_presheafPushforwardCompPresheafFiber_app`,
  {forward (full := CategoryTheory.GrothendieckTopology.Point.toSheafFiber_sheafPushforwardCompSheafFiber_app)}`Point.toSheafFiber_sheafPushforwardCompSheafFiber_app`:
  their germ rules.
* {forward (full := CategoryTheory.GrothendieckTopology.Point.sheafPushforwardCompSheafFiber_comp_app)}`Point.sheafPushforwardCompSheafFiber_comp_app`,
  {forward (full := CategoryTheory.GrothendieckTopology.Point.sheafPushforwardCompSheafFiber_precompose_app)}`Point.sheafPushforwardCompSheafFiber_precompose_app`,
  {forward (full := CategoryTheory.GrothendieckTopology.Point.sheafPushforwardCompSheafFiber_id_app)}`Point.sheafPushforwardCompSheafFiber_id_app`:
  compatibility with composition of site functors, natural transformations of site functors and the
  identity site functor, where the map becomes Mathlib's
  {name (full := CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber)}`Point.Hom.sheafFiber`.

## References

* A. Grothendieck, J.-L. Verdier, _SGA 4_, Exposé IV, §6.2.
* [Stacks Project, Lemma 59.55.3](https://stacks.math.columbia.edu/tag/0959).
-/

public section

universe w

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology.Point

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} (Φ : Point.{w} K) (F : C ⥤ D) {Ψ : Point.{w} J}
  (η : Ψ.fiber ⟶ F ⋙ Φ.fiber) (A : Type*) [Category* A] [HasColimitsOfSize.{w, w} A]

/-- A map from the fibre of {lean}`Ψ` to the fibre of {lean}`Φ` after {lean}`F` induces a natural
map from the {lean}`Ψ`-stalk of the restriction of a presheaf along {lean}`F` to the {lean}`Φ`-stalk
of the presheaf. -/
noncomputable def presheafPushforwardCompPresheafFiber :
    (Functor.whiskeringLeft _ _ A).obj F.op ⋙ Ψ.presheafFiber ⟶ Φ.presheafFiber where
  app P := Ψ.presheafFiberDesc (fun U y ↦ Φ.toPresheafFiber (F.obj U) (η.app U y) P) <| by
    intro U V a x
    -- Restriction along `a` in `F.op ⋙ P` is restriction along `F.map a` in `P`.
    refine (Φ.toPresheafFiber_w (F.map a) (η.app U x) P).trans ?_
    congr 1
    exact (ConcreteCategory.congr_hom (η.naturality a) x).symm
  naturality P Q g := Ψ.presheafFiber_hom_ext fun U y ↦ by simp

/-- On germs, the presheaf stalk map takes the section over {lean}`U` to its germ over
{lean}`F.obj U` at the image of the chosen fibre element. -/
@[reassoc (attr := simp)]
theorem toPresheafFiber_presheafPushforwardCompPresheafFiber_app
    (P : Dᵒᵖ ⥤ A) (U : C) (y : Ψ.fiber.obj U) :
    Ψ.toPresheafFiber U y (F.op ⋙ P) ≫ (Φ.presheafPushforwardCompPresheafFiber F η A).app P =
      Φ.toPresheafFiber (F.obj U) (η.app U y) P :=
  Ψ.toPresheafFiber_presheafFiberDesc (P := F.op ⋙ P)
    (fun U y ↦ Φ.toPresheafFiber (F.obj U) (η.app U y) P) (by intros; simp) U y

variable [F.IsContinuous J K]

/-- A map from the fibre of {lean}`Ψ` to the fibre of {lean}`Φ` after {lean}`F` induces a natural
map from the {lean}`Ψ`-stalk of a direct image to the {lean}`Φ`-stalk of the original sheaf. -/
noncomputable def sheafPushforwardCompSheafFiber :
    F.sheafPushforwardContinuous A J K ⋙ Ψ.sheafFiber ⟶ Φ.sheafFiber :=
  Functor.whiskerLeft (sheafToPresheaf K A) (presheafPushforwardCompPresheafFiber Φ F η A)

/-- On germs, the stalk map takes the section over {lean}`U` to its germ over {lean}`F.obj U` at the
image of the chosen fibre element. -/
@[simp]
theorem toSheafFiber_sheafPushforwardCompSheafFiber_app
    (S : Sheaf K A) (U : C) (y : Ψ.fiber.obj U) :
    Ψ.toSheafFiber U y ((F.sheafPushforwardContinuous A J K).obj S) ≫
      (Φ.sheafPushforwardCompSheafFiber F η A).app S =
        Φ.toSheafFiber (F.obj U) (η.app U y) S := by
  rw [toSheafFiber_def, toSheafFiber_def]
  exact Φ.toPresheafFiber_presheafPushforwardCompPresheafFiber_app F η A S.obj U y

-- Explicit: `@[reassoc]` would give the right side the source of the left side, the sections of
-- the direct image over `U`, so later rewrites on the right side would not match.
/-- The germ rule {name}`Point.toSheafFiber_sheafPushforwardCompSheafFiber_app` for the stalk map
followed by a further map {lean}`h` out of the {lean}`Φ`-stalk. -/
@[simp]
theorem toSheafFiber_sheafPushforwardCompSheafFiber_app_assoc
    (S : Sheaf K A) (U : C) (y : Ψ.fiber.obj U) {Z : A} (h : Φ.sheafFiber.obj S ⟶ Z) :
    Ψ.toSheafFiber U y ((F.sheafPushforwardContinuous A J K).obj S) ≫
      (Φ.sheafPushforwardCompSheafFiber F η A).app S ≫ h =
        Φ.toSheafFiber (F.obj U) (η.app U y) S ≫ h :=
  (Category.assoc _ _ _).symm.trans
    (eq_whisker (Φ.toSheafFiber_sheafPushforwardCompSheafFiber_app F η A S U y) h)

/-- Restriction to the final stalk along a composite is restriction along its two factors. -/
theorem sheafPushforwardCompSheafFiber_comp_app
    {E : Type*} [Category* E] {L : GrothendieckTopology E}
    (Ξ : Point.{w} L) (G : D ⥤ E) [G.IsContinuous K L]
    (θ : Φ.fiber ⟶ G ⋙ Ξ.fiber) (S : Sheaf L A) :
    letI := Functor.isContinuous_comp F G J K L
    Ψ.sheafFiber.map ((Functor.sheafPushforwardContinuousComp F G A J K L).hom.app S) ≫
        (Ξ.sheafPushforwardCompSheafFiber (F ⋙ G)
          (η ≫ Functor.whiskerLeft F θ ≫ (Functor.associator F G Ξ.fiber).inv) A).app S =
      (Φ.sheafPushforwardCompSheafFiber F η A).app
          ((G.sheafPushforwardContinuous A K L).obj S) ≫
        (Ξ.sheafPushforwardCompSheafFiber G θ A).app S := by
  let := Functor.isContinuous_comp F G J K L
  refine Ψ.sheafFiber_hom_ext fun U x ↦ ?_
  rw [toSheafFiber_naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [toSheafFiber_sheafPushforwardCompSheafFiber_app_assoc,
    toSheafFiber_sheafPushforwardCompSheafFiber_app,
    toSheafFiber_sheafPushforwardCompSheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousComp_hom_app_hom_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app]
  -- The identity is taken in the sections of the direct image along `F ⋙ G` over `U`.
  exact Category.id_comp _

/-- Replacing the site functor by a natural transformation transports the chosen fibre
elements by that transformation. -/
theorem sheafPushforwardCompSheafFiber_precompose_app
    {F' : C ⥤ D} [F'.IsContinuous J K] (α : F ⟶ F') (S : Sheaf K A) :
    Ψ.sheafFiber.map ((Functor.sheafPushforwardContinuousNatTrans α A J K).app S) ≫
        (Φ.sheafPushforwardCompSheafFiber F η A).app S =
      (Φ.sheafPushforwardCompSheafFiber F' (η ≫ Functor.whiskerRight α Φ.fiber) A).app S := by
  refine Ψ.sheafFiber_hom_ext fun U y ↦ ?_
  rw [toSheafFiber_naturality_assoc, toSheafFiber_sheafPushforwardCompSheafFiber_app,
    toSheafFiber_sheafPushforwardCompSheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousNatTrans_app_hom, Functor.whiskerRight_app,
    NatTrans.op_app, NatTrans.comp_app]
  -- Restriction along `α.app U` starts in the sections of the direct image along `F'` over `U`.
  exact Φ.toSheafFiber_w (α.app U) (η.app U y) S

/-- Along the identity site functor, the stalk map for a morphism of points {lean}`f` is the stalk
map {name (full := CategoryTheory.GrothendieckTopology.Point.Hom.sheafFiber)}`Point.Hom.sheafFiber`
of {lean}`f`, once the direct image is identified with the sheaf itself. -/
theorem sheafPushforwardCompSheafFiber_id_app {Φ₁ Φ₂ : Point.{w} J} (f : Φ₁ ⟶ Φ₂)
    (S : Sheaf J A) :
    (Φ₁.sheafPushforwardCompSheafFiber (𝟭 C) (f.hom ≫ (Functor.leftUnitor Φ₁.fiber).inv) A).app S =
      Φ₂.sheafFiber.map ((Functor.sheafPushforwardContinuousId A J).hom.app S) ≫
        (Hom.sheafFiber f).app S := by
  refine Φ₂.sheafFiber_hom_ext (S := (Functor.sheafPushforwardContinuous (𝟭 C) A J J).obj S)
    fun U y ↦ ?_
  rw [toSheafFiber_sheafPushforwardCompSheafFiber_app, toSheafFiber_naturality_assoc]
  dsimp only [Functor.id_obj]
  rw [Hom.toSheafFiber_sheafFiber_app]
  simp only [Functor.sheafPushforwardContinuousId_hom_app_hom_app, NatTrans.comp_app,
    Functor.leftUnitor_inv_app]
  -- The identity is taken in the sections of the direct image along `𝟭 C` over `U`.
  exact (Category.id_comp _).symm

/-- Along the identity site functor and the identity fibre map, the stalk map is the stalk of
the identification of the direct image with the sheaf itself. -/
@[simp]
theorem sheafPushforwardCompSheafFiber_leftUnitor_inv_app (Θ : Point.{w} J) (S : Sheaf J A) :
    (Θ.sheafPushforwardCompSheafFiber (𝟭 C) (Functor.leftUnitor Θ.fiber).inv A).app S =
      Θ.sheafFiber.map ((Functor.sheafPushforwardContinuousId A J).hom.app S) := by
  simpa using Θ.sheafPushforwardCompSheafFiber_id_app A (𝟙 Θ) S

end CategoryTheory.GrothendieckTopology.Point
