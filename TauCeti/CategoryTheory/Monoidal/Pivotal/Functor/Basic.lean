/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Symmetric
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# Pivotal functors

A strong monoidal functor $`F \colon C \longrightarrow D` between rigid categories carries a
canonical isomorphism $`\delta_X \colon F(X^\vee) \cong F(X)^\vee`, given by
{name}`CategoryTheory.Functor.mapRightDualIso` at $`X`. When $`C` and $`D` are pivotal, with pivotal
isomorphisms $`\varphi`, the functor $`F` is _pivotal_ if it carries the pivotal structure of $`C`
to that of $`D`: $`F(\varphi_X) = \varphi_{F X} \gg (\delta_X)^\vee \gg \delta_{X^\vee}^{-1}`, an
identity of morphisms $`F(X) \longrightarrow F(X^{\vee\vee})` along the path
$`F(X) \longrightarrow F(X)^{\vee\vee} \longrightarrow F(X^\vee)^\vee \longrightarrow F(X^{\vee\vee})`.
Equivalently, $`F` is pivotal exactly when $`F(\varphi_X) \gg \kappa_X = \varphi_{F X}` for every
$`X`, where $`\kappa_X \colon F(X^{\vee\vee}) \cong F(X)^{\vee\vee}`, given by
{name}`CategoryTheory.Functor.mapDoubleRightDualIso` at $`X`, is the bidual comparison.

The identity functor is pivotal, and a composite of pivotal functors is pivotal. A pivotal functor
preserves the left and right traces, and hence the left and right dimensions, up to the unit
comparison $`\varepsilon_F \colon \mathbb{1}_D \longrightarrow F(\mathbb{1}_C)`: for instance
$`\operatorname{rightTrace}(F(f)) = \varepsilon_F \gg F(\operatorname{rightTrace}(f)) \gg \eta_F`.
Between spherical categories it therefore preserves the trace and the quantum dimension.

A braided functor carries the Drinfeld isomorphism $`u_X` of $`X` to that of $`F(X)`, up to the
comparisons $`\delta`; equivalently, $`F(u_X) \gg \kappa_X = u_{F X}`. Consequently every braided
functor between symmetric rigid categories is pivotal for their canonical pivotal structures.

## Main declarations

* {forward}`CategoryTheory.Functor.IsPivotal`: a strong monoidal functor between pivotal categories
  that preserves the pivotal structure;
* {forward}`CategoryTheory.Functor.isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom`:
  the pivotal condition in terms of the bidual comparison;
* {forward}`CategoryTheory.Functor.isPivotal_id`,
  {forward}`CategoryTheory.Functor.isPivotal_id_iff_eq`, and
  {forward}`CategoryTheory.Functor.isPivotal_comp`: identities and composites of pivotal functors
  are pivotal, and $`\mathbf{1}_C` is pivotal between two pivotal structures on $`C` iff they agree;
* {forward}`CategoryTheory.Functor.rightTrace_map` and
  {forward}`CategoryTheory.Functor.leftTrace_map`: a pivotal functor preserves the two traces, with
  the corollaries {forward}`CategoryTheory.Functor.rightDim_map`,
  {forward}`CategoryTheory.Functor.leftDim_map`, {forward}`CategoryTheory.Functor.trace_map` and
  {forward}`CategoryTheory.Functor.quantumDim_map`;
* {forward}`CategoryTheory.Functor.map_drinfeldIso_hom_comp_mapRightDualIso_hom`: a braided functor
  preserves Drinfeld isomorphisms, restated along the bidual comparison by
  {forward}`CategoryTheory.Functor.map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom` and
  {forward}`CategoryTheory.Functor.map_drinfeldIso_inv`;
* {forward}`CategoryTheory.Functor.isPivotal_of_braided`: a braided functor between symmetric rigid
  categories is pivotal.

## References

* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937), §2.1
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §4.7
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open TauCeti

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [MonoidalCategory C]
variable {D : Type*} [Category* D] [MonoidalCategory D]

section Pivotal

variable [RigidCategory C] [PivotalCategory C] [RigidCategory D] [PivotalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- A strong monoidal functor {lean}`F` between pivotal categories is _pivotal_ if it carries the
pivotal isomorphism $`\varphi_X` of {lean}`C` to the pivotal isomorphism $`\varphi_{F X}` of
{lean}`D`, transported along the comparisons $`\delta_X \colon F(X^\vee) \cong F(X)^\vee` and
$`\delta_{X^\vee}`. -/
class IsPivotal : Prop where
  /-- The image of $`\varphi_X` is $`\varphi_{F X} \gg (\delta_X)^\vee \gg \delta_{X^\vee}^{-1}`. -/
  map_pivotalIsoApp_hom (X : C) : F.map (pivotalIsoApp X).hom =
    (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ ≫ (F.mapRightDualIso Xᘁ).inv

/-- The defining identity of a pivotal functor, with the comparison $`\delta_{X^\vee}` moved to the
left: $`F(\varphi_X) \gg \delta_{X^\vee} = \varphi_{F X} \gg (\delta_X)^\vee`. -/
@[reassoc]
theorem map_pivotalIsoApp_hom_comp_mapRightDualIso_hom [F.IsPivotal] (X : C) :
    F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ := by
  rw [IsPivotal.map_pivotalIsoApp_hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

variable {F} in
/-- A monoidal functor is pivotal as soon as
$`F(\varphi_X) \gg \delta_{X^\vee} = \varphi_{F X} \gg (\delta_X)^\vee` for every $`X`. -/
theorem IsPivotal.mk' (h : ∀ X : C, F.map (pivotalIsoApp X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
    (pivotalIsoApp (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ) : F.IsPivotal where
  map_pivotalIsoApp_hom X := by rw [← Category.assoc, Iso.eq_comp_inv, h]

variable {F} in
/-- A monoidal functor is pivotal if and only if it carries $`\varphi_X` to $`\varphi_{F X}` along
the bidual comparison $`\kappa_X \colon F(X^{\vee\vee}) \cong F(X)^{\vee\vee}`, that is,
$`F(\varphi_X) \gg \kappa_X = \varphi_{F X}` for every $`X`. -/
theorem isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom :
    F.IsPivotal ↔ ∀ X : C,
      F.map (pivotalIsoApp X).hom ≫ (F.mapDoubleRightDualIso X).hom =
        (pivotalIsoApp (F.obj X)).hom := by
  refine ⟨fun _ X => ?_, fun h => ⟨fun X => ?_⟩⟩
  · rw [IsPivotal.map_pivotalIsoApp_hom, Category.assoc, ← mapDoubleRightDualIso_inv,
      Iso.inv_hom_id, Category.comp_id]
  · rw [← mapDoubleRightDualIso_inv, ← h X, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The identity functor is pivotal. -/
instance isPivotal_id : (𝟭 C).IsPivotal where
  map_pivotalIsoApp_hom X := by simp

/-- The identity functor {lean}`𝟭 C` is pivotal from a pivotal structure {lean}`P` to a pivotal
structure {lean}`Q` if and only if $`P = Q`. -/
@[simp]
theorem isPivotal_id_iff_eq {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (P Q : PivotalCategory C) :
    @IsPivotal C _ _ C _ _ _ P _ Q (𝟭 C) _ ↔ P = Q := by
  constructor
  · intro h
    have hEq := (@isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom
      C _ _ C _ _ _ P _ Q (𝟭 C) _).mp h
    apply PivotalCategory.ext
    ext X
    have hX := hEq X
    simp only [Functor.id_obj, Functor.id_map, mapDoubleRightDualIso_id, Iso.refl_hom,
      Category.comp_id] at hX
    exact (@pivotalIso_hom_app C _ _ _ P X).trans
      (hX.trans (@pivotalIso_hom_app C _ _ _ Q X).symm)
  · rintro rfl
    let := P
    infer_instance

/-- A composite of pivotal functors is pivotal. -/
instance isPivotal_comp {E : Type*} [Category* E] [MonoidalCategory E] [RigidCategory E]
    [PivotalCategory E] (G : D ⥤ E) [G.Monoidal] [F.IsPivotal] [G.IsPivotal] :
    (F ⋙ G).IsPivotal where
  map_pivotalIsoApp_hom X := by
    -- Expand the comparisons of `F ⋙ G` and the images of `φ` under `F` and then `G`.
    simp only [mapRightDualIso_comp, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Functor.comp_map, IsPivotal.map_pivotalIsoApp_hom, Functor.map_comp,
      comp_rightAdjointMate, Category.assoc, Functor.comp_obj]
    -- The comparison `δ` of `G` slides past the image of that of `F`.
    rw [reassoc_of% (mapRightDualIso_inv_naturality (F := G) (F.mapRightDualIso X).hom)]

/-- *A pivotal functor preserves the right trace*: the right trace of {lean}`F.map f` is the image
of the right trace of {lean}`f`, read in $`𝟙_D \longrightarrow 𝟙_D` through the unit comparison of
{lean}`F`. -/
theorem rightTrace_map [F.IsPivotal] {X : C} (f : X ⟶ X) :
    rightTrace (F.map f) = ε F ≫ F.map (rightTrace f) ≫ η F := by
  rw [rightTrace_eq_pivotalIsoApp, rightTrace_eq_pivotalIsoApp]
  simp only [Functor.map_comp, map_whiskerRight, Category.assoc, μ_δ_assoc]
  -- Rewrite the image of the evaluation of `(Xᘁ, Xᘁᘁ)` and of the coevaluation of `(X, Xᘁ)`
  -- through the comparisons `δ`, and use that `F` is pivotal to replace `F.map φ_X ≫ δ_{Xᘁ}`.
  rw [← mapRightDualIso_hom_whiskerRight_evaluation,
    ← comp_whiskerRight_assoc (F.map (pivotalIsoApp X).hom),
    F.map_pivotalIsoApp_hom_comp_mapRightDualIso_hom, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, ← coevaluation_whiskerLeft_mapRightDualIso_inv_assoc]
  -- The comparison `δ_X` now slides around the loop and cancels against its inverse.
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, whiskerLeft_inv_hom_assoc]

/-- *A pivotal functor preserves the left trace*: the left trace of {lean}`F.map f` is the image of
the left trace of {lean}`f`, read in $`𝟙_D \longrightarrow 𝟙_D` through the unit comparison of
{lean}`F`. -/
theorem leftTrace_map [F.IsPivotal] {X : C} (f : X ⟶ X) :
    leftTrace (F.map f) = ε F ≫ F.map (leftTrace f) ≫ η F := by
  rw [← rightTrace_rightAdjointMate, ← rightTrace_rightAdjointMate, ← F.rightTrace_map,
    ← rightTrace_conj (F.mapRightDualIso X), mapRightDualIso_hom_naturality, Iso.inv_hom_id_assoc]

/-- A pivotal functor preserves the right dimension. -/
theorem rightDim_map [F.IsPivotal] (X : C) :
    rightDim (F.obj X) = ε F ≫ F.map (rightDim X) ≫ η F := by
  rw [← rightTrace_id, ← rightTrace_id, ← F.map_id, F.rightTrace_map]

/-- A pivotal functor preserves the left dimension. -/
theorem leftDim_map [F.IsPivotal] (X : C) :
    leftDim (F.obj X) = ε F ≫ F.map (leftDim X) ≫ η F := by
  rw [← leftTrace_id, ← leftTrace_id, ← F.map_id, F.leftTrace_map]

variable [SphericalCategory C] [SphericalCategory D]

/-- A pivotal functor between spherical categories preserves the trace. -/
theorem trace_map [F.IsPivotal] {X : C} (f : X ⟶ X) :
    trace (F.map f) = ε F ≫ F.map (trace f) ≫ η F := by
  rw [trace_eq_rightTrace, trace_eq_rightTrace, F.rightTrace_map]

/-- A pivotal functor between spherical categories preserves the quantum dimension. -/
theorem quantumDim_map [F.IsPivotal] (X : C) :
    quantumDim (F.obj X) = ε F ≫ F.map (quantumDim X) ≫ η F := by
  rw [quantumDim_eq_rightDim, quantumDim_eq_rightDim, F.rightDim_map]

end Pivotal

section Braided

variable [BraidedCategory C] [RightRigidCategory C] [BraidedCategory D] [RightRigidCategory D]
variable (F : C ⥤ D) [F.Braided]

/-- A braided functor carries the Drinfeld isomorphism of {lean}`X` to that of {lean}`F.obj X`,
transported along the comparisons $`\delta_X \colon F(X^\vee) \cong F(X)^\vee` and
$`\delta_{X^\vee}`. -/
@[reassoc]
theorem map_drinfeldIso_hom_comp_mapRightDualIso_hom (X : C) :
    F.map (drinfeldIso X).hom ≫ (F.mapRightDualIso Xᘁ).hom =
      (drinfeldIso (F.obj X)).hom ≫ ((F.mapRightDualIso X).hom)ᘁ := by
  refine ExactPairing.rightHom_ext (X := F.obj Xᘁ) ?_
  -- Both sides evaluate to the braided evaluation of `(F.obj X, F.obj Xᘁ)`: on the left, this is
  -- the image of the corresponding identity in `C`.
  have h : F.map ((drinfeldIso X).hom ▷ Xᘁ) ≫ F.map (ε_ Xᘁ Xᘁᘁ) =
      F.map (β_ X Xᘁ).hom ≫ F.map (ε_ X Xᘁ) := by
    rw [← F.map_comp, drinfeldIso_hom_comp_evaluation, F.map_comp]
  simp only [comp_whiskerRight, Category.assoc, mapRightDualIso_hom_whiskerRight_evaluation,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, μ_natural_left_assoc,
    reassoc_of% h, LaxBraided.braided_assoc, drinfeldIso_hom_comp_evaluation,
    BraidedCategory.braiding_naturality_right_assoc]

/-- A braided functor carries the Drinfeld isomorphism of {lean}`X` to that of {lean}`F.obj X` along
the bidual comparison $`\kappa_X \colon F(X^{\vee\vee}) \cong F(X)^{\vee\vee}`:
$`F(u_X) \gg \kappa_X = u_{F X}`. -/
@[reassoc]
theorem map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom (X : C) :
    F.map (drinfeldIso X).hom ≫ (F.mapDoubleRightDualIso X).hom = (drinfeldIso (F.obj X)).hom := by
  rw [mapDoubleRightDualIso_hom, map_drinfeldIso_hom_comp_mapRightDualIso_hom_assoc,
    ← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id, Category.comp_id]

/-- A braided functor carries the inverse Drinfeld isomorphism of {lean}`X` to that of
{lean}`F.obj X`, after the bidual comparison: $`F(u_X^{-1}) = \kappa_X \gg u_{F X}^{-1}`. -/
theorem map_drinfeldIso_inv (X : C) :
    F.map (drinfeldIso X).inv =
      (F.mapDoubleRightDualIso X).hom ≫ (drinfeldIso (F.obj X)).inv := by
  rw [Iso.eq_comp_inv, ← map_drinfeldIso_hom_comp_mapDoubleRightDualIso_hom, ← F.map_comp_assoc,
    Iso.inv_hom_id, F.map_id, Category.id_comp]

end Braided

section Symmetric

variable [SymmetricCategory C] [RigidCategory C] [SymmetricCategory D] [RigidCategory D]

/-- A braided functor between symmetric rigid categories is pivotal for their canonical pivotal
structures. -/
instance isPivotal_of_braided (F : C ⥤ D) [F.Braided] : F.IsPivotal :=
  IsPivotal.mk' fun X => by
    simpa only [pivotalIsoApp_eq_drinfeldIso] using F.map_drinfeldIso_hom_comp_mapRightDualIso_hom X

end Symmetric

end CategoryTheory.Functor
