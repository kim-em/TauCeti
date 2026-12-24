/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Exact pairings under strong monoidal functors

A strong monoidal functor $`F : C \to D` carries an exact pairing
{name}`CategoryTheory.ExactPairing` between $`X` and $`Y` in $`C` to an exact pairing
$`\operatorname{ExactPairing}(F(X), F(Y))` in $`D`: its evaluation and coevaluation are the images
of those of $`(X, Y)`, conjugated by the unit and tensor comparisons of $`F`
({forward}`CategoryTheory.Functor.mapExactPairing`). In particular, a strong monoidal functor
preserves objects with a left or right dual ({forward}`CategoryTheory.Functor.mapHasLeftDual` and
{forward}`CategoryTheory.Functor.mapHasRightDual`).

Since right duals are unique up to unique isomorphism, the image $`F(X^\vee)` of a right dual of
$`X` is canonically isomorphic to the right dual $`F(X)^\vee` of its image
({forward}`CategoryTheory.Functor.mapRightDualIso`). These comparisons are natural with respect to
adjoint mates, are identities for the identity functor, and compose along a composite of functors.
They are the comparisons against which a monoidal functor between pivotal categories is required to
preserve the pivotal structure. They are also natural in the functor: a monoidal natural
transformation $`\tau : F \longrightarrow G` satisfies
$`\tau_{X^\vee} \gg \delta^G_X \gg (\tau_X)^\vee = \delta^F_X` and
$`(\tau_X)^\vee \gg (\delta^F_X)^{-1} \gg \tau_{X^\vee} = (\delta^G_X)^{-1}`. Likewise the image
$`F({}^\vee Y)` of a left dual of $`Y` is canonically isomorphic to the left dual $`{}^\vee F(Y)`
({forward}`CategoryTheory.Functor.mapLeftDualIso`), characterized through the two evaluations.

Between right rigid categories, applying the comparison twice gives the bidual comparison
$`\kappa_X = \delta_{X^\vee} \gg ((\delta_X)^\vee)^{-1} : F(X^{\vee\vee}) \cong F(X)^{\vee\vee}`
({forward}`CategoryTheory.Functor.mapDoubleRightDualIso`). It is natural in $`X`, so it assembles
into a natural isomorphism
$`\operatorname{doubleRightDualFunctor}(C) \ggg F \cong F \ggg \operatorname{doubleRightDualFunctor}(D)`.
It is the identity for the identity functor, satisfies
$`\kappa^{F \ggg G}_X = G(\kappa^F_X) \gg \kappa^G_{F(X)}` for a composite, and commutes with
monoidal natural isomorphisms. It is the comparison along which a braided functor preserves Drinfeld
isomorphisms and a pivotal functor preserves pivotal structures.

Consequently, if $`Y` has a left dual $`X` and both $`Y` and $`F(Y)` are closed, then the internal
Hom comparison
$`F(\underline{\operatorname{Hom}}_C(Y, B)) \to \underline{\operatorname{Hom}}_D(F(Y), F(B))` of
$`F` is an isomorphism ({forward}`CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing`):
{name}`TauCeti.ihomIsoTensorLeft` identifies its source with $`F(X \otimes B)` through the pairing
in $`C`, and its target with $`F(X) \otimes F(B)` through the image pairing in $`D`.

A strong monoidal functor also carries the dual-tensor comparison {name}`TauCeti.dualTensorIhom`
of $`Y`, with components
$`(\underline{\operatorname{Hom}}_C(Y, \mathbb{1}_C)) \otimes Z \to \underline{\operatorname{Hom}}_C(Y, Z)`,
to the dual-tensor comparison of
$`F(Y)`, up to its internal Hom comparisons
({forward}`CategoryTheory.Functor.map_dualTensorIhom_app_comp_ihomComparison`). So when those
comparisons are invertible, invertibility of the dual-tensor comparison of $`F(Y)` reflects back
to the image of that of $`Y` ({forward}`CategoryTheory.Functor.isIso_map_dualTensorIhom_app`). For
restriction of sheaves of modules to the members of a cover, this is how the dual-tensor comparison,
and hence dualizability, is checked locally.

A strong monoidal functor $`F` _sends a self-duality_ {name}`CategoryTheory.ExactPairing` between
$`g` and $`g` to a self-duality {name}`CategoryTheory.ExactPairing` between $`V` and $`V` along an
isomorphism $`e : F(g) \cong V` when the coevaluation and evaluation of $`V` are the images of those
of $`g`, transported along $`e` and the comparisons of $`F` ({forward}`TauCeti.SendsSelfDuality`).
This is the condition in universal properties of monoidal categories presented by self-dual
generators.

The dual transfers are the forward counterparts of Mathlib's
{name (scope := "Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence")}`CategoryTheory.hasLeftDualOfEquivalence`
and
{name (scope := "Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence")}`CategoryTheory.hasRightDualOfEquivalence`
in {module -checked}`Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence`, which pull duals back
along a monoidal equivalence.

## Main declarations

* {forward}`CategoryTheory.Functor.mapExactPairing`: the image of an exact pairing under a strong
  monoidal functor, with evaluation and coevaluation computed by
  {forward}`CategoryTheory.Functor.mapExactPairing_evaluation` and
  {forward}`CategoryTheory.Functor.mapExactPairing_coevaluation`;
* {forward}`CategoryTheory.Functor.tensorHom_δ_comp_tensor_evaluation`: $`F` carries the evaluation
  of a tensor product pairing to that of the image pairings;
* {forward}`CategoryTheory.Functor.map_tensorLeftAdjunction_counit_app`: $`F` carries the counit of
  the adjunction attached to an exact pairing to the counit for the image pairing;
* {forward}`CategoryTheory.Functor.mapHasLeftDual` and
  {forward}`CategoryTheory.Functor.mapHasRightDual`: the image of an object with a left or right
  dual has the image of that dual as a dual;
* {forward}`CategoryTheory.Functor.mapRightDualIso`: the comparison $`F(X^\vee) \cong F(X)^\vee`,
  characterized by {forward}`CategoryTheory.Functor.mapRightDualIso_hom_whiskerRight_evaluation`,
  natural by {forward}`CategoryTheory.Functor.mapRightDualIso_hom_naturality`, and computed for
  identities and composites by {forward}`CategoryTheory.Functor.mapRightDualIso_id` and
  {forward}`CategoryTheory.Functor.mapRightDualIso_comp`; as a mate of the identity it is
  {forward}`CategoryTheory.Functor.mapRightDualIso_hom_eq_rightMate`;
* {forward}`CategoryTheory.Functor.rightDualIso_eq_mapIso`: $`F` carries the comparison between two
  right duals of $`X` to the comparison between right duals of $`F(X)` evaluating through the
  images;
* {forward}`CategoryTheory.Functor.rightDualIso_tensor_eq_mapIso`: likewise for the comparison
  between a right dual of $`X_1 \otimes X_2` and the tensor product of right duals of $`X_2` and
  $`X_1`;
* {forward}`CategoryTheory.Functor.mapLeftDualIso`: the comparison
  $`F({}^\vee Y) \cong {}^\vee F(Y)`, characterized by
  {forward}`CategoryTheory.Functor.whiskerLeft_mapLeftDualIso_hom_evaluation`, with its inverse
  compatible with coevaluation by
  {forward}`CategoryTheory.Functor.coevaluation_mapLeftDualIso_inv_whiskerRight`, and expressed as a
  left mate of the identity by {forward}`CategoryTheory.Functor.mapLeftDualIso_hom_eq_leftMate`;
* {forward}`CategoryTheory.NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate` and
  {forward}`CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom`: the comparison is natural with
  respect to monoidal natural transformations and isomorphisms;
* {forward}`CategoryTheory.NatTrans.tensorHom_app_comp_μ_map_comp_η` and
  {forward}`CategoryTheory.NatTrans.ε_map_comp_δ_comp_tensorHom_app`: a monoidal natural
  transformation between strong monoidal functors is compatible with the images of morphisms into
  and out of the unit, such as an evaluation or a coevaluation;
* {forward}`CategoryTheory.NatTrans.app_comp_rightMate_app`,
  {forward}`CategoryTheory.NatTrans.rightMate_app_comp_app` and their left-mate counterparts: the
  component of such a transformation at one member of an exact pairing is inverse to the mate of its
  component at the other member, with respect to the image pairings. So
  {forward}`CategoryTheory.NatTrans.app_right_eq_of_app_left_eq` and
  {forward}`CategoryTheory.NatTrans.app_left_eq_of_app_right_eq`: two such transformations which
  agree at one member of an exact pairing agree at the other;
* {forward}`TauCeti.doubleRightDualFunctor_mapRightDualIso`: the comparison is the identity for the
  double right dual functor, so that {forward}`CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom`
  specializes to the Freyd–Yetter identity {forward}`CategoryTheory.Iso.hom_app_rightDual` for a
  monoidal natural isomorphism from the identity to the fourth right dual functor;
* {forward}`CategoryTheory.Functor.mapDoubleRightDualIso`: the bidual comparison
  $`F(X^{\vee\vee}) \cong F(X)^{\vee\vee}`, characterized by
  {forward}`CategoryTheory.Functor.mapDoubleRightDualIso_hom_whiskerRight_evaluation`, natural by
  {forward}`CategoryTheory.Functor.mapDoubleRightDualIso_hom_naturality` and
  {forward}`CategoryTheory.Iso.hom_app_comp_mapDoubleRightDualIso_hom`, and computed for identities
  and composites by {forward}`CategoryTheory.Functor.mapDoubleRightDualIso_id` and
  {forward}`CategoryTheory.Functor.mapDoubleRightDualIso_comp`;
* {forward}`CategoryTheory.Functor.mapDoubleRightDualNatIso`: the bidual comparisons as a natural
  isomorphism
  $`\operatorname{doubleRightDualFunctor}(C) \ggg F \cong F \ggg \operatorname{doubleRightDualFunctor}(D)`;
* {forward}`CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing`: the internal Hom
  comparison of a strong monoidal functor is invertible at an object with a left dual;
* {forward}`CategoryTheory.Functor.map_dualTensorIhom_app_comp_ihomComparison` and
  {forward}`CategoryTheory.Functor.isIso_map_dualTensorIhom_app`: the dual-tensor comparison under a
  strong monoidal functor;
* {forward}`TauCeti.SendsSelfDuality`: a strong monoidal functor sends one self-duality to another
  along an isomorphism.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

/-- The image of an exact pairing under a strong monoidal functor {lean}`F`. The evaluation of
{lean}`(F.obj X, F.obj Y)` is the image of the evaluation of $`(X, Y)`, preceded by the tensor
comparison and followed by the inverse unit comparison; dually for the coevaluation. -/
@[instance_reducible]
def mapExactPairing (X Y : C) [ExactPairing X Y] : ExactPairing (F.obj X) (F.obj Y) where
  coevaluation' := ε F ≫ F.map (η_ X Y) ≫ δ F X Y
  evaluation' := μ F Y X ≫ F.map (ε_ X Y) ≫ η F
  coevaluation_evaluation' := by
    -- Expand the image of the zigzag identity of `(X, Y)` through the comparisons of `F`.
    have h := congrArg F.map (ExactPairing.coevaluation_evaluation X Y)
    simp only [Functor.map_comp, map_whiskerLeft, map_associator_inv, map_whiskerRight,
      map_rightUnitor, map_leftUnitor_inv, Category.assoc, μ_δ_assoc, cancel_epi] at h
    rw [← cancel_mono (ε F ▷ F.obj Y ≫ μ F (𝟙_ C) Y)]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, whiskerRight_η_ε_assoc, h, whiskerLeft_ε_η_assoc]
  evaluation_coevaluation' := by
    -- Expand the image of the zigzag identity of `(X, Y)` through the comparisons of `F`.
    have h := congrArg F.map (ExactPairing.evaluation_coevaluation X Y)
    simp only [Functor.map_comp, map_whiskerLeft, map_associator, map_whiskerRight,
      map_leftUnitor, map_rightUnitor_inv, Category.assoc, μ_δ_assoc, cancel_epi] at h
    rw [← cancel_mono (F.obj X ◁ ε F ≫ μ F X (𝟙_ C))]
    simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, whiskerLeft_η_ε_assoc, h, whiskerRight_ε_η_assoc]

variable {F}

/-- The evaluation of the image of an exact pairing under a strong monoidal functor. -/
@[simp]
theorem mapExactPairing_evaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.evaluation D _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F :=
  (rfl)

/-- The coevaluation of the image of an exact pairing under a strong monoidal functor. -/
@[simp]
theorem mapExactPairing_coevaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.coevaluation D _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      ε F ≫ F.map (η_ X Y) ≫ δ F X Y :=
  (rfl)

/-- *A strong monoidal functor carries the evaluation of a tensor product pairing to that of the
image pairings*: if exact pairings {lean}`q₁` of {lean}`(F.obj X₁, F.obj Y₁)` and {lean}`q₂` of
{lean}`(F.obj X₂, F.obj Y₂)` evaluate through the images of the evaluations of $`(X_1, Y_1)` and
$`(X_2, Y_2)`, then so does their tensor product pairing, up to the tensor comparisons of {lean}`F`.
-/
theorem tensorHom_δ_comp_tensor_evaluation {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (q₁ : ExactPairing (F.obj X₁) (F.obj Y₁))
    (q₂ : ExactPairing (F.obj X₂) (F.obj Y₂))
    (h₁ : @ExactPairing.evaluation _ _ _ _ _ q₁ = μ F Y₁ X₁ ≫ F.map (ε_ X₁ Y₁) ≫ η F)
    (h₂ : @ExactPairing.evaluation _ _ _ _ _ q₂ = μ F Y₂ X₂ ≫ F.map (ε_ X₂ Y₂) ≫ η F) :
    (δ F Y₂ Y₁ ⊗ₘ δ F X₁ X₂) ≫ ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁) =
      μ F (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) ≫ F.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) ≫ η F := by
  rw [ExactPairing.tensor_evaluation_eq_comp, ExactPairing.tensor_evaluation_eq_comp, h₁, h₂]
  simp only [Functor.map_comp, map_associator, map_whiskerLeft, map_whiskerRight,
    map_associator_inv, map_leftUnitor, Category.assoc, μ_δ_assoc]
  -- Both sides are now composites of whiskered tensor comparisons of `F`, which cancel.
  simp only [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_right_assoc, μ_δ_assoc, MonoidalCategory.comp_whiskerRight]

/-- A strong monoidal functor carries the counit of the adjunction
{lean}`tensorLeft Y ⊣ tensorLeft X` attached to an exact pairing {lean}`ExactPairing X Y` to the
counit for the image pairing {lean}`F.mapExactPairing X Y`, preceded by the tensor comparisons of
{lean}`F`. -/
theorem map_tensorLeftAdjunction_counit_app (X Y : C) [ExactPairing X Y] (T : C) :
    letI := F.mapExactPairing X Y
    F.map ((tensorLeftAdjunction X Y).counit.app T) =
      δ F Y (X ⊗ T) ≫ F.obj Y ◁ δ F X T ≫
        (tensorLeftAdjunction (F.obj X) (F.obj Y)).counit.app (F.obj T) := by
  simp only [TauCeti.tensorLeftAdjunction_counit_app]
  -- Reassociate the two tensor comparisons to cancel the image of the associator.
  rw [δ_comp_whiskerLeft_δ_assoc, Iso.hom_inv_id_assoc]
  -- Expand the image evaluation and cancel the tensor comparison on the pairing.
  rw [← comp_whiskerRight_assoc, mapExactPairing_evaluation, δ_μ_assoc]
  -- Move the image of evaluation through the remaining comparison and apply unit coherence.
  rw [comp_whiskerRight_assoc, δ_natural_left_assoc, left_unitality_hom]
  simp only [Functor.map_comp]

variable (F)

/-- A strong monoidal functor carries an object with a left dual to an object with a left dual, the
image of the dual. Not an instance: the dual it produces depends on {lean}`F`, and several functors
may have the same object as a value. -/
@[instance_reducible]
def mapHasLeftDual (Y : C) [HasLeftDual Y] : HasLeftDual (F.obj Y) where
  leftDual := F.obj (ᘁY)
  exact := F.mapExactPairing (ᘁY) Y

/-- A strong monoidal functor carries an object with a right dual to an object with a right
dual, the image of the dual. Not an instance, for the reason given on
{name}`CategoryTheory.Functor.mapHasLeftDual`. -/
@[instance_reducible]
def mapHasRightDual (X : C) [HasRightDual X] : HasRightDual (F.obj X) where
  rightDual := F.obj (Xᘁ)
  exact := F.mapExactPairing X (Xᘁ)

variable {F}

/-- The left dual of {lean}`F.obj Y` produced by {name}`CategoryTheory.Functor.mapHasLeftDual` is
the image of the left dual of {lean}`Y`. -/
@[simp]
theorem mapHasLeftDual_leftDual (Y : C) [HasLeftDual Y] :
    @HasLeftDual.leftDual D _ _ (F.obj Y) (F.mapHasLeftDual Y) = F.obj (ᘁY) :=
  (rfl)

/-- The right dual of {lean}`F.obj X` produced by {name}`CategoryTheory.Functor.mapHasRightDual` is
the image of the right dual of {lean}`X`. -/
@[simp]
theorem mapHasRightDual_rightDual (X : C) [HasRightDual X] :
    @HasRightDual.rightDual D _ _ (F.obj X) (F.mapHasRightDual X) = F.obj (Xᘁ) :=
  (rfl)

/-! ### The comparison between the image of a dual and the dual of an image -/

variable (F)

/-- The canonical isomorphism {lean}`F.obj Xᘁ ≅ (F.obj X)ᘁ` between the image of the right dual of
{lean}`X` under a strong monoidal functor and the right dual of {lean}`F.obj X`: both are right
duals of {lean}`F.obj X`, the first through the image pairing {lean}`F.mapExactPairing X Xᘁ`. -/
noncomputable def mapRightDualIso (X : C) [HasRightDual X] [_hFX : HasRightDual (F.obj X)] :
    F.obj Xᘁ ≅ (F.obj X)ᘁ :=
  rightDualIso (F.mapExactPairing X Xᘁ) HasRightDual.exact

variable {F}

/-- Through {lean}`F.mapRightDualIso X`, the evaluation of {lean}`(F.obj X, (F.obj X)ᘁ)` is the
image of the evaluation of {lean}`(X, Xᘁ)`. This characterizes {lean}`F.mapRightDualIso X`, by
{name}`CategoryTheory.ExactPairing.rightHom_ext`. -/
@[reassoc]
theorem mapRightDualIso_hom_whiskerRight_evaluation (X : C) [HasRightDual X]
    [_hFX : HasRightDual (F.obj X)] :
    (F.mapRightDualIso X).hom ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
      μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ η F :=
  ExactPairing.rightDualIso_hom_whiskerRight_evaluation _ _

/-- Through the inverse of {lean}`F.mapRightDualIso X`, the coevaluation of
{lean}`(F.obj X, (F.obj X)ᘁ)` is the image of the coevaluation of {lean}`(X, Xᘁ)`. -/
@[reassoc]
theorem coevaluation_whiskerLeft_mapRightDualIso_inv (X : C) [HasRightDual X]
    [HasRightDual (F.obj X)] :
    η_ (F.obj X) (F.obj X)ᘁ ≫ F.obj X ◁ (F.mapRightDualIso X).inv =
      ε F ≫ F.map (η_ X Xᘁ) ≫ δ F X Xᘁ := by
  rw [mapRightDualIso, ExactPairing.rightDualIso_inv, ExactPairing.coevaluation_comp_rightMate]
  simp

/-- The comparison {lean}`F.mapRightDualIso X` is the mate of the identity of {lean}`F.obj X`, from
the image pairing {lean}`F.mapExactPairing X Xᘁ` to the chosen pairing of {lean}`F.obj X`. -/
theorem mapRightDualIso_hom_eq_rightMate (X : C) [HasRightDual X] [HasRightDual (F.obj X)] :
    (F.mapRightDualIso X).hom =
      ExactPairing.rightMate HasRightDual.exact (F.mapExactPairing X Xᘁ) (𝟙 (F.obj X)) := by
  rw [mapRightDualIso, ExactPairing.rightDualIso_hom]

/-- The inverse of the comparison {lean}`F.mapRightDualIso X` is the mate of the identity of
{lean}`F.obj X`, from the chosen pairing of {lean}`F.obj X` to the image pairing
{lean}`F.mapExactPairing X Xᘁ`. -/
theorem mapRightDualIso_inv_eq_rightMate (X : C) [HasRightDual X] [HasRightDual (F.obj X)] :
    (F.mapRightDualIso X).inv =
      ExactPairing.rightMate (F.mapExactPairing X Xᘁ) HasRightDual.exact (𝟙 (F.obj X)) := by
  rw [mapRightDualIso, ExactPairing.rightDualIso_inv]

/-- Naturality of {lean}`F.mapRightDualIso`: it intertwines the image of the mate of {lean}`f` with
the mate of the image of {lean}`f`. -/
@[reassoc]
theorem mapRightDualIso_hom_naturality {X Y : C} [HasRightDual X] [HasRightDual Y]
    [HasRightDual (F.obj X)] [HasRightDual (F.obj Y)] (f : X ⟶ Y) :
    F.map (fᘁ) ≫ (F.mapRightDualIso X).hom = (F.mapRightDualIso Y).hom ≫ (F.map f)ᘁ := by
  refine ExactPairing.rightHom_ext (X := F.obj X) ?_
  -- Both sides evaluate to the image of the evaluation `Yᘁ ◁ f ≫ ε_ Y Yᘁ` of `fᘁ`.
  have h : F.map (fᘁ ▷ X) ≫ F.map (ε_ X Xᘁ) = F.map (Yᘁ ◁ f) ≫ F.map (ε_ Y Yᘁ) := by
    rw [← F.map_comp, rightAdjointMate_comp_evaluation, F.map_comp]
  simp only [comp_whiskerRight, Category.assoc, mapRightDualIso_hom_whiskerRight_evaluation,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, μ_natural_left_assoc,
    μ_natural_right_assoc, reassoc_of% h]

/-- Naturality of the inverse of {lean}`F.mapRightDualIso`. -/
@[reassoc]
theorem mapRightDualIso_inv_naturality {X Y : C} [HasRightDual X] [HasRightDual Y]
    [HasRightDual (F.obj X)] [HasRightDual (F.obj Y)] (f : X ⟶ Y) :
    (F.map f)ᘁ ≫ (F.mapRightDualIso X).inv = (F.mapRightDualIso Y).inv ≫ F.map (fᘁ) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapRightDualIso_hom_naturality, Iso.inv_hom_id_assoc]

variable (F) in
/-- A strong monoidal functor carries the comparison {lean}`rightDualIso p₁ p₂ : Y₁ ≅ Y₂` between
two right duals of {lean}`X` to the comparison between any two right duals {lean}`F.obj Y₁` and
{lean}`F.obj Y₂` of {lean}`F.obj X` whose evaluations are those of the image pairings. -/
theorem rightDualIso_eq_mapIso {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂)
    (q₁ : ExactPairing (F.obj X) (F.obj Y₁)) (q₂ : ExactPairing (F.obj X) (F.obj Y₂))
    (h₁ : @ExactPairing.evaluation _ _ _ _ _ q₁ =
      μ F Y₁ X ≫ F.map (@ExactPairing.evaluation _ _ _ _ _ p₁) ≫ η F)
    (h₂ : @ExactPairing.evaluation _ _ _ _ _ q₂ =
      μ F Y₂ X ≫ F.map (@ExactPairing.evaluation _ _ _ _ _ p₂) ≫ η F) :
    rightDualIso q₁ q₂ = F.mapIso (rightDualIso p₁ p₂) := by
  refine Iso.ext (@ExactPairing.rightHom_ext _ _ _ (F.obj X) (F.obj Y₂) _ q₂ _ _ ?_)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, h₁, h₂, Functor.mapIso_hom,
    μ_natural_left_assoc, ← F.map_comp_assoc,
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation]

variable (F) in
/-- A strong monoidal functor carries the comparison
{lean}`rightDualIso p ExactPairing.tensor : Y ≅ Y₂ ⊗ Y₁` between a right dual of $`X_1 \otimes X_2`
and the tensor product of right duals of {lean}`X₂` and {lean}`X₁` to the comparison
{lean}`F.obj Y ≅ F.obj Y₂ ⊗ F.obj Y₁` between the corresponding right duals of
{lean}`F.obj X₁ ⊗ F.obj X₂`, up to the tensor comparison of {lean}`F`. The pairings {lean}`q`,
{lean}`q₁` and {lean}`q₂` of the images are any whose evaluations are those of the image pairings,
through the tensor comparisons of {lean}`F`. -/
theorem rightDualIso_tensor_eq_mapIso {X₁ X₂ Y₁ Y₂ Y : C} [ExactPairing X₁ Y₁]
    [ExactPairing X₂ Y₂] (p : ExactPairing (X₁ ⊗ X₂) Y)
    (q : ExactPairing (F.obj X₁ ⊗ F.obj X₂) (F.obj Y))
    (q₁ : ExactPairing (F.obj X₁) (F.obj Y₁)) (q₂ : ExactPairing (F.obj X₂) (F.obj Y₂))
    (h : @ExactPairing.evaluation _ _ _ _ _ q = F.obj Y ◁ μ F X₁ X₂ ≫ μ F Y (X₁ ⊗ X₂) ≫
      F.map (@ExactPairing.evaluation _ _ _ _ _ p) ≫ η F)
    (h₁ : @ExactPairing.evaluation _ _ _ _ _ q₁ = μ F Y₁ X₁ ≫ F.map (ε_ X₁ Y₁) ≫ η F)
    (h₂ : @ExactPairing.evaluation _ _ _ _ _ q₂ = μ F Y₂ X₂ ≫ F.map (ε_ X₂ Y₂) ≫ η F) :
    rightDualIso q (ExactPairing.tensor (X₁ := F.obj X₁) (X₂ := F.obj X₂) (Y₁ := F.obj Y₁)
        (Y₂ := F.obj Y₂)) =
      F.mapIso (rightDualIso p (ExactPairing.tensor (X₁ := X₁) (X₂ := X₂) (Y₁ := Y₁)
        (Y₂ := Y₂))) ≪≫ (μIso F Y₂ Y₁).symm := by
  -- Through the tensor comparisons of `F`, the evaluation of the tensor product of `q₁` and `q₂`
  -- is the image of that of `(X₁ ⊗ X₂, Y₂ ⊗ Y₁)`.
  have ht : δ F Y₂ Y₁ ▷ (F.obj X₁ ⊗ F.obj X₂) ≫ ε_ (F.obj X₁ ⊗ F.obj X₂) (F.obj Y₂ ⊗ F.obj Y₁) =
      F.obj (Y₂ ⊗ Y₁) ◁ μ F X₁ X₂ ≫ μ F (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) ≫ F.map (ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) ≫
        η F := by
    rw [← F.tensorHom_δ_comp_tensor_evaluation q₁ q₂ h₁ h₂, tensorHom_def', Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, μ_δ, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  refine Iso.ext (ExactPairing.rightHom_ext (X := F.obj X₁ ⊗ F.obj X₂) ?_)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, h, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, μIso_inv, MonoidalCategory.comp_whiskerRight, Category.assoc, ht,
    ← whisker_exchange_assoc, μ_natural_left_assoc, ← F.map_comp_assoc,
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation]

/-- For the identity functor, the comparison between the image of a dual and the dual of an image
is the identity. Only {lean}`X` needs a right dual; it is passed explicitly as the right dual of
{lean}`(𝟭 C).obj X`, which instance search does not unfold to {lean}`X`. -/
@[simp]
theorem mapRightDualIso_id (X : C) [hX : HasRightDual X] :
    (𝟭 C).mapRightDualIso X (_hFX := hX) = Iso.refl _ := by
  ext
  refine ExactPairing.rightHom_ext (X := X) (Y := Xᘁ) ?_
  refine (mapRightDualIso_hom_whiskerRight_evaluation (F := 𝟭 C) X (_hFX := hX)).trans ?_
  simp

/-- For a composite {lean}`F ⋙ G`, the comparison between the image of a dual and the dual of an
image is the image under {lean}`G` of the comparison for {lean}`F`, followed by the comparison for
{lean}`G`. Only the objects involved need right duals; that of {lean}`G.obj (F.obj X)` is passed
explicitly as the right dual of {lean}`(F ⋙ G).obj X`, which instance search does not unfold. -/
@[simp]
theorem mapRightDualIso_comp {E : Type*} [Category* E] [MonoidalCategory E]
    (G : D ⥤ E) [G.Monoidal] (X : C) [HasRightDual X] [HasRightDual (F.obj X)]
    [hGFX : HasRightDual (G.obj (F.obj X))] :
    (F ⋙ G).mapRightDualIso X (_hFX := hGFX) =
      G.mapIso (F.mapRightDualIso X) ≪≫ G.mapRightDualIso (F.obj X) := by
  ext
  refine ExactPairing.rightHom_ext (X := G.obj (F.obj X)) (Y := (G.obj (F.obj X))ᘁ) ?_
  refine (mapRightDualIso_hom_whiskerRight_evaluation (F := F ⋙ G) X (_hFX := hGFX)).trans ?_
  -- Unfold the objects of the composite, so that the evaluation identities of `F` and `G` apply.
  dsimp only [Functor.comp_obj, Iso.trans_hom, Functor.mapIso_hom]
  rw [comp_whiskerRight_assoc, mapRightDualIso_hom_whiskerRight_evaluation, μ_natural_left_assoc,
    ← G.map_comp_assoc, mapRightDualIso_hom_whiskerRight_evaluation]
  simp

variable (F)

/-- The canonical isomorphism {lean}`F.obj (ᘁY) ≅ ᘁ(F.obj Y)` between the image of the left dual of
{lean}`Y` under a strong monoidal functor and the left dual of {lean}`F.obj Y`: both are left duals
of {lean}`F.obj Y`, the first through the image pairing {lean}`F.mapExactPairing (ᘁY) Y`. -/
noncomputable def mapLeftDualIso (Y : C) [HasLeftDual Y] [_hFY : HasLeftDual (F.obj Y)] :
    F.obj (ᘁY) ≅ ᘁ(F.obj Y) :=
  leftDualIso (F.mapExactPairing (ᘁY) Y) HasLeftDual.exact

variable {F}

/-- Through {lean}`F.mapLeftDualIso Y`, the evaluation of {lean}`(ᘁ(F.obj Y), F.obj Y)` is the image
of the evaluation of {lean}`(ᘁY, Y)`. This characterizes {lean}`F.mapLeftDualIso Y`, by
{name}`CategoryTheory.ExactPairing.leftDualHom_ext`. -/
@[reassoc]
theorem whiskerLeft_mapLeftDualIso_hom_evaluation (Y : C) [HasLeftDual Y]
    [_hFY : HasLeftDual (F.obj Y)] :
    F.obj Y ◁ (F.mapLeftDualIso Y).hom ≫ ε_ (ᘁ(F.obj Y)) (F.obj Y) =
      μ F Y (ᘁY) ≫ F.map (ε_ (ᘁY) Y) ≫ η F := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_hom, ExactPairing.leftMate_comp_evaluation,
    id_whiskerRight, Category.id_comp, mapExactPairing_evaluation]

/-- Through the inverse of {lean}`F.mapLeftDualIso Y`, the coevaluation of
{lean}`(ᘁ(F.obj Y), F.obj Y)` is the image of the coevaluation of {lean}`(ᘁY, Y)`. -/
@[reassoc]
theorem coevaluation_mapLeftDualIso_inv_whiskerRight (Y : C) [HasLeftDual Y]
    [_hFY : HasLeftDual (F.obj Y)] :
    η_ (ᘁ(F.obj Y)) (F.obj Y) ≫ (F.mapLeftDualIso Y).inv ▷ F.obj Y =
      ε F ≫ F.map (η_ (ᘁY) Y) ≫ δ F (ᘁY) Y := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_inv, ExactPairing.coevaluation_comp_leftMate]
  simp

/-- The comparison {lean}`F.mapLeftDualIso Y` is the left mate of the identity of {lean}`F.obj Y`,
from the image pairing {lean}`F.mapExactPairing (ᘁY) Y` to the chosen pairing of {lean}`F.obj Y`. -/
theorem mapLeftDualIso_hom_eq_leftMate (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)] :
    (F.mapLeftDualIso Y).hom =
      ExactPairing.leftMate HasLeftDual.exact (F.mapExactPairing (ᘁY) Y) (𝟙 (F.obj Y)) := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_hom]

/-- The inverse of the comparison {lean}`F.mapLeftDualIso Y` is the left mate of the identity of
{lean}`F.obj Y`, from the chosen pairing of {lean}`F.obj Y` to the image pairing
{lean}`F.mapExactPairing (ᘁY) Y`. -/
theorem mapLeftDualIso_inv_eq_leftMate (Y : C) [HasLeftDual Y] [HasLeftDual (F.obj Y)] :
    (F.mapLeftDualIso Y).inv =
      ExactPairing.leftMate (F.mapExactPairing (ᘁY) Y) HasLeftDual.exact (𝟙 (F.obj Y)) := by
  rw [mapLeftDualIso, ExactPairing.leftDualIso_inv]

/-! ### Internal Hom comparisons -/

variable (F)

/-- A strong monoidal functor inverts the internal Hom comparison at an object {lean}`Y` with a left
dual {lean}`X`: both $`F(\underline{\operatorname{Hom}}_C(Y, B))` and
$`\underline{\operatorname{Hom}}_D(F(Y), F(B))` are identified with $`F(X) \otimes F(B)`, through
the pairing and its image. -/
theorem ihomComparison_isIso_of_exactPairing (X Y : C) [ExactPairing X Y] [Closed Y]
    [Closed (F.obj Y)] :
    IsIso (F.ihomComparison Y) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro B
  let := F.mapExactPairing X Y
  refine ihomComparison_isIso_of_tensor_comparison F Y B
    ((TauCeti.ihomIsoTensorLeft (F.obj X) (F.obj Y)).app (F.obj B))
    (F.mapIso ((TauCeti.ihomIsoTensorLeft X Y).app B) ≪≫ (μIso F X B).symm) ?_
  -- Both evaluations are the evaluation of a pairing, in `C` and in `D`; expand the image of the
  -- former through the comparisons of `F`.
  rw [← TauCeti.whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation (D := X) (Y := Y) B]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, μIso_inv, Iso.app_inv,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev, mapExactPairing_evaluation,
    MonoidalCategory.comp_whiskerRight, Functor.map_comp, map_whiskerLeft, map_associator_inv,
    map_whiskerRight, μ_δ_assoc, curriedTensor_obj_obj, LaxMonoidal.left_unitality,
    whiskerRight_η_ε_assoc]

/-- A strong monoidal functor carries the dual-tensor comparison of {lean}`Y` to that of
{lean}`F.obj Y`: after the internal Hom comparison, the image of
$`(Y \longrightarrow[C] 𝟙_C) \otimes Z \longrightarrow (Y \longrightarrow[C] Z)` is the dual-tensor
comparison of {lean}`F.obj Y` at {lean}`F.obj Z`, preceded by the tensor comparison of {lean}`F` and
the comparison {lean}`F.obj (Y ⟶[C] 𝟙_ C) ⟶ (F.obj Y ⟶[D] 𝟙_ D)` of the duals. -/
@[reassoc]
theorem map_dualTensorIhom_app_comp_ihomComparison (Y Z : C) [Closed Y] [Closed (F.obj Y)] :
    F.map ((TauCeti.dualTensorIhom Y).app Z) ≫ (F.ihomComparison Y).app Z =
      δ F (Y ⟶[C] 𝟙_ C) Z ≫
        ((F.ihomComparison Y).app (𝟙_ C) ≫ (ihom (F.obj Y)).map (η F)) ▷ F.obj Z ≫
        (TauCeti.dualTensorIhom (F.obj Y)).app (F.obj Z) := by
  apply uncurry_injective
  simp only [uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev, ihomComparison_ev, μ_natural_right_assoc,
    ← F.map_comp]
  -- Move the dual comparison past the associator and evaluate it.
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]
  -- The rest is coherence; fold the associator of `D` into the image of that of `C`.
  simp [← LaxMonoidal.associativity_inv_assoc]

/-- If the internal Hom comparisons of a strong monoidal functor {lean}`F` at {lean}`Y` are
invertible at {lean}`Z` and at the unit, and the dual-tensor comparison of {lean}`F.obj Y` is
invertible at {lean}`F.obj Z`, then the image of the dual-tensor comparison of {lean}`Y` at
{lean}`Z` is invertible. -/
theorem isIso_map_dualTensorIhom_app (Y Z : C) [Closed Y] [Closed (F.obj Y)]
    [IsIso ((F.ihomComparison Y).app Z)]
    [IsIso ((F.ihomComparison Y).app (𝟙_ C))]
    [IsIso ((TauCeti.dualTensorIhom (F.obj Y)).app (F.obj Z))] :
    IsIso (F.map ((TauCeti.dualTensorIhom Y).app Z)) := by
  have : IsIso (F.map ((TauCeti.dualTensorIhom Y).app Z) ≫
      (F.ihomComparison Y).app Z) := by
    rw [map_dualTensorIhom_app_comp_ihomComparison]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((F.ihomComparison Y).app Z)

end CategoryTheory.Functor

/-! ### Sending a self-duality along an isomorphism -/

namespace TauCeti

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A strong monoidal functor {lean}`F : D ⥤ C` *sends the self-duality of {lean}`g` to the
self-duality of {lean}`V` along {lean}`e : F.obj g ≅ V`* when the coevaluation and the evaluation of
{lean}`V` are the images under {lean}`F` of those of {lean}`g`, composed with the unit and tensor
comparisons of {lean}`F` and with {lean}`e`. -/
structure SendsSelfDuality {g : D} [ExactPairing g g] (F : D ⥤ C) [F.Monoidal] (V : C)
    [ExactPairing V V] (e : F.obj g ≅ V) : Prop where
  /-- The coevaluation of {lean}`g` is sent to the coevaluation of {lean}`V`. -/
  coevaluation : ε F ≫ F.map (η_ g g) = η_ V V ≫ (e.inv ⊗ₘ e.inv) ≫ μ F g g
  /-- The evaluation of {lean}`g` is sent to the evaluation of {lean}`V`. -/
  evaluation : (e.inv ⊗ₘ e.inv) ≫ μ F g g ≫ F.map (ε_ g g) ≫ η F = ε_ V V

/-- A functor sending a self-duality along an isomorphism preserves its closed circle,
using the unit comparisons to view its image as a scalar. -/
@[reassoc]
theorem SendsSelfDuality.coevaluation_comp_evaluation {g : D} [ExactPairing g g]
    {F : D ⥤ C} [F.Monoidal] {V : C} [ExactPairing V V] {e : F.obj g ≅ V}
    (h : SendsSelfDuality F V e) :
    ε F ≫ F.map (η_ g g ≫ ε_ g g) ≫ η F = η_ V V ≫ ε_ V V := by
  rw [Functor.map_comp_assoc, reassoc_of% h.coevaluation, h.evaluation]

/-- Sending a self-duality along an isomorphism is preserved by composition of strong
monoidal functors. The composite identification is the mapped first identification followed
by the second. -/
theorem SendsSelfDuality.comp {E : Type*} [Category* E] [MonoidalCategory E]
    {g : C} [ExactPairing g g] {W : D} [ExactPairing W W] {V : E} [ExactPairing V V]
    {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal]
    {eF : F.obj g ≅ W} {eG : G.obj W ≅ V}
    (hF : SendsSelfDuality F W eF) (hG : SendsSelfDuality G V eG) :
    SendsSelfDuality (F ⋙ G) V (G.mapIso eF ≪≫ eG) where
  coevaluation := by
    simp only [comp_ε, comp_μ, Functor.comp_map, Iso.trans_inv, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc]
    rw [← G.map_comp, hF.coevaluation]
    simp only [Functor.map_comp, map_tensor, Category.assoc]
    rw [← Category.assoc, hG.coevaluation]
    simp
  evaluation := by
    simp only [comp_η, comp_μ, Functor.comp_map, Iso.trans_inv, Functor.mapIso_inv,
      ← tensorHom_comp_tensorHom, Category.assoc]
    rw [μ_natural_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc, ← G.map_comp_assoc]
    simp only [Category.assoc]
    rw [hF.evaluation]
    exact hG.evaluation

end TauCeti

/-! ### Naturality of the dual comparison in the functor -/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

/-- A monoidal natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors
is compatible with the images of a morphism $`f : X \otimes Y \longrightarrow 𝟙_C` into the unit,
such as an evaluation:
$`(\tau_X \otimes \tau_Y) \gg \mu^G \gg G f \gg \eta^G = \mu^F \gg F f \gg \eta^F`. In particular
{lean}`τ` carries the evaluation of the image pairing {lean}`F.mapExactPairing` to that of
{lean}`G.mapExactPairing`. -/
@[reassoc]
theorem NatTrans.tensorHom_app_comp_μ_map_comp_η (τ : F ⟶ G) [τ.IsMonoidal] {X Y : C}
    (f : X ⊗ Y ⟶ 𝟙_ C) :
    (τ.app X ⊗ₘ τ.app Y) ≫ μ G X Y ≫ G.map f ≫ η G = μ F X Y ≫ F.map f ≫ η F := by
  have hη : τ.app (𝟙_ C) ≫ η G = η F := by
    rw [← cancel_epi (ε F), IsMonoidal.unit_assoc, ε_η, ε_η]
  rw [← IsMonoidal.tensor_assoc, ← τ.naturality_assoc, hη]

/-- A monoidal natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors
is compatible with the images of a morphism $`g : 𝟙_C \longrightarrow X \otimes Y` out of the unit,
such as a coevaluation:
$`\varepsilon^F \gg F g \gg \delta^F \gg (\tau_X \otimes \tau_Y) = \varepsilon^G \gg G g \gg \delta^G`.
In particular {lean}`τ` carries the coevaluation of the image pairing {lean}`F.mapExactPairing` to
that of {lean}`G.mapExactPairing`. -/
@[reassoc]
theorem NatTrans.ε_map_comp_δ_comp_tensorHom_app (τ : F ⟶ G) [τ.IsMonoidal] {X Y : C}
    (g : 𝟙_ C ⟶ X ⊗ Y) :
    ε F ≫ F.map g ≫ δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = ε G ≫ G.map g ≫ δ G X Y := by
  have hδ : δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y) = τ.app (X ⊗ Y) ≫ δ G X Y := by
    rw [← cancel_epi (μ F X Y), μ_δ_assoc, IsMonoidal.tensor_assoc, μ_δ, Category.comp_id]
  rw [hδ, τ.naturality_assoc, IsMonoidal.unit_assoc]

/-- A monoidal natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors
cancels against the mate of its own component at the left member of an exact pairing: for an exact
pairing $`(X, Y)`, $`\tau_Y \gg m = 𝟙` where $`m : G(Y) \to F(Y)` is the right mate of $`\tau_X`
with respect to the image pairings {lean}`F.mapExactPairing X Y` and {lean}`G.mapExactPairing X Y`.
-/
@[reassoc]
theorem NatTrans.app_comp_rightMate_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    τ.app Y ≫ ExactPairing.rightMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app X) =
      𝟙 _ := by
  let _ := F.mapExactPairing X Y
  -- Both sides evaluate to the image under `F` of the evaluation of `(X, Y)`.
  refine ExactPairing.rightHom_ext (X := F.obj X) ?_
  rw [comp_whiskerRight, Category.assoc, ExactPairing.rightMate_comp_evaluation,
    ← tensorHom_def_assoc, Functor.mapExactPairing_evaluation,
    Functor.mapExactPairing_evaluation, NatTrans.tensorHom_app_comp_μ_map_comp_η,
    id_whiskerRight, Category.id_comp]

/-- A monoidal natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors
cancels against the mate of its own component at the left member of an exact pairing: for an exact
pairing $`(X, Y)`, $`m \gg \tau_Y = 𝟙` where $`m : G(Y) \to F(Y)` is the right mate of $`\tau_X`
with respect to the image pairings {lean}`F.mapExactPairing X Y` and {lean}`G.mapExactPairing X Y`.
-/
@[reassoc]
theorem NatTrans.rightMate_app_comp_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing.rightMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app X) ≫ τ.app Y =
      𝟙 _ := by
  let _ := G.mapExactPairing X Y
  -- Both sides give the image under `G` of the coevaluation of `(X, Y)`.
  refine ExactPairing.rightDualHom_ext (X := G.obj X) ?_
  rw [whiskerLeft_comp, ExactPairing.coevaluation_comp_rightMate_assoc, ← tensorHom_def,
    Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_coevaluation, Category.assoc,
    Category.assoc, NatTrans.ε_map_comp_δ_comp_tensorHom_app, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- A monoidal natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors
cancels against the mate of its own component at the right member of an exact pairing: for an exact
pairing $`(X, Y)`, $`\tau_X \gg m = 𝟙` where $`m : G(X) \to F(X)` is the left mate of $`\tau_Y`
with respect to the image pairings {lean}`F.mapExactPairing X Y` and {lean}`G.mapExactPairing X Y`.
-/
@[reassoc]
theorem NatTrans.app_comp_leftMate_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    τ.app X ≫ ExactPairing.leftMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app Y) =
      𝟙 _ := by
  let _ := F.mapExactPairing X Y
  -- Both sides evaluate to the image under `F` of the evaluation of `(X, Y)`.
  refine ExactPairing.leftDualHom_ext (Y := F.obj Y) ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ExactPairing.leftMate_comp_evaluation,
    ← tensorHom_def'_assoc, Functor.mapExactPairing_evaluation,
    Functor.mapExactPairing_evaluation, NatTrans.tensorHom_app_comp_μ_map_comp_η,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- A monoidal natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors
cancels against the mate of its own component at the right member of an exact pairing: for an exact
pairing $`(X, Y)`, $`m \gg \tau_X = 𝟙` where $`m : G(X) \to F(X)` is the left mate of $`\tau_Y`
with respect to the image pairings {lean}`F.mapExactPairing X Y` and {lean}`G.mapExactPairing X Y`.
-/
@[reassoc]
theorem NatTrans.leftMate_app_comp_app (τ : F ⟶ G) [τ.IsMonoidal] (X Y : C) [ExactPairing X Y] :
    ExactPairing.leftMate (F.mapExactPairing X Y) (G.mapExactPairing X Y) (τ.app Y) ≫ τ.app X =
      𝟙 _ := by
  let _ := G.mapExactPairing X Y
  -- Both sides give the image under `G` of the coevaluation of `(X, Y)`.
  refine ExactPairing.leftHom_ext (Y := G.obj Y) ?_
  rw [comp_whiskerRight, ExactPairing.coevaluation_comp_leftMate_assoc, ← tensorHom_def',
    Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_coevaluation, Category.assoc,
    Category.assoc, NatTrans.ε_map_comp_δ_comp_tensorHom_app, id_whiskerRight, Category.comp_id]

/-- A monoidal natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors
is compatible with the comparisons between images of duals and duals of images:
$`\tau_{X^\vee} \gg \delta^G_X \gg (\tau_X)^\vee = \delta^F_X` as morphisms
{lean}`F.obj Xᘁ ⟶ (F.obj X)ᘁ`. -/
@[reassoc]
theorem NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate (τ : F ⟶ G) [τ.IsMonoidal]
    (X : C) [HasRightDual X] [HasRightDual (F.obj X)] [HasRightDual (G.obj X)] :
    τ.app Xᘁ ≫ (G.mapRightDualIso X).hom ≫ (τ.app X)ᘁ = (F.mapRightDualIso X).hom := by
  -- Both comparisons and `(τ_X)ᘁ` are mates, and `δ^G_X ≫ (τ_X)ᘁ` is the mate of `τ_X` with
  -- respect to the image pairing of `G`, followed by `δ^F_X`.
  have h : (G.mapRightDualIso X).hom ≫ (τ.app X)ᘁ =
      ExactPairing.rightMate (F.mapExactPairing X Xᘁ) (G.mapExactPairing X Xᘁ) (τ.app X) ≫
        (F.mapRightDualIso X).hom := by
    rw [Functor.mapRightDualIso, Functor.mapRightDualIso, ExactPairing.rightDualIso_hom,
      ExactPairing.rightDualIso_hom, TauCeti.rightAdjointMate_eq_rightMate,
      ← ExactPairing.comp_rightMate, ← ExactPairing.comp_rightMate, Category.id_comp,
      Category.comp_id]
  rw [h, NatTrans.app_comp_rightMate_app_assoc]

/-- The coevaluation counterpart of
{name}`CategoryTheory.NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate`: a monoidal
natural transformation $`\tau : F \longrightarrow G` between strong monoidal functors satisfies
$`(\tau_X)^\vee \gg (\delta^F_X)^{-1} \gg \tau_{X^\vee} = (\delta^G_X)^{-1}` as morphisms
{lean}`(G.obj X)ᘁ ⟶ G.obj Xᘁ`. Together, the two identities make the mate $`(\tau_X)^\vee`,
transported through the dual-comparison isomorphisms as
$`\delta^G_X \gg (\tau_X)^\vee \gg (\delta^F_X)^{-1}`, a two-sided inverse of $`\tau_{X^\vee}`. -/
@[reassoc]
theorem NatTrans.rightAdjointMate_comp_mapRightDualIso_inv_comp_app (τ : F ⟶ G) [τ.IsMonoidal]
    (X : C) [HasRightDual X] [HasRightDual (F.obj X)] [HasRightDual (G.obj X)] :
    (τ.app X)ᘁ ≫ (F.mapRightDualIso X).inv ≫ τ.app Xᘁ = (G.mapRightDualIso X).inv := by
  -- `(τ_X)ᘁ ≫ (δ^F_X)⁻¹` is `(δ^G_X)⁻¹` followed by the mate of `τ_X` with respect to the image
  -- pairings.
  have h : (τ.app X)ᘁ ≫ (F.mapRightDualIso X).inv = (G.mapRightDualIso X).inv ≫
      ExactPairing.rightMate (F.mapExactPairing X Xᘁ) (G.mapExactPairing X Xᘁ) (τ.app X) := by
    rw [Functor.mapRightDualIso, Functor.mapRightDualIso, ExactPairing.rightDualIso_inv,
      ExactPairing.rightDualIso_inv, TauCeti.rightAdjointMate_eq_rightMate,
      ← ExactPairing.comp_rightMate, ← ExactPairing.comp_rightMate, Category.id_comp,
      Category.comp_id]
  rw [reassoc_of% h, NatTrans.rightMate_app_comp_app, Category.comp_id]

/-- A monoidal natural isomorphism $`\alpha : F \cong G` intertwines the comparisons between images
of duals and duals of images:
$`\alpha_{X^\vee} \gg \delta^G_X = \delta^F_X \gg (\alpha_X^{-1})^\vee`. -/
@[reassoc]
theorem Iso.hom_app_comp_mapRightDualIso_hom (α : F ≅ G) [α.hom.IsMonoidal] (X : C)
    [HasRightDual X] [HasRightDual (F.obj X)] [HasRightDual (G.obj X)] :
    α.hom.app Xᘁ ≫ (G.mapRightDualIso X).hom = (F.mapRightDualIso X).hom ≫ (α.inv.app X)ᘁ := by
  rw [← NatTrans.app_comp_mapRightDualIso_hom_comp_rightAdjointMate α.hom X, Category.assoc,
    Category.assoc, ← comp_rightAdjointMate, Iso.inv_hom_id_app, rightAdjointMate_id,
    Category.comp_id]

/-- Two monoidal natural transformations between strong monoidal functors which agree at the left
member {lean}`X` of an exact pairing $`(X, Y)` also agree at its right member {lean}`Y`. -/
theorem NatTrans.app_right_eq_of_app_left_eq (τ τ' : F ⟶ G) [τ.IsMonoidal] [τ'.IsMonoidal]
    (X Y : C) [ExactPairing X Y] (h : τ.app X = τ'.app X) : τ.app Y = τ'.app Y := by
  -- `τ_Y` and `τ'_Y` are both inverse to the common mate of `τ_X = τ'_X`.
  rw [← Category.comp_id (τ.app Y), ← NatTrans.rightMate_app_comp_app τ' X Y, ← h,
    NatTrans.app_comp_rightMate_app_assoc]

/-- Two monoidal natural transformations between strong monoidal functors which agree at the
right member {lean}`Y` of an exact pairing $`(X, Y)` also agree at its left member {lean}`X`. -/
theorem NatTrans.app_left_eq_of_app_right_eq (τ τ' : F ⟶ G) [τ.IsMonoidal] [τ'.IsMonoidal]
    (X Y : C) [ExactPairing X Y] (h : τ.app Y = τ'.app Y) : τ.app X = τ'.app X := by
  -- `τ_X` and `τ'_X` are both inverse to the common left mate of `τ_Y = τ'_Y`.
  rw [← Category.comp_id (τ.app X), ← NatTrans.leftMate_app_comp_app τ' X Y, ← h,
    NatTrans.app_comp_leftMate_app_assoc]

end CategoryTheory

namespace CategoryTheory.Functor

open TauCeti

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-! ### The bidual comparison -/

section DoubleRightDual

variable [RightRigidCategory C] [RightRigidCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The bidual comparison $`\kappa_X : F(X^{\vee\vee}) \cong F(X)^{\vee\vee}` of a strong monoidal
functor between right rigid categories: the comparison
$`\delta_{X^\vee} : F(X^{\vee\vee}) \cong F(X^\vee)^\vee`, followed by the inverse of the right dual
$`(\delta_X)^\vee : F(X)^{\vee\vee} \cong F(X^\vee)^\vee` of
$`\delta_X : F(X^\vee) \cong F(X)^\vee`. -/
noncomputable def mapDoubleRightDualIso (X : C) :
    F.obj ((Xᘁ : C)ᘁ) ≅ (((F.obj X)ᘁ : D)ᘁ : D) :=
  F.mapRightDualIso Xᘁ ≪≫ (F.mapRightDualIso X).symm.rightAdjointMate

variable {F}

/-- The bidual comparison is $`\kappa_X = \delta_{X^\vee} \gg (\delta_X^{-1})^\vee`. -/
theorem mapDoubleRightDualIso_hom (X : C) :
    (F.mapDoubleRightDualIso X).hom =
      (F.mapRightDualIso Xᘁ).hom ≫ ((F.mapRightDualIso X).inv)ᘁ := by
  simp [mapDoubleRightDualIso]

/-- The inverse of the bidual comparison is
$`\kappa_X^{-1} = (\delta_X)^\vee \gg \delta_{X^\vee}^{-1}`. -/
theorem mapDoubleRightDualIso_inv (X : C) :
    (F.mapDoubleRightDualIso X).inv =
      ((F.mapRightDualIso X).hom)ᘁ ≫ (F.mapRightDualIso Xᘁ).inv := by
  simp [mapDoubleRightDualIso]

/-- Through the bidual comparison $`\kappa_X`, the evaluation of $`(F(X)^\vee, F(X)^{\vee\vee})` is
the image of the evaluation of $`(X^\vee, X^{\vee\vee})`, after identifying {lean}`(F.obj X)ᘁ` with
{lean}`F.obj Xᘁ` along $`\delta_X`. -/
@[reassoc]
theorem mapDoubleRightDualIso_hom_whiskerRight_evaluation (X : C) :
    (F.mapDoubleRightDualIso X).hom ▷ (F.obj X)ᘁ ≫ ε_ (F.obj X)ᘁ (F.obj X)ᘁᘁ =
      F.obj Xᘁᘁ ◁ (F.mapRightDualIso X).inv ≫ μ F Xᘁᘁ Xᘁ ≫ F.map (ε_ Xᘁ Xᘁᘁ) ≫ η F := by
  rw [mapDoubleRightDualIso_hom, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    mapRightDualIso_hom_whiskerRight_evaluation]

/-- Naturality of the bidual comparison: it intertwines the image of the double mate of {lean}`f`
with the double mate of the image of {lean}`f`. -/
@[reassoc]
theorem mapDoubleRightDualIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    F.map (fᘁᘁ) ≫ (F.mapDoubleRightDualIso Y).hom =
      (F.mapDoubleRightDualIso X).hom ≫ (F.map f)ᘁᘁ := by
  rw [mapDoubleRightDualIso_hom, mapDoubleRightDualIso_hom, mapRightDualIso_hom_naturality_assoc,
    Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
    mapRightDualIso_inv_naturality]

/-- For the identity functor, the bidual comparison is the identity. -/
@[simp]
theorem mapDoubleRightDualIso_id (X : C) : (𝟭 C).mapDoubleRightDualIso X = Iso.refl _ := by
  ext
  simp [mapDoubleRightDualIso_hom]

/-- For a composite {lean}`F ⋙ G`, the bidual comparison is the image under {lean}`G` of the bidual
comparison for {lean}`F`, followed by the bidual comparison for {lean}`G`:
$`\kappa^{F \ggg G}_X = G(\kappa^F_X) \gg \kappa^G_{F(X)}`. -/
@[simp]
theorem mapDoubleRightDualIso_comp {E : Type*} [Category* E] [MonoidalCategory E]
    [RightRigidCategory E] (G : D ⥤ E) [G.Monoidal] (X : C) :
    (F ⋙ G).mapDoubleRightDualIso X =
      G.mapIso (F.mapDoubleRightDualIso X) ≪≫ G.mapDoubleRightDualIso (F.obj X) := by
  ext
  simp only [mapDoubleRightDualIso_hom, mapRightDualIso_comp, Iso.trans_hom, Iso.trans_inv,
    mapIso_hom, mapIso_inv, comp_rightAdjointMate, Functor.map_comp, Category.assoc]
  -- The comparison `δ` of `G` slides past the image of the inverse of that of `F`.
  rw [mapRightDualIso_hom_naturality_assoc]

/-- A monoidal natural isomorphism $`\alpha : F \cong G` intertwines the bidual comparisons:
$`\alpha_{X^{\vee\vee}} \gg \kappa^G_X = \kappa^F_X \gg (\alpha_X)^{\vee\vee}`. -/
@[reassoc]
theorem _root_.CategoryTheory.Iso.hom_app_comp_mapDoubleRightDualIso_hom {G : C ⥤ D}
    [G.Monoidal] (α : F ≅ G) [α.hom.IsMonoidal] (X : C) :
    α.hom.app Xᘁᘁ ≫ (G.mapDoubleRightDualIso X).hom =
      (F.mapDoubleRightDualIso X).hom ≫ (α.hom.app X)ᘁᘁ := by
  -- The inverse of a monoidal natural isomorphism is monoidal; this instance is stated for
  -- `α.inv`, which instance search does not identify with `α.symm.hom`.
  have : α.symm.hom.IsMonoidal := inferInstanceAs α.inv.IsMonoidal
  have h : (α.hom.app X)ᘁ ≫ (F.mapRightDualIso X).inv =
      (G.mapRightDualIso X).inv ≫ α.inv.app Xᘁ := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (Iso.hom_app_comp_mapRightDualIso_hom α.symm X).symm
  rw [mapDoubleRightDualIso_hom, mapDoubleRightDualIso_hom, Category.assoc,
    ← comp_rightAdjointMate, h, comp_rightAdjointMate,
    ← Iso.hom_app_comp_mapRightDualIso_hom_assoc]

variable (F)

/-- The bidual comparisons of a strong monoidal functor {lean}`F` between right rigid categories, as
a natural isomorphism {lean}`doubleRightDualFunctor C ⋙ F ≅ F ⋙ doubleRightDualFunctor D`. -/
noncomputable def mapDoubleRightDualNatIso :
    doubleRightDualFunctor C ⋙ F ≅ F ⋙ doubleRightDualFunctor D :=
  NatIso.ofComponents F.mapDoubleRightDualIso fun f => mapDoubleRightDualIso_hom_naturality f

variable {F}

/-- The components of {lean}`F.mapDoubleRightDualNatIso` are the bidual comparisons. -/
@[simp]
theorem mapDoubleRightDualNatIso_hom_app (X : C) :
    F.mapDoubleRightDualNatIso.hom.app X = (F.mapDoubleRightDualIso X).hom :=
  (rfl)

/-- The components of the inverse of {lean}`F.mapDoubleRightDualNatIso` are the inverse bidual
comparisons. -/
@[simp]
theorem mapDoubleRightDualNatIso_inv_app (X : C) :
    F.mapDoubleRightDualNatIso.inv.app X = (F.mapDoubleRightDualIso X).inv :=
  (rfl)

end DoubleRightDual

end CategoryTheory.Functor

/-! ### The dual comparison of the double right dual functor -/

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- For the double right dual functor, the comparison between the image of a dual and the dual of an
image is the identity of $`X^{\vee\vee\vee}`: the double right dual functor carries the evaluation
of {lean}`(X, Xᘁ)` to that of $`(X^{\vee\vee}, X^{\vee\vee\vee})`, by
{name}`TauCeti.doubleRightDualFunctor_μ_comp_map_evaluation`. -/
@[simp]
theorem doubleRightDualFunctor_mapRightDualIso (X : C) :
    (doubleRightDualFunctor C).mapRightDualIso X = Iso.refl _ := by
  ext
  refine ExactPairing.rightHom_ext (X := (doubleRightDualFunctor C).obj X) ?_
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation, ← Category.assoc,
    doubleRightDualFunctor_μ_comp_map_evaluation]
  -- The object `Xᘁᘁᘁ` now appears both as `(Xᘁᘁ)ᘁ` and as `(Xᘁ)ᘁᘁ`, which agree only up to
  -- unfolding `doubleRightDualFunctor`.
  erw [Category.assoc, Functor.Monoidal.ε_η, Category.comp_id, id_whiskerRight, Category.id_comp]

end TauCeti

namespace CategoryTheory.Iso

open TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- *The Freyd–Yetter identity for the fourth dual*: a monoidal natural isomorphism {lean}`e` from
the identity to the fourth right dual functor satisfies $`e_{X^\vee} = (e_X^{-1})^\vee`. This is the
analogue of
{name (scope := "TauCeti.CategoryTheory.Monoidal.Pivotal.Basic")}`TauCeti.pivotalIsoApp_rightDual`
for the fourth dual, and the case of {name}`CategoryTheory.Iso.hom_app_comp_mapRightDualIso_hom` in
which both dual comparisons are identities, by {name}`CategoryTheory.Functor.mapRightDualIso_id`,
{name}`CategoryTheory.Functor.mapRightDualIso_comp` and
{name}`TauCeti.doubleRightDualFunctor_mapRightDualIso`.
-/
theorem hom_app_rightDual (e : 𝟭 C ≅ doubleRightDualFunctor C ⋙ doubleRightDualFunctor C)
    [NatTrans.IsMonoidal e.hom] (X : C) : e.hom.app Xᘁ = (e.inv.app X)ᘁ := by
  have hF : ((𝟭 C).mapRightDualIso X).hom = 𝟙 Xᘁ := by
    rw [Functor.mapRightDualIso_id]
    rfl
  have hG : ((doubleRightDualFunctor C ⋙ doubleRightDualFunctor C).mapRightDualIso X).hom =
      𝟙 _ := by
    rw [Functor.mapRightDualIso_comp, doubleRightDualFunctor_mapRightDualIso,
      doubleRightDualFunctor_mapRightDualIso]
    exact (Category.comp_id _).trans ((doubleRightDualFunctor C).map_id _)
  have h := e.hom_app_comp_mapRightDualIso_hom X
  rw [hF, hG] at h
  -- The identities are those of objects that agree only up to unfolding.
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

end CategoryTheory.Iso
