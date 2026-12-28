/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

set_option doc.verso true

/-!
# Pivotal categories

A _pivotal structure_ on a rigid monoidal category $`C` is a monoidal natural isomorphism
$`\varphi : \mathbb{1}_C \cong D(C)` from the identity functor to the double right dual functor
$`D(C)` = {name}`TauCeti.doubleRightDualFunctor` of $`C`, sending $`X \mapsto X^{\vee\vee}`.
Monoidality is Mathlib's {name}`CategoryTheory.NatTrans.IsMonoidal`, taken with respect to the
strong monoidal structure on {name}`TauCeti.doubleRightDualFunctor` of $`C`; a bare natural
isomorphism to the double dual is not a pivotal structure. A pivotal structure is what makes the
left and right categorical traces of an endomorphism, and the left and right dimensions of an
object, definable.

Unwinding the definition, the components $`\varphi_X : X \cong X^{\vee\vee}` are natural in $`X`,
so that the double mate of a morphism is its conjugate by $`\varphi`, and they are compatible with
the unit and tensor comparisons of the double right dual functor. The classical definition of
Freyd and Yetter adds a further axiom $`\varphi_{X^\vee} = (\varphi_X^{-1})^\vee`. This axiom is
redundant: it follows from monoidality, because the double right dual functor carries the
evaluation of $`(X, X^\vee)` to the evaluation of $`(X^{\vee\vee}, X^{\vee\vee\vee})`.

Through $`\varphi_X`, the object $`X` becomes a right dual of $`X^\vee`, so in a pivotal category
every right dual is also a left dual. The same observation shows that a pivotal structure needs
only right duals to make sense: in a right rigid category, a monoidal natural isomorphism
$`\mathbb{1}_C \cong D(C)` makes $`X^\vee` a left dual of $`X`, and is then a pivotal structure
for the resulting rigid structure.

## Main declarations

* {forward}`TauCeti.PivotalCategory`: a pivotal structure on a rigid monoidal category, with
  fields {forward}`TauCeti.PivotalCategory.pivotalIso` and the instance
  {forward}`TauCeti.PivotalCategory.pivotalIso_isMonoidal`;
* {forward}`TauCeti.pivotalIsoApp`: the component $`\varphi_X : X \cong X^{\vee\vee}`;
* {forward}`TauCeti.pivotalIsoApp_hom_naturality` and
  {forward}`TauCeti.rightAdjointMate_rightAdjointMate`: the double mate $`f^{\vee\vee}` of
  $`f : X \longrightarrow Y` is $`\varphi_X^{-1} \gg f \gg \varphi_Y`;
* {forward}`TauCeti.pivotalIsoApp_unit_hom`, {forward}`TauCeti.pivotalIsoApp_unit_inv` and
  {forward}`TauCeti.pivotalIsoApp_tensor_hom`: monoidality of $`\varphi`, in components;
* {forward}`TauCeti.pivotalIsoApp_rightDual`: the Freyd–Yetter identity
  $`\varphi_{X^\vee} = (\varphi_X^{-1})^\vee`, with its inverse form
  {forward}`TauCeti.pivotalIsoApp_rightDual_inv`;
* {forward}`TauCeti.pivotalExactPairing`: the exact pairing
  ({name}`CategoryTheory.ExactPairing`) of $`X^\vee` and $`X` obtained from $`\varphi_X`, whose
  evaluation and coevaluation are dinatural by
  {forward}`TauCeti.whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight` and
  {forward}`TauCeti.pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight`;
* {forward}`TauCeti.pivotalCategoryOfRightRigid`: a monoidal trivialization of the double right
  dual functor of a right rigid category is a pivotal structure for the rigid structure
  {forward}`TauCeti.rigidCategoryOfIsoDoubleRightDual`, whose left duals are the right duals.

## References

* {cite "freydyetter1989"}[P. Freyd, D. Yetter, _Braided compact closed categories with
  applications to low-dimensional topology_]
* {cite "selinger2011"}[P. Selinger, _A survey of graphical languages for monoidal categories_],
  Lemma 4.11, for the redundancy of the Freyd–Yetter axiom
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §4.7
* [leanprover-community/mathlib4#42150](https://github.com/leanprover-community/mathlib4/pull/42150),
  for the names {forward}`TauCeti.PivotalCategory`, {forward}`TauCeti.PivotalCategory.pivotalIso`,
  {forward}`TauCeti.pivotalExactPairing` and {forward}`TauCeti.rightAdjointMate_rightAdjointMate`
-/

public section

open CategoryTheory MonoidalCategory ExactPairing Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace TauCeti

/-- A _pivotal structure_ on a rigid monoidal category {lean}`C`: a monoidal natural isomorphism
{lean}`𝟭 C ≅ doubleRightDualFunctor C` from the identity functor to the double right dual functor.
-/
@[ext]
class PivotalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] where
  /-- The pivotal isomorphism, with components $`X \cong X^{ᘁᘁ}`. -/
  pivotalIso : 𝟭 C ≅ doubleRightDualFunctor C
  /-- The pivotal isomorphism is a monoidal natural transformation. -/
  pivotalIso_isMonoidal : NatTrans.IsMonoidal pivotalIso.hom := by infer_instance

attribute [instance] PivotalCategory.pivotalIso_isMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

open PivotalCategory

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

/-- The component $`\varphi_X` : {lean}`X ≅ ((Xᘁ : C)ᘁ : C)` of the pivotal structure. -/
noncomputable def pivotalIsoApp (X : C) : X ≅ ((Xᘁ : C)ᘁ : C) :=
  pivotalIso.app X

/-- The components of the pivotal isomorphism are the morphisms {lean}`(pivotalIsoApp X).hom`. -/
@[simp]
theorem pivotalIso_hom_app (X : C) : (pivotalIso (C := C)).hom.app X = (pivotalIsoApp X).hom :=
  (rfl)

/-- The components of the inverse of the pivotal isomorphism are the morphisms
{lean}`(pivotalIsoApp X).inv`. -/
@[simp]
theorem pivotalIso_inv_app (X : C) : (pivotalIso (C := C)).inv.app X = (pivotalIsoApp X).inv :=
  (rfl)

/-- Naturality of the pivotal isomorphism. -/
@[reassoc]
theorem pivotalIsoApp_hom_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (pivotalIsoApp Y).hom = (pivotalIsoApp X).hom ≫ fᘁᘁ :=
  pivotalIso.hom.naturality f

/-- Naturality of the inverse of the pivotal isomorphism. -/
@[reassoc]
theorem pivotalIsoApp_inv_naturality {X Y : C} (f : X ⟶ Y) :
    fᘁᘁ ≫ (pivotalIsoApp Y).inv = (pivotalIsoApp X).inv ≫ f :=
  pivotalIso.inv.naturality f

/-- In a pivotal category, the double mate {lean}`fᘁᘁ` of $`f : X \longrightarrow Y` is the
conjugate $`\varphi_X^{-1} \gg f \gg \varphi_Y` of {lean}`f` by the pivotal isomorphism. -/
theorem rightAdjointMate_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    fᘁᘁ = (pivotalIsoApp X).inv ≫ f ≫ (pivotalIsoApp Y).hom := by
  rw [pivotalIsoApp_hom_naturality, Iso.inv_hom_id_assoc]

/-- The component of the pivotal isomorphism at the unit is the unit comparison of the double
right dual functor. -/
theorem pivotalIsoApp_unit_hom :
    (pivotalIsoApp (𝟙_ C)).hom = ε (doubleRightDualFunctor C) :=
  -- The unit comparison of the identity functor is the identity.
  (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.unit (τ := (pivotalIso (C := C)).hom))

/-- The inverse of the component of the pivotal isomorphism at the unit is the inverse unit
comparison of the double right dual functor. -/
theorem pivotalIsoApp_unit_inv :
    (pivotalIsoApp (𝟙_ C)).inv = η (doubleRightDualFunctor C) :=
  Iso.inv_ext ((congrArg (· ≫ η (doubleRightDualFunctor C)) pivotalIsoApp_unit_hom).trans
    (Functor.Monoidal.ε_η _))

/-- The component of the pivotal isomorphism at a tensor product is the tensor product of the
components, followed by the tensor comparison of the double right dual functor. -/
theorem pivotalIsoApp_tensor_hom (X Y : C) :
    (pivotalIsoApp (X ⊗ Y)).hom =
      ((pivotalIsoApp X).hom ⊗ₘ (pivotalIsoApp Y).hom) ≫ μ (doubleRightDualFunctor C) X Y :=
  -- The tensor comparison of the identity functor is the identity.
  (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.tensor (τ := (pivotalIso (C := C)).hom) X Y)

/-- The tensor product of the components of the pivotal isomorphism at {lean}`Xᘁ` and at {lean}`X`
carries the evaluation of $`(X^{\vee\vee}, X^{\vee\vee\vee})` back to the evaluation of
{lean}`(X, Xᘁ)`. -/
@[reassoc]
theorem pivotalIsoApp_tensorHom_comp_evaluation (X : C) :
    ((pivotalIsoApp Xᘁ).hom ⊗ₘ (pivotalIsoApp X).hom) ≫
      ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) = ε_ X Xᘁ := by
  -- The statements below mix `Xᘁᘁ` with `(doubleRightDualFunctor C).obj X`, which agree only up
  -- to unfolding, so they are chained by `Eq.trans` rather than by rewriting.
  rw [← cancel_mono (ε (doubleRightDualFunctor C)), Category.assoc]
  refine (congrArg (_ ≫ ·) (doubleRightDualFunctor_μ_comp_map_evaluation X).symm).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (pivotalIsoApp_tensor_hom Xᘁ X).symm).trans ?_
  exact (pivotalIsoApp_hom_naturality (ε_ X Xᘁ)).symm.trans
    (congrArg (_ ≫ ·) pivotalIsoApp_unit_hom)

/-- *The Freyd–Yetter identity*: the component of the pivotal isomorphism at {lean}`Xᘁ` is the mate
of the inverse of its component at {lean}`X`. -/
theorem pivotalIsoApp_rightDual (X : C) :
    (pivotalIsoApp Xᘁ).hom = ((pivotalIsoApp X).inv)ᘁ := by
  refine rightHom_ext (X := ((Xᘁ : C)ᘁ : C)) ?_
  rw [rightAdjointMate_comp_evaluation]
  -- Cancel the isomorphism `Xᘁ ◁ φ_X` on the left; on the right it cancels against `φ_X⁻¹`.
  rw [← cancel_epi (Xᘁ ◁ (pivotalIsoApp X).hom), whiskerLeft_hom_inv_assoc]
  -- The left side is the evaluation calculation `(φ_{Xᘁ} ⊗ φ_X) ≫ ε = ε`.
  rw [whisker_exchange_assoc, ← tensorHom_def_assoc]
  exact pivotalIsoApp_tensorHom_comp_evaluation X

/-- The inverse form of the Freyd–Yetter identity: the inverse of the component of the pivotal
isomorphism at {lean}`Xᘁ` is the mate of its component at {lean}`X`. -/
theorem pivotalIsoApp_rightDual_inv (X : C) :
    (pivotalIsoApp Xᘁ).inv = ((pivotalIsoApp X).hom)ᘁ :=
  Iso.inv_ext (by
    rw [pivotalIsoApp_rightDual, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id])

/-- In a pivotal category, {lean}`X` is a right dual of {lean}`Xᘁ`: the pairing of {lean}`Xᘁ` with
its right dual $`X^{\vee\vee}`, transported along $`\varphi_X` : {lean}`X ≅ ((Xᘁ : C)ᘁ : C)`. -/
@[instance_reducible]
noncomputable def pivotalExactPairing (X : C) : ExactPairing Xᘁ X :=
  exactPairingCongrRight (pivotalIsoApp X)

/-- The pivotal pairing is the right transport of the chosen pairing along the pivotal
isomorphism. -/
theorem pivotalExactPairing_def (X : C) :
    pivotalExactPairing X = exactPairingCongrRight (pivotalIsoApp X) :=
  (rfl)

/-- The evaluation {lean}`X ⊗ Xᘁ ⟶ 𝟙_ C` of {lean}`pivotalExactPairing X`. -/
theorem pivotalExactPairing_evaluation (X : C) :
    @ExactPairing.evaluation C _ _ Xᘁ X (pivotalExactPairing X) =
      (pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
  exactPairingCongrRight_evaluation _

/-- The coevaluation {lean}`𝟙_ C ⟶ Xᘁ ⊗ X` of {lean}`pivotalExactPairing X`. -/
theorem pivotalExactPairing_coevaluation (X : C) :
    @ExactPairing.coevaluation C _ _ Xᘁ X (pivotalExactPairing X) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ (pivotalIsoApp X).inv :=
  exactPairingCongrRight_coevaluation _

/-- The evaluation of the pivotal pairing is dinatural: for $`f : X \longrightarrow Y`, pairing
{lean}`X` with {lean}`Yᘁ` through {lean}`fᘁ` or through {lean}`f` gives the same morphism. -/
@[reassoc]
theorem whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight {X Y : C} (f : X ⟶ Y) :
    X ◁ fᘁ ≫ (pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      f ▷ Yᘁ ≫ (pivotalIsoApp Y).hom ▷ Yᘁ ≫ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := by
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    ← pivotalIsoApp_hom_naturality, comp_whiskerRight_assoc]

/-- The coevaluation of the pivotal pairing is dinatural: for $`f : X \longrightarrow Y`, pairing
{lean}`Yᘁ` with {lean}`Y` and then applying {lean}`fᘁ`, or pairing {lean}`Xᘁ` with {lean}`X` and
then applying {lean}`f`, gives the same morphism. -/
@[reassoc]
theorem pivotalExactPairing_coevaluation_comp_rightAdjointMate_whiskerRight {X Y : C}
    (f : X ⟶ Y) :
    @ExactPairing.coevaluation C _ _ Yᘁ Y (pivotalExactPairing Y) ≫ fᘁ ▷ Y =
      @ExactPairing.coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫ Xᘁ ◁ f := by
  rw [pivotalExactPairing_coevaluation, pivotalExactPairing_coevaluation, Category.assoc,
    whisker_exchange, ← coevaluation_comp_rightAdjointMate_assoc,
    ← MonoidalCategory.whiskerLeft_comp, pivotalIsoApp_inv_naturality,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Pivotal

section RightRigid

variable [RightRigidCategory C]

/-- A monoidal trivialization {lean}`φ : 𝟭 C ≅ doubleRightDualFunctor C` of the double right dual
functor of a right rigid category is a pivotal structure, for the rigid structure whose left
duals are the right duals, paired with $`X` through {lean}`φ`. -/
@[instance_reducible]
noncomputable def pivotalCategoryOfRightRigid (φ : 𝟭 C ≅ doubleRightDualFunctor C)
    [NatTrans.IsMonoidal φ.hom] :
    @PivotalCategory C _ _ (rigidCategoryOfIsoDoubleRightDual φ.app) :=
  @PivotalCategory.mk C _ _ (rigidCategoryOfIsoDoubleRightDual φ.app) φ ‹_›

/-- The components of the pivotal structure built from a monoidal trivialization {lean}`φ` of the
double right dual are the components of {lean}`φ`. -/
theorem pivotalIsoApp_pivotalCategoryOfRightRigid (φ : 𝟭 C ≅ doubleRightDualFunctor C)
    [NatTrans.IsMonoidal φ.hom] (X : C) :
    @pivotalIsoApp C _ _ (rigidCategoryOfIsoDoubleRightDual φ.app)
      (pivotalCategoryOfRightRigid φ) X = φ.app X :=
  Iso.ext (@pivotalIso_hom_app C _ _ (rigidCategoryOfIsoDoubleRightDual φ.app)
    (pivotalCategoryOfRightRigid φ) X).symm

end RightRigid

end TauCeti
