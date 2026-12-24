/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
public import TauCeti.CategoryTheory.Monoidal.Rigid.LeftDualFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# Left and right duals in a pivotal category

In a rigid monoidal category the left dual $`{}^{\vee}X` and the right dual $`X^{\vee}` of an object
need not be isomorphic. A pivotal structure $`\varphi_X : X \cong X^{\vee\vee}` makes $`X` a right
dual of $`X^{\vee}` ({name}`TauCeti.pivotalExactPairing`), so $`X^{\vee}` becomes a second left dual
of $`X`, and comparing it with the chosen left dual gives an isomorphism
$`{}^{\vee}X \cong X^{\vee}`. These isomorphisms are natural in $`X` and compatible with the unit
and tensor comparisons, so they identify the left and right dual functors
$`C \rightarrow (C^{\mathrm{op}})^{\mathrm{mop}}` as monoidal functors. Conversely the
identification determines the pivotal structure: $`\varphi_X` is the right mate of the comparison
$`X^{\vee} \cong {}^{\vee}X`.

The same observation shows that a pivotal structure needs only right duals to make sense. If $`C` is
merely right rigid, an isomorphism $`X \cong X^{\vee\vee}` for every $`X` makes $`X^{\vee}` a left
dual of $`X`, so $`C` is rigid; when the isomorphisms form a monoidal natural isomorphism
$`𝟭 C \cong \operatorname{doubleRightDualFunctor}(C)` they are a pivotal structure for that rigid
structure ({name}`TauCeti.pivotalCategoryOfRightRigid`), whose left duals are the right duals, and
the comparison $`{}^{\vee}X \cong X^{\vee}` for it is the identity.

## Main declarations

* {forward}`TauCeti.leftDualIsoRightDual`: the isomorphism $`{}^{\vee}X \cong X^{\vee}` in a pivotal
  category, characterized by {forward}`TauCeti.whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation`
  and {forward}`TauCeti.rightMate_leftDualIsoRightDual_inv`, natural by
  {forward}`TauCeti.leftAdjointMate_comp_leftDualIsoRightDual_hom`, and compatible with the unit and
  tensor comparisons by {forward}`TauCeti.leftDualIsoRightDual_unit_inv` and
  {forward}`TauCeti.leftDualIsoRightDual_tensor_inv`;
* {forward}`TauCeti.dualFunctorIso`: the natural isomorphism
  $`\operatorname{leftDualFunctor}(C) \cong \operatorname{rightDualFunctor}(C)`, monoidal by
  {forward}`TauCeti.dualFunctorIso_isMonoidal`;
* {forward}`TauCeti.leftDualIsoRightDual_pivotalCategoryOfRightRigid`: for the pivotal structure
  {name}`TauCeti.pivotalCategoryOfRightRigid` built from a monoidal trivialization of the double
  right dual functor of a right rigid category, left and right duals are identified by the identity.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §4.7
* [leanprover-community/mathlib4#42150](https://github.com/leanprover-community/mathlib4/pull/42150),
  for the names {forward (full := TauCeti.leftDualIsoRightDual)}`leftDualIsoRightDual` and
  {forward (full := TauCeti.dualFunctorIso)}`dualFunctorIso`
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Pivotal

variable [RigidCategory C] [PivotalCategory C]

/-- In a pivotal category, the left dual {lean}`ᘁX` is isomorphic to the right dual {lean}`Xᘁ`: both
are left duals of {lean}`X`, the latter through the pivotal pairing {lean}`pivotalExactPairing X`,
and the component is the comparison {name}`leftDualIso` between them. -/
noncomputable def leftDualIsoRightDual (X : C) : (ᘁX) ≅ Xᘁ :=
  leftDualIso HasLeftDual.exact (pivotalExactPairing X)

/-- The isomorphism $`{}^{\vee}X \cong X^{\vee}` is the left mate of {lean}`𝟙 X` from the chosen
left dual of {lean}`X` to the pivotal one. -/
theorem leftDualIsoRightDual_hom (X : C) :
    (leftDualIsoRightDual X).hom = leftMate (pivotalExactPairing X) HasLeftDual.exact (𝟙 X) :=
  leftDualIso_hom _ _

/-- The inverse of the isomorphism $`{}^{\vee}X \cong X^{\vee}` is the left mate of {lean}`𝟙 X` from
the pivotal left dual of {lean}`X` to the chosen one. -/
theorem leftDualIsoRightDual_inv (X : C) :
    (leftDualIsoRightDual X).inv = leftMate HasLeftDual.exact (pivotalExactPairing X) (𝟙 X) :=
  leftDualIso_inv _ _

/-- The characteristic property of {lean}`leftDualIsoRightDual X`: it carries the evaluation of the
pivotal pairing, $`\varphi_X \triangleright X^{\vee} \gg \varepsilon_{X^{\vee}, X^{\vee\vee}}`, to
the evaluation {lean}`ε_ (ᘁX) X` of the left dual. -/
@[reassoc]
theorem whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation (X : C) :
    X ◁ (leftDualIsoRightDual X).hom ≫ (pivotalIsoApp X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
      ε_ (ᘁX) X := by
  rw [← pivotalExactPairing_evaluation, leftDualIsoRightDual_hom, leftMate_comp_evaluation,
    id_whiskerRight, Category.id_comp]

/-- The coevaluation of the left dual, followed by {lean}`leftDualIsoRightDual X`, is the
coevaluation of the pivotal pairing,
$`\eta_{X^{\vee}, X^{\vee\vee}} \gg X^{\vee} \triangleleft \varphi_X^{-1}`. -/
@[reassoc]
theorem coevaluation_comp_leftDualIsoRightDual_hom_whiskerRight (X : C) :
    η_ (ᘁX) X ≫ (leftDualIsoRightDual X).hom ▷ X =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ (pivotalIsoApp X).inv := by
  rw [← pivotalExactPairing_coevaluation, leftDualIsoRightDual_hom, coevaluation_comp_leftMate,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- *The pivotal structure is determined by the identification of left and right duals*: the
component $`\varphi_X : X \to X^{\vee\vee}` is the right mate of the comparison {lean}`Xᘁ ⟶ ᘁX`,
taken with respect to the pairings $`(X^{\vee}, X^{\vee\vee})` and {lean}`(ᘁX, X)`. -/
theorem rightMate_leftDualIsoRightDual_inv (X : C) :
    rightMate HasRightDual.exact HasLeftDual.exact (leftDualIsoRightDual X).inv =
      (pivotalIsoApp X).hom :=
  rightHom_ext (X := Xᘁ) (by
    rw [rightMate_comp_evaluation, ← whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation,
      whiskerLeft_inv_hom_assoc])

/-- *Naturality of {name}`leftDualIsoRightDual`*: it intertwines the left adjoint mate {lean}`ᘁf`
with the right adjoint mate {lean}`fᘁ`. -/
@[reassoc]
theorem leftAdjointMate_comp_leftDualIsoRightDual_hom {X Y : C} (f : X ⟶ Y) :
    (ᘁf) ≫ (leftDualIsoRightDual X).hom = (leftDualIsoRightDual Y).hom ≫ fᘁ := by
  refine @leftDualHom_ext C _ _ Xᘁ X (ᘁY) (pivotalExactPairing X) _ _ ?_
  rw [pivotalExactPairing_evaluation, MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation, leftAdjointMate_comp_evaluation,
    MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_rightAdjointMate_comp_pivotalIsoApp_hom_whiskerRight, whisker_exchange_assoc,
    whiskerLeft_leftDualIsoRightDual_hom_comp_evaluation]

/-- Naturality of the inverse of {name}`leftDualIsoRightDual`: it intertwines the right adjoint mate
{lean}`fᘁ` with the left adjoint mate {lean}`ᘁf`. -/
@[reassoc]
theorem rightAdjointMate_comp_leftDualIsoRightDual_inv {X Y : C} (f : X ⟶ Y) :
    fᘁ ≫ (leftDualIsoRightDual X).inv = (leftDualIsoRightDual Y).inv ≫ (ᘁf) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    leftAdjointMate_comp_leftDualIsoRightDual_hom]

/-- The comparison at the unit: the inverse of {lean}`leftDualIsoRightDual (𝟙_ C)`, followed by the
identification of the left dual of $`𝟙_C` with $`𝟙_C`, is the identification of the right dual of
$`𝟙_C` with $`𝟙_C`. -/
theorem leftDualIsoRightDual_unit_inv :
    (leftDualIsoRightDual (𝟙_ C)).inv ≫
        (leftDualIso (LeftRigidCategory.leftDual (𝟙_ C)).exact exactPairingUnit).hom =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  rw [leftDualIsoRightDual_inv, leftDualIso_hom, ← comp_leftMate, Category.comp_id]
  -- Both sides are now maps out of `(𝟙_ C)ᘁ` into the left dual `𝟙_ C` of `𝟙_ C`; compare them
  -- after evaluation, where the pivotal component `φ_𝟙` is the unit comparison of the double dual.
  refine (@leftDualHom_ext C _ _ (𝟙_ C) (𝟙_ C) _ exactPairingUnit _ _ ?_).symm
  rw [leftMate_comp_evaluation, pivotalExactPairing_evaluation, pivotalIsoApp_unit_hom,
    doubleRightDualFunctor_ε]
  -- `φ_𝟙` is a composite of two right mates; evaluate them one after the other.
  simp only [comp_whiskerRight, Category.assoc, rightMate_comp_evaluation, rightDualIso_hom,
    rightDualIso_inv]
  rw [← whisker_exchange_assoc, rightMate_comp_evaluation]
  simp

/-- The comparison at a tensor product: {lean}`leftDualIsoRightDual (X ⊗ Y)` is the reversed tensor
product of the comparisons at {lean}`Y` and at {lean}`X`, up to the tensor comparisons of the left
and right duals. -/
theorem leftDualIsoRightDual_tensor_inv (X Y : C) :
    (leftDualIsoRightDual (X ⊗ Y)).inv ≫ (leftDualTensorIso X Y).hom =
      (rightDualTensorIso X Y).hom ≫
        ((leftDualIsoRightDual Y).inv ⊗ₘ (leftDualIsoRightDual X).inv) := by
  -- All four maps are left mates of identities between left duals of `X ⊗ Y`, and so are the
  -- two composites.
  rw [leftDualIsoRightDual_inv, leftDualIsoRightDual_inv, leftDualIsoRightDual_inv,
    leftDualTensorIso, leftDualIso_hom, rightDualTensorIso_hom_eq_leftMate,
    ← leftMate_tensorHom, ← comp_leftMate, ← comp_leftMate]
  simp only [tensorHom_id, id_whiskerRight, Category.comp_id]

variable (C) in
/-- In a pivotal category, the left and right dual functors {lean}`C ⥤ (Cᵒᵖ)ᴹᵒᵖ` are naturally
isomorphic. As both functors are contravariant, the component at $`X` is the inverse
$`X^{\vee} \to {}^{\vee}X` of {name}`leftDualIsoRightDual` at $`X`, seen in {lean}`(Cᵒᵖ)ᴹᵒᵖ`. -/
noncomputable def dualFunctorIso : leftDualFunctor C ≅ rightDualFunctor C :=
  NatIso.ofComponents (fun X => (mopFunctor Cᵒᵖ).mapIso (leftDualIsoRightDual X).symm.op)
    fun {X Y} f => by
      -- Composition in `(Cᵒᵖ)ᴹᵒᵖ` is that of `C` in the reverse order, by definition, so after
      -- removing the wrappers the naturality square is definitionally the identity in `C`.
      apply Quiver.Hom.unmop_inj
      apply Quiver.Hom.unop_inj
      exact (rightAdjointMate_comp_leftDualIsoRightDual_inv f).symm

/-- The components of {lean}`dualFunctorIso C` are the inverses of {name}`leftDualIsoRightDual`. -/
@[simp]
theorem dualFunctorIso_hom_app (X : C) :
    (dualFunctorIso C).hom.app X = (leftDualIsoRightDual X).inv.op.mop :=
  (rfl)

/-- The components of the inverse of {lean}`dualFunctorIso C` are the morphisms
{name}`leftDualIsoRightDual`. -/
@[simp]
theorem dualFunctorIso_inv_app (X : C) :
    (dualFunctorIso C).inv.app X = (leftDualIsoRightDual X).hom.op.mop :=
  (rfl)

/-! As for {forward}`dualFunctorIso`, after {name}`Quiver.Hom.unmop_inj` and
{name}`Quiver.Hom.unop_inj` the coherence conditions below are definitionally the identities
{forward}`leftDualIsoRightDual_unit_inv` and {forward}`leftDualIsoRightDual_tensor_inv` in $`C`,
since composition and tensor products in {lean}`(Cᵒᵖ)ᴹᵒᵖ` are those of $`C` in the reverse order. -/

/-- The natural isomorphism between the left and right dual functors is monoidal. -/
instance dualFunctorIso_isMonoidal : NatTrans.IsMonoidal (dualFunctorIso C).hom where
  unit := by
    rw [leftDualFunctor_ε, rightDualFunctor_ε, dualFunctorIso_hom_app]
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    exact leftDualIsoRightDual_unit_inv (C := C)
  tensor X Y := by
    rw [leftDualFunctor_μ, rightDualFunctor_μ, dualFunctorIso_hom_app, dualFunctorIso_hom_app,
      dualFunctorIso_hom_app]
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    exact leftDualIsoRightDual_tensor_inv X Y

end Pivotal

section RightRigid

variable [RightRigidCategory C]

/-- For the pivotal structure built from a monoidal trivialization of the double right dual, the
left duals are the right duals, and {name}`leftDualIsoRightDual` is the identity. -/
theorem leftDualIsoRightDual_pivotalCategoryOfRightRigid (φ : 𝟭 C ≅ doubleRightDualFunctor C)
    [NatTrans.IsMonoidal φ.hom] (X : C) :
    @leftDualIsoRightDual C _ _ (rigidCategoryOfIsoDoubleRightDual φ.app)
      (pivotalCategoryOfRightRigid φ) X = Iso.refl _ := by
  let := rigidCategoryOfIsoDoubleRightDual φ.app
  let := pivotalCategoryOfRightRigid φ
  rw [leftDualIsoRightDual, pivotalExactPairing_def,
    pivotalIsoApp_pivotalCategoryOfRightRigid]
  exact leftDualIso_id (C := C) _

end RightRigid

end TauCeti
