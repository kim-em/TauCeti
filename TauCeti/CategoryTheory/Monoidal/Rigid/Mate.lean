/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoint mates for explicit exact pairings

Mathlib's {name}`CategoryTheory.rightAdjointMate` sends $`f : X \longrightarrow Y` to
$`f^{\text{ᘁ}} : Y^{\text{ᘁ}} \longrightarrow X^{\text{ᘁ}}`, where the duals are the ambient
{name}`CategoryTheory.HasRightDual` choices. Several right duals are not of that form: the tensor
product pairing $`\operatorname{ExactPairing}(X \otimes Y, Y^{\text{ᘁ}} \otimes X^{\text{ᘁ}})`, the
self-pairing of the unit, or a pairing transported along an isomorphism. This file takes the exact
pairings as explicit arguments instead: for $`\mathit{pX} : \operatorname{ExactPairing}(X, X')` and
$`\mathit{pY} : \operatorname{ExactPairing}(Y, Y')`, the mate of $`f : X \longrightarrow Y` is
{forward}`CategoryTheory.ExactPairing.rightMate`
$`(\mathit{pX}, \mathit{pY}, f) : Y' \longrightarrow X'`. This is Mathlib's
{forward (full := CategoryTheory.Iso.rightAdjointMate)}`rightAdjointMate` with the given pairings
made ambient, and its basic properties are Mathlib's; what the definition adds is the type
$`Y' \longrightarrow X'`, so that rewriting sees $`X'` and $`Y'` rather than projections out of
{name}`CategoryTheory.HasRightDual` records.

A morphism into a right dual is determined by its composite with the evaluation
({forward}`CategoryTheory.ExactPairing.rightHom_ext`), and the mate is characterized by
{forward}`CategoryTheory.ExactPairing.rightMate_comp_evaluation`. From these we compute the mates of
the monoidal structure morphisms with respect to the tensor product pairings: the mate of a tensor
product of morphisms is the reversed tensor product of their mates, and the mates of the associator
and the unitors are again an associator and unitors. These are the identities that make the right
dual functor $`C \to (C^{\mathrm{op}})^{\mathrm{mop}}` monoidal.

The same is done for left duals: for $`\mathit{pX} : \operatorname{ExactPairing}(X', X)` and
$`\mathit{pY} : \operatorname{ExactPairing}(Y', Y)`, the left mate of $`f : X \longrightarrow Y` is
{forward}`CategoryTheory.ExactPairing.leftMate`
$`(\mathit{pX}, \mathit{pY}, f) : Y' \longrightarrow X'`, Mathlib's
{forward (full := CategoryTheory.Iso.leftAdjointMate)}`leftAdjointMate` with the given pairings made
ambient. A morphism into a left dual is determined by its composite with the evaluation
({forward}`CategoryTheory.ExactPairing.leftDualHom_ext`), and the left mates of tensor products and
of the structure morphisms are computed in the same way. These are the identities that make the left
dual functor $`C \to (C^{\mathrm{op}})^{\mathrm{mop}}` monoidal.

Taking a left adjoint mate and then a right adjoint mate, or conversely, recovers the original
morphism.

## Main declarations

* {forward}`CategoryTheory.ExactPairing.rightHom_ext`: morphisms into a right dual agree once they
  agree after evaluation, and {forward}`CategoryTheory.ExactPairing.leftHom_ext` and
  {forward}`CategoryTheory.ExactPairing.rightDualHom_ext`: morphisms out of the left or the right
  member of an exact pairing agree once they agree after coevaluation;
* {forward}`CategoryTheory.ExactPairing.tensor_evaluation_eq_comp`: the evaluation of a tensor
  product pairing, written out as a composite;
* {forward}`CategoryTheory.leftAdjointMate_rightAdjointMate` and
  {forward}`CategoryTheory.rightAdjointMate_leftAdjointMate`: taking the opposite-handed mate
  recovers the original morphism, so {forward}`CategoryTheory.rightAdjointMate_injective`;
* {forward}`CategoryTheory.Iso.rightAdjointMate`: the isomorphism $`Y^{\text{ᘁ}} \cong X^{\text{ᘁ}}`
  induced by $`X \cong Y`, with
  {forward}`CategoryTheory.Iso.rightAdjointMate_inv_tensorHom_hom_comp_evaluation` and
  {forward}`CategoryTheory.Iso.coevaluation_comp_hom_tensorHom_rightAdjointMate_inv` transporting
  the evaluation and coevaluation along $`X \cong Y`;
* {forward}`CategoryTheory.Iso.leftAdjointMate`: the isomorphism
  $`{}^{\text{ᘁ}}Y \cong {}^{\text{ᘁ}}X` induced by $`X \cong Y`;
* {forward}`CategoryTheory.ExactPairing.rightMate`: the right adjoint mate with respect to explicit
  exact pairings, characterized by {forward}`CategoryTheory.ExactPairing.rightMate_comp_evaluation`
  (and its whiskered form {forward}`CategoryTheory.ExactPairing.whiskerRight_rightMate_evaluation`)
  and {forward}`CategoryTheory.ExactPairing.coevaluation_comp_rightMate`, with
  {forward (full := CategoryTheory.ExactPairing.rightMate_id)}`rightMate_id` and
  {forward (full := CategoryTheory.ExactPairing.comp_rightMate)}`comp_rightMate`;
* {forward}`CategoryTheory.ExactPairing.rightMate_whiskerLeft`,
  {forward}`CategoryTheory.ExactPairing.rightMate_whiskerRight` and
  {forward}`CategoryTheory.ExactPairing.rightMate_tensorHom`: mates with respect to tensor product
  pairings;
* {forward}`CategoryTheory.ExactPairing.rightMate_associator_hom`,
  {forward}`CategoryTheory.ExactPairing.rightMate_leftUnitor_hom` and
  {forward}`CategoryTheory.ExactPairing.rightMate_rightUnitor_hom`: mates of the structure
  morphisms;
* {forward}`CategoryTheory.ExactPairing.rightMate_evaluation` and
  {forward}`CategoryTheory.ExactPairing.rightMate_coevaluation`: the mate of an evaluation is a
  coevaluation, and conversely;
* {forward}`TauCeti.rightAdjointMate_eq_rightMate`,
  {forward}`CategoryTheory.ExactPairing.rightDualIso_hom` and
  {forward}`CategoryTheory.ExactPairing.rightDualIso_inv`: Mathlib's
  {forward (full := CategoryTheory.Iso.rightAdjointMate)}`rightAdjointMate` and
  {name}`CategoryTheory.rightDualIso` as mates, with the evaluation identities
  {forward (full := CategoryTheory.ExactPairing.rightDualIso_hom_whiskerRight_evaluation)}`rightDualIso_hom_whiskerRight_evaluation`
  and
  {forward (full := CategoryTheory.ExactPairing.rightDualIso_inv_whiskerRight_evaluation)}`rightDualIso_inv_whiskerRight_evaluation`;
* {forward}`CategoryTheory.ExactPairing.leftDualHom_ext`: morphisms into a left dual agree once they
  agree after evaluation;
* {forward}`CategoryTheory.ExactPairing.leftMate`: the left adjoint mate with respect to explicit
  exact pairings, characterized by {forward}`CategoryTheory.ExactPairing.leftMate_comp_evaluation`
  and {forward}`CategoryTheory.ExactPairing.coevaluation_comp_leftMate`, with
  {forward (full := CategoryTheory.ExactPairing.leftMate_id)}`leftMate_id`,
  {forward (full := CategoryTheory.ExactPairing.comp_leftMate)}`comp_leftMate`, the tensor product
  formulas
  {forward (full := CategoryTheory.ExactPairing.leftMate_whiskerLeft)}`leftMate_whiskerLeft`,
  {forward (full := CategoryTheory.ExactPairing.leftMate_whiskerRight)}`leftMate_whiskerRight` and
  {forward (full := CategoryTheory.ExactPairing.leftMate_tensorHom)}`leftMate_tensorHom`, and the
  structure-morphism formulas
  {forward (full := CategoryTheory.ExactPairing.leftMate_associator_hom)}`leftMate_associator_hom`,
  {forward (full := CategoryTheory.ExactPairing.leftMate_leftUnitor_hom)}`leftMate_leftUnitor_hom`
  and
  {forward (full := CategoryTheory.ExactPairing.leftMate_rightUnitor_hom)}`leftMate_rightUnitor_hom`;
* {forward}`TauCeti.leftAdjointMate_eq_leftMate`,
  {forward}`CategoryTheory.ExactPairing.leftDualIso_hom` and
  {forward}`CategoryTheory.ExactPairing.leftDualIso_inv`: Mathlib's
  {forward (full := CategoryTheory.Iso.leftAdjointMate)}`leftAdjointMate` and
  {name}`CategoryTheory.leftDualIso` as left mates;
* {forward}`CategoryTheory.ExactPairing.leftMate_rightDualIso_hom` and
  {forward}`CategoryTheory.ExactPairing.rightMate_leftDualIso_hom`: the opposite-handed mate of the
  comparison between two duals is an identity;
* {forward}`CategoryTheory.ExactPairing.leftMate_rightDualIso_inv` and
  {forward}`CategoryTheory.ExactPairing.rightMate_leftDualIso_inv`: the opposite-handed mate of the
  inverse comparison between two duals is the comparison between the two opposite-handed duals;
* {forward}`CategoryTheory.ExactPairing.rightDualIso_trans`,
  {forward}`CategoryTheory.ExactPairing.rightDualIso_tensor` and
  {forward}`CategoryTheory.ExactPairing.rightDualIso_exactPairingCongrRight` and
  {forward}`CategoryTheory.ExactPairing.rightDualIso_exactPairingCongrLeft`: comparisons between
  right duals compose, are reversed tensor products on tensor product pairings, and absorb the
  transport of a pairing along an isomorphism, with the left dual analogues
  {forward}`CategoryTheory.ExactPairing.leftDualIso_trans`,
  {forward}`CategoryTheory.ExactPairing.leftDualIso_tensor` and
  {forward}`CategoryTheory.ExactPairing.leftDualIso_exactPairingCongrLeft`;
* {forward}`CategoryTheory.ExactPairing.rightDualIso_exactPairingCongrRight_tensor` and
  {forward}`CategoryTheory.ExactPairing.leftDualIso_exactPairingCongrLeft_tensor`: the comparison of
  the chosen dual of a tensor product with a transported tensor product pairing, through
  {name}`CategoryTheory.rightDualTensorIso` and {name}`CategoryTheory.leftDualTensorIso`;
* {forward}`CategoryTheory.Iso.hom_tensorHom_leftAdjointMate_inv_comp_evaluation` and
  {forward}`CategoryTheory.Iso.coevaluation_comp_leftAdjointMate_inv_tensorHom_hom`: transport of
  the evaluation and coevaluation of left duals along $`X \cong Y`.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §2.10
* [leanprover-community/mathlib4#42145](https://github.com/leanprover-community/mathlib4/pull/42145),
  for the explicit-pairing form of {forward}`CategoryTheory.ExactPairing.leftHom_ext` and the two
  mate-inverse lemmas
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two morphisms into a right dual {lean}`Y` of {lean}`X` agree as soon as they agree after
evaluation against {lean}`X`. -/
theorem rightHom_ext {X Y A : C} [ExactPairing X Y] {f g : A ⟶ Y}
    (h : f ▷ X ≫ ε_ X Y = g ▷ X ≫ ε_ X Y) : f = g := by
  -- Mathlib states the transposition formula for an ambient right dual; `⟨Y⟩` makes the given
  -- pairing the ambient one, and its right dual is `Y` by definition.
  have := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X A ⟨Y⟩
  rw [← cancel_mono (λ_ Y).inv]
  exact (this f).symm.trans ((congrArg _ h).trans (this g))

/-- Two morphisms out of the left member {lean}`X` of an exact pairing agree as soon as they agree
after the coevaluation of the pairing. -/
theorem leftHom_ext {X Y A : C} [ExactPairing X Y] {f g : X ⟶ A}
    (h : η_ X Y ≫ f ▷ Y = η_ X Y ≫ g ▷ Y) : f = g := by
  simpa using congrArg (tensorRightHomEquiv (𝟙_ C) X Y A).symm h

/-- Two morphisms out of the right member {lean}`Y` of an exact pairing $`(X, Y)` agree as soon as
they agree after the coevaluation of the pairing. -/
theorem rightDualHom_ext {X Y A : C} [ExactPairing X Y] {f g : Y ⟶ A}
    (h : η_ X Y ≫ X ◁ f = η_ X Y ≫ X ◁ g) : f = g := by
  simpa using congrArg (tensorLeftHomEquiv (𝟙_ C) X Y A).symm h

/-- The evaluation of the tensor product pairing of $`(X_1, Y_1)` and $`(X_2, Y_2)`, written out as
a composite: associators, the evaluation of $`(X_1, Y_1)` whiskered on both sides, a left unitor,
and the evaluation of $`(X_2, Y_2)`. -/
theorem tensor_evaluation_eq_comp {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ _ _ _).hom ≫ Y₂ ◁ (α_ _ _ _).inv ≫
      Y₂ ◁ ε_ X₁ Y₁ ▷ X₂ ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  simp [tensor_evaluation, monoidalComp]

/-- The right adjoint mate $`Y' \longrightarrow X'` of $`f : X \longrightarrow Y`, with respect to
explicitly given exact pairings $`(X, X')` and $`(Y, Y')`: Mathlib's
{name}`CategoryTheory.rightAdjointMate` with the given pairings made ambient. Stating it with the
type $`Y' \longrightarrow X'` keeps the duals {lean}`X'` and {lean}`Y'` visible to rewriting: as a
term {lean}`@rightAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f`, its source and target are the projections
{name}`CategoryTheory.HasRightDual.rightDual` of the structure $`\langle Y' \rangle` and
{name}`CategoryTheory.HasRightDual.rightDual` of the structure $`\langle X' \rangle`, and Mathlib's
lemmas about it do not rewrite against the evaluation {lean}`ε_ X X'` of the given pairing. -/
def rightMate {X X' Y Y' : C} (_ : ExactPairing X X') (_ : ExactPairing Y Y') (f : X ⟶ Y) :
    Y' ⟶ X' :=
  @rightAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The characteristic property of the right adjoint mate: evaluating it against {lean}`X` is the
same as evaluating against {lean}`Y` after applying {lean}`f`. -/
@[reassoc]
theorem rightMate_comp_evaluation {X X' Y Y' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (f : X ⟶ Y) :
    rightMate pX pY f ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' :=
  @rightAdjointMate_comp_evaluation C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The characteristic property of the right adjoint mate, after a morphism
$`a : W \longrightarrow Y'` into the dual of the target: evaluating {lean}`a` followed by the mate
of $`f : X \longrightarrow Y` against {lean}`X` is evaluating {lean}`a` against {lean}`Y` after
applying {lean}`f` to {lean}`X`. Morphisms into a right dual are compared in this form via
{name}`CategoryTheory.ExactPairing.rightHom_ext`. -/
theorem whiskerRight_rightMate_evaluation {W X X' Y Y' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (a : W ⟶ Y') (f : X ⟶ Y) :
    a ▷ X ≫ rightMate pX pY f ▷ X ≫ ε_ X X' = W ◁ f ≫ a ▷ Y ≫ ε_ Y Y' := by
  rw [rightMate_comp_evaluation, whisker_exchange_assoc]

/-- The dual characterization of the right adjoint mate: applying it after the coevaluation of
$`(Y, Y')` is the same as applying {lean}`f` after the coevaluation of $`(X, X')`. -/
@[reassoc]
theorem coevaluation_comp_rightMate {X X' Y Y' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (f : X ⟶ Y) :
    η_ Y Y' ≫ Y ◁ rightMate pX pY f = η_ X X' ≫ f ▷ X' :=
  @coevaluation_comp_rightAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The mate of an identity is an identity. -/
@[simp]
theorem rightMate_id {X X' : C} (p : ExactPairing X X') : rightMate p p (𝟙 X) = 𝟙 X' :=
  @rightAdjointMate_id C _ _ X ⟨X'⟩

/-- Taking mates reverses composition. -/
theorem comp_rightMate {X X' Y Y' Z Z' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (pZ : ExactPairing Z Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightMate pX pZ (f ≫ g) = rightMate pY pZ g ≫ rightMate pX pY f :=
  @comp_rightAdjointMate C _ _ X Y Z ⟨X'⟩ ⟨Y'⟩ ⟨Z'⟩ f g

/-- The mate of {lean}`f ▷ Z` with respect to the tensor product pairings is
$`Z' \triangleleft f^{\text{ᘁ}}`. -/
@[simp]
theorem rightMate_whiskerRight {X X' Y Y' Z Z' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') (f : X ⟶ Y) :
    rightMate (tensor : ExactPairing (X ⊗ Z) (Z' ⊗ X')) (tensor : ExactPairing (Y ⊗ Z) (Z' ⊗ Y'))
      (f ▷ Z) = Z' ◁ rightMate pX pY f := by
  refine rightHom_ext (X := X ⊗ Z) ?_
  rw [rightMate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ Z' ◁ ((Y' ◁ f ≫ ε_ Y Y') ▷ Z) ⊗≫ ε_ Z Z' := by
      rw [tensor_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ Z' ◁ ((rightMate pX pY f ▷ X ≫ ε_ X X') ▷ Z) ⊗≫ ε_ Z Z' := by
      rw [rightMate_comp_evaluation]
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The mate of {lean}`Z ◁ f` with respect to the tensor product pairings is
$`f^{\text{ᘁ}} \triangleright Z'`. -/
@[simp]
theorem rightMate_whiskerLeft {X X' Y Y' Z Z' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') (f : X ⟶ Y) :
    rightMate (tensor : ExactPairing (Z ⊗ X) (X' ⊗ Z')) (tensor : ExactPairing (Z ⊗ Y) (Y' ⊗ Z'))
      (Z ◁ f) = rightMate pX pY f ▷ Z' := by
  refine rightHom_ext (X := Z ⊗ X) ?_
  rw [rightMate_comp_evaluation]
  -- Slide `f` past the evaluation of `(Z, Z')`, take its mate, and slide the mate back.
  calc
    _ = (α_ (Y' ⊗ Z') Z X).inv ≫ ((Y' ⊗ Z') ⊗ Z) ◁ f ≫
          ((α_ Y' Z' Z).hom ≫ Y' ◁ ε_ Z Z' ≫ (ρ_ Y').hom) ▷ Y ≫ ε_ Y Y' := by
      rw [tensor_evaluation]; monoidal
    _ = (α_ (Y' ⊗ Z') Z X).inv ≫ ((α_ Y' Z' Z).hom ≫ Y' ◁ ε_ Z Z' ≫ (ρ_ Y').hom) ▷ X ≫
          rightMate pX pY f ▷ X ≫ ε_ X X' := by
      rw [whisker_exchange_assoc, rightMate_comp_evaluation]
    _ = (α_ (Y' ⊗ Z') Z X).inv ≫
          ((α_ Y' Z' Z).hom ≫ (rightMate pX pY f ▷ (Z' ⊗ Z) ≫ X' ◁ ε_ Z Z') ≫ (ρ_ X').hom) ▷ X ≫
          ε_ X X' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The mate of a tensor product of morphisms with respect to the tensor product pairings is the
tensor product of their mates, in the reverse order. -/
@[simp]
theorem rightMate_tensorHom {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : C} (pX₁ : ExactPairing X₁ X₁')
    (pX₂ : ExactPairing X₂ X₂') (pY₁ : ExactPairing Y₁ Y₁') (pY₂ : ExactPairing Y₂ Y₂')
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    rightMate (tensor : ExactPairing (X₁ ⊗ X₂) (X₂' ⊗ X₁'))
      (tensor : ExactPairing (Y₁ ⊗ Y₂) (Y₂' ⊗ Y₁')) (f ⊗ₘ g) =
        rightMate pX₂ pY₂ g ⊗ₘ rightMate pX₁ pY₁ f := by
  rw [tensorHom_def, comp_rightMate (pY := (tensor : ExactPairing (Y₁ ⊗ X₂) (X₂' ⊗ Y₁'))),
    rightMate_whiskerLeft pX₂ pY₂ pY₁, rightMate_whiskerRight pX₁ pY₁ pX₂, ← tensorHom_def]

/-- The mate of the associator of {lean}`X`, {lean}`Y`, {lean}`Z` with respect to the tensor product
pairings is the associator of their duals. -/
@[simp]
theorem rightMate_associator_hom {X X' Y Y' Z Z' : C} (pX : ExactPairing X X')
    (pY : ExactPairing Y Y') (pZ : ExactPairing Z Z') :
    rightMate (tensor : ExactPairing ((X ⊗ Y) ⊗ Z) (Z' ⊗ Y' ⊗ X'))
      (tensor : ExactPairing (X ⊗ Y ⊗ Z) ((Z' ⊗ Y') ⊗ X')) (α_ X Y Z).hom =
        (α_ Z' Y' X').hom := by
  refine rightHom_ext (X := (X ⊗ Y) ⊗ Z) ?_
  rw [rightMate_comp_evaluation]
  simp only [tensor_evaluation]
  monoidal

/-- The mate of the left unitor of {lean}`X` with respect to the tensor product of the self-pairing
of the unit with $`(X, X')` is the inverse right unitor of {lean}`X'`. -/
@[simp]
theorem rightMate_leftUnitor_hom {X X' : C} (pX : ExactPairing X X') :
    rightMate (tensor : ExactPairing (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C)) pX (λ_ X).hom = (ρ_ X').inv := by
  refine rightHom_ext (X := 𝟙_ C ⊗ X) ?_
  rw [rightMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The mate of the right unitor of {lean}`X` with respect to the tensor product of $`(X, X')` with
the self-pairing of the unit is the inverse left unitor of {lean}`X'`. -/
@[simp]
theorem rightMate_rightUnitor_hom {X X' : C} (pX : ExactPairing X X') :
    rightMate (tensor : ExactPairing (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X')) pX (ρ_ X).hom = (λ_ X').inv := by
  refine rightHom_ext (X := X ⊗ 𝟙_ C) ?_
  rw [rightMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The comparison {lean}`rightDualIso p₁ p₂ : Y₁ ≅ Y₂` between two right duals of {lean}`X` is the
mate of the identity of {lean}`X`. -/
theorem rightDualIso_hom {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom = rightMate p₂ p₁ (𝟙 X) :=
  rightHom_ext (X := X) (by
    rw [rightMate_comp_evaluation]
    -- `rightDualIso` is defined as the mate of `𝟙 X` with `p₂` and `p₁` made ambient.
    exact @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X))

/-- The inverse of the comparison {lean}`rightDualIso p₁ p₂ : Y₁ ≅ Y₂` is the mate of the identity
of {lean}`X` taken in the other direction. -/
theorem rightDualIso_inv {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).inv = rightMate p₁ p₂ (𝟙 X) :=
  -- `(rightDualIso p₁ p₂).inv` and `(rightDualIso p₂ p₁).hom` are the same mate of `𝟙 X`.
  rightDualIso_hom p₂ p₁

/-- Through the comparison {lean}`rightDualIso p₁ p₂ : Y₁ ≅ Y₂`, the evaluation of {lean}`p₂` is the
evaluation of {lean}`p₁`. -/
@[reassoc]
theorem rightDualIso_hom_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) : (rightDualIso p₁ p₂).hom ▷ X ≫ ε_ X Y₂ = ε_ X Y₁ := by
  rw [rightDualIso_hom, rightMate_comp_evaluation, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Through the inverse comparison {lean}`(rightDualIso p₁ p₂).inv : Y₂ ⟶ Y₁`, the evaluation of
{lean}`p₁` is the evaluation of {lean}`p₂`. -/
@[reassoc]
theorem rightDualIso_inv_whiskerRight_evaluation {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) : (rightDualIso p₁ p₂).inv ▷ X ≫ ε_ X Y₁ = ε_ X Y₂ := by
  rw [rightDualIso_inv, ← rightDualIso_hom, rightDualIso_hom_whiskerRight_evaluation]

/-- Through the comparison {lean}`rightDualIso p₁ p₂ : Y₁ ≅ Y₂`, the coevaluation of {lean}`p₁` is
the coevaluation of {lean}`p₂`. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rightDualIso_hom {X Y₁ Y₂ : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) : η_ X Y₁ ≫ X ◁ (rightDualIso p₁ p₂).hom = η_ X Y₂ := by
  rw [rightDualIso_hom, coevaluation_comp_rightMate, id_whiskerRight, Category.comp_id]

/-- The mate of the evaluation {lean}`ε_ X X' : X' ⊗ X ⟶ 𝟙_ C`, taken with respect to the tensor
product pairing of $`(X', X'')` with $`(X, X')` and the self-pairing of the unit, is the
coevaluation {lean}`η_ X' X'' : 𝟙_ C ⟶ X' ⊗ X''`. -/
theorem rightMate_evaluation {X X' X'' : C} (pX : ExactPairing X X') (pX' : ExactPairing X' X'') :
    rightMate (tensor : ExactPairing (X' ⊗ X) (X' ⊗ X'')) exactPairingUnit (ε_ X X') =
      η_ X' X'' := by
  refine rightHom_ext (X := X' ⊗ X) ?_
  rw [rightMate_comp_evaluation, tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ X' X'' ▷ X' ⊗≫ X' ◁ ε_ X' X'') ▷ X ⊗≫ ε_ X X' := by
      rw [evaluation_coevaluation'']; monoidal
    _ = _ := by monoidal

/-- The mate of the coevaluation {lean}`η_ X X' : 𝟙_ C ⟶ X ⊗ X'`, taken with respect to the
self-pairing of the unit and the tensor product pairing of $`(X, X')` with $`(X', X'')`, is the
evaluation {lean}`ε_ X' X'' : X'' ⊗ X' ⟶ 𝟙_ C`. -/
theorem rightMate_coevaluation {X X' X'' : C} (pX : ExactPairing X X')
    (pX' : ExactPairing X' X'') :
    rightMate exactPairingUnit (tensor : ExactPairing (X ⊗ X') (X'' ⊗ X')) (η_ X X') =
      ε_ X' X'' := by
  refine rightHom_ext (X := 𝟙_ C) ?_
  rw [rightMate_comp_evaluation, tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ X'' ◁ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ ε_ X' X'' := by monoidal
    _ = _ := by
      rw [coevaluation_evaluation'']; monoidal

/-! ### Left adjoint mates -/

/-- Two morphisms into the left member {lean}`X` of an exact pairing $`(X, Y)`, that is into a left
dual of {lean}`Y`, agree as soon as they agree after evaluation against {lean}`Y`. -/
theorem leftDualHom_ext {X Y A : C} [ExactPairing X Y] {f g : A ⟶ X}
    (h : Y ◁ f ≫ ε_ X Y = Y ◁ g ≫ ε_ X Y) : f = g := by
  -- Mathlib states the transposition formula for an ambient left dual; `⟨X⟩` makes the given
  -- pairing the ambient one, and its left dual is `X` by definition.
  have := @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ A Y ⟨X⟩
  rw [← cancel_mono (ρ_ X).inv]
  exact (this f).symm.trans ((congrArg _ h).trans (this g))

/-- The left adjoint mate $`Y' \longrightarrow X'` of $`f : X \longrightarrow Y`, with respect to
explicitly given exact pairings $`(X', X)` and $`(Y', Y)`: Mathlib's
{name}`CategoryTheory.leftAdjointMate` with the given pairings made ambient. As for
{name}`CategoryTheory.ExactPairing.rightMate`, the type $`Y' \longrightarrow X'` keeps the left
duals {lean}`X'` and {lean}`Y'` visible to rewriting. -/
def leftMate {X X' Y Y' : C} (_ : ExactPairing X' X) (_ : ExactPairing Y' Y) (f : X ⟶ Y) :
    Y' ⟶ X' :=
  @leftAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The characteristic property of the left adjoint mate: evaluating it against {lean}`X` is the
same as evaluating against {lean}`Y` after applying {lean}`f`. -/
@[reassoc]
theorem leftMate_comp_evaluation {X X' Y Y' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (f : X ⟶ Y) :
    X ◁ leftMate pX pY f ≫ ε_ X' X = f ▷ Y' ≫ ε_ Y' Y :=
  @leftAdjointMate_comp_evaluation C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The dual characterization of the left adjoint mate: applying it after the coevaluation of
$`(Y', Y)` is the same as applying {lean}`f` after the coevaluation of $`(X', X)`. -/
@[reassoc]
theorem coevaluation_comp_leftMate {X X' Y Y' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (f : X ⟶ Y) :
    η_ Y' Y ≫ leftMate pX pY f ▷ Y = η_ X' X ≫ X' ◁ f :=
  @coevaluation_comp_leftAdjointMate C _ _ X Y ⟨X'⟩ ⟨Y'⟩ f

/-- The left mate of an identity is an identity. -/
@[simp]
theorem leftMate_id {X X' : C} (p : ExactPairing X' X) : leftMate p p (𝟙 X) = 𝟙 X' :=
  @leftAdjointMate_id C _ _ X ⟨X'⟩

/-- Taking left mates reverses composition. -/
theorem comp_leftMate {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X) (pY : ExactPairing Y' Y)
    (pZ : ExactPairing Z' Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    leftMate pX pZ (f ≫ g) = leftMate pY pZ g ≫ leftMate pX pY f :=
  @comp_leftAdjointMate C _ _ X Y Z ⟨X'⟩ ⟨Y'⟩ ⟨Z'⟩ f g

/-- The left mate of {lean}`Z ◁ f` with respect to the tensor product pairings is
$`{}^{\text{ᘁ}}f \triangleright Z'`. -/
@[simp]
theorem leftMate_whiskerLeft {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z' Z) (f : X ⟶ Y) :
    leftMate (tensor : ExactPairing (X' ⊗ Z') (Z ⊗ X)) (tensor : ExactPairing (Y' ⊗ Z') (Z ⊗ Y))
      (Z ◁ f) = leftMate pX pY f ▷ Z' := by
  refine leftDualHom_ext (Y := Z ⊗ X) ?_
  rw [leftMate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ ((f ▷ Y' ≫ ε_ Y' Y) ▷ Z') ⊗≫ ε_ Z' Z := by
      rw [tensor_evaluation]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ ((X ◁ leftMate pX pY f ≫ ε_ X' X) ▷ Z') ⊗≫ ε_ Z' Z := by
      rw [leftMate_comp_evaluation]
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The left mate of {lean}`f ▷ Z` with respect to the tensor product pairings is
$`Z' \triangleleft {}^{\text{ᘁ}}f`. -/
@[simp]
theorem leftMate_whiskerRight {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z' Z) (f : X ⟶ Y) :
    leftMate (tensor : ExactPairing (Z' ⊗ X') (X ⊗ Z)) (tensor : ExactPairing (Z' ⊗ Y') (Y ⊗ Z))
      (f ▷ Z) = Z' ◁ leftMate pX pY f := by
  refine leftDualHom_ext (Y := X ⊗ Z) ?_
  rw [leftMate_comp_evaluation]
  -- Slide `f` past the evaluation of `(Z', Z)`, take its left mate, and slide the mate back.
  calc
    _ = (α_ X Z (Z' ⊗ Y')).hom ≫ f ▷ (Z ⊗ Z' ⊗ Y') ≫
          Y ◁ ((α_ Z Z' Y').inv ≫ ε_ Z' Z ▷ Y' ≫ (λ_ Y').hom) ≫ ε_ Y' Y := by
      rw [tensor_evaluation]; monoidal
    _ = (α_ X Z (Z' ⊗ Y')).hom ≫ X ◁ ((α_ Z Z' Y').inv ≫ ε_ Z' Z ▷ Y' ≫ (λ_ Y').hom) ≫
          X ◁ leftMate pX pY f ≫ ε_ X' X := by
      rw [← whisker_exchange_assoc, leftMate_comp_evaluation]
    _ = (α_ X Z (Z' ⊗ Y')).hom ≫
          X ◁ ((α_ Z Z' Y').inv ≫ ((Z ⊗ Z') ◁ leftMate pX pY f ≫ ε_ Z' Z ▷ X') ≫ (λ_ X').hom) ≫
          ε_ X' X := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [tensor_evaluation]; monoidal

/-- The left mate of a tensor product of morphisms with respect to the tensor product pairings
is the tensor product of their left mates, in the reverse order. -/
@[simp]
theorem leftMate_tensorHom {X₁ X₁' X₂ X₂' Y₁ Y₁' Y₂ Y₂' : C} (pX₁ : ExactPairing X₁' X₁)
    (pX₂ : ExactPairing X₂' X₂) (pY₁ : ExactPairing Y₁' Y₁) (pY₂ : ExactPairing Y₂' Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    leftMate (tensor : ExactPairing (X₂' ⊗ X₁') (X₁ ⊗ X₂))
      (tensor : ExactPairing (Y₂' ⊗ Y₁') (Y₁ ⊗ Y₂)) (f ⊗ₘ g) =
        leftMate pX₂ pY₂ g ⊗ₘ leftMate pX₁ pY₁ f := by
  rw [tensorHom_def, comp_leftMate (pY := (tensor : ExactPairing (X₂' ⊗ Y₁') (Y₁ ⊗ X₂))),
    leftMate_whiskerLeft pX₂ pY₂ pY₁, leftMate_whiskerRight pX₁ pY₁ pX₂, ← tensorHom_def]

/-- The left mate of the associator of {lean}`X`, {lean}`Y`, {lean}`Z` with respect to the tensor
product pairings is the associator of their left duals. -/
@[simp]
theorem leftMate_associator_hom {X X' Y Y' Z Z' : C} (pX : ExactPairing X' X)
    (pY : ExactPairing Y' Y) (pZ : ExactPairing Z' Z) :
    leftMate (tensor : ExactPairing (Z' ⊗ Y' ⊗ X') ((X ⊗ Y) ⊗ Z))
      (tensor : ExactPairing ((Z' ⊗ Y') ⊗ X') (X ⊗ Y ⊗ Z)) (α_ X Y Z).hom =
        (α_ Z' Y' X').hom := by
  refine leftDualHom_ext (Y := (X ⊗ Y) ⊗ Z) ?_
  rw [leftMate_comp_evaluation]
  simp only [tensor_evaluation]
  monoidal

/-- The left mate of the left unitor of {lean}`X` with respect to the tensor product of the
self-pairing of the unit with $`(X', X)` is the inverse right unitor of {lean}`X'`. -/
@[simp]
theorem leftMate_leftUnitor_hom {X X' : C} (pX : ExactPairing X' X) :
    leftMate (tensor : ExactPairing (X' ⊗ 𝟙_ C) (𝟙_ C ⊗ X)) pX (λ_ X).hom = (ρ_ X').inv := by
  refine leftDualHom_ext (Y := 𝟙_ C ⊗ X) ?_
  rw [leftMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The left mate of the right unitor of {lean}`X` with respect to the tensor product of $`(X', X)`
with the self-pairing of the unit is the inverse left unitor of {lean}`X'`. -/
@[simp]
theorem leftMate_rightUnitor_hom {X X' : C} (pX : ExactPairing X' X) :
    leftMate (tensor : ExactPairing (𝟙_ C ⊗ X') (X ⊗ 𝟙_ C)) pX (ρ_ X).hom = (λ_ X').inv := by
  refine leftDualHom_ext (Y := X ⊗ 𝟙_ C) ?_
  rw [leftMate_comp_evaluation]
  simp only [tensor_evaluation, TauCeti.ExactPairing.unit_evaluation]
  monoidal

/-- The comparison {lean}`leftDualIso p₁ p₂ : X₁ ≅ X₂` between two left duals of {lean}`Y` is the
left mate of the identity of {lean}`Y`. -/
theorem leftDualIso_hom {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    (leftDualIso p₁ p₂).hom = leftMate p₂ p₁ (𝟙 Y) :=
  leftDualHom_ext (Y := Y) (by
    rw [leftMate_comp_evaluation]
    -- `leftDualIso` is defined as the left mate of `𝟙 Y` with `p₂` and `p₁` made ambient.
    exact @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y))

/-- The inverse of the comparison {lean}`leftDualIso p₁ p₂ : X₁ ≅ X₂` is the left mate of the
identity of {lean}`Y` taken in the other direction. -/
theorem leftDualIso_inv {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    (leftDualIso p₁ p₂).inv = leftMate p₁ p₂ (𝟙 Y) :=
  -- `(leftDualIso p₁ p₂).inv` and `(leftDualIso p₂ p₁).hom` are the same left mate of `𝟙 Y`.
  leftDualIso_hom p₂ p₁

/-- Through the comparison {lean}`leftDualIso p₁ p₂ : X₁ ≅ X₂`, the evaluation of {lean}`p₂` is the
evaluation of {lean}`p₁`. -/
@[reassoc]
theorem whiskerLeft_leftDualIso_hom_evaluation {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) : Y ◁ (leftDualIso p₁ p₂).hom ≫ ε_ X₂ Y = ε_ X₁ Y := by
  rw [leftDualIso_hom, leftMate_comp_evaluation, id_whiskerRight, Category.id_comp]

/-- Through the comparison {lean}`leftDualIso p₁ p₂ : X₁ ≅ X₂`, the coevaluation of {lean}`p₁` is
the coevaluation of {lean}`p₂`. -/
@[reassoc]
theorem coevaluation_comp_leftDualIso_hom_whiskerRight {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) : η_ X₁ Y ≫ (leftDualIso p₁ p₂).hom ▷ Y = η_ X₂ Y := by
  rw [leftDualIso_hom, coevaluation_comp_leftMate, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- If {lean}`X` has two right duals {lean}`Y₁` and {lean}`Y₂`, then taking the left mate with
respect to $`(X, Y_1)` turns the comparison {lean}`rightDualIso p₁ p₂ : Y₁ ≅ Y₂` into the identity,
transported to the pairing $`(X, Y_2)`. With $`q = p_2`, the left mate of the comparison is
{lean}`𝟙 X`. -/
theorem leftMate_rightDualIso_hom {X Y₁ Y₂ Z : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) (q : ExactPairing Z Y₂) :
    leftMate p₁ q (rightDualIso p₁ p₂).hom = leftMate p₂ q (𝟙 Y₂) := by
  have h : leftMate p₁ p₂ (rightDualIso p₁ p₂).hom = 𝟙 X :=
    leftDualHom_ext (Y := Y₁) (by
      rw [leftMate_comp_evaluation, rightDualIso_hom_whiskerRight_evaluation,
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
  rw [← Category.comp_id (rightDualIso p₁ p₂).hom, comp_leftMate p₁ p₂ q, h, Category.comp_id]

/-- If {lean}`Y` has two left duals {lean}`X₁` and {lean}`X₂`, then taking the right mate with
respect to $`(X_1, Y)` turns the comparison {lean}`leftDualIso p₁ p₂ : X₁ ≅ X₂` into the identity,
transported to the pairing $`(X_2, Y)`. With $`q = p_2`, the right mate of the comparison is
{lean}`𝟙 Y`. -/
theorem rightMate_leftDualIso_hom {X₁ X₂ Y Z : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) (q : ExactPairing X₂ Z) :
    rightMate p₁ q (leftDualIso p₁ p₂).hom = rightMate p₂ q (𝟙 X₂) := by
  have h : rightMate p₁ p₂ (leftDualIso p₁ p₂).hom = 𝟙 Y :=
    rightHom_ext (X := X₁) (by
      rw [rightMate_comp_evaluation, leftDualIso_hom, leftMate_comp_evaluation])
  rw [← Category.comp_id (leftDualIso p₁ p₂).hom, comp_rightMate p₁ p₂ q, h, Category.comp_id]

/-- If {lean}`X` has two right duals {lean}`Y₁` and {lean}`Y₂` and {lean}`Z` is a left dual of
{lean}`Y₁`, then the left mate of the inverse comparison $`Y_2 \longrightarrow Y_1` is the
comparison {lean}`leftDualIso q p₁ : Z ≅ X` of the two left duals of {lean}`Y₁`. -/
theorem leftMate_rightDualIso_inv {X Y₁ Y₂ Z : C} (p₁ : ExactPairing X Y₁)
    (p₂ : ExactPairing X Y₂) (q : ExactPairing Z Y₁) :
    leftMate p₂ q (rightDualIso p₁ p₂).inv = (leftDualIso q p₁).hom := by
  rw [rightDualIso_inv, ← rightDualIso_hom, leftMate_rightDualIso_hom, ← leftDualIso_hom]

/-- If {lean}`Y` has two left duals {lean}`X₁` and {lean}`X₂` and {lean}`Z` is a right dual of
{lean}`X₁`, then the right mate of the inverse comparison $`X_2 \longrightarrow X_1` is the
comparison {lean}`rightDualIso q p₁ : Z ≅ Y` of the two right duals of {lean}`X₁`. -/
theorem rightMate_leftDualIso_inv {X₁ X₂ Y Z : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) (q : ExactPairing X₁ Z) :
    rightMate p₂ q (leftDualIso p₁ p₂).inv = (rightDualIso q p₁).hom := by
  rw [leftDualIso_inv, ← leftDualIso_hom, rightMate_leftDualIso_hom, ← rightDualIso_hom]

end CategoryTheory.ExactPairing

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An isomorphism $`X \cong Y` induces an isomorphism {lean}`Yᘁ ≅ Xᘁ` of right duals, whose
components are the right adjoint mates of those of $`X \cong Y`. -/
def Iso.rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := e.homᘁ
  inv := e.invᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

/-- The component of {lean}`Iso.rightAdjointMate e` is the right adjoint mate of that of {lean}`e`.
-/
@[simp]
theorem Iso.rightAdjointMate_hom {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) :
    e.rightAdjointMate.hom = e.homᘁ :=
  (rfl)

/-- The inverse of {lean}`Iso.rightAdjointMate e` is the right adjoint mate of the inverse of
{lean}`e`. -/
@[simp]
theorem Iso.rightAdjointMate_inv {X Y : C} [HasRightDual X] [HasRightDual Y] (e : X ≅ Y) :
    e.rightAdjointMate.inv = e.invᘁ :=
  (rfl)

end CategoryTheory

namespace CategoryTheory.ExactPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Calculus of the comparisons between duals -/

/-- The comparisons between three right duals of {lean}`X` compose. -/
@[simp]
theorem rightDualIso_trans {X Y₁ Y₂ Y₃ : C} (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂)
    (p₃ : ExactPairing X Y₃) : rightDualIso p₁ p₂ ≪≫ rightDualIso p₂ p₃ = rightDualIso p₁ p₃ := by
  ext
  rw [Iso.trans_hom, rightDualIso_hom, rightDualIso_hom, rightDualIso_hom, ← comp_rightMate,
    Category.comp_id]

/-- The comparisons between three left duals of {lean}`Y` compose. -/
@[simp]
theorem leftDualIso_trans {X₁ X₂ X₃ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y)
    (p₃ : ExactPairing X₃ Y) : leftDualIso p₁ p₂ ≪≫ leftDualIso p₂ p₃ = leftDualIso p₁ p₃ := by
  ext
  rw [Iso.trans_hom, leftDualIso_hom, leftDualIso_hom, leftDualIso_hom, ← comp_leftMate,
    Category.comp_id]

/-- The comparison between two tensor product pairings on $`X_1 \otimes X_2` is the reversed tensor
product of the comparisons between the pairings of the factors. -/
@[simp]
theorem rightDualIso_tensor {X₁ X₂ Y₁ Y₂ Y₁' Y₂' : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) (q₁ : ExactPairing X₁ Y₁') (q₂ : ExactPairing X₂ Y₂') :
    rightDualIso (@tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) (@tensor C _ _ X₁ X₂ Y₁' Y₂' q₁ q₂) =
      rightDualIso p₂ q₂ ⊗ᵢ rightDualIso p₁ q₁ := by
  ext
  rw [rightDualIso_hom, tensorIso_hom, rightDualIso_hom, rightDualIso_hom, ← rightMate_tensorHom,
    id_tensorHom_id]

/-- The comparison between two tensor product pairings with $`Y_1 \otimes Y_2` is the reversed
tensor product of the comparisons between the pairings of the factors. -/
@[simp]
theorem leftDualIso_tensor {X₁ X₂ X₁' X₂' Y₁ Y₂ : C} (p₁ : ExactPairing X₁ Y₁)
    (p₂ : ExactPairing X₂ Y₂) (q₁ : ExactPairing X₁' Y₁) (q₂ : ExactPairing X₂' Y₂) :
    leftDualIso (@tensor C _ _ X₂ X₁ Y₂ Y₁ p₂ p₁) (@tensor C _ _ X₂' X₁' Y₂ Y₁ q₂ q₁) =
      leftDualIso p₂ q₂ ⊗ᵢ leftDualIso p₁ q₁ := by
  ext
  rw [leftDualIso_hom, tensorIso_hom, leftDualIso_hom, leftDualIso_hom, ← leftMate_tensorHom,
    id_tensorHom_id]

/-- Comparing a right dual of {lean}`X` with a pairing transported along $`i : Y_2 \cong Y_2'` goes
through the comparison with the untransported pairing, followed by the inverse of {lean}`i`. -/
@[simp]
theorem rightDualIso_exactPairingCongrRight {X Y₁ Y₂ Y₂' : C} (p : ExactPairing X Y₁)
    (q : ExactPairing X Y₂') (i : Y₂ ≅ Y₂') :
    rightDualIso p (@exactPairingCongrRight C _ _ X Y₂ Y₂' q i) = rightDualIso p q ≪≫ i.symm := by
  ext
  refine @rightHom_ext C _ _ X Y₂ Y₁ (exactPairingCongrRight i) _ _ ?_
  rw [rightDualIso_hom_whiskerRight_evaluation, Iso.trans_hom, Iso.symm_hom,
    TauCeti.exactPairingCongrRight_evaluation]
  simp [rightDualIso_hom_whiskerRight_evaluation]

/-- Transporting the left member of an exact pairing transports its right-dual comparison by the
mate. -/
@[simp]
theorem rightDualIso_exactPairingCongrLeft {X X' Y : C} [HasRightDual X] [HasRightDual X']
    (p : ExactPairing X' Y) (i : X ≅ X') :
    rightDualIso (@exactPairingCongrLeft C _ _ X X' Y p i) HasRightDual.exact =
      rightDualIso p HasRightDual.exact ≪≫ i.rightAdjointMate := by
  refine Iso.ext (ExactPairing.rightHom_ext (X := X) ?_)
  rw [ExactPairing.rightDualIso_hom_whiskerRight_evaluation, Iso.trans_hom,
    Iso.rightAdjointMate_hom, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    ExactPairing.rightDualIso_hom_whiskerRight_evaluation]
  -- The remaining evaluation is the defining evaluation of exactPairingCongrLeft.
  rfl


/-- Comparing a left dual of {lean}`Y` with a pairing transported along $`i : X_2 \cong X_2'` goes
through the comparison with the untransported pairing, followed by the inverse of {lean}`i`. -/
@[simp]
theorem leftDualIso_exactPairingCongrLeft {X₁ X₂ X₂' Y : C} (p : ExactPairing X₁ Y)
    (q : ExactPairing X₂' Y) (i : X₂ ≅ X₂') :
    leftDualIso p (@exactPairingCongrLeft C _ _ X₂ X₂' Y q i) = leftDualIso p q ≪≫ i.symm := by
  ext
  refine @leftDualHom_ext C _ _ X₂ Y X₁ (exactPairingCongrLeft i) _ _ ?_
  rw [leftDualIso_hom, leftMate_comp_evaluation, Iso.trans_hom, Iso.symm_hom,
    TauCeti.exactPairingCongrLeft_evaluation]
  simp [leftDualIso_hom, leftMate_comp_evaluation]

/-- Comparing the chosen right dual of $`X_1 \otimes X_2` with a tensor product pairing transported
along $`i : Y \cong Y_2 \otimes Y_1` goes through the reversal {name}`rightDualTensorIso` of the
chosen dual of the tensor product, the reversed tensor product of the comparisons for the factors,
and the inverse of {lean}`i`. -/
theorem rightDualIso_exactPairingCongrRight_tensor {X₁ X₂ Y₁ Y₂ Y : C} [HasRightDual X₁]
    [HasRightDual X₂] [HasRightDual (X₁ ⊗ X₂)] (q₁ : ExactPairing X₁ Y₁) (q₂ : ExactPairing X₂ Y₂)
    (i : Y ≅ Y₂ ⊗ Y₁) :
    rightDualIso HasRightDual.exact
        (@exactPairingCongrRight C _ _ (X₁ ⊗ X₂) Y (Y₂ ⊗ Y₁) (@tensor C _ _ X₁ X₂ Y₁ Y₂ q₁ q₂) i) =
      rightDualTensorIso X₁ X₂ ≪≫
        (rightDualIso HasRightDual.exact q₂ ⊗ᵢ rightDualIso HasRightDual.exact q₁) ≪≫ i.symm := by
  rw [rightDualIso_exactPairingCongrRight,
    ← rightDualIso_trans _ (@tensor C _ _ X₁ X₂ X₁ᘁ X₂ᘁ HasRightDual.exact HasRightDual.exact),
    rightDualIso_tensor, Iso.trans_assoc, rightDualTensorIso]

/-- Comparing the chosen left dual of $`Y_1 \otimes Y_2` with a tensor product pairing transported
along $`i : X \cong X_2 \otimes X_1` goes through the reversal {name}`leftDualTensorIso` of the
chosen dual of the tensor product, the reversed tensor product of the comparisons for the factors,
and the inverse of {lean}`i`. -/
theorem leftDualIso_exactPairingCongrLeft_tensor {X₁ X₂ Y₁ Y₂ X : C} [HasLeftDual Y₁]
    [HasLeftDual Y₂] [HasLeftDual (Y₁ ⊗ Y₂)] (q₁ : ExactPairing X₁ Y₁) (q₂ : ExactPairing X₂ Y₂)
    (i : X ≅ X₂ ⊗ X₁) :
    leftDualIso HasLeftDual.exact
        (@exactPairingCongrLeft C _ _ X (X₂ ⊗ X₁) (Y₁ ⊗ Y₂) (@tensor C _ _ X₂ X₁ Y₂ Y₁ q₂ q₁) i) =
      leftDualTensorIso Y₁ Y₂ ≪≫
        (leftDualIso HasLeftDual.exact q₂ ⊗ᵢ leftDualIso HasLeftDual.exact q₁) ≪≫ i.symm := by
  rw [leftDualIso_exactPairingCongrLeft,
    ← leftDualIso_trans _ (@tensor C _ _ (ᘁY₂) (ᘁY₁) Y₂ Y₁ HasLeftDual.exact HasLeftDual.exact),
    leftDualIso_tensor, Iso.trans_assoc, leftDualTensorIso]

end CategoryTheory.ExactPairing

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Taking the left adjoint mate of a right adjoint mate recovers the original morphism. -/
@[simp]
theorem leftAdjointMate_rightAdjointMate {X Y : C} [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) : leftAdjointMate (fᘁ) = f := by
  apply ExactPairing.leftHom_ext (Y := Xᘁ)
  calc
    _ = η_ Y Yᘁ ≫ Y ◁ fᘁ := coevaluation_comp_leftAdjointMate (fᘁ)
    _ = _ := coevaluation_comp_rightAdjointMate f

/-- Taking the right adjoint mate of a left adjoint mate recovers the original morphism. -/
@[simp]
theorem rightAdjointMate_leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) : rightAdjointMate (leftAdjointMate f) = f := by
  apply ExactPairing.rightHom_ext (X := ᘁY)
  calc
    _ = X ◁ leftAdjointMate f ≫ ε_ (ᘁX) X :=
      rightAdjointMate_comp_evaluation (leftAdjointMate f)
    _ = _ := leftAdjointMate_comp_evaluation f

/-- Taking right adjoint mates is injective: the left adjoint mate is a left inverse. -/
theorem rightAdjointMate_injective {X Y : C} [HasRightDual X] [HasRightDual Y] :
    Function.Injective (rightAdjointMate : (X ⟶ Y) → (Yᘁ ⟶ Xᘁ)) :=
  Function.LeftInverse.injective leftAdjointMate_rightAdjointMate

/-- An isomorphism $`a : X \cong Y`, applied to {lean}`X` and through the mate of its inverse to
{lean}`Xᘁ`, carries the evaluation of {lean}`(Y, Yᘁ)` back to the evaluation of {lean}`(X, Xᘁ)`. -/
@[reassoc]
theorem Iso.rightAdjointMate_inv_tensorHom_hom_comp_evaluation {X Y : C} [HasRightDual X]
    [HasRightDual Y] (a : X ≅ Y) : (a.invᘁ ⊗ₘ a.hom) ≫ ε_ Y Yᘁ = ε_ X Xᘁ := by
  rw [tensorHom_def'_assoc, rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc,
    a.hom_inv_id, whiskerLeft_id, Category.id_comp]

/-- An isomorphism $`a : X \cong Y`, applied to {lean}`X` and through the mate of its inverse to
{lean}`Xᘁ`, carries the coevaluation of {lean}`(X, Xᘁ)` to the coevaluation of {lean}`(Y, Yᘁ)`. -/
@[reassoc]
theorem Iso.coevaluation_comp_hom_tensorHom_rightAdjointMate_inv {X Y : C} [HasRightDual X]
    [HasRightDual Y] (a : X ≅ Y) : η_ X Xᘁ ≫ (a.hom ⊗ₘ a.invᘁ) = η_ Y Yᘁ := by
  rw [tensorHom_def', coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight,
    a.inv_hom_id, id_whiskerRight, Category.comp_id]

/-- An isomorphism $`X \cong Y` induces an isomorphism $`{}^{\text{ᘁ}}Y \cong {}^{\text{ᘁ}}X` of
left duals, whose components are the left adjoint mates of those of $`X \cong Y`. -/
def Iso.leftAdjointMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (e : X ≅ Y) :
    (ᘁY : C) ≅ (ᘁX : C) where
  hom := ᘁe.hom
  inv := ᘁe.inv
  hom_inv_id := by rw [← comp_leftAdjointMate, e.inv_hom_id, leftAdjointMate_id]
  inv_hom_id := by rw [← comp_leftAdjointMate, e.hom_inv_id, leftAdjointMate_id]

/-- The component of {lean}`Iso.leftAdjointMate e` is the left adjoint mate of that of {lean}`e`. -/
@[simp]
theorem Iso.leftAdjointMate_hom {X Y : C} [HasLeftDual X] [HasLeftDual Y] (e : X ≅ Y) :
    e.leftAdjointMate.hom = ᘁe.hom :=
  (rfl)

/-- The inverse of {lean}`Iso.leftAdjointMate e` is the left adjoint mate of the inverse of
{lean}`e`. -/
@[simp]
theorem Iso.leftAdjointMate_inv {X Y : C} [HasLeftDual X] [HasLeftDual Y] (e : X ≅ Y) :
    e.leftAdjointMate.inv = ᘁe.inv :=
  (rfl)

/-- An isomorphism $`a : X \cong Y`, applied to {lean}`X` and through the left mate of its inverse
to {lean}`ᘁX`, carries the evaluation of {lean}`(ᘁY, Y)` back to the evaluation of {lean}`(ᘁX, X)`.
-/
@[reassoc]
theorem Iso.hom_tensorHom_leftAdjointMate_inv_comp_evaluation {X Y : C} [HasLeftDual X]
    [HasLeftDual Y] (a : X ≅ Y) : (a.hom ⊗ₘ (ᘁa.inv)) ≫ ε_ (ᘁY) Y = ε_ (ᘁX) X := by
  rw [tensorHom_def_assoc, leftAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    a.hom_inv_id, id_whiskerRight, Category.id_comp]

/-- An isomorphism $`a : X \cong Y`, applied to {lean}`X` and through the left mate of its inverse
to {lean}`ᘁX`, carries the coevaluation of {lean}`(ᘁX, X)` to the coevaluation of {lean}`(ᘁY, Y)`.
-/
@[reassoc]
theorem Iso.coevaluation_comp_leftAdjointMate_inv_tensorHom_hom {X Y : C} [HasLeftDual X]
    [HasLeftDual Y] (a : X ≅ Y) : η_ (ᘁX) X ≫ ((ᘁa.inv) ⊗ₘ a.hom) = η_ (ᘁY) Y := by
  rw [tensorHom_def, coevaluation_comp_leftAdjointMate_assoc, ← whiskerLeft_comp,
    a.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

end CategoryTheory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Mathlib's right adjoint mate is the mate with respect to the ambient right duals. -/
theorem rightAdjointMate_eq_rightMate {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    fᘁ = ExactPairing.rightMate HasRightDual.exact HasRightDual.exact f :=
  ExactPairing.rightHom_ext (X := X) (by
    rw [rightAdjointMate_comp_evaluation, ExactPairing.rightMate_comp_evaluation])

/-- Mathlib's left adjoint mate is the left mate with respect to the ambient left duals. -/
theorem leftAdjointMate_eq_leftMate {X Y : C} [HasLeftDual X] [HasLeftDual Y] (f : X ⟶ Y) :
    (ᘁf) = ExactPairing.leftMate HasLeftDual.exact HasLeftDual.exact f :=
  ExactPairing.leftDualHom_ext (Y := X) (by
    rw [leftAdjointMate_comp_evaluation, ExactPairing.leftMate_comp_evaluation])

end TauCeti
