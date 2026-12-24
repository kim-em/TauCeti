/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Opposite
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import scripts.DocRoles

set_option doc.verso true

/-!
# The right dual functor is a monoidal equivalence, and the double right dual functor

Mathlib's $`\operatorname{rightDualFunctor}(C) : C \to (C^{\mathrm{op}})^{\mathrm{mop}}` sends an
object $`X` of a right rigid monoidal category to its right dual $`X^{\vee}` and a morphism $`f` to
its right adjoint mate $`f^{\vee}`. Its target is the monoidal opposite of the opposite category:
the functor is contravariant, and it reverses the order of tensor products, since
$`(X \otimes Y)^{\vee} \cong Y^{\vee} \otimes X^{\vee}` (Mathlib's
{name}`CategoryTheory.rightDualTensorIso`).

This file makes $`\operatorname{rightDualFunctor}(C)` a strong monoidal functor. Its tensor
comparison is {name (full := CategoryTheory.rightDualTensorIso)}`rightDualTensorIso` and its unit
comparison is the identification $`(\mathbb{1}_C)^{\vee} \cong \mathbb{1}_C` of the right dual of
the unit with the unit, through the self-pairing
{name (full := CategoryTheory.exactPairingUnit)}`exactPairingUnit`. The coherence conditions are
first proved in $`C`, for arbitrary objects with right duals, as identities between mates; there the
comparisons are mates of identities and every coherence morphism is a mate of a coherence morphism
({module}`TauCeti.CategoryTheory.Monoidal.Rigid.Mate`).

In a rigid monoidal category, the right dual functor is also an equivalence of categories. Full
faithfulness follows because taking a left adjoint mate undoes taking a right adjoint mate, while
essential surjectivity follows because every object is the right dual of its left dual. Together
with the strong monoidal structure, this makes the right dual functor a monoidal equivalence.

Applying the right dual functor twice gives the double right dual functor $`C \to C`, sending $`X`
to $`X^{\vee\vee}` and $`f` to $`f^{\vee\vee}`. Its second application goes through the opposite
monoidal opposite of the right dual functor ({name}`CategoryTheory.Functor.op` followed by
{name}`CategoryTheory.Functor.opMop`), so the double right dual functor is a composite of strong
monoidal functors and inherits a strong monoidal structure. This monoidal structure is what makes a
monoidal natural isomorphism from the identity functor to the double right dual functor, a pivotal
structure, expressible with Mathlib's
{name (scope := "Mathlib.CategoryTheory.Monoidal.NaturalTransformation")}`CategoryTheory.NatTrans.IsMonoidal`.
In a rigid monoidal category the double right dual functor is a monoidal autoequivalence.

## Main declarations

* {forward}`TauCeti.rightDualTensorIso_hom_naturality`: naturality of
  {name (full := CategoryTheory.rightDualTensorIso)}`rightDualTensorIso`;
* {forward}`TauCeti.rightDualTensorIso_associativity`,
  {forward}`TauCeti.rightDualTensorIso_leftUnitality` and
  {forward}`TauCeti.rightDualTensorIso_rightUnitality`: its compatibility with the associator and
  the unitors;
* {forward}`TauCeti.rightDualTensorIso_hom_whiskerRight_evaluation`,
  {forward}`TauCeti.rightDualTensorIso_inv_whiskerRight_evaluation` and
  {forward}`TauCeti.coevaluation_comp_whiskerLeft_rightDualTensorIso_hom`: it carries the evaluation
  and coevaluation of $`(X \otimes Y, (X \otimes Y)^{\vee})` to those of the tensor product pairing;
* {forward}`TauCeti.rightDualUnitIso` and
  {forward}`TauCeti.coevaluation_comp_whiskerLeft_rightDualUnitIso_hom`: the canonical
  identification $`(\mathbb{1}_C)^{\vee} \cong \mathbb{1}_C` of the chosen right dual of the tensor
  unit with the unit and its interaction with coevaluation;
* {forward}`TauCeti.rightDualFunctorCoreMonoidal` and the instance
  {forward}`TauCeti.rightDualFunctorMonoidal`: the strong monoidal structure on
  $`\operatorname{rightDualFunctor}(C)`, with structure morphisms given by
  {forward}`TauCeti.rightDualFunctor_ε`, {forward}`TauCeti.rightDualFunctor_η`,
  {forward}`TauCeti.rightDualFunctor_μ` and {forward}`TauCeti.rightDualFunctor_δ`;
* {forward}`TauCeti.rightDualFunctorFullyFaithful`: the explicit full-faithfulness structure whose
  preimage operation takes left adjoint mates;
* {forward}`TauCeti.rightDualFunctorIsEquivalence`: right duality is an equivalence; together with
  its {name (full := CategoryTheory.Functor.Monoidal)}`Functor.Monoidal` instance, it is a monoidal
  equivalence;
* {forward}`TauCeti.doubleRightDualFunctor` and the instance
  {forward}`TauCeti.doubleRightDualFunctorMonoidal`: the strong monoidal double right dual functor,
  with structure morphisms given by {forward}`TauCeti.doubleRightDualFunctor_ε`,
  {forward}`TauCeti.doubleRightDualFunctor_η`, {forward}`TauCeti.doubleRightDualFunctor_μ` and
  {forward}`TauCeti.doubleRightDualFunctor_δ` (the unit comparison is also given in terms of a right
  adjoint mate by {forward}`TauCeti.doubleRightDualFunctor_ε_eq_rightAdjointMate`);
* {forward}`TauCeti.doubleRightDualFunctor_map_evaluation` and
  {forward}`TauCeti.doubleRightDualFunctor_map_coevaluation`: the double right dual functor carries
  the evaluation and coevaluation of $`(X, X^{\vee})` to those of
  $`(X^{\vee\vee}, X^{\vee\vee\vee})`, with the evaluation also in the form
  {forward}`TauCeti.doubleRightDualFunctor_μ_comp_map_evaluation`;
* {forward}`TauCeti.rigidCategoryOfIsoDoubleRightDual`: a right rigid category with isomorphisms
  $`X \cong X^{\vee\vee}` is rigid, with left duals described by
  {forward}`TauCeti.rigidCategoryOfIsoDoubleRightDual_evaluation` and
  {forward}`TauCeti.rigidCategoryOfIsoDoubleRightDual_coevaluation`;
* {forward}`TauCeti.doubleRightDualFunctorIsEquivalence`: in a rigid monoidal category, the double
  right dual functor is an equivalence, hence a monoidal autoequivalence.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §2.10
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Opposite ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The comparison {lean}`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` is natural in {lean}`X` and {lean}`Y`. -/
@[reassoc]
theorem rightDualTensorIso_hom_naturality {X X' Y Y' : C} [HasRightDual X] [HasRightDual X']
    [HasRightDual Y] [HasRightDual Y'] [HasRightDual (X ⊗ Y)] [HasRightDual (X' ⊗ Y')]
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g)ᘁ ≫ (rightDualTensorIso X Y).hom = (rightDualTensorIso X' Y').hom ≫ (gᘁ ⊗ₘ fᘁ) := by
  simp only [rightDualTensorIso, rightDualIso_hom, rightAdjointMate_eq_rightMate,
    ← rightMate_tensorHom, ← comp_rightMate, Category.id_comp, Category.comp_id]

/-- The comparison {lean}`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` is compatible with the associators: the two ways of
identifying {lean}`(X ⊗ Y ⊗ Z)ᘁ` with {lean}`Zᘁ ⊗ Yᘁ ⊗ Xᘁ` agree. -/
@[reassoc]
theorem rightDualTensorIso_associativity (X Y Z : C) [HasRightDual X] [HasRightDual Y]
    [HasRightDual Z] [HasRightDual (X ⊗ Y)] [HasRightDual (Y ⊗ Z)] [HasRightDual ((X ⊗ Y) ⊗ Z)]
    [HasRightDual (X ⊗ Y ⊗ Z)] :
    ((α_ X Y Z).hom)ᘁ ≫ (rightDualTensorIso (X ⊗ Y) Z).hom ≫ Zᘁ ◁ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X (Y ⊗ Z)).hom ≫ (rightDualTensorIso Y Z).hom ▷ Xᘁ ≫
        (α_ Zᘁ Yᘁ Xᘁ).hom := by
  simp only [rightDualTensorIso, rightDualIso_hom, rightAdjointMate_eq_rightMate]
  rw [← rightMate_whiskerRight _ _ (HasRightDual.exact (X := Z)),
    ← rightMate_whiskerLeft _ _ (HasRightDual.exact (X := X)),
    ← rightMate_associator_hom (HasRightDual.exact (X := X)) (HasRightDual.exact (X := Y))
      (HasRightDual.exact (X := Z)),
    ← comp_rightMate, ← comp_rightMate, ← comp_rightMate, ← comp_rightMate]
  simp

/-- The mate {lean}`Xᘁ ⟶ (𝟙_ C ⊗ X)ᘁ` of the left unitor of {lean}`X`, followed by the comparison
{lean}`(𝟙_ C ⊗ X)ᘁ ≅ Xᘁ ⊗ (𝟙_ C)ᘁ` and the identification of {lean}`(𝟙_ C)ᘁ` with $`𝟙_C`, is the
inverse right unitor {lean}`Xᘁ ⟶ Xᘁ ⊗ 𝟙_ C` of {lean}`Xᘁ`. -/
theorem rightDualTensorIso_leftUnitality (X : C) [HasRightDual X] [HasRightDual (𝟙_ C)]
    [HasRightDual (𝟙_ C ⊗ X)] :
    (ρ_ Xᘁ).inv = ((λ_ X).hom)ᘁ ≫ (rightDualTensorIso (𝟙_ C) X).hom ≫
      Xᘁ ◁ (rightDualIso HasRightDual.exact exactPairingUnit).hom := by
  simp only [rightDualTensorIso, rightDualIso_hom, rightAdjointMate_eq_rightMate]
  rw [← rightMate_whiskerRight _ _ (HasRightDual.exact (X := X)),
    ← rightMate_leftUnitor_hom (HasRightDual.exact (X := X)), ← comp_rightMate, ← comp_rightMate]
  simp

/-- The mate {lean}`Xᘁ ⟶ (X ⊗ 𝟙_ C)ᘁ` of the right unitor of {lean}`X`, followed by the comparison
{lean}`(X ⊗ 𝟙_ C)ᘁ ≅ (𝟙_ C)ᘁ ⊗ Xᘁ` and the identification of {lean}`(𝟙_ C)ᘁ` with $`𝟙_C`, is the
inverse left unitor {lean}`Xᘁ ⟶ 𝟙_ C ⊗ Xᘁ` of {lean}`Xᘁ`. -/
theorem rightDualTensorIso_rightUnitality (X : C) [HasRightDual X] [HasRightDual (𝟙_ C)]
    [HasRightDual (X ⊗ 𝟙_ C)] :
    (λ_ Xᘁ).inv = ((ρ_ X).hom)ᘁ ≫ (rightDualTensorIso X (𝟙_ C)).hom ≫
      (rightDualIso HasRightDual.exact exactPairingUnit).hom ▷ Xᘁ := by
  simp only [rightDualTensorIso, rightDualIso_hom, rightAdjointMate_eq_rightMate]
  rw [← rightMate_whiskerLeft _ _ (HasRightDual.exact (X := X)),
    ← rightMate_rightUnitor_hom (HasRightDual.exact (X := X)), ← comp_rightMate, ← comp_rightMate]
  simp

section Evaluation

variable (X Y : C) [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)]

/-- Through the comparison {lean}`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the evaluation of the tensor product pairing
of {lean}`(X, Xᘁ)` and {lean}`(Y, Yᘁ)` is the evaluation of {lean}`(X ⊗ Y, (X ⊗ Y)ᘁ)`. -/
@[reassoc]
theorem rightDualTensorIso_hom_whiskerRight_evaluation :
    (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) = ε_ (X ⊗ Y) (X ⊗ Y)ᘁ := by
  rw [rightDualTensorIso, rightDualIso_hom_whiskerRight_evaluation]

/-- Through the comparison {lean}`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the evaluation of {lean}`(X ⊗ Y, (X ⊗ Y)ᘁ)`
is the evaluation of the tensor product pairing of {lean}`(X, Xᘁ)` and {lean}`(Y, Yᘁ)`. -/
@[reassoc]
theorem rightDualTensorIso_inv_whiskerRight_evaluation :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (X ⊗ Y)ᘁ = ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
  rw [← rightDualTensorIso_hom_whiskerRight_evaluation, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Through the comparison {lean}`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the coevaluation of {lean}`(X ⊗ Y, (X ⊗ Y)ᘁ)`
is the coevaluation of the tensor product pairing of {lean}`(X, Xᘁ)` and {lean}`(Y, Yᘁ)`. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rightDualTensorIso_hom :
    η_ (X ⊗ Y) (X ⊗ Y)ᘁ ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom = η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
  rw [rightDualTensorIso, rightDualIso_hom, coevaluation_comp_rightMate, id_whiskerRight,
    Category.comp_id]

end Evaluation

variable (C) [RightRigidCategory C]

/-- In a right rigid monoidal category, the right dual
{lean}`(RightRigidCategory.rightDual (𝟙_ C)).rightDual` assigned to $`𝟙_C` by the rigid structure
(unlike {name}`CategoryTheory.hasRightDualUnit`, which fixes the dual of $`𝟙_C` to $`𝟙_C`) is
canonically isomorphic to $`𝟙_C` via {name}`CategoryTheory.exactPairingUnit`. -/
noncomputable def rightDualUnitIso :
    (RightRigidCategory.rightDual (𝟙_ C)).rightDual ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit

/-- The forward morphism of {name}`TauCeti.rightDualUnitIso` is the dual comparison
{name}`rightDualIso`. -/
theorem rightDualUnitIso_hom :
    (rightDualUnitIso C).hom =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom :=
  (rfl)

/-- The inverse morphism of {name}`TauCeti.rightDualUnitIso` is the inverse dual comparison
{name}`rightDualIso`. -/
theorem rightDualUnitIso_inv :
    (rightDualUnitIso C).inv =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv :=
  (rfl)

/-- Through {name}`TauCeti.rightDualUnitIso`, the coevaluation of the chosen right dual of $`𝟙_C` is
the inverse right unitor of $`𝟙_C`. -/
@[reassoc]
theorem coevaluation_comp_whiskerLeft_rightDualUnitIso_hom :
    @ExactPairing.coevaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact ≫
      𝟙_ C ◁ (rightDualUnitIso C).hom = (ρ_ (𝟙_ C)).inv := by
  rw [rightDualUnitIso_hom, rightDualIso_hom, coevaluation_comp_rightMate, id_whiskerRight,
    Category.comp_id, TauCeti.ExactPairing.unit_coevaluation]

/-! In $`(C^{\mathrm{op}})^{\mathrm{mop}}`, composition and tensor products are those of $`C` in the
reverse order, by definition. So after {name}`Quiver.Hom.unmop_inj` and {name}`Quiver.Hom.unop_inj`,
each coherence condition for $`\operatorname{rightDualFunctor}(C)` is definitionally the
corresponding identity in $`C` proved above, up to reassociating the composites. -/

/-- The right dual functor {lean}`C ⥤ (Cᵒᵖ)ᴹᵒᵖ` of a right rigid monoidal category is strong
monoidal: the tensor comparison is {name}`rightDualTensorIso` and the unit comparison identifies the
right dual of the unit with the unit. -/
noncomputable def rightDualFunctorCoreMonoidal : (rightDualFunctor C).CoreMonoidal where
  εIso := (mopFunctor _).mapIso (rightDualUnitIso C).op
  μIso X Y := (mopFunctor _).mapIso (rightDualTensorIso X Y).op
  μIso_hom_natural_left f X' := by
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    have h : (rightDualTensorIso _ X').hom ≫ (X'ᘁ : C) ◁ fᘁ =
        (f ▷ X')ᘁ ≫ (rightDualTensorIso _ X').hom := by
      simpa using (rightDualTensorIso_hom_naturality f (𝟙 X')).symm
    exact h
  μIso_hom_natural_right X' f := by
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    have h : (rightDualTensorIso X' _).hom ≫ fᘁ ▷ (X'ᘁ : C) =
        (X' ◁ f)ᘁ ≫ (rightDualTensorIso X' _).hom := by
      simpa using (rightDualTensorIso_hom_naturality (𝟙 X') f).symm
    exact h
  associativity X Y Z := by
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    exact (Category.assoc _ _ _).trans
      ((rightDualTensorIso_associativity X Y Z).trans (Category.assoc _ _ _).symm)
  left_unitality X := by
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    -- The unit comparison uses the rigid structure's right dual of `𝟙_ C`, not `hasRightDualUnit`.
    exact (@rightDualTensorIso_leftUnitality C _ _ X _ (RightRigidCategory.rightDual _) _).trans
      (Category.assoc _ _ _).symm
  right_unitality X := by
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    -- The unit comparison uses the rigid structure's right dual of `𝟙_ C`, not `hasRightDualUnit`.
    exact (@rightDualTensorIso_rightUnitality C _ _ X _ (RightRigidCategory.rightDual _) _).trans
      (Category.assoc _ _ _).symm

/-- The right dual functor of a right rigid monoidal category is strong monoidal. -/
noncomputable instance rightDualFunctorMonoidal : (rightDualFunctor C).Monoidal :=
  (rightDualFunctorCoreMonoidal C).toMonoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- The unit comparison of the right dual functor is the identification of the right dual of the
unit with the unit. -/
@[simp]
theorem rightDualFunctor_ε :
    ε (rightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom.op.mop :=
  (rfl)

/-- The inverse unit comparison of the right dual functor. -/
@[simp]
theorem rightDualFunctor_η :
    η (rightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv.op.mop :=
  (rfl)

/-- The tensor comparison of the right dual functor is {name}`rightDualTensorIso`. -/
@[simp]
theorem rightDualFunctor_μ (X Y : C) :
    μ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).hom.op.mop :=
  (rfl)

/-- The inverse tensor comparison of the right dual functor. -/
@[simp]
theorem rightDualFunctor_δ (X Y : C) :
    δ (rightDualFunctor C) X Y = (rightDualTensorIso X Y).inv.op.mop :=
  (rfl)

end TauCeti

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

section RightRigid

variable [RightRigidCategory C]

/-- The right dual functor is fully faithful. Its inverse on each hom-set takes left adjoint
mates. -/
def rightDualFunctorFullyFaithful : (rightDualFunctor C).FullyFaithful where
  preimage {X Y} f := by
    -- Expose the object formula through the two opposite-category wrappers so the left mate has
    -- the original objects `X` and `Y` as its endpoints.
    change mop (op Xᘁ) ⟶ mop (op Yᘁ) at f
    exact leftAdjointMate f.unmop.unop
  map_preimage {X Y} f := by
    -- Expose both the object and morphism formulas before cancelling the wrapper constructors.
    change mop (op Xᘁ) ⟶ mop (op Yᘁ) at f
    simp only [rightDualFunctor_map]
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unop_inj
    exact rightAdjointMate_leftAdjointMate f.unmop.unop
  preimage_map f := leftAdjointMate_rightAdjointMate f

/-- The preimage operation for the full faithfulness of the right dual functor takes left adjoint
mates. -/
@[simp]
theorem rightDualFunctorFullyFaithful_preimage {X Y : C}
    (f : mop (op Xᘁ) ⟶ mop (op Yᘁ)) :
    (rightDualFunctorFullyFaithful C).preimage f = leftAdjointMate f.unmop.unop := by
  rfl

/-- The right dual functor of a right rigid monoidal category is faithful. -/
instance rightDualFunctorFaithful : (rightDualFunctor C).Faithful :=
  (rightDualFunctorFullyFaithful C).faithful

/-- The right dual functor of a right rigid monoidal category is full. -/
instance rightDualFunctorFull : (rightDualFunctor C).Full :=
  (rightDualFunctorFullyFaithful C).full

end RightRigid

section Rigid

variable [RigidCategory C]

/-- The right dual functor of a rigid monoidal category is an equivalence of categories. -/
instance rightDualFunctorIsEquivalence : (rightDualFunctor C).IsEquivalence where
  essSurj :=
    { mem_essImage := fun X =>
        ⟨ᘁ(X.unmop.unop),
          ⟨(mopFunctor (Cᵒᵖ)).mapIso
            (rightDualIso (RightRigidCategory.rightDual (ᘁ(X.unmop.unop))).exact
              (LeftRigidCategory.leftDual (X.unmop.unop)).exact).symm.op⟩⟩ }

end Rigid

end TauCeti

namespace TauCeti

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

section DoubleRightDual

variable [RightRigidCategory C]

-- The name and the assembly through `Functor.opMop` follow
-- https://github.com/leanprover-community/mathlib4/pull/42145.
/-- The double right dual functor {lean}`C ⥤ C` of a right rigid monoidal category, sending $`X` to
$`X^{\vee\vee}` and $`f` to $`f^{\vee\vee}`. It applies the right dual functor {lean}`C ⥤ (Cᵒᵖ)ᴹᵒᵖ`
twice, the second time through its opposite monoidal opposite, and returns to {lean}`C` by removing
the wrappers. -/
@[expose]
noncomputable def doubleRightDualFunctor : C ⥤ C :=
  rightDualFunctor C ⋙ (rightDualFunctor C).op.opMop ⋙ (opMopOpMopEquivalence C).functor

/-- The double right dual functor is strong monoidal, as the composite of the strong monoidal
right dual functor, its opposite monoidal opposite, and the removal of the wrappers. -/
noncomputable instance doubleRightDualFunctorMonoidal : (doubleRightDualFunctor C).Monoidal :=
  inferInstanceAs
    (rightDualFunctor C ⋙ (rightDualFunctor C).op.opMop ⋙
      (opMopOpMopEquivalence C).functor).Monoidal

variable {C}

/-- The double right dual functor sends {lean}`X` to $`X^{\vee\vee}`. -/
@[simp]
theorem doubleRightDualFunctor_obj (X : C) :
    (doubleRightDualFunctor C).obj X = ((Xᘁ : C)ᘁ : C) :=
  (rfl)

/-- The double right dual functor sends {lean}`f` to {lean}`fᘁᘁ`. -/
@[simp]
theorem doubleRightDualFunctor_map {X Y : C} (f : X ⟶ Y) :
    (doubleRightDualFunctor C).map f = fᘁᘁ :=
  (rfl)

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (C)

/-! The structure morphisms of a composite of monoidal functors are composites of the structure
morphisms of its factors ({name}`Functor.LaxMonoidal.comp_μ` and its relatives). Those of the right
dual functor and of its opposite monoidal opposite are, after removing the wrappers, the morphisms
of $`C` displayed below, while those of the removal of the wrappers are identities. -/

/-- The unit comparison $`\mathbb{1}_C \to (\mathbb{1}_C)^{\vee\vee}` of the double right dual
functor: identify $`𝟙_C` with {lean}`(𝟙_ C)ᘁ`, then take the mate of the identification of
{lean}`(𝟙_ C)ᘁ` with $`𝟙_C`. The pairings are explicit because {lean}`(𝟙_ C)ᘁ` is the dual chosen by
the rigid structure, which need not be Mathlib's {name}`hasRightDualUnit`. -/
theorem doubleRightDualFunctor_ε :
    ε (doubleRightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv ≫
        rightMate HasRightDual.exact (RightRigidCategory.rightDual (𝟙_ C)).exact
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom :=
  (Category.id_comp _ =≫ _).trans
    (_ ≫= @rightAdjointMate_eq_rightMate C _ _ _ _ _ (RightRigidCategory.rightDual (𝟙_ C)) _)

/-- The unit comparison of the double right dual functor, with the mate written as the right
adjoint mate $`f^{\vee}` for the duals chosen by the rigid structure rather than as an
{name}`ExactPairing.rightMate`, so that lemmas about right adjoint mates apply to it directly. The
instances are explicit because instance search would pick {name}`hasRightDualUnit` for $`𝟙_C`. -/
theorem doubleRightDualFunctor_ε_eq_rightAdjointMate :
    ε (doubleRightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv ≫
        @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual (𝟙_ C))
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom :=
  Category.id_comp _ =≫ _

/-- The inverse unit comparison $`(\mathbb{1}_C)^{\vee\vee} \to \mathbb{1}_C` of the double right
dual functor. -/
theorem doubleRightDualFunctor_η :
    η (doubleRightDualFunctor C) =
      rightMate (RightRigidCategory.rightDual (𝟙_ C)).exact HasRightDual.exact
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv ≫
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom :=
  (_ ≫= Category.comp_id _).trans
    (@rightAdjointMate_eq_rightMate C _ _ _ _ (RightRigidCategory.rightDual (𝟙_ C)) _ _ =≫ _)

/-- The tensor comparison $`X^{\vee\vee} \otimes Y^{\vee\vee} \to (X \otimes Y)^{\vee\vee}` of the
double right dual functor: identify $`X^{\vee\vee} \otimes Y^{\vee\vee}` with {lean}`(Yᘁ ⊗ Xᘁ)ᘁ`,
then take the mate of the comparison {lean}`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
theorem doubleRightDualFunctor_μ (X Y : C) :
    μ (doubleRightDualFunctor C) X Y =
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ ((rightDualTensorIso X Y).hom)ᘁ :=
  (Functor.LaxMonoidal.comp_μ _ _ X Y).trans
    ((Functor.LaxMonoidal.comp_μ _ _ _ _ =≫ _).trans (Category.id_comp _ =≫ _))

/-- The inverse tensor comparison $`(X \otimes Y)^{\vee\vee} \to X^{\vee\vee} \otimes Y^{\vee\vee}`
of the double right dual functor. -/
theorem doubleRightDualFunctor_δ (X Y : C) :
    δ (doubleRightDualFunctor C) X Y =
      ((rightDualTensorIso X Y).inv)ᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom :=
  (Functor.OplaxMonoidal.comp_δ _ _ X Y).trans
    (_ ≫= (Functor.OplaxMonoidal.comp_δ _ _ _ _).trans (Category.comp_id _))

variable {C}

/-- The double right dual functor carries the evaluation of {lean}`(X, Xᘁ)` to the evaluation of
$`(X^{\vee\vee}, X^{\vee\vee\vee})`, up to its tensor and unit comparisons. -/
theorem doubleRightDualFunctor_map_evaluation (X : C) :
    (doubleRightDualFunctor C).map (ε_ X Xᘁ) =
      δ (doubleRightDualFunctor C) Xᘁ X ≫ ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫
        ε (doubleRightDualFunctor C) := by
  -- The same identity with the structure maps unfolded and the objects written as iterated duals
  -- rather than through the functor, so that the mates below compose. The dual of `𝟙_ C` must be
  -- the one chosen by the rigid structure.
  have key : ((rightDualTensorIso Xᘁ Xᘁᘁ).inv ≫ ((rightDualTensorIso Xᘁ X).hom)ᘁ) ≫
      (@rightAdjointMate C _ _ _ _ _ (RightRigidCategory.rightDual (𝟙_ C)) (ε_ X Xᘁ))ᘁ ≫
        rightMate (RightRigidCategory.rightDual (𝟙_ C)).exact HasRightDual.exact
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv ≫
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom =
      ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
    simp only [rightDualTensorIso, rightDualIso_hom, rightDualIso_inv,
      rightAdjointMate_eq_rightMate, ← comp_rightMate, Category.id_comp, Category.comp_id,
      rightMate_evaluation, rightMate_coevaluation]
  have h : μ (doubleRightDualFunctor C) Xᘁ X ≫ (doubleRightDualFunctor C).map (ε_ X Xᘁ) ≫
      η (doubleRightDualFunctor C) = ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
    rw [doubleRightDualFunctor_μ, doubleRightDualFunctor_η, doubleRightDualFunctor_map]
    exact key
  calc
    _ = δ (doubleRightDualFunctor C) Xᘁ X ≫ (μ (doubleRightDualFunctor C) Xᘁ X ≫
          (doubleRightDualFunctor C).map (ε_ X Xᘁ) ≫ η (doubleRightDualFunctor C)) ≫
        ε (doubleRightDualFunctor C) := by
      simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc, Functor.Monoidal.η_ε,
        Category.comp_id]
    _ = _ := by rw [h]

/-- The double right dual functor carries the evaluation of {lean}`(X, Xᘁ)` to the evaluation of
$`(X^{\vee\vee}, X^{\vee\vee\vee})`, up to its tensor and unit comparisons: the form of
{name}`TauCeti.doubleRightDualFunctor_map_evaluation` with the tensor comparison on the other side.
-/
theorem doubleRightDualFunctor_μ_comp_map_evaluation (X : C) :
    μ (doubleRightDualFunctor C) Xᘁ X ≫ (doubleRightDualFunctor C).map (ε_ X Xᘁ) =
      ε_ ((doubleRightDualFunctor C).obj X) ((doubleRightDualFunctor C).obj X)ᘁ ≫
        ε (doubleRightDualFunctor C) := by
  rw [doubleRightDualFunctor_map_evaluation, Functor.Monoidal.μ_δ_assoc]
  -- The two sides differ only in how the objects `Xᘁᘁ` are written.
  rfl

/-- The double right dual functor carries the coevaluation of {lean}`(X, Xᘁ)` to the coevaluation of
$`(X^{\vee\vee}, X^{\vee\vee\vee})`, up to its unit and tensor comparisons. -/
theorem doubleRightDualFunctor_map_coevaluation (X : C) :
    (doubleRightDualFunctor C).map (η_ X Xᘁ) =
      η (doubleRightDualFunctor C) ≫ η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) ≫
        μ (doubleRightDualFunctor C) X Xᘁ := by
  -- As in `doubleRightDualFunctor_map_evaluation`, the dual of `𝟙_ C` must be the one chosen by
  -- the rigid structure.
  have key : ((rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv ≫
        rightMate HasRightDual.exact (RightRigidCategory.rightDual (𝟙_ C)).exact
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom) ≫
      (@rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual (𝟙_ C)) _ (η_ X Xᘁ))ᘁ ≫
        ((rightDualTensorIso X Xᘁ).inv)ᘁ ≫ (rightDualTensorIso Xᘁᘁ Xᘁ).hom =
      η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
    simp only [rightDualTensorIso, rightDualIso_hom, rightDualIso_inv,
      rightAdjointMate_eq_rightMate, ← comp_rightMate, Category.id_comp, Category.comp_id,
      rightMate_evaluation, rightMate_coevaluation]
  have h : ε (doubleRightDualFunctor C) ≫ (doubleRightDualFunctor C).map (η_ X Xᘁ) ≫
      δ (doubleRightDualFunctor C) X Xᘁ = η_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
    rw [doubleRightDualFunctor_ε, doubleRightDualFunctor_δ, doubleRightDualFunctor_map]
    exact key
  calc
    _ = η (doubleRightDualFunctor C) ≫ (ε (doubleRightDualFunctor C) ≫
          (doubleRightDualFunctor C).map (η_ X Xᘁ) ≫ δ (doubleRightDualFunctor C) X Xᘁ) ≫
        μ (doubleRightDualFunctor C) X Xᘁ := by
      simp only [Category.assoc, Functor.Monoidal.η_ε_assoc, Functor.Monoidal.δ_μ,
        Category.comp_id]
    _ = _ := by
      rw [h]
      -- The two sides differ only in how the intermediate objects are written.
      rfl

/-- A right rigid category in which every object $`X` is isomorphic to its double right dual
$`\operatorname{doubleRightDualFunctor}(C)(X) = X^{\vee\vee}` is rigid: transporting the pairing of
$`X^{\vee}` with $`X^{\vee\vee}` along the isomorphism makes $`X^{\vee}` a left dual of $`X`. Not an
instance, as the left duals depend on the chosen isomorphisms. -/
@[expose, instance_reducible]
noncomputable def rigidCategoryOfIsoDoubleRightDual
    (φ : ∀ X : C, X ≅ (doubleRightDualFunctor C).obj X) : RigidCategory C where
  toRightRigidCategory := ‹_›
  leftDual X :=
    { leftDual := Xᘁ
      exact := @exactPairingCongrRight C _ _ Xᘁ X ((Xᘁ : C)ᘁ : C) HasRightDual.exact (φ X) }

/-- The evaluation {lean}`X ⊗ Xᘁ ⟶ 𝟙_ C` of the left dual of {lean}`X` in
{lean}`rigidCategoryOfIsoDoubleRightDual φ`: the evaluation of $`(X^{\vee}, X^{\vee\vee})`
precomposed with {lean}`φ X`. -/
@[simp, reassoc]
theorem rigidCategoryOfIsoDoubleRightDual_evaluation
    (φ : ∀ X : C, X ≅ (doubleRightDualFunctor C).obj X) (X : C) :
    letI := rigidCategoryOfIsoDoubleRightDual φ
    ε_ (ᘁX) X = (φ X).hom ▷ Xᘁ ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
  exactPairingCongrRight_evaluation _

/-- The coevaluation {lean}`𝟙_ C ⟶ Xᘁ ⊗ X` of the left dual of {lean}`X` in
{lean}`rigidCategoryOfIsoDoubleRightDual φ`: the coevaluation of $`(X^{\vee}, X^{\vee\vee})`
followed by the inverse of {lean}`φ X`. -/
@[simp, reassoc]
theorem rigidCategoryOfIsoDoubleRightDual_coevaluation
    (φ : ∀ X : C, X ≅ (doubleRightDualFunctor C).obj X) (X : C) :
    letI := rigidCategoryOfIsoDoubleRightDual φ
    η_ (ᘁX) X = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ Xᘁ ◁ (φ X).inv :=
  exactPairingCongrRight_coevaluation _

end DoubleRightDual

/-- The double right dual functor of a rigid monoidal category is an equivalence of categories;
with its {name}`Functor.Monoidal` instance, it is a monoidal autoequivalence. -/
instance doubleRightDualFunctorIsEquivalence [RigidCategory C] :
    (doubleRightDualFunctor C).IsEquivalence :=
  inferInstanceAs
    (rightDualFunctor C ⋙ (rightDualFunctor C).op.opMop ⋙
      (opMopOpMopEquivalence C).functor).IsEquivalence

end TauCeti
