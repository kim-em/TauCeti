/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.OfHom
public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.Semisimple.DualBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The induction functor into the Drinfeld centre

Let $`C` be a rigid, $`k`-linear, finite semisimple abelian monoidal category over an algebraically
closed field $`k`, with finitely many simple classes and finite-dimensional morphism spaces, as a
fusion category is (simplicity of the unit is not needed). For $`X : C` the object

$`I(X) = \bigoplus_S S \otimes X \otimes S^\vee`,

summed over the simple classes $`S` of $`C`, carries a canonical half-braiding, and $`X \mapsto I X`
is a functor $`C \to \operatorname{Center}(C)`, the induction functor. Mathematically it is adjoint
on both sides to the forgetful functor $`\operatorname{Center}(C) \to C`, which makes it the basic
tool for studying the centre of a fusion category: for instance, it is the functor $`G` to which the
semisimplicity criterion
{name (scope := "TauCeti.CategoryTheory.Semisimple.Split")}`TauCeti.IsFiniteSemisimpleCategory.of_natTrans`
is applied for the centre. This file constructs the functor, not the adjunctions.

The component of the half-braiding $`I X \otimes Y \longrightarrow Y \otimes I X` from the summand
of $`S` to that of $`T` is, up to associators,

$`\sum_i (b_i \triangleright X \triangleright S^\vee \triangleright Y) \gg (Y \triangleleft T \triangleleft X \triangleleft m(b_i^*)) : (S \otimes X \otimes S^\vee) \otimes Y \longrightarrow Y \otimes T \otimes X \otimes T^\vee`,

where $`b_i` runs over a basis of $`S \longrightarrow Y \otimes T`, $`b_i^*` over the dual basis of
$`Y \otimes T \longrightarrow S`, and $`m(g) : S^\vee \otimes Y \longrightarrow T^\vee` is the mate
of $`g : Y \otimes T \longrightarrow S`, obtained by inserting the coevaluation of $`T` and
evaluating against $`S^\vee`. This element does not depend on the basis. Naturality in $`Y` is the
naturality of the canonical element $`\sum_i b_i^* \otimes b_i`, and compatibility with tensor
products of $`Y` follows by computing the canonical element of
$`S \longrightarrow Y \otimes Z \otimes R` through the simple constituents $`T` of $`Z \otimes R`;
both are supplied by {module}`TauCeti.CategoryTheory.Semisimple.DualBasis`. At the unit object the
components are the unitors, so
{name (full := CategoryTheory.HalfBraiding.ofHom)}`HalfBraiding.ofHom` turns this natural monoidal
family into a half-braiding, with inverses built from left duals.

## Main declarations

* {forward}`CategoryTheory.Center.inductionMate` and {forward}`CategoryTheory.Center.inductionTerm`:
  the mate $`m(g)` and the $`k`-bilinear building block of the half-braiding, with their naturality,
  tensor and unit identities;
* {forward}`CategoryTheory.Center.inductionβComponent`: the components of the half-braiding,
  independent of the chosen basis by {forward}`CategoryTheory.Center.inductionβComponent_eq`;
* {forward}`CategoryTheory.Center.inductionObj` and {forward}`CategoryTheory.Center.inductionβHom`:
  the object $`\bigoplus_S S \otimes X \otimes S^\vee` and its half-braiding, characterized by its
  components ({forward}`CategoryTheory.Center.ι_whiskerRight_inductionβHom_whiskerLeft_π`), natural
  ({forward}`CategoryTheory.Center.inductionβHom_naturality`), monoidal
  ({forward}`CategoryTheory.Center.inductionβHom_tensor`) and unital
  ({forward}`CategoryTheory.Center.inductionβHom_tensorUnit`);
* {forward}`CategoryTheory.Center.inductionHalfBraiding` and
  {forward}`CategoryTheory.Center.inductionCenterObj`: the resulting object of the Drinfeld centre;
* {forward}`CategoryTheory.Center.induction`: the induction functor
  $`C \to \operatorname{Center}(C)`.

## References

* M. Müger, *From subfactors to categories and topology II: The quantum double of tensor
  categories and subfactors*, J. Pure Appl. Algebra *180* (2003)
* P. Etingof, D. Nikshych, V. Ostrik, _On fusion categories_, Ann. of Math. *162* (2005), §2
* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §7.13
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti

universe w v u

namespace CategoryTheory.Center

section Term

variable (k : Type w) [Field k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- The mate {lean}`Aᘁ ⊗ Y ⟶ Bᘁ` of a morphism $`g : Y \otimes B \longrightarrow A`: insert the
coevaluation of {lean}`B`, apply $`g`, and evaluate against {lean}`Aᘁ`. It is the composite of the
two Frobenius reciprocities {lean}`(Y ⊗ B ⟶ A) ≃ (Y ⟶ A ⊗ Bᘁ) ≃ (Aᘁ ⊗ Y ⟶ Bᘁ)`. -/
def inductionMate (Y : C) {A B : C} : (Y ⊗ B ⟶ A) →ₗ[k] (Aᘁ ⊗ Y ⟶ Bᘁ) :=
  ((tensorRightHomLinearEquiv k Y B Bᘁ A).trans (tensorLeftHomLinearEquiv k Y A Aᘁ Bᘁ).symm)

/-- The mate of $`g : Y \otimes B \longrightarrow A` inserts the coevaluation of {lean}`B`, applies
{lean}`g`, and evaluates against {lean}`Aᘁ`. -/
theorem inductionMate_apply {Y A B : C} (g : Y ⊗ B ⟶ A) :
    inductionMate k Y g =
      𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ η_ B Bᘁ ⊗≫ Aᘁ ◁ g ▷ Bᘁ ⊗≫ ε_ A Aᘁ ▷ Bᘁ ⊗≫ 𝟙 _ := by
  simp only [inductionMate, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    tensorRightHomLinearEquiv_apply, tensorLeftHomLinearEquiv_symm_apply, tensorRightHomEquiv,
    tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- The mate is natural in {lean}`Y`. -/
theorem whiskerLeft_comp_inductionMate {Y Y' A B : C} (h : Y ⟶ Y') (g : Y' ⊗ B ⟶ A) :
    (Aᘁ : C) ◁ h ≫ inductionMate k Y' g = inductionMate k Y (h ▷ B ≫ g) := by
  rw [inductionMate_apply, inductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (h ▷ 𝟙_ C ≫ Y' ◁ η_ B Bᘁ) ⊗≫ Aᘁ ◁ g ▷ Bᘁ ⊗≫
          ε_ A Aᘁ ▷ Bᘁ ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Evaluating the mate of {lean}`g` against {lean}`B` is evaluating {lean}`g` against {lean}`Aᘁ`.
-/
theorem inductionMate_whiskerRight_evaluation {Y A B : C} (g : Y ⊗ B ⟶ A) :
    inductionMate k Y g ▷ B ≫ ε_ B Bᘁ = (α_ _ _ _).hom ≫ (Aᘁ : C) ◁ g ≫ ε_ A Aᘁ := by
  rw [inductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ η_ B Bᘁ ▷ B ⊗≫ (Aᘁ ◁ g) ▷ (Bᘁ ⊗ B) ⊗≫
          (ε_ A Aᘁ ▷ (Bᘁ ⊗ B) ≫ 𝟙_ C ◁ ε_ B Bᘁ) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ η_ B Bᘁ ▷ B ⊗≫ ((Aᘁ ◁ g) ▷ (Bᘁ ⊗ B) ≫ (Aᘁ ⊗ A) ◁ ε_ B Bᘁ) ⊗≫
          ε_ A Aᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ Y ◁ (η_ B Bᘁ ▷ B ⊗≫ B ◁ ε_ B Bᘁ) ⊗≫ Aᘁ ◁ g ⊗≫ ε_ A Aᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Inserting the coevaluation of {lean}`A` and applying the mate of
$`g : Y \otimes B \longrightarrow A` to {lean}`Aᘁ ⊗ Y` is inserting the coevaluation of {lean}`B`
and applying {lean}`g`. -/
theorem coevaluation_whiskerRight_comp_whiskerLeft_inductionMate {Y A B : C}
    (g : Y ⊗ B ⟶ A) :
    η_ A Aᘁ ▷ Y ≫ (α_ _ _ _).hom ≫ A ◁ inductionMate k Y g =
      (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ η_ B Bᘁ ≫ (α_ _ _ _).inv ≫ g ▷ Bᘁ := by
  -- `inductionMate` is defined as `(tensorLeftHomEquiv ..).symm ∘ tensorRightHomEquiv ..`.
  have h : tensorLeftHomEquiv Y A Aᘁ Bᘁ (inductionMate k Y g) =
      tensorRightHomEquiv Y B Bᘁ A g := by
    simp only [inductionMate, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      tensorRightHomLinearEquiv_apply, tensorLeftHomLinearEquiv_symm_apply, Equiv.apply_symm_apply]
  simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk] at h
  rw [← cancel_epi (λ_ Y).inv, Iso.inv_hom_id_assoc, h]

/-- The mate of a composite $`(Y \otimes Z) \otimes R \longrightarrow Y \otimes T \longrightarrow S`
is the composite of the mates. -/
theorem inductionMate_tensor {Y Z S T R : C} (g : Y ⊗ T ⟶ S) (g' : Z ⊗ R ⟶ T) :
    inductionMate k (Y ⊗ Z) ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g) =
      (α_ _ _ _).inv ≫ inductionMate k Y g ▷ Z ≫ inductionMate k Z g' := by
  symm
  rw [inductionMate_apply k g']
  calc
    _ = 𝟙 _ ⊗≫ (inductionMate k Y g ▷ Z ▷ 𝟙_ C ≫ (Tᘁ ⊗ Z) ◁ η_ R Rᘁ) ⊗≫ Tᘁ ◁ g' ▷ Rᘁ ⊗≫
          ε_ T Tᘁ ▷ Rᘁ ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (Sᘁ : C) ◁ Y ◁ Z ◁ η_ R Rᘁ ⊗≫
          (inductionMate k Y g ▷ ((Z ⊗ R) ⊗ Rᘁ) ≫ Tᘁ ◁ (g' ▷ Rᘁ)) ⊗≫ ε_ T Tᘁ ▷ Rᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Sᘁ : C) ◁ Y ◁ Z ◁ η_ R Rᘁ ⊗≫ Sᘁ ◁ Y ◁ g' ▷ Rᘁ ⊗≫
          (inductionMate k Y g ▷ T ≫ ε_ T Tᘁ) ▷ Rᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [inductionMate_whiskerRight_evaluation, inductionMate_apply]; monoidal

/-- The mate of the left unitor $`𝟙_C \otimes A \longrightarrow A` is the right unitor of
{lean}`Aᘁ`. -/
@[simp]
theorem inductionMate_leftUnitor (A : C) : inductionMate k (𝟙_ C) (λ_ A).hom = (ρ_ _).hom := by
  rw [inductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ ((Aᘁ : C) ◁ η_ A Aᘁ ⊗≫ ε_ A Aᘁ ▷ Aᘁ) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

variable (X : C)

/-- The building block of the half-braiding of the induced object: for
$`g : Y \otimes B \longrightarrow A` and $`f : A \longrightarrow Y' \otimes B`, the morphism
{lean}`(A ⊗ X ⊗ Aᘁ) ⊗ Y ⟶ Y' ⊗ B ⊗ X ⊗ Bᘁ` which applies $`f` to {lean}`A` and the mate
{lean}`Aᘁ ⊗ Y ⟶ Bᘁ` of $`g` to the remaining factors. It is {lean}`k`-bilinear in $`g` and $`f`. -/
def inductionTerm {A B Y Y' : C} :
    (Y ⊗ B ⟶ A) →ₗ[k] (A ⟶ Y' ⊗ B) →ₗ[k] ((A ⊗ X ⊗ Aᘁ) ⊗ Y ⟶ Y' ⊗ B ⊗ X ⊗ Bᘁ) :=
  LinearMap.mk₂ k (fun g f ↦ 𝟙 _ ⊗≫ f ▷ X ▷ Aᘁ ▷ Y ⊗≫ Y' ◁ B ◁ X ◁ inductionMate k Y g)
    (fun g₁ g₂ f ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])
    (fun g f₁ f₂ ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])

/-- {name}`inductionTerm` applies {lean}`f` to {lean}`A` and the mate of {lean}`g` to
{lean}`Aᘁ ⊗ Y`. -/
theorem inductionTerm_apply {A B Y Y' : C} (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    inductionTerm k X g f = 𝟙 _ ⊗≫ f ▷ X ▷ Aᘁ ▷ Y ⊗≫ Y' ◁ B ◁ X ◁ inductionMate k Y g :=
  (rfl)

/-- {name}`inductionTerm` is natural in the object braided past from the left. -/
theorem whiskerLeft_comp_inductionTerm {A B Y Y₁ Y' : C} (h : Y ⟶ Y₁) (g : Y₁ ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    (A ⊗ X ⊗ Aᘁ) ◁ h ≫ inductionTerm k X g f = inductionTerm k X (h ▷ B ≫ g) f := by
  rw [inductionTerm_apply, inductionTerm_apply, ← whiskerLeft_comp_inductionMate]
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ X ⊗ Aᘁ) ◁ h ≫ (f ▷ (X ⊗ Aᘁ)) ▷ Y₁) ⊗≫ Y' ◁ B ◁ X ◁ inductionMate k Y₁ g :=
      by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- {name}`inductionTerm` is natural in the object braided past to the right. -/
theorem inductionTerm_comp_whiskerRight {A B Y Y' Y'' : C} (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B)
    (h : Y' ⟶ Y'') :
    inductionTerm k X g f ≫ h ▷ (B ⊗ X ⊗ Bᘁ) = inductionTerm k X g (f ≫ h ▷ B) := by
  rw [inductionTerm_apply, inductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ X ▷ Aᘁ ▷ Y ⊗≫ (Y' ◁ (B ◁ X ◁ inductionMate k Y g) ≫ h ▷ (B ⊗ X ⊗ Bᘁ)) :=
      by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- {name}`inductionTerm` is natural in {lean}`X`. -/
theorem whiskerRight_comp_inductionTerm {X' A B Y Y' : C} (h : X ⟶ X') (g : Y ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    (A ◁ h ▷ Aᘁ) ▷ Y ≫ inductionTerm k X' g f =
      inductionTerm k X g f ≫ Y' ◁ B ◁ h ▷ Bᘁ := by
  rw [inductionTerm_apply, inductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ (h ▷ (Aᘁ ⊗ Y)) ≫ f ▷ (X' ⊗ Aᘁ ⊗ Y)) ⊗≫
          Y' ◁ B ◁ X' ◁ inductionMate k Y g ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ f ▷ X ▷ Aᘁ ▷ Y ⊗≫ Y' ◁ B ◁ (h ▷ (Aᘁ ⊗ Y) ≫ X' ◁ inductionMate k Y g) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- {name}`inductionTerm` of composites through $`Y \otimes T` and $`Z \otimes R` is the composite
of the terms for {lean}`Y` and for {lean}`Z`. -/
theorem inductionTerm_tensor {Y Z S T R : C} (g : Y ⊗ T ⟶ S) (f : S ⟶ Y ⊗ T)
    (g' : Z ⊗ R ⟶ T) (f' : T ⟶ Z ⊗ R) :
    inductionTerm k X ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g) (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) =
      (α_ _ _ _).inv ≫ inductionTerm k X g f ▷ Z ≫ (α_ _ _ _).hom ≫
        Y ◁ inductionTerm k X g' f' ≫ (α_ _ _ _).inv := by
  rw [inductionTerm_apply, inductionTerm_apply, inductionTerm_apply, inductionMate_tensor]
  symm
  calc
    _ = 𝟙 _ ⊗≫ f ▷ X ▷ Sᘁ ▷ Y ▷ Z ⊗≫
          Y ◁ (T ◁ (X ◁ inductionMate k Y g ▷ Z) ≫ f' ▷ (X ⊗ Tᘁ ⊗ Z)) ⊗≫
            Y ◁ Z ◁ R ◁ X ◁ inductionMate k Z g' ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- At the unit object, {name}`inductionTerm` of the left unitor and its inverse is the composite of
the unitors. -/
theorem inductionTerm_leftUnitor (A : C) :
    inductionTerm k X (λ_ A).hom (λ_ A).inv = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [inductionTerm_apply, inductionMate_leftUnitor]
  monoidal

end Term

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (X : C)

/-- The component
$`(S \otimes X \otimes S^\vee) \otimes Y \longrightarrow Y \otimes T \otimes X \otimes T^\vee` of
the half-braiding of {forward (full := CategoryTheory.Center.inductionObj)}`inductionObj` applied
to {lean}`X`, for simple classes {lean}`S` and {lean}`T`: the sum of {name}`inductionTerm` over a
basis of $`S \longrightarrow Y \otimes T` and its dual basis. It does not depend on the basis
({forward}`inductionβComponent_eq`). -/
def inductionβComponent (Y : C) (S T : SimpleClasses C) :
    (S.repr ⊗ X ⊗ S.reprᘁ) ⊗ Y ⟶ Y ⊗ T.repr ⊗ X ⊗ T.reprᘁ :=
  ∑ i, inductionTerm k X ((Module.finBasis k (S.repr ⟶ Y ⊗ T.repr)).homDual i)
    (Module.finBasis k (S.repr ⟶ Y ⊗ T.repr) i)

/-- {name}`inductionβComponent` may be computed with any basis of $`S \longrightarrow Y \otimes T`.
-/
theorem inductionβComponent_eq (Y : C) (S T : SimpleClasses C) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι k (S.repr ⟶ Y ⊗ T.repr)) :
    inductionβComponent k X Y S T = ∑ i, inductionTerm k X (b.homDual i) (b i) :=
  Basis.sum_homDual_eq _ _ _

/-- The components of the half-braiding are natural in the object braided past. -/
theorem whiskerLeft_comp_inductionβComponent {Y Y' : C} (f : Y ⟶ Y') (S T : SimpleClasses C) :
    (S.repr ⊗ X ⊗ S.reprᘁ) ◁ f ≫ inductionβComponent k X Y' S T =
      inductionβComponent k X Y S T ≫ f ▷ (T.repr ⊗ X ⊗ T.reprᘁ) := by
  simp only [inductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerLeft_comp_inductionTerm, inductionTerm_comp_whiskerRight]
  exact (Basis.sum_homDual_comp _ _ (f ▷ T.repr) (inductionTerm k X)).symm

/-- The components of the half-braiding are natural in {lean}`X`. -/
theorem whiskerRight_comp_inductionβComponent {X' : C} (h : X ⟶ X') (Y : C)
    (S T : SimpleClasses C) :
    (S.repr ◁ h ▷ S.reprᘁ) ▷ Y ≫ inductionβComponent k X' Y S T =
      inductionβComponent k X Y S T ≫ Y ◁ T.repr ◁ h ▷ T.reprᘁ := by
  simp only [inductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerRight_comp_inductionTerm]

/-- At the unit object, the diagonal components of the half-braiding are the unitors. -/
theorem inductionβComponent_tensorUnit_self (S : SimpleClasses C) :
    inductionβComponent k X (𝟙_ C) S S = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [inductionβComponent, Basis.sum_homDual_eq_of_iso _ (λ_ S.repr).symm,
    Iso.symm_inv, Iso.symm_hom, inductionTerm_leftUnitor]

/-- At the unit object, the off-diagonal components of the half-braiding vanish. -/
theorem inductionβComponent_tensorUnit_of_ne {S T : SimpleClasses C} (h : S ≠ T) :
    inductionβComponent k X (𝟙_ C) S T = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := C) h
  exact Basis.sum_homDual_eq_zero_of_iso _ (λ_ T.repr) _

variable [Fintype (SimpleClasses C)]

/-- The components of the half-braiding at $`Y \otimes Z` are composites of those at {lean}`Y` and
at {lean}`Z`, summed over the intermediate simple class. -/
theorem inductionβComponent_tensor (Y Z : C) (S R : SimpleClasses C) :
    inductionβComponent k X (Y ⊗ Z) S R =
      ∑ T, (α_ _ _ _).inv ≫ inductionβComponent k X Y S T ▷ Z ≫ (α_ _ _ _).hom ≫
        Y ◁ inductionβComponent k X Z T R ≫ (α_ _ _ _).inv := by
  rw [inductionβComponent, sum_homDual_tensor_eq_sum_whiskerLeft_homDual Y Z R.repr _
    (fun T ↦ Module.finBasis k (T.repr ⟶ Z ⊗ R.repr))
    (fun T ↦ Module.finBasis k (S.repr ⟶ Y ⊗ T.repr))]
  simp only [inductionTerm_tensor, inductionβComponent, sum_whiskerRight, whiskerLeft_sum,
    Preadditive.comp_sum, Preadditive.sum_comp]

/-- The summand $`S \otimes X \otimes S^\vee` of
{forward (full := CategoryTheory.Center.inductionObj)}`inductionObj` applied to {lean}`X`, indexed
by the simple class {lean}`S`. -/
abbrev inductionSummand (S : SimpleClasses C) : C :=
  S.repr ⊗ X ⊗ S.reprᘁ

/-- The object $`\bigoplus_S S \otimes X \otimes S^\vee` of {lean}`C`, summed over the simple
classes $`S` of {lean}`C`. It underlies the image of {lean}`X` under the induction functor. -/
abbrev inductionObj : C :=
  ⨁ inductionSummand X

/-- The half-braiding of {lean}`inductionObj X` at {lean}`Y`, assembled from the components
{name}`inductionβComponent`. -/
def inductionβHom (Y : C) : inductionObj X ⊗ Y ⟶ Y ⊗ inductionObj X :=
  ∑ S, ∑ T, biproduct.π (inductionSummand X) S ▷ Y ≫ inductionβComponent k X Y S T ≫
    Y ◁ biproduct.ι (inductionSummand X) T

/-- The components of {name}`inductionβHom` are {name}`inductionβComponent`. -/
@[reassoc (attr := simp)]
theorem ι_whiskerRight_inductionβHom_whiskerLeft_π (Y : C) (S T : SimpleClasses C) :
    biproduct.ι (inductionSummand X) S ▷ Y ≫ inductionβHom k X Y ≫
      Y ◁ biproduct.π (inductionSummand X) T = inductionβComponent k X Y S T :=
  biproduct.ι_whiskerRight_sum_sum_whiskerLeft_π _ S T

omit [IsFiniteSemisimpleCategory C] in
/-- Morphisms {lean}`inductionObj X ⊗ Y ⟶ Y' ⊗ inductionObj X'` are determined by their components.
-/
theorem inductionObj_hom_ext {X' Y Y' : C} {f g : inductionObj X ⊗ Y ⟶ Y' ⊗ inductionObj X'}
    (h : ∀ S T, biproduct.ι (inductionSummand X) S ▷ Y ≫ f ≫
      Y' ◁ biproduct.π (inductionSummand X') T =
        biproduct.ι (inductionSummand X) S ▷ Y ≫ g ≫ Y' ◁ biproduct.π (inductionSummand X') T) :
    f = g :=
  biproduct.hom_ext_whiskerRight_whiskerLeft h

/-- The half-braiding of {lean}`inductionObj X` is natural in the object braided past. -/
theorem inductionβHom_naturality {Y Y' : C} (f : Y ⟶ Y') :
    inductionObj X ◁ f ≫ inductionβHom k X Y' = inductionβHom k X Y ≫ f ▷ inductionObj X := by
  refine inductionObj_hom_ext X fun S T ↦ ?_
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    ← whisker_exchange, ι_whiskerRight_inductionβHom_whiskerLeft_π_assoc,
    whiskerLeft_comp_inductionβComponent]

/-- The half-braiding of {lean}`inductionObj X` is monoidal in the object braided past. -/
theorem inductionβHom_tensor (Y Z : C) :
    inductionβHom k X (Y ⊗ Z) = (α_ _ _ _).inv ≫ inductionβHom k X Y ▷ Z ≫ (α_ _ _ _).hom ≫
      Y ◁ inductionβHom k X Z ≫ (α_ _ _ _).inv := by
  refine inductionObj_hom_ext X fun S R ↦ ?_
  simp only [Category.assoc]
  rw [ι_whiskerRight_inductionβHom_whiskerLeft_π, inductionβComponent_tensor,
    biproduct.ι_whiskerRight_whiskerRight_whiskerLeft_whiskerLeft_π]
  simp only [ι_whiskerRight_inductionβHom_whiskerLeft_π]

/-- At the unit object, the half-braiding of {lean}`inductionObj X` is the composite of the unitors.
-/
theorem inductionβHom_tensorUnit : inductionβHom k X (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv := by
  classical
  refine inductionObj_hom_ext X fun S T ↦ ?_
  simp only [Category.assoc]
  rw [ι_whiskerRight_inductionβHom_whiskerLeft_π, rightUnitor_naturality_assoc,
    ← leftUnitor_inv_naturality]
  by_cases h : S = T
  · subst h
    simp [inductionβComponent_tensorUnit_self]
  · rw [biproduct.ι_π_ne_assoc _ h, zero_comp, comp_zero,
      inductionβComponent_tensorUnit_of_ne k X h]

/-- The morphism
$`\bigoplus_S S \otimes X \otimes S^\vee \longrightarrow \bigoplus_S S \otimes X' \otimes S^\vee`
induced by $`h : X \longrightarrow X'`. -/
abbrev inductionMap {X X' : C} (h : X ⟶ X') : inductionObj X ⟶ inductionObj X' :=
  biproduct.map fun S ↦ S.repr ◁ h ▷ S.reprᘁ

/-- {lean}`inductionMap h` commutes with the half-braidings of {lean}`inductionObj X` and
{lean}`inductionObj X'`. -/
theorem inductionMap_whiskerRight_comp_inductionβHom {X' : C} (h : X ⟶ X') (Y : C) :
    inductionMap h ▷ Y ≫ inductionβHom k X' Y = inductionβHom k X Y ≫ Y ◁ inductionMap h := by
  refine inductionObj_hom_ext X fun S T ↦ ?_
  simp only [← comp_whiskerRight_assoc, biproduct.ι_map, Category.assoc, ← whiskerLeft_comp,
    biproduct.map_π]
  rw [comp_whiskerRight_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π, whiskerLeft_comp,
    ι_whiskerRight_inductionβHom_whiskerLeft_π_assoc, whiskerRight_comp_inductionβComponent]

variable [LeftRigidCategory C]

/-- The half-braiding of $`\operatorname{inductionObj}(X) = \bigoplus_S S \otimes X \otimes S^\vee`.
Its components are {lean}`inductionβHom k X`, and its inverse components are obtained from them
using left duals ({name}`CategoryTheory.HalfBraiding.ofHom`). -/
def inductionHalfBraiding : HalfBraiding (inductionObj X) :=
  HalfBraiding.ofHom (inductionβHom_tensorUnit k X) (inductionβHom_tensor k X)
    (inductionβHom_naturality k X)

/-- The components of {lean}`inductionHalfBraiding k X` are {lean}`inductionβHom k X`. -/
@[simp]
theorem inductionHalfBraiding_β_hom (Y : C) :
    ((inductionHalfBraiding k X).β Y).hom = inductionβHom k X Y :=
  HalfBraiding.ofHom_β_hom _ _ _ Y

/-- The object $`\bigoplus_S S \otimes X \otimes S^\vee` of the Drinfeld centre, with the
half-braiding {name}`inductionHalfBraiding`. -/
@[expose]
def inductionCenterObj : Center C :=
  ⟨inductionObj X, inductionHalfBraiding k X⟩

/-- The object of {lean}`C` underlying {lean}`inductionCenterObj k X` is {lean}`inductionObj X`. -/
@[simp]
theorem inductionCenterObj_fst : (inductionCenterObj k X).1 = inductionObj X :=
  rfl

/-- The half-braiding of {lean}`inductionCenterObj k X` is {lean}`inductionHalfBraiding k X`. -/
@[simp]
theorem inductionCenterObj_snd : (inductionCenterObj k X).2 = inductionHalfBraiding k X :=
  rfl

variable (C) in
/-- The *induction functor* {lean}`C ⥤ Center C` of a fusion category {lean}`C`: it sends $`X` to
$`\bigoplus_S S \otimes X \otimes S^\vee`, summed over the simple classes $`S`, with the
half-braiding {name}`inductionHalfBraiding` built from dual bases of the spaces
$`S \longrightarrow Y \otimes T`.
-/
@[expose]
def induction : C ⥤ Center C where
  obj X := inductionCenterObj k X
  map h :=
    { f := inductionMap h
      comm U := by simpa using inductionMap_whiskerRight_comp_inductionβHom k _ h U }
  map_id X := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp
  map_comp f g := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp

/-- The induction functor sends {lean}`X` to {lean}`inductionCenterObj k X`. -/
@[simp]
theorem induction_obj : (induction k C).obj X = inductionCenterObj k X :=
  rfl

/-- The morphism underlying the induction of {lean}`h` is {lean}`inductionMap h`. -/
@[simp]
theorem induction_map_f {X' : C} (h : X ⟶ X') : ((induction k C).map h).f = inductionMap h :=
  rfl

end Fusion

end CategoryTheory.Center
