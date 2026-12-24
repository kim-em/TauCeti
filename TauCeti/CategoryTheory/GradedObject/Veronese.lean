/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GradedObject.MonObj
import scripts.DocRoles

set_option doc.verso true

/-!
# Veronese subalgebras of graded monoid objects

Let $`A = \bigoplus_n A_n` be a monoid object in $`\mathbb{N}`-graded objects of a monoidal category
$`C`, such as a graded algebra of modules on a scheme. For $`d : \mathbb{N}`, its _$`d`-th Veronese
subalgebra_ $`A^{(d)} = \bigoplus_k A_{dk}` is the graded monoid object whose degree-$`k` component
is $`A_{dk}`, with the unit of $`A` and the homogeneous multiplications
$`A_{di} \otimes A_{dj} \longrightarrow A_{d(i+j)}` of $`A`. Its degree-zero part is that of $`A`.
When $`A` is commutative, so is $`A^{(d)}`.

This is the sheaf-level Veronese subalgebra behind the comparison of the relative
$`\operatorname{Proj}` of $`A^{(d)}` with that of $`A` (Stacks Project, Lemma 0B5J).

## Main definitions

* {forward}`CategoryTheory.Mon.veronese` of $`A` and $`d`: the $`d`-th Veronese subalgebra of a
  graded monoid object;
* {forward}`CategoryTheory.CommMon.veronese` of $`A` and $`d`: the same for a commutative graded
  monoid object.

## Main results

* {forward}`CategoryTheory.Mon.veronese_mul` and {forward}`CategoryTheory.Mon.veronese_one`: the
  homogeneous multiplications and unit of $`A^{(d)}` are those of $`A`, up to the identifications of
  degrees.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj

namespace CategoryTheory.Mon

variable {C : Type*} [Category* C] [MonoidalCategory C]
  [∀ (X₁ X₂ : GradedObject ℕ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℕ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℕ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℕ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  (A : Mon (GradedObject ℕ C)) (d : ℕ)

/-- The unit of the {lean}`d`-th Veronese subalgebra: the unit of {lean}`A`, landing in
$`A_{d\cdot0} = A_0`. -/
def veroneseOne : 𝟙_ C ⟶ A.X (d * 0) :=
  A.one ≫ eqToHom (congrArg A.X (mul_zero d).symm)

/-- The unit of the {lean}`d`-th Veronese subalgebra is the unit of {lean}`A`, transported along
$`0 = d \cdot 0`. -/
theorem veroneseOne_eq : A.veroneseOne d = A.one ≫ eqToHom (congrArg A.X (mul_zero d).symm) :=
  (rfl)

/-- The homogeneous multiplications of the {lean}`d`-th Veronese subalgebra: the multiplication
$`A_{di} \otimes A_{dj} \longrightarrow A_{di + dj} = A_{d(i+j)}` of {lean}`A`. -/
def veroneseMul (i j : ℕ) : A.X (d * i) ⊗ A.X (d * j) ⟶ A.X (d * (i + j)) :=
  A.mul (d * i) (d * j) ≫ eqToHom (congrArg A.X (mul_add d i j).symm)

/-- The homogeneous multiplication of the {lean}`d`-th Veronese subalgebra is that of {lean}`A`,
transported along $`d \cdot i + d \cdot j = d \cdot (i + j)`. -/
theorem veroneseMul_eq (i j : ℕ) :
    A.veroneseMul d i j = A.mul (d * i) (d * j) ≫ eqToHom (congrArg A.X (mul_add d i j).symm) :=
  (rfl)

/-- The unit of the {lean}`d`-th Veronese subalgebra is a left identity. -/
@[reassoc (attr := simp)]
theorem veroneseOne_whiskerRight_veroneseMul (n : ℕ) :
    (A.veroneseOne d ▷ A.X (d * n)) ≫ A.veroneseMul d 0 n =
      (λ_ (A.X (d * n))).hom ≫ eqToHom (congrArg (fun k ↦ A.X (d * k)) (zero_add n).symm) := by
  simp [veroneseOne_eq, veroneseMul_eq]

/-- The unit of the {lean}`d`-th Veronese subalgebra is a right identity. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_veroneseOne_veroneseMul (n : ℕ) :
    (A.X (d * n) ◁ A.veroneseOne d) ≫ A.veroneseMul d n 0 =
      (ρ_ (A.X (d * n))).hom ≫ eqToHom (congrArg (fun k ↦ A.X (d * k)) (add_zero n).symm) := by
  simp [veroneseOne_eq, veroneseMul_eq]

/-- The homogeneous multiplications of the {lean}`d`-th Veronese subalgebra are associative. -/
@[reassoc]
theorem veroneseMul_assoc (i j k : ℕ) :
    (A.veroneseMul d i j ▷ A.X (d * k)) ≫ A.veroneseMul d (i + j) k =
      (α_ _ _ _).hom ≫ (A.X (d * i) ◁ A.veroneseMul d j k) ≫ A.veroneseMul d i (j + k) ≫
        eqToHom (congrArg (fun m ↦ A.X (d * m)) (add_assoc i j k).symm) := by
  simp only [veroneseMul_eq, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [eqToHom_whiskerRight_mul_assoc _ (mul_add d i j).symm,
    whiskerLeft_eqToHom_mul_assoc _ _ (mul_add d j k).symm, mul_assoc_assoc]
  simp

/-- The {lean}`d`-th Veronese subalgebra $`A^{(d)} = \bigoplus_k A_{dk}` of a graded monoid object
{lean}`A`, with the unit and homogeneous multiplications of {lean}`A`. -/
def veronese : Mon (GradedObject ℕ C) :=
  letI := GradedObject.monObjOfHomogeneous (fun k ↦ A.X (d * k)) (A.veroneseOne d)
    (A.veroneseMul d) (A.veroneseOne_whiskerRight_veroneseMul d)
    (A.whiskerLeft_veroneseOne_veroneseMul d) (A.veroneseMul_assoc d)
  Mon.mk fun k ↦ A.X (d * k)

/-- The degree-{lean}`k` component of the {lean}`d`-th Veronese subalgebra is the
degree-{lean}`d * k` component. -/
@[simp]
theorem veronese_X (k : ℕ) : (A.veronese d).X k = A.X (d * k) :=
  (rfl)

/-- The homogeneous multiplications of the {lean}`d`-th Veronese subalgebra are those of {lean}`A`,
up to the identifications {name}`veronese_X` of components. -/
@[simp]
theorem veronese_mul (i j : ℕ) :
    (A.veronese d).mul i j =
      (eqToHom (A.veronese_X d i) ⊗ₘ eqToHom (A.veronese_X d j)) ≫ A.veroneseMul d i j ≫
        eqToHom (A.veronese_X d (i + j)).symm := by
  have h : (A.veronese d).mul i j = A.veroneseMul d i j :=
    mul_mk_monObjOfHomogeneous _ _ _ _ _ (A.veroneseMul_assoc d) i j
  exact h.trans (by simp : A.veroneseMul d i j =
    (eqToHom rfl ⊗ₘ eqToHom rfl) ≫ A.veroneseMul d i j ≫ eqToHom rfl)

/-- The unit of the {lean}`d`-th Veronese subalgebra is that of {lean}`A`, up to the identification
{name}`veronese_X` of degree-zero components. -/
@[simp]
theorem veronese_one :
    (A.veronese d).one = A.veroneseOne d ≫ eqToHom (A.veronese_X d 0).symm := by
  have h : (A.veronese d).one = A.veroneseOne d :=
    one_mk_monObjOfHomogeneous _ _ _ _ _ (A.veroneseMul_assoc d)
  exact h.trans (Category.comp_id _).symm

end CategoryTheory.Mon

namespace CategoryTheory.CommMon

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [∀ (X₁ X₂ : GradedObject ℕ C), GradedObject.HasTensor X₁ X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℕ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℕ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasInitial C]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℕ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  (A : CommMon (GradedObject ℕ C)) (d : ℕ)

/-- The homogeneous multiplications of the {lean}`d`-th Veronese subalgebra of a commutative graded
monoid object are commutative. -/
@[reassoc]
theorem veroneseMul_comm (i j : ℕ) :
    (β_ (A.toMon.X (d * i)) (A.toMon.X (d * j))).hom ≫ A.toMon.veroneseMul d j i =
      A.toMon.veroneseMul d i j ≫
        eqToHom (congrArg (fun k ↦ A.toMon.X (d * k)) (add_comm i j)) := by
  rw [Mon.veroneseMul_eq, Mon.veroneseMul_eq, mul_comm_assoc]
  simp

/-- The {lean}`d`-th Veronese subalgebra $`A^{(d)} = \bigoplus_k A_{dk}` of a commutative graded
monoid object {lean}`A`. -/
def veronese : CommMon (GradedObject ℕ C) :=
  letI := GradedObject.monObjOfHomogeneous (fun k ↦ A.toMon.X (d * k)) (A.toMon.veroneseOne d)
    (A.toMon.veroneseMul d) (A.toMon.veroneseOne_whiskerRight_veroneseMul d)
    (A.toMon.whiskerLeft_veroneseOne_veroneseMul d) (A.toMon.veroneseMul_assoc d)
  haveI := GradedObject.isCommMonObj_monObjOfHomogeneous (fun k ↦ A.toMon.X (d * k))
    (A.toMon.veroneseOne d) (A.toMon.veroneseMul d)
    (A.toMon.veroneseOne_whiskerRight_veroneseMul d)
    (A.toMon.whiskerLeft_veroneseOne_veroneseMul d) (A.toMon.veroneseMul_assoc d)
    (veroneseMul_comm A d)
  CommMon.mk fun k ↦ A.toMon.X (d * k)

/-- The underlying graded monoid object of the {lean}`d`-th Veronese subalgebra of a commutative
graded monoid object is the {lean}`d`-th Veronese subalgebra of its underlying graded monoid object.
-/
@[simp]
theorem veronese_toMon : (A.veronese d).toMon = A.toMon.veronese d :=
  (rfl)

/-- The degree-{lean}`k` component of the {lean}`d`-th Veronese subalgebra is the
degree-{lean}`d * k` component. -/
@[simp]
theorem veronese_X (k : ℕ) : (A.veronese d).X k = A.X (d * k) :=
  (rfl)

/-- The unit of the Veronese subalgebra, transported to degree $`d \cdot 0` of {lean}`A`, is the
unit of {lean}`A`. -/
theorem veronese_one_comp_eqToHom :
    (A.veronese d).toMon.one ≫ eqToHom (A.veronese_X d 0) =
      A.toMon.veroneseOne d := by
  -- CommMon.veronese is not exposed; generalize its monoid and transport equalities
  -- so that veronese_toMon lets us use the Mon.veronese formulas.
  have key : ∀ M : Mon (GradedObject ℕ C), M = A.toMon.veronese d →
      ∀ e : M.X 0 = A.toMon.X (d * 0), M.one ≫ eqToHom e =
        A.toMon.veroneseOne d := by
    rintro M rfl e
    simp
  exact key _ (A.veronese_toMon d) _

/-- The homogeneous multiplication of the Veronese subalgebra, transported to degree $`d(i + j)` of
{lean}`A`, is the multiplication of {lean}`A` in degrees {lean}`d * i` and {lean}`d * j`. -/
theorem veronese_mul_comp_eqToHom (i j : ℕ) :
    (A.veronese d).toMon.mul i j ≫ eqToHom (A.veronese_X d (i + j)) =
      (eqToHom (A.veronese_X d i) ⊗ₘ eqToHom (A.veronese_X d j)) ≫
        A.toMon.veroneseMul d i j := by
  -- CommMon.veronese is not exposed; generalize its monoid and transport equalities
  -- so that veronese_toMon lets us use the Mon.veronese formulas.
  have key : ∀ M : Mon (GradedObject ℕ C), M = A.toMon.veronese d →
      ∀ (e : ∀ k, M.X k = A.toMon.X (d * k)), M.mul i j ≫ eqToHom (e (i + j)) =
        (eqToHom (e i) ⊗ₘ eqToHom (e j)) ≫
          A.toMon.veroneseMul d i j := by
    rintro M rfl e
    simp
  exact key _ (A.veronese_toMon d) (A.veronese_X d)

end CategoryTheory.CommMon
