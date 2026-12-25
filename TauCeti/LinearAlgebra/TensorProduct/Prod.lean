/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.Algebra.Algebra.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor products with binary products

Mathlib's {name}`TensorProduct.prodRight` distributes a tensor product over a binary product. When
the second factor of the product is the base ring $`R` itself, composing with the right unitor
{name}`TensorProduct.AlgebraTensorModule.rid` gives the identification
$`M_1 \otimes_{R} (M_2 \times R) \simeq (M_1 \otimes_{R} M_2) \times M_1`,
$`m_1 \otimes (m_2, r) \mapsto (m_1 \otimes m_2, r \cdot m_1)`. It is linear over any $`R`-algebra
$`S` acting on $`M_1`. For $`M_1 = S` this describes the scalar extension of $`M_2 \times R` to
$`S`: adjoining one direction to $`M_2` and then extending scalars adjoins one direction to the
scalar extension of $`M_2`. Applying the right unitor to both factors identifies
$`M_1 \otimes_{R} (R \times R)` with $`M_1 \times M_1`,
$`m_1 \otimes (a, b) \mapsto (a \cdot m_1, b \cdot m_1)`.

When the structure maps of two $`R`-algebras $`A` and $`B` make $`R \to A \times B` surjective, an
$`A`-module and a $`B`-module have trivial tensor product over $`R`, and base change to $`A` of the
product $`P \times Q` of an $`A`-module and a $`B`-module recovers $`P` (and similarly for $`B`).
When $`R \to A \times B` is moreover bijective, so that $`R` is the product ring $`A \times B`,
every $`R`-module is the product of its base changes to $`A` and to $`B`.

## Main declarations

* {forward}`TensorProduct.prodRightRid`: the identification
  $`M_1 \otimes_{R} (M_2 \times R) \simeq (M_1 \otimes_{R} M_2) \times M_1`.
* {forward}`TensorProduct.prodRightRid_tmul` and {forward}`TensorProduct.prodRightRid_symm_apply`:
  its values on pure tensors and its inverse.
* {forward}`TensorProduct.prodScalarRight`: the identification
  $`M_1 \otimes_{R} (R \times R) \simeq M_1 \times M_1`, with
  {forward}`TensorProduct.prodScalarRight_tmul` and
  {forward}`TensorProduct.prodScalarRight_symm_apply`.
* {forward}`TensorProduct.subsingleton_of_surjective_prod`: if $`R \to A \times B` is surjective,
  then $`P \otimes_{R} Q` is trivial for an $`A`-module $`P` and a $`B`-module $`Q`.
* {forward}`TensorProduct.prodRightEquivFstOfSurjective` and
  {forward}`TensorProduct.prodRightEquivSndOfSurjective`: if $`R \to A \times B` is surjective, then
  $`A \otimes_{R} (P \times Q) \simeq P` and $`B \otimes_{R} (P \times Q) \simeq Q`.
* {forward}`TensorProduct.equivProdOfBijective`: if $`R \to A \times B` is bijective, then
  $`M \simeq (A \otimes_{R} M) \times (B \otimes_{R} M)` for every $`R`-module $`M`.
* {forward}`TensorProduct.prodRight_rTensor`: {name}`TensorProduct.prodRight` commutes with
  {name}`LinearMap.rTensor` of $`f` for a linear map $`f` of the left factor.
-/

public section

open scoped TensorProduct

namespace TensorProduct

variable (R S M₁ M₂ : Type*)
variable [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M₁] [AddCommMonoid M₂]
variable [Module R M₁] [Module S M₁] [IsScalarTower R S M₁] [Module R M₂]

/-- The {lean}`S`-linear equivalence
$`M_1 \otimes_{R} (M_2 \times R) \simeq (M_1 \otimes_{R} M_2) \times M_1`,
$`m_1 \otimes (m_2, r) \mapsto (m_1 \otimes m_2, r \cdot m_1)`, obtained from
{name}`TensorProduct.prodRight` and the right unitor. -/
noncomputable def prodRightRid : M₁ ⊗[R] (M₂ × R) ≃ₗ[S] (M₁ ⊗[R] M₂) × M₁ :=
  prodRight R S M₁ M₂ R ≪≫ₗ (LinearEquiv.refl S _).prodCongr (AlgebraTensorModule.rid R S M₁)

variable {R S M₁ M₂}

/-- {name}`TensorProduct.prodRightRid` sends $`m_1 \otimes (m_2, r)` to
$`(m_1 \otimes m_2, r \cdot m_1)`. -/
@[simp]
theorem prodRightRid_tmul (m₁ : M₁) (m : M₂ × R) :
    prodRightRid R S M₁ M₂ (m₁ ⊗ₜ m) = (m₁ ⊗ₜ m.1, m.2 • m₁) := by
  simp [prodRightRid]

/-- The inverse of {name}`TensorProduct.prodRightRid` sends $`(x, m_1)` to the image of {lean}`x`
under the inclusion $`M_2 \to M_2 \times R`, plus $`m_1 \otimes (0, 1)`. -/
@[simp]
theorem prodRightRid_symm_apply (x : M₁ ⊗[R] M₂) (m₁ : M₁) :
    (prodRightRid R S M₁ M₂).symm (x, m₁) =
      (LinearMap.inl R M₂ R).lTensor M₁ x + m₁ ⊗ₜ (0, 1) := by
  simp [prodRightRid, prodRight]

variable (R S M₁) in
/-- The {lean}`S`-linear equivalence $`M_1 \otimes_{R} (R \times R) \simeq M_1 \times M_1`,
$`m_1 \otimes (a, b) \mapsto (a \cdot m_1, b \cdot m_1)`, obtained from
{name}`TensorProduct.prodRight` and the right unitor on both factors. -/
noncomputable def prodScalarRight : M₁ ⊗[R] (R × R) ≃ₗ[S] M₁ × M₁ :=
  prodRight R S M₁ R R ≪≫ₗ
    (AlgebraTensorModule.rid R S M₁).prodCongr (AlgebraTensorModule.rid R S M₁)

/-- {name}`TensorProduct.prodScalarRight` sends $`m_1 \otimes (a, b)` to
$`(a \cdot m_1, b \cdot m_1)`. -/
@[simp]
theorem prodScalarRight_tmul (m₁ : M₁) (r : R × R) :
    prodScalarRight R S M₁ (m₁ ⊗ₜ r) = (r.1 • m₁, r.2 • m₁) := by
  simp [prodScalarRight]

/-- The inverse of {name}`TensorProduct.prodScalarRight` sends $`(m, m')` to
$`m \otimes (1, 0) + m' \otimes (0, 1)`. -/
@[simp]
theorem prodScalarRight_symm_apply (m : M₁ × M₁) :
    (prodScalarRight R S M₁).symm m = m.1 ⊗ₜ (1, 0) + m.2 ⊗ₜ (0, 1) := by
  simp [prodScalarRight, prodRight]

/-! ### Tensor products over a product of rings

If the structure maps of two $`R`-algebras $`A` and $`B` make $`R \to A \times B` surjective, then
an $`A`-module and a $`B`-module have trivial tensor product over $`R`. -/

/-- If $`R \to A \times B` is surjective, an {lean}`A`-module and a {lean}`B`-module have trivial
tensor product over {lean}`R`. -/
theorem subsingleton_of_surjective_prod {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B]
    (h : Function.Surjective ((algebraMap R A).prod (algebraMap R B))) {P Q : Type*}
    [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P] [AddCommMonoid Q]
    [Module R Q] [Module B Q] [IsScalarTower R B Q] :
    Subsingleton (P ⊗[R] Q) := by
  obtain ⟨e, he⟩ := h (1, 0)
  have hA : algebraMap R A e = 1 := congr_arg Prod.fst he
  have hB : algebraMap R B e = 0 := congr_arg Prod.snd he
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul p q =>
    rw [← one_smul A p, ← hA, algebraMap_smul, smul_tmul, ← algebraMap_smul B, hB, zero_smul,
      tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

section Surjective

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B] (h : Function.Surjective ((algebraMap R A).prod (algebraMap R B)))

include h

variable (P Q : Type*) [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
  [AddCommMonoid Q] [Module R Q] [Module B Q] [IsScalarTower R B Q]

/-- If $`R \to A \times B` is surjective, the base change to {lean}`A` of the product of an
{lean}`A`-module {lean}`P` and a {lean}`B`-module {lean}`Q` is {lean}`P`. -/
noncomputable def prodRightEquivFstOfSurjective : A ⊗[R] (P × Q) ≃ₗ[A] P :=
  haveI := subsingleton_of_surjective_prod h (P := A) (Q := Q)
  letI : Unique (A ⊗[R] Q) := uniqueOfSubsingleton 0
  haveI : CompatibleSMul R A A P :=
    .of_algebraMap_surjective _ _ (Algebra.algebraMap_surjective_fst_of_surjective_prod h)
  prodRight R A A P Q ≪≫ₗ LinearEquiv.prodUnique ≪≫ₗ lidOfCompatibleSMul R A P

@[simp]
theorem prodRightEquivFstOfSurjective_tmul (a : A) (x : P × Q) :
    prodRightEquivFstOfSurjective h P Q (a ⊗ₜ x) = a • x.1 := by
  simp [prodRightEquivFstOfSurjective, lidOfCompatibleSMul_tmul]

@[simp]
theorem prodRightEquivFstOfSurjective_symm_apply (p : P) :
    (prodRightEquivFstOfSurjective h P Q).symm p = 1 ⊗ₜ (p, 0) := by
  rw [LinearEquiv.symm_apply_eq, prodRightEquivFstOfSurjective_tmul, one_smul]

/-- If $`R \to A \times B` is surjective, the base change to {lean}`B` of the product of an
{lean}`A`-module {lean}`P` and a {lean}`B`-module {lean}`Q` is {lean}`Q`. -/
noncomputable def prodRightEquivSndOfSurjective : B ⊗[R] (P × Q) ≃ₗ[B] Q :=
  haveI := subsingleton_of_surjective_prod h (P := P) (Q := B)
  haveI : Subsingleton (B ⊗[R] P) := (TensorProduct.comm R B P).toEquiv.subsingleton
  letI : Unique (B ⊗[R] P) := uniqueOfSubsingleton 0
  haveI : CompatibleSMul R B B Q :=
    .of_algebraMap_surjective _ _ (Algebra.algebraMap_surjective_snd_of_surjective_prod h)
  prodRight R B B P Q ≪≫ₗ LinearEquiv.uniqueProd ≪≫ₗ lidOfCompatibleSMul R B Q

@[simp]
theorem prodRightEquivSndOfSurjective_tmul (b : B) (x : P × Q) :
    prodRightEquivSndOfSurjective h P Q (b ⊗ₜ x) = b • x.2 := by
  simp [prodRightEquivSndOfSurjective, lidOfCompatibleSMul_tmul]

@[simp]
theorem prodRightEquivSndOfSurjective_symm_apply (q : Q) :
    (prodRightEquivSndOfSurjective h P Q).symm q = 1 ⊗ₜ (0, q) := by
  rw [LinearEquiv.symm_apply_eq, prodRightEquivSndOfSurjective_tmul, one_smul]

end Surjective

section Bijective

/-! ### Modules over a product of rings

If the structure maps of two $`R`-algebras $`A` and $`B` make $`R \to A \times B` bijective, then
every $`R`-module is the product of its base changes to $`A` and to $`B`. -/

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B] [Algebra R A]
  [Algebra R B] (h : Function.Bijective ((algebraMap R A).prod (algebraMap R B)))

variable (M : Type*) [AddCommMonoid M] [Module R M]

/-- If $`R \to A \times B` is bijective, every {lean}`R`-module {lean}`M` is the product of its base
changes to {lean}`A` and to {lean}`B`, by $`m \mapsto (1 \otimes m, 1 \otimes m)`. -/
noncomputable def equivProdOfBijective : M ≃ₗ[R] (A ⊗[R] M) × (B ⊗[R] M) :=
  (TensorProduct.lid R M).symm ≪≫ₗ (Algebra.linearEquivProdOfBijective h).rTensor M
    ≪≫ₗ prodLeft R R A B M

@[simp]
theorem equivProdOfBijective_apply (m : M) :
    equivProdOfBijective h M m = (1 ⊗ₜ m, 1 ⊗ₜ m) := by
  simp [equivProdOfBijective]

end Bijective

section RTensor

variable {R S S' M₁ M₁' M₂ M₃ : Type*} [CommSemiring R] [Semiring S] [Semiring S']
  [Algebra R S] [Algebra R S'] [AddCommMonoid M₁] [AddCommMonoid M₁'] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁] [Module R M₁']
  [Module S' M₁'] [IsScalarTower R S' M₁'] [Module R M₂] [Module R M₃]

/-- *Naturality of {name}`TensorProduct.prodRight` in the left factor.* Distributing
$`M_1 \otimes_{R} (M_2 \times M_3)` over the product commutes with {name}`LinearMap.rTensor` of $`f`
for an {lean}`R`-linear map $`f : M_1 \to M_1'`. -/
theorem prodRight_rTensor (f : M₁ →ₗ[R] M₁') (x : M₁ ⊗[R] (M₂ × M₃)) :
    prodRight R S' M₁' M₂ M₃ (f.rTensor (M₂ × M₃) x) =
      Prod.map (f.rTensor M₂) (f.rTensor M₃) (prodRight R S M₁ M₂ M₃ x) := by
  induction x with
  | tmul a m => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    ext <;> simp

end RTensor

end TensorProduct
