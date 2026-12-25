/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Prod
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# CM types on a product

A CM algebra is a finite product of CM fields. This file treats one product $`E_1 \times E_2` of
commutative rings. Every ring homomorphism $`E_1 \times E_2 \to \mathbb{C}` factors through exactly
one of the two projections ({name}`RingHom.exists_eq_comp_fst_or_snd`), so the complex embeddings of
$`E_1 \times E_2` are those of $`E_1` and those of $`E_2`. Accordingly CM types on $`E_1 \times E_2`
are pairs of CM types ({forward}`TauCeti.CMType.prodEquiv`): the product type
$`\operatorname{prod}(\Phi_1, \Phi_2)` ({forward}`TauCeti.CMType.prod`) consists of the embeddings
$`\varphi_1 \circ \operatorname{fst}`, $`\varphi_1 \in \Phi_1`, and
$`\varphi_2 \circ \operatorname{snd}`, $`\varphi_2 \in \Phi_2`
({forward}`TauCeti.CMType.mem_prod_iff`). It has $`|\Phi_1| + |\Phi_2|` elements, type trace
$`\operatorname{typeTrace}_{\Phi_1}(a) + \operatorname{typeTrace}_{\Phi_2}(b)` at $`(a, b)`, and
reflex field the compositum $`E_1^* E_2^*` of the two reflex fields.

## Main definitions

* {forward_lean}`TauCeti.CMType.prod Φ₁ Φ₂`: the CM type on $`E_1 \times E_2` of a pair of CM types.
* {forward}`TauCeti.CMType.prodEquiv`: CM types on $`E_1 \times E_2` are pairs of CM types.

## Main results

* {forward}`TauCeti.CMType.mem_prod_iff`: the embeddings in $`\operatorname{prod}(\Phi_1, \Phi_2)`.
* {forward}`TauCeti.CMType.natCard_prod`: $`\operatorname{prod}(\Phi_1, \Phi_2)` has
  $`|\Phi_1| + |\Phi_2|` elements.
* {forward}`TauCeti.CMType.two_mul_natCard_eq_finrank_add_finrank`: on a product of two number
  fields, a CM type has half of the total degree many elements.
* {forward}`TauCeti.CMType.typeTrace_prod`: the type trace of $`\operatorname{prod}(\Phi_1, \Phi_2)`
  at $`(a, b)` is $`\operatorname{typeTrace}_{\Phi_1}(a) + \operatorname{typeTrace}_{\Phi_2}(b)`.
* {forward}`TauCeti.CMType.reflexField_prod`: the reflex field of
  $`\operatorname{prod}(\Phi_1, \Phi_2)` is the compositum of the reflex fields of $`\Phi_1` and
  $`\Phi_2`.
* {forward}`TauCeti.CMType.reflexField_le_reflexField_prod_left`,
  {forward}`TauCeti.CMType.reflexField_le_reflexField_prod_right`: the reflex fields of $`\Phi_1`
  and $`\Phi_2` are contained in that of $`\operatorname{prod}(\Phi_1, \Phi_2)`.

## References

* J. S. Milne, _Complex Multiplication_, §1, Definition 1.8, p.11, and Proposition 1.18, p.14.
-/

public section

namespace TauCeti.CMType

variable {E₁ E₂ : Type*} [CommRing E₁] [CommRing E₂]

/-! ### The product type -/

/-- *The product CM type on $`E_1 \times E_2`* of {lean}`Φ₁` and {lean}`Φ₂`: the embeddings
$`\varphi_1 \circ \operatorname{fst}` with $`\varphi_1 \in \Phi_1` and
$`\varphi_2 \circ \operatorname{snd}` with $`\varphi_2 \in \Phi_2`. Every CM type on
$`E_1 \times E_2` is of this form ({forward}`TauCeti.CMType.prodEquiv`). -/
def prod (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) : CMType (E₁ × E₂) where
  carrier := (fun ψ : E₁ →+* ℂ ↦ ψ.comp (RingHom.fst E₁ E₂)) '' Φ₁ ∪
    (fun ψ : E₂ →+* ℂ ↦ ψ.comp (RingHom.snd E₁ E₂)) '' Φ₂
  star_mem_iff' φ := by
    rcases φ.exists_eq_comp_fst_or_snd with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;>
      simp only [RingHom.star_comp_right, RingHom.comp_fst_mem_union_iff,
        RingHom.comp_snd_mem_union_iff, SetLike.mem_coe, star_mem_iff]

theorem coe_prod (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) :
    (prod Φ₁ Φ₂ : Set (E₁ × E₂ →+* ℂ)) =
      (fun ψ : E₁ →+* ℂ ↦ ψ.comp (RingHom.fst E₁ E₂)) '' Φ₁ ∪
        (fun ψ : E₂ →+* ℂ ↦ ψ.comp (RingHom.snd E₁ E₂)) '' Φ₂ :=
  (rfl)

/-- An embedding of $`E_1 \times E_2` lies in {lean}`prod Φ₁ Φ₂` exactly when it is
$`\varphi_1 \circ \operatorname{fst}` with $`\varphi_1 \in \Phi_1` or
$`\varphi_2 \circ \operatorname{snd}` with $`\varphi_2 \in \Phi_2`. -/
theorem mem_prod_iff {Φ₁ : CMType E₁} {Φ₂ : CMType E₂} {φ : E₁ × E₂ →+* ℂ} :
    φ ∈ prod Φ₁ Φ₂ ↔ (∃ φ₁ ∈ Φ₁, φ₁.comp (RingHom.fst E₁ E₂) = φ) ∨
      ∃ φ₂ ∈ Φ₂, φ₂.comp (RingHom.snd E₁ E₂) = φ := by
  rw [← SetLike.mem_coe, coe_prod]
  simp only [Set.mem_union, Set.mem_image, SetLike.mem_coe]

@[simp]
theorem comp_fst_mem_prod {Φ₁ : CMType E₁} {Φ₂ : CMType E₂} {ψ : E₁ →+* ℂ} :
    ψ.comp (RingHom.fst E₁ E₂) ∈ prod Φ₁ Φ₂ ↔ ψ ∈ Φ₁ := by
  rw [← SetLike.mem_coe, coe_prod, RingHom.comp_fst_mem_union_iff, SetLike.mem_coe]

@[simp]
theorem comp_snd_mem_prod {Φ₁ : CMType E₁} {Φ₂ : CMType E₂} {ψ : E₂ →+* ℂ} :
    ψ.comp (RingHom.snd E₁ E₂) ∈ prod Φ₁ Φ₂ ↔ ψ ∈ Φ₂ := by
  rw [← SetLike.mem_coe, coe_prod, RingHom.comp_snd_mem_union_iff, SetLike.mem_coe]

/-- The conjugate of a product type is the product of the conjugates. -/
@[simp]
theorem star_prod (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) :
    star (prod Φ₁ Φ₂) = prod (star Φ₁) (star Φ₂) := by
  ext φ
  rcases φ.exists_eq_comp_fst_or_snd with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;> simp

/-- Restricting {lean}`prod Φ₁ Φ₂` to the first factor gives {lean}`Φ₁`. -/
@[simp]
theorem induced_fst_prod (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) :
    (prod Φ₁ Φ₂).induced (RingHom.fst E₁ E₂) = Φ₁ := by
  ext; simp

/-- Restricting {lean}`prod Φ₁ Φ₂` to the second factor gives {lean}`Φ₂`. -/
@[simp]
theorem induced_snd_prod (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) :
    (prod Φ₁ Φ₂).induced (RingHom.snd E₁ E₂) = Φ₂ := by
  ext; simp

/-- Every CM type on $`E_1 \times E_2` is the product of its restrictions to the two factors. -/
@[simp]
theorem prod_induced_fst_induced_snd (Φ : CMType (E₁ × E₂)) :
    prod (Φ.induced (RingHom.fst E₁ E₂)) (Φ.induced (RingHom.snd E₁ E₂)) = Φ := by
  ext φ
  rcases φ.exists_eq_comp_fst_or_snd with ⟨ψ, rfl⟩ | ⟨ψ, rfl⟩ <;> simp

/-- *CM types on $`E_1 \times E_2` are pairs of CM types*, by restriction to the two factors. -/
def prodEquiv : CMType (E₁ × E₂) ≃ CMType E₁ × CMType E₂ where
  toFun Φ := (Φ.induced (RingHom.fst E₁ E₂), Φ.induced (RingHom.snd E₁ E₂))
  invFun Φ := prod Φ.1 Φ.2
  left_inv := prod_induced_fst_induced_snd
  right_inv Φ := by simp

@[simp]
theorem prodEquiv_apply (Φ : CMType (E₁ × E₂)) :
    prodEquiv Φ = (Φ.induced (RingHom.fst E₁ E₂), Φ.induced (RingHom.snd E₁ E₂)) :=
  (rfl)

@[simp]
theorem prodEquiv_symm_apply (Φ : CMType E₁ × CMType E₂) :
    (prodEquiv (E₁ := E₁) (E₂ := E₂)).symm Φ = prod Φ.1 Φ.2 :=
  (rfl)

/-- *The product type has $`|\Phi_1| + |\Phi_2|` elements.* -/
theorem natCard_prod [Finite (E₁ →+* ℂ)] [Finite (E₂ →+* ℂ)] (Φ₁ : CMType E₁)
    (Φ₂ : CMType E₂) : Nat.card (prod Φ₁ Φ₂) = Nat.card Φ₁ + Nat.card Φ₂ := by
  simp only [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, coe_prod]
  rw [Set.ncard_union_eq (RingHom.disjoint_image_comp_fst_image_comp_snd _ _) (Set.toFinite _)
    (Set.toFinite _)]
  simp [Set.ncard_image_of_injective _ RingHom.comp_fst_injective,
    Set.ncard_image_of_injective _ RingHom.comp_snd_injective]

/-- *A CM type on a product of two number fields has half of the total degree many elements.* -/
theorem two_mul_natCard_eq_finrank_add_finrank {K₁ K₂ : Type*} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] (Φ : CMType (K₁ × K₂)) :
    2 * Nat.card Φ = Module.finrank ℚ K₁ + Module.finrank ℚ K₂ := by
  rw [← prod_induced_fst_induced_snd Φ, natCard_prod, mul_add, two_mul_card_eq_finrank,
    two_mul_card_eq_finrank]

/-! ### Type trace and reflex field -/

variable [Finite (E₁ →+* ℂ)] [Finite (E₂ →+* ℂ)]

/-- The type trace of {lean}`prod Φ₁ Φ₂` at $`(a, b)` is
$`\operatorname{typeTrace}_{\Phi_1}(a) + \operatorname{typeTrace}_{\Phi_2}(b)`. -/
@[simp]
theorem typeTrace_prod (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) (a : E₁) (b : E₂) :
    (prod Φ₁ Φ₂).typeTrace (a, b) = Φ₁.typeTrace a + Φ₂.typeTrace b := by
  have hdisj :=
    RingHom.disjoint_image_comp_fst_image_comp_snd (E₁ := E₁) (E₂ := E₂) (K := ℂ) Φ₁ Φ₂
  rw [typeTrace_apply, coe_prod, finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _),
    finsum_mem_image RingHom.comp_fst_injective.injOn,
    finsum_mem_image RingHom.comp_snd_injective.injOn]
  simp [typeTrace_apply]

/-- *The reflex field of a product is the compositum of the reflex fields.* -/
@[simp]
theorem reflexField_prod (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) :
    (prod Φ₁ Φ₂).reflexField = Φ₁.reflexField ⊔ Φ₂.reflexField := by
  refine le_antisymm (reflexField_le_iff.mpr fun ⟨a, b⟩ ↦ ?_) (sup_le ?_ ?_)
  · rw [typeTrace_prod]
    exact add_mem (le_sup_left (a := Φ₁.reflexField) (typeTrace_mem_reflexField Φ₁ a))
      (le_sup_right (a := Φ₁.reflexField) (typeTrace_mem_reflexField Φ₂ b))
  · refine reflexField_le_iff.mpr fun a ↦ ?_
    simpa using typeTrace_mem_reflexField (prod Φ₁ Φ₂) (a, 0)
  · refine reflexField_le_iff.mpr fun b ↦ ?_
    simpa using typeTrace_mem_reflexField (prod Φ₁ Φ₂) (0, b)

/-- The reflex field of {lean}`Φ₁` is contained in the reflex field of {lean}`prod Φ₁ Φ₂`. -/
theorem reflexField_le_reflexField_prod_left (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) :
    Φ₁.reflexField ≤ (prod Φ₁ Φ₂).reflexField :=
  (reflexField_prod Φ₁ Φ₂).symm ▸ le_sup_left

/-- The reflex field of {lean}`Φ₂` is contained in the reflex field of {lean}`prod Φ₁ Φ₂`. -/
theorem reflexField_le_reflexField_prod_right (Φ₁ : CMType E₁) (Φ₂ : CMType E₂) :
    Φ₂.reflexField ≤ (prod Φ₁ Φ₂).reflexField :=
  (reflexField_prod Φ₁ Φ₂).symm ▸ le_sup_right

end TauCeti.CMType
