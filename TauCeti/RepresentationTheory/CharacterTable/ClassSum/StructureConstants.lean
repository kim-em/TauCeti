/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Structure constants of the class algebra

For conjugacy classes $`C_i`, $`C_j`, and $`C_k` of a finite group, the structure constant
$`\operatorname{structureConstant}(C_i, C_j, C_k)` counts factorizations $`x \cdot y = g`, where
$`x \in C_i`, $`y \in C_j`, and $`g` is any representative of $`C_k`. Conjugating both factors
proves that this count is independent of the representative.

These natural numbers are the coefficients for multiplication in the class-sum basis of the center
of the group algebra. They are the integral input to the Dixon--Schneider character-table algorithm.
The class of $`1` is a unit for them ({forward}`TauCeti.structureConstant_mk_one_right`), since its
class sum is the unit of the group algebra.
-/

public section

namespace TauCeti

open scoped BigOperators

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The type of factorizations of {lean}`g` with first factor in {lean}`Cᵢ` and second factor in
{lean}`Cⱼ`. -/
private def StructureConstantFiber (Cᵢ Cⱼ : ConjClasses G) (g : G) :=
  {p : Cᵢ.carrier × Cⱼ.carrier // (p.1.val : G) * p.2.val = g}

private instance (Cᵢ Cⱼ : ConjClasses G) (g : G) :
    Fintype (StructureConstantFiber Cᵢ Cⱼ g) :=
  by
    unfold StructureConstantFiber
    infer_instance

private def structureConstantFiberEquiv (Cᵢ Cⱼ : ConjClasses G) {g h : G}
    (s : G) (hs : s * g * s⁻¹ = h) :
    StructureConstantFiber Cᵢ Cⱼ g ≃ StructureConstantFiber Cᵢ Cⱼ h where
  toFun p := ⟨
    (conjugateCarrierEquiv s Cᵢ p.val.1, conjugateCarrierEquiv s Cⱼ p.val.2),
    by simpa [conj_mul, p.property] using hs⟩
  invFun p := ⟨
    (conjugateCarrierEquiv s⁻¹ Cᵢ p.val.1, conjugateCarrierEquiv s⁻¹ Cⱼ p.val.2),
    by
      rw [conjugateCarrierEquiv_apply, conjugateCarrierEquiv_apply, conj_mul, p.property, ← hs]
      simp [mul_assoc]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [conjugateCarrierEquiv_apply, mul_assoc]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [conjugateCarrierEquiv_apply, mul_assoc]

/-- The number of factorizations $`x \cdot y = g`, for $`x \in C_i`, $`y \in C_j`, and any
representative $`g` of {lean}`Cₖ`. This is independent of the representative by simultaneous
conjugation. -/
def structureConstant (Cᵢ Cⱼ Cₖ : ConjClasses G) : ℕ :=
  Quotient.liftOn Cₖ
    (fun g => Fintype.card (StructureConstantFiber Cᵢ Cⱼ g))
    fun g h hgh => by
      obtain ⟨s, hs⟩ := isConj_iff.mp hgh
      exact Fintype.card_congr (structureConstantFiberEquiv Cᵢ Cⱼ s hs)

/-- The structure constant at the conjugacy class of {lean}`g` counts the corresponding
factorizations of {lean}`g`. -/
@[simp] theorem structureConstant_mk (Cᵢ Cⱼ : ConjClasses G) (g : G) :
    structureConstant Cᵢ Cⱼ (ConjClasses.mk g) =
      ((Finset.univ ×ˢ Finset.univ).filter
        fun p : Cᵢ.carrier × Cⱼ.carrier => (p.1.val : G) * p.2.val = g).card := by
  calc
    structureConstant Cᵢ Cⱼ (ConjClasses.mk g) =
        Fintype.card {p : Cᵢ.carrier × Cⱼ.carrier //
          (p.1.val : G) * p.2.val = g} := rfl
    _ = _ := Fintype.card_of_subtype _ (by simp)

/-- Multiplication of class sums is governed by the structure constants. -/
theorem classSum_mul (k : Type*) [Semiring k] (Cᵢ Cⱼ : ConjClasses G) :
    classSum k Cᵢ * classSum k Cⱼ =
      ∑ Cₖ : ConjClasses G, (structureConstant Cᵢ Cⱼ Cₖ : k) • classSum k Cₖ := by
  ext g
  rw [classSum_eq_sum, classSum_eq_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [classSum_coeff, MonoidAlgebra.coeff_sum, sum_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single (ConjClasses.mk g)]
  · rw [ite_eq_left rfl, mul_one, structureConstant_mk]
    simpa only [Finset.sum_product, @eq_comm _ g] using
      (Finset.sum_boole (R := k)
        (fun p : Cᵢ.carrier × Cⱼ.carrier => (p.1.val : G) * p.2.val = g)
        (Finset.univ ×ˢ Finset.univ))
  · intro Cₖ _ hCₖ
    rw [ite_eq_right hCₖ.symm, mul_zero]
  · simp

/-- *The coordinate identity*: multiplication of class sums inside the centre of the group
algebra expands in the class-sum basis with the structure constants as coefficients. This is
{name}`TauCeti.classSum_mul` read in the centre, where the class sums are a basis. -/
theorem classSumCenter_mul (k : Type*) [CommSemiring k] (Cᵢ Cⱼ : ConjClasses G) :
    classSumCenter (k := k) Cᵢ * classSumCenter Cⱼ =
      ∑ Cₖ : ConjClasses G, (structureConstant Cᵢ Cⱼ Cₖ : k) • classSumCenter Cₖ := by
  refine Subtype.ext ?_
  push_cast [classSumCenter_coe]
  exact classSum_mul k Cᵢ Cⱼ

/-- The coefficient of {lean}`g` in a product of two class sums is the structure constant at the
conjugacy class of {lean}`g`. This is the pointwise form of {name}`TauCeti.classSum_mul`. -/
theorem coeff_classSum_mul (k : Type*) [Semiring k] (Cᵢ Cⱼ : ConjClasses G) (g : G) :
    (classSum k Cᵢ * classSum k Cⱼ).coeff g = (structureConstant Cᵢ Cⱼ (ConjClasses.mk g) : k) := by
  rw [classSum_mul]
  simp only [MonoidAlgebra.coeff_sum, sum_apply, MonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, classSum_coeff]
  rw [Finset.sum_eq_single (ConjClasses.mk g)]
  · rw [ite_eq_left rfl, mul_one]
  · intro Cₖ _ hCₖ
    rw [ite_eq_right hCₖ.symm, mul_zero]
  · simp

/-- *The structure constants are symmetric in their two class arguments*, because the two class
sums commute in the group algebra. -/
theorem structureConstant_comm (Cᵢ Cⱼ Cₖ : ConjClasses G) :
    structureConstant Cᵢ Cⱼ Cₖ = structureConstant Cⱼ Cᵢ Cₖ := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep Cₖ
  have hcomm : classSum ℤ Cᵢ * classSum ℤ Cⱼ = classSum ℤ Cⱼ * classSum ℤ Cᵢ :=
    Subalgebra.mem_center_iff.mp (classSum_mem_center ℤ Cⱼ) _
  have h := congrArg (fun a : MonoidAlgebra ℤ G => a.coeff g) hcomm
  simp only [coeff_classSum_mul] at h
  exact_mod_cast h

/-- *The class of $`1` is a unit for the structure constants*: because
$`K_{C_i} \cdot K_{[1]} = K_{C_i}`, the constant $`a_{i,[1],k}` is $`1` when $`C_k = C_i` and $`0`
otherwise. -/
@[simp]
theorem structureConstant_mk_one_right (Cᵢ Cₖ : ConjClasses G) :
    structureConstant Cᵢ (ConjClasses.mk (1 : G)) Cₖ = if Cₖ = Cᵢ then 1 else 0 := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep Cₖ
  have h := coeff_classSum_mul ℕ Cᵢ (ConjClasses.mk (1 : G)) g
  rw [classSum_mk_one, mul_one, classSum_coeff] at h
  simpa using h.symm

/-- The symmetric companion of {name}`TauCeti.structureConstant_mk_one_right`. -/
@[simp]
theorem structureConstant_mk_one_left (Cⱼ Cₖ : ConjClasses G) :
    structureConstant (ConjClasses.mk (1 : G)) Cⱼ Cₖ = if Cₖ = Cⱼ then 1 else 0 := by
  rw [structureConstant_comm, structureConstant_mk_one_right]

/-- *The structure constant at the class of {lean}`g`, as a count of pairs of group elements*: the
pairs $`(x, y)` in $`G \times G` with $`x` in {lean}`Cᵢ`, $`y` in {lean}`Cⱼ` and $`x \cdot y = g`.
This is {name}`TauCeti.structureConstant_mk` with the membership in the two class carriers turned
into conditions on a pair of group elements, so that it can be compared with, or computed alongside,
other counts indexed by {lean}`G`. -/
theorem structureConstant_mk_eq_card_filter (Cᵢ Cⱼ : ConjClasses G) (g : G) :
    structureConstant Cᵢ Cⱼ (ConjClasses.mk g) =
      {q ∈ (Finset.univ : Finset (G × G)) |
        ConjClasses.mk q.1 = Cᵢ ∧ ConjClasses.mk q.2 = Cⱼ ∧ q.1 * q.2 = g}.card := by
  rw [structureConstant_mk]
  refine Finset.card_bij (fun p _ => ((p.1 : G), (p.2 : G))) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ConjClasses.mem_carrier_iff_mk_eq.1 x.property, ConjClasses.mem_carrier_iff_mk_eq.1
          y.property, hp.2⟩
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · rintro ⟨x, y⟩ hq
    rw [Finset.mem_filter] at hq
    exact ⟨(⟨x, ConjClasses.mem_carrier_iff_mk_eq.2 hq.2.1⟩,
        ⟨y, ConjClasses.mem_carrier_iff_mk_eq.2 hq.2.2.1⟩),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        hq.2.2.2⟩, rfl⟩

end TauCeti
