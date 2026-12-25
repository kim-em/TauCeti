/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.Data.Finset.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate inclusions of a product over a disjoint union

A product $`\Pi_k A k` over a disjoint union $`S \oplus T` is the product
$`(\Pi_s A(\operatorname{inl}(s))) \times (\Pi_t A(\operatorname{inr}(t)))`
({name}`LinearEquiv.sumPiEquivProdPi`). Under this identification the inclusion of the coordinate
$`A(\operatorname{inl}(s))` of $`\Pi_k A k` is the inclusion of the coordinate $`s` of the first
factor, followed by the inclusion of the first factor of the product, and similarly for
{name}`Sum.inr`. In the non-dependent case, the identification
{name}`LinearEquiv.sumArrowLequivProdArrow` of $`S \oplus T \to M` with
$`(S \to M) \times (T \to M)` sends {forward_lean}`Sum.elim f g` to $`(f, g)`.

The finite-set analogue is {forward}`LinearEquiv.piFinsetSum`: a product over a finite set $`s` of
indices in $`S \oplus T` is the product of the products over its sets of left and right indices.

## Main definitions

* {forward}`LinearEquiv.piFinsetSum`: the splitting
  $`\Pi_{k \in s} A(k) \simeq (\Pi_{s \in l} A(\operatorname{inl}(s))) \times (\Pi_{t \in r} A(\operatorname{inr}(t)))`
  for a finite $`s \subseteq S \oplus T` with left indices $`l` and right indices $`r`.

## Main results

* {forward}`LinearEquiv.sumPiEquivProdPi_symm_comp_inl_comp_single`,
  {forward}`LinearEquiv.sumPiEquivProdPi_symm_comp_inr_comp_single`: the coordinate inclusions of
  $`\Pi_k A k` through the two factors of the product.
* {forward}`LinearEquiv.sumArrowLequivProdArrow_apply_sumElim`,
  {forward}`LinearEquiv.sumArrowLequivProdArrow_symm_apply`:
  {name}`LinearEquiv.sumArrowLequivProdArrow` and its inverse in terms of {name}`Sum.elim`.
-/

public section

namespace LinearEquiv

variable (R : Type*) [Semiring R] {S T : Type*} [DecidableEq S] [DecidableEq T]
  (A : S ⊕ T → Type*) [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]

/-- The inclusion of the coordinate {lean}`s` of $`\Pi_s A(\operatorname{inl}(s))`, followed by the
inclusion of the first factor of
$`(\Pi_s A(\operatorname{inl}(s))) \times (\Pi_t A(\operatorname{inr}(t))) \simeq \Pi_k A(k)`, is
the inclusion of the coordinate {lean}`(Sum.inl s : S ⊕ T)` of $`\Pi_k A k`. -/
@[simp]
theorem sumPiEquivProdPi_symm_comp_inl_comp_single (s : S) :
    (sumPiEquivProdPi R S T A).symm.toLinearMap ∘ₗ
        LinearMap.inl R _ _ ∘ₗ LinearMap.single R (fun s ↦ A (.inl s)) s =
      LinearMap.single R A (.inl s) := by
  ext x (s' | t)
  · obtain rfl | h := eq_or_ne s' s
    · simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inl_injective.ne h)]
  · simp

/-- The inclusion of the coordinate {lean}`t` of $`\Pi_t A(\operatorname{inr}(t))`, followed by the
inclusion of the second factor of
$`(\Pi_s A(\operatorname{inl}(s))) \times (\Pi_t A(\operatorname{inr}(t))) \simeq \Pi_k A(k)`, is
the inclusion of the coordinate {lean}`(Sum.inr t : S ⊕ T)` of $`\Pi_k A k`. -/
@[simp]
theorem sumPiEquivProdPi_symm_comp_inr_comp_single (t : T) :
    (sumPiEquivProdPi R S T A).symm.toLinearMap ∘ₗ
        LinearMap.inr R _ _ ∘ₗ LinearMap.single R (fun t ↦ A (.inr t)) t =
      LinearMap.single R A (.inr t) := by
  ext x (s | t')
  · simp
  · obtain rfl | h := eq_or_ne t' t
    · simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Sum.inr_injective.ne h)]

end LinearEquiv

namespace LinearEquiv

variable {R : Type*} [Semiring R] {S T M : Type*} [AddCommMonoid M] [Module R M]

/-- The identification of $`S \oplus T \to M` with $`(S \to M) \times (T \to M)` sends
{lean}`Sum.elim f g` to $`(f, g)`. -/
@[simp]
theorem sumArrowLequivProdArrow_apply_sumElim (f : S → M) (g : T → M) :
    sumArrowLequivProdArrow S T R M (Sum.elim f g) = (f, g) := by
  ext <;> simp

/-- The inverse of the identification of $`S \oplus T \to M` with $`(S \to M) \times (T \to M)`
sends $`(f, g)` to {lean}`Sum.elim f g`. -/
@[simp]
theorem sumArrowLequivProdArrow_symm_apply (f : S → M) (g : T → M) :
    (sumArrowLequivProdArrow S T R M).symm (f, g) = Sum.elim f g := by
  ext (s | t) <;> simp

end LinearEquiv

namespace LinearEquiv

variable (R : Type*) [Semiring R] {S T : Type*} (A : S ⊕ T → Type*) [∀ k, AddCommMonoid (A k)]
  [∀ k, Module R (A k)] (s : Finset (S ⊕ T)) (l : Finset S) (r : Finset T)

/-- A product of modules over a finite set {lean}`s` of indices in $`S \oplus T` is the product of
the products over its sets {lean}`l` and {lean}`r` of left and right indices, such as
{lean}`s.toLeft` and {lean}`s.toRight`. This is {name}`Equiv.piFinsetSum` as a linear equivalence,
the finite-set analogue of {name}`LinearEquiv.sumPiEquivProdPi`. The membership conditions are
discharged by {tactic}`simp` when omitted. -/
def piFinsetSum (hl : ∀ a, .inl a ∈ s ↔ a ∈ l := by simp)
    (hr : ∀ b, .inr b ∈ s ↔ b ∈ r := by simp) :
    (∀ k : s, A k) ≃ₗ[R] (∀ a : l, A (.inl a)) × ∀ b : r, A (.inr b) where
  __ := Equiv.piFinsetSum A s l r hl hr
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

variable (hl : ∀ a, .inl a ∈ s ↔ a ∈ l) (hr : ∀ b, .inr b ∈ s ↔ b ∈ r)

/-- {name}`LinearEquiv.piFinsetSum` acts as {name}`Equiv.piFinsetSum`. -/
@[simp]
theorem coe_piFinsetSum : ⇑(piFinsetSum R A s l r hl hr) = Equiv.piFinsetSum A s l r hl hr :=
  (rfl)

/-- The inverse of {name}`LinearEquiv.piFinsetSum` acts as the inverse of {name}`Equiv.piFinsetSum`.
-/
@[simp]
theorem coe_piFinsetSum_symm :
    ⇑(piFinsetSum R A s l r hl hr).symm = (Equiv.piFinsetSum A s l r hl hr).symm :=
  (rfl)

end LinearEquiv
