/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic identities for finite expectations

Lightweight algebraic identities for {name}`Finset.expect` ($`\mathbb{E}`), with no dependence on
order theory, the real numbers, or completeness:

* {forward}`TauCeti.expect_mul_eq_one_sub_two_mul_dens_ne`: the correlation of two sign-valued
  functions in a field of characteristic zero is one minus twice their disagreement density.
* {forward}`Finset.prod_expect` and {forward}`TauCeti.prod_expect`: a product of finite expectations
  equals the expectation of the products over choice functions (the normalized forms of Mathlib's
  {name}`Finset.prod_sum` and {name}`Fintype.prod_sum`).
* {forward}`TauCeti.expect_prod_type`: the expectation over $`\alpha \times \beta` is the iterated
  expectation.
* {forward}`TauCeti.expect_eq_expect_expect_funSplitAt`: the expectation over functions
  $`\alpha \to \beta` is the iterated expectation over the restrictions to
  {forward_lean}`{j // j ≠ i}` and the values at $`i`.
* {forward}`TauCeti.expect_apply`: pointwise evaluation commutes with {name}`Finset.expect` for
  arbitrary $`\mathbb{Q}\ge0`-module-valued functions (generalizing Mathlib's
  {name}`Finset.expect_apply`, which requires a {name}`CommSemiring`).

Preorder bounds for {name}`Finset.expect` live in
{module -checked}`TauCeti.Algebra.Order.BigOperators.Expect`.
-/

public section

open scoped BigOperators

/-- A product of finite expectations over {lean}`s` equals the expectation of the products over
choice functions in {lean}`s.pi t`. This is the normalized form of Mathlib's
{name}`Finset.prod_sum`. -/
theorem Finset.prod_expect {α : Type*} {κ : α → Type*} {N : Type*}
    [DecidableEq α] [CommSemiring N] [Module ℚ≥0 N]
    (s : Finset α) (t : ∀ i, Finset (κ i)) (f : ∀ i, κ i → N) :
    (∏ i ∈ s, 𝔼 j ∈ t i, f i j) =
      𝔼 p ∈ s.pi t, ∏ x ∈ s.attach, f x.val (p x.val x.property) := by
  simp only [Finset.expect, Finset.prod_smul, Finset.prod_sum, Finset.card_pi,
    Nat.cast_prod, Finset.prod_inv_distrib]

namespace TauCeti

/-- The expectation over a product of finite types is the iterated expectation. -/
theorem expect_prod_type {α β N : Type*} [Fintype α] [Fintype β] [AddCommMonoid N]
    [Module ℚ≥0 N] (f : α × β → N) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

/-- The expectation over functions $`\alpha \to \beta` is the iterated expectation over their
restrictions to the points other than {lean}`i` and over their values at {lean}`i`. -/
theorem expect_eq_expect_expect_funSplitAt {α β N : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [AddCommMonoid N] [Module ℚ≥0 N] (i : α) (F : (α → β) → N) :
    𝔼 x, F x = 𝔼 y : {j // j ≠ i} → β, 𝔼 b : β, F ((Equiv.funSplitAt i β).symm (b, y)) := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i β) F (fun z ↦ F ((Equiv.funSplitAt i β).symm z))
    (fun x ↦ congrArg F ((Equiv.funSplitAt i β).symm_apply_apply x).symm), expect_prod_type,
    Finset.expect_comm]

/-- Pointwise evaluation commutes with {name}`Finset.expect` for any family of functions valued in
$`\mathbb{Q}\ge0`-modules. This generalizes Mathlib's {name}`Finset.expect_apply`, which requires a
{name}`CommSemiring` codomain. -/
@[simp]
theorem expect_apply {ι α : Type*} {π : α → Type*}
    [∀ a, AddCommMonoid (π a)] [∀ a, Module ℚ≥0 (π a)]
    {s : Finset ι} (f : ι → ∀ a, π a) (a : α) :
    (𝔼 i ∈ s, f i) a = 𝔼 i ∈ s, f i a :=
  map_expect (LinearMap.proj (R := ℚ≥0) (φ := π) a) f s

/-- A product of finite expectations over finite types equals the expectation of the products over
choice functions. This is the normalized form of Mathlib's {name}`Fintype.prod_sum`. -/
theorem prod_expect {α : Type*} {κ : α → Type*} {N : Type*}
    [Fintype α] [DecidableEq α] [∀ i, Fintype (κ i)] [CommSemiring N] [Module ℚ≥0 N]
    (f : ∀ i, κ i → N) :
    (∏ i, 𝔼 j, f i j) = 𝔼 x : ∀ i, κ i, ∏ i, f i (x i) := by
  simp only [Finset.expect_univ, Finset.prod_smul, Fintype.prod_sum, Fintype.card_pi,
    Nat.cast_prod, Finset.prod_inv_distrib]

open Finset in
/-- The correlation of two sign-valued functions measures their disagreement. -/
theorem expect_mul_eq_one_sub_two_mul_dens_ne {α K : Type*} [Field K] [CharZero K]
    [DecidableEq K] [Fintype α] [Nonempty α] {f g : α → K}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    𝔼 x, f x * g x = 1 - 2 * ({x | f x ≠ g x} : Finset α).dens := by
  set s : Finset α := {x | f x ≠ g x}
  have h (x : α) : f x * g x = 1 - 2 * Set.indicator (s : Set α) 1 x := by
    by_cases he : f x = g x
    · rw [he]
      rcases hg x with b | b <;> simp [s, he, b]
    · have hne : f x * g x = -1 := by
        rcases hf x with a | a <;> rcases hg x with b | b <;> simp_all
      have h₂ : (1 : K) - 2 = -1 := by grind
      simp [s, he, hne, h₂]
  simp_rw [h, expect_sub_distrib, ← mul_expect, Fintype.expect_const, expect_indicator_one]

end TauCeti
