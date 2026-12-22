/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Monomials with integral exponents

For a family $`x : \iota \to G` and exponents $`\gamma`, a finitely supported function from $`\iota`
to $`\mathbb{N}`, the monomial $`\prod_i x_i ^ {\gamma_i}` may also be formed with the exponents
$`\gamma` cast to integers. This file records that the two agree, and that, when every $`x_i` is
nonzero in a commutative group with zero, the monomial with integral exponents $`\alpha - \beta`
times the monomial with exponents $`\beta` is the monomial with exponents $`\alpha`.

## Main results

* {forward}`Finsupp.prod_mapRange_natCast_zpow`: casting natural exponents to integers does not
  change the monomial.
* {forward}`Finsupp.prod_zpow_sub_mul_prod_pow`: $`x^{\alpha - \beta} \cdot x^{\beta} = x^{\alpha}`
  for monomials in nonzero elements of a commutative group with zero.
-/

public section

namespace Finsupp

variable {ι : Type*}

/-- Casting natural exponents to integers does not change a monomial: the product of $`x i^k` over
{lean}`γ` with the exponents cast to $`\mathbb{Z}` is the product over {lean}`γ` with natural
exponents. -/
@[simp]
theorem prod_mapRange_natCast_zpow {G : Type*} [DivisionCommMonoid G] (γ : ι →₀ ℕ) (x : ι → G) :
    ((γ.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero).prod fun i k ↦ x i ^ k) =
      γ.prod fun i k ↦ x i ^ k := by
  rw [prod_mapRange_index fun _ ↦ zpow_zero _]
  simp

/-- In a commutative group with zero, the monomial with integral exponents $`\alpha - \beta` times
the monomial with exponents {lean}`β` is the monomial with exponents {lean}`α`, when every $`x(i)`
is nonzero. -/
theorem prod_zpow_sub_mul_prod_pow {G₀ : Type*} [CommGroupWithZero G₀] {x : ι → G₀}
    (hx : ∀ i, x i ≠ 0) (α β : ι →₀ ℕ) :
    ((α.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero - β.mapRange Nat.cast Nat.cast_zero).prod
      fun i k ↦ x i ^ k) * (β.prod fun i k ↦ x i ^ k) = α.prod fun i k ↦ x i ^ k := by
  rw [← prod_mapRange_natCast_zpow β, ← prod_add_index' (fun _ ↦ zpow_zero _)
    (fun i _ _ ↦ zpow_add₀ (hx i) _ _), sub_add_cancel, prod_mapRange_natCast_zpow]

end Finsupp
