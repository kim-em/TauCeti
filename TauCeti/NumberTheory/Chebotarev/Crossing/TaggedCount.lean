/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements with a prescribed divisibility condition on their order

In the cyclic auxiliary group used by the Chebotarev crossing, the useful tags are the elements
whose order is divisible by the order of the chosen Frobenius element. This file gives that finite
carrier together with its membership and divisibility API.

## Main definitions

* {forward}`TauCeti.NumberField.Chebotarev.taggedElements`: elements whose order is divisible by a
  given natural number.

## Main results

* {forward}`TauCeti.NumberField.Chebotarev.mem_taggedElements_iff`: the defining membership
  condition.
* {forward}`TauCeti.NumberField.Chebotarev.taggedElements_subset_of_dvd`: divisibility makes the tag
  carrier shrink.
* {forward}`TauCeti.NumberField.Chebotarev.card_taggedElements_eq_sum_totient`: the exact cyclic
  count, expressed as a sum of Euler totients over the allowed orders.
* {forward}`TauCeti.NumberField.Chebotarev.card_taggedElements_cyclic`: the exact count as $`\#H`
  times an Euler product over the primes of $`f`, over $`\mathbb{R}`.
* {forward}`TauCeti.NumberField.Chebotarev.le_card_taggedElements_cyclic`: a uniform lower bound for
  that count, over $`\mathbb{R}`.

## References

The crossing construction follows R. Sharifi, _Algebraic Number Theory_, Theorem 7.2.2.
-/

public section

open scoped BigOperators

namespace TauCeti.NumberField.Chebotarev

open Finset Nat

/-- The elements of a finite group whose order is divisible by {lean}`f`.

The carrier is deliberately a {name}`Finset`, so the tags can be indexed by their order. -/
noncomputable def taggedElements {H : Type*} [Group H] [Fintype H] (f : ℕ) : Finset H :=
  Finset.univ.filter fun τ ↦ f ∣ orderOf τ

/-- Membership in {name}`taggedElements`, unfolded to the order divisibility condition. -/
@[simp]
theorem mem_taggedElements_iff {H : Type*} [Group H] [Fintype H] {f : ℕ} {τ : H} :
    τ ∈ taggedElements f ↔ f ∣ orderOf τ := by
  simp [taggedElements]

/-- A stronger divisibility requirement gives a smaller tagged carrier. -/
theorem taggedElements_subset_of_dvd {H : Type*} [Group H] [Fintype H] {f g : ℕ} (hfg : f ∣ g) :
    taggedElements (H := H) g ⊆ taggedElements (H := H) f := by
  unfold taggedElements
  exact Finset.monotone_filter_right Finset.univ fun _ _ h => hfg.trans h

/-- Every element is tagged for the vacuous order condition $`f = 1`. -/
@[simp]
theorem taggedElements_one {H : Type*} [Group H] [Fintype H] :
    taggedElements (H := H) 1 = Finset.univ := by
  ext τ
  simp [taggedElements]

/-- In a finite cyclic group, count the tagged elements by their exact orders. -/
theorem card_taggedElements_eq_sum_totient {H : Type*} [Group H] [Fintype H] [IsCyclic H]
    (f : ℕ) :
    (taggedElements (H := H) f).card =
      ∑ d ∈ (Fintype.card H).divisors.filter (f ∣ ·), Nat.totient d := by
  unfold taggedElements
  exact IsCyclic.card_filter_dvd_orderOf_eq_sum_totient f

/-- *The exact tagged count in a cyclic group.* When {lean}`f` divides the order of {lean}`H`, the
number of elements whose order is divisible by {lean}`f` is {forward_lean}`#H` times a product over
the primes dividing {lean}`f`.

This restates {name}`IsCyclic.card_filter_dvd_orderOf_eq_mul_prod_primeFactors` for the
{name}`taggedElements` carrier and over $`\mathbb{R}`. No positivity hypothesis on {lean}`f` is
needed: {lean}`f` divides {lean}`Nat.card H`, which is nonzero, so {lean}`f` is nonzero already. -/
theorem card_taggedElements_cyclic {H : Type*} [Group H] [Fintype H] [IsCyclic H] (f : ℕ)
    (hf : f ∣ Nat.card H) :
    ((taggedElements (H := H) f).card : ℝ) =
      (Nat.card H : ℝ) * ∏ p ∈ f.primeFactors,
        (1 - (p : ℝ) ^ (-(((Nat.card H).factorization p - f.factorization p + 1 : ℕ) : ℤ))) := by
  unfold taggedElements
  rw [Nat.card_eq_fintype_card] at hf ⊢
  have hQ := (Rat.cast_inj (α := ℝ)).mpr
    (IsCyclic.card_filter_dvd_orderOf_eq_mul_prod_primeFactors hf)
  push_cast at hQ
  refine hQ.trans (congrArg _ (Finset.prod_congr rfl fun p _ ↦ ?_))
  rw [← inv_zpow', zpow_natCast, inv_pow]

/-- *The tagged elements of a cyclic group make up at least a fixed proportion of it.* When $`f^r`
divides the order of {lean}`H`, at least {lean}`(1 - (2 : ℝ) ^ (-(r : ℤ))) ^ #f.primeFactors` of the
elements of {lean}`H` have order divisible by {lean}`f`. The exact proportion is
{name}`card_taggedElements_cyclic`.

This restates {name}`IsCyclic.le_card_filter_dvd_orderOf` for the {name}`taggedElements` carrier and
over $`\mathbb{R}`, which is where the density statements consuming it live. No positivity
hypothesis on {lean}`f` is needed: $`f^r` divides {lean}`Nat.card H`, which is nonzero, so {lean}`f`
is nonzero already. -/
theorem le_card_taggedElements_cyclic {H : Type*} [Group H] [Fintype H] [IsCyclic H] (f r : ℕ)
    (hrpos : 0 < r) (hf : f ^ r ∣ Nat.card H) :
    (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ f.primeFactors.card * (Nat.card H : ℝ) ≤
      ((taggedElements (H := H) f).card : ℝ) := by
  unfold taggedElements
  rw [Nat.card_eq_fintype_card] at hf ⊢
  have hR := (Rat.cast_le (K := ℝ)).mpr (IsCyclic.le_card_filter_dvd_orderOf hrpos hf)
  push_cast at hR
  rwa [← inv_zpow', zpow_natCast]

end TauCeti.NumberField.Chebotarev
