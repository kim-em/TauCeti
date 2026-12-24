/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight
import scripts.DocRoles

set_option doc.verso true

/-!
# Multisets of exponent vectors

Mathlib's {name}`Finsupp.toMultiset` sends an exponent vector $`e : \alpha \to_0 \mathbb{N}` to the
multiset in which each $`a` occurs $`e(a)` times. Its cardinality is the total degree of $`e`. This
file also computes it on exponent vectors built from unit steps {forward_lean}`Finsupp.single a 1`:
adding one unit step conses its index, and a sum of unit steps along a finite family is the multiset
of values of the family. The coefficients of such a sum are the letter counts of the family: the
number of indices at which it takes each value. The letter-count lemmas hold with coefficients in
any additive commutative monoid with one, the count being cast from $`\mathbb{N}`.

## Main results

* {forward}`Finsupp.card_toMultiset_eq_degree`:
  {forward_lean (ns := Finsupp)}`∀ e : α →₀ ℕ, Multiset.card (toMultiset e) = e.degree`.
* {forward}`Finsupp.sum_map_toMultiset`: the sum of mapped multiset entries counts their
  multiplicities.
* {forward}`Finsupp.toMultiset_add_single_one`:
  {forward_lean (ns := Finsupp)}`toMultiset (e + single a 1) = a ::ₘ toMultiset e`.
* {forward}`Finsupp.induction_add_single_one`: induction on exponent vectors by unit steps.
* {forward}`Finsupp.toMultiset_sum_single_one`:
  {forward_lean (ns := Finsupp)}`toMultiset (∑ i ∈ s, single (p i) 1) = s.val.map p`.
* {forward}`Finsupp.finsetSum_single_one_apply`: the coefficient of $`a` in the indicator
  {forward_lean (ns := Finsupp)}`∑ i ∈ s, single i 1` of a finset $`s` is $`1` if $`a \in s` and
  $`0` otherwise.
* {forward}`Finsupp.sum_single_one_injective`: when $`1 \ne 0`, a finset is determined by the sum of
  its unit steps.
* {forward}`Finsupp.sum_single_one_apply`: along a family $`f` on a finset $`s`, the coefficient of
  $`a` in $`\sum_{t \in s} \operatorname{single}(f(t), 1)` is the number of indices $`t \in s` with
  $`f(t) = a`; {forward}`Finsupp.sum_sum_single_one_apply` and
  {forward}`Finsupp.sum_single_one_apply_ne_zero_iff` record that these letter counts sum to $`\#s`
  and, in characteristic zero, are nonzero exactly at the values of $`f` on $`s`.
* {forward}`Finsupp.exists_sum_single_eq_iff`: the letter counts of families indexed by a finite
  type $`\iota` are exactly the exponent vectors of total degree
  {lean}`∀ (ι : Type) [Fintype ι], Fintype.card ι = Fintype.card ι`.
* {forward}`Multiset.toFinsupp_replicate`:
  $`\operatorname{toFinsupp}(\operatorname{replicate}(k, i)) = \operatorname{single}(i, k)`.
* {forward}`Multiset.toFinsupp_prod_ite_eq_one`: weighting single occurrences by $`a` and repeated
  occurrences by zero gives $`a ^ {\operatorname{card}(s)}` for a multiset without duplicates and
  zero otherwise.

The same unit steps summed along a list count the occurrences of each letter; in characteristic
zero these counts determine a constant list.

* {forward}`List.sum_map_single_one_apply`:
  $`\left(\sum_{k \in l} \operatorname{single}(k, 1)\right)(a) = \operatorname{count}(l, a)`.
* {forward}`List.length_eq_degree_of_sum_map_single_one`: a list with sum of unit steps $`\nu` has
  length $`|\nu|`.
* {forward}`List.sum_map_single_one_eq_single_iff`: a list has the letter counts of $`m` copies of
  $`i` exactly when it is $`m` copies of $`i`.
-/

public section

open scoped Finset

namespace Finsupp

/-- The number of letters of the monomial with exponent vector {lean}`d` is its total degree. This
is not a {tactic}`simp` lemma: {name}`Finsupp.card_toMultiset` already rewrites the left-hand side
to {lean}`d.sum fun _ => id`, so tagging it would leave it out of simp-normal form. -/
theorem card_toMultiset_eq_degree {α : Type*} (d : α →₀ ℕ) :
    Multiset.card d.toMultiset = d.degree := by
  rw [card_toMultiset, degree_apply]
  rfl

/-- Summing values over the multiset of a finitely supported multiplicity function weights each
value by its multiplicity. -/
theorem sum_map_toMultiset {α A : Type*} [AddCommMonoid A] (s : α →₀ ℕ) (f : α → A) :
    (s.toMultiset.map f).sum = s.sum (fun a n ↦ n • f a) := by
  rw [toMultiset_apply, multiset_map_sum, multiset_sum_sum]
  simp only [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton,
    Finsupp.sum]

/-- Adding one unit step at {lean}`a` to an exponent vector conses {lean}`a` onto its multiset. -/
theorem toMultiset_add_single_one {α : Type*} (e : α →₀ ℕ) (a : α) :
    toMultiset (e + single a 1) = a ::ₘ toMultiset e := by
  simp [toMultiset_add, add_comm]

/-- Induction on exponent vectors by unit steps: a property of $`0` that is preserved by adding
{forward_lean}`single a 1` for every $`a` holds for every exponent vector. -/
@[elab_as_elim]
theorem induction_add_single_one {α : Type*} {motive : (α →₀ ℕ) → Prop} (e : α →₀ ℕ)
    (zero : motive 0) (add_single_one : ∀ a e, motive e → motive (e + single a 1)) :
    motive e := by
  induction e using Finsupp.induction with
  | zero => exact zero
  | single_add a n e _ _ ih =>
    clear * - ih add_single_one
    induction n with
    | zero => simpa using ih
    | succ n ihn =>
      rw [single_add, add_right_comm]
      exact add_single_one a _ ihn

/-- The multiset of a sum of unit steps along a family {lean}`p` indexed by a finset {lean}`s` is
the multiset of the values of {lean}`p` on {lean}`s`. -/
theorem toMultiset_sum_single_one {α ι : Type*} (s : Finset ι) (p : ι → α) :
    toMultiset (∑ i ∈ s, single (p i) 1) = s.val.map p := by
  simpa [toMultiset_sum, one_nsmul, Finset.sum_map_val] using
    Multiset.sum_map_singleton (s.val.map p)

/-- The coefficients of the indicator {lean}`∑ i ∈ s, single i 1` of a finset {lean}`s`: the
coefficient of {lean}`a` is $`1` if $`a \in s` and $`0` otherwise. -/
theorem finsetSum_single_one_apply {α R : Type*} [AddCommMonoidWithOne R] [DecidableEq α]
    (s : Finset α) (a : α) :
    (∑ i ∈ s, single i (1 : R)) a = if a ∈ s then 1 else 0 := by
  simp [single_apply]

/-- When $`1 \ne 0` in the coefficients, a finite set is determined by the sum of the unit steps at
its elements, its indicator; over $`\mathbb{N}` this is the exponent vector of its squarefree
monomial. -/
theorem sum_single_one_injective {ι R : Type*} [AddCommMonoidWithOne R] [NeZero (1 : R)] :
    Function.Injective fun s : Finset ι ↦ ∑ i ∈ s, single i (1 : R) := fun s t h ↦ by
  classical
  ext i
  have hi := congr($h i)
  simp only [finsetSum_single_one_apply] at hi
  split_ifs at hi <;> simp_all

/-- The letter counts of a family: the coefficient of {lean}`a` in {lean}`∑ t ∈ s, single (f t) 1`
is the number of indices $`t \in s` with $`f(t) = a`. -/
theorem sum_single_one_apply {α ι R : Type*} [AddCommMonoidWithOne R] [DecidableEq α]
    (s : Finset ι) (f : ι → α) (a : α) :
    (∑ t ∈ s, single (f t) (1 : R)) a = #{t ∈ s | f t = a} := by
  simp [single_apply, eq_comm]

/-- The letter counts of a family with values in {lean}`F` on {lean}`s` sum, over {lean}`F`, to the
number of indices in {lean}`s`. -/
theorem sum_sum_single_one_apply {α ι R : Type*} [AddCommMonoidWithOne R] {s : Finset ι}
    {f : ι → α} {F : Finset α} (hf : ∀ t ∈ s, f t ∈ F) :
    ∑ a ∈ F, (∑ t ∈ s, single (f t) (1 : R)) a = #s := by
  classical
  simp only [sum_single_one_apply, ← Nat.cast_sum]
  exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise hf).symm

/-- In characteristic zero, a value is taken by a family on {lean}`s` exactly when its letter count
is nonzero. -/
theorem sum_single_one_apply_ne_zero_iff {α ι R : Type*} [AddCommMonoidWithOne R] [CharZero R]
    {s : Finset ι} {f : ι → α} {a : α} :
    (∑ t ∈ s, single (f t) (1 : R)) a ≠ 0 ↔ ∃ t ∈ s, f t = a := by
  classical
  rw [sum_single_one_apply]
  simp

/-- The letter counts of families indexed by a finite type {lean}`ι` are exactly the exponent
vectors of total degree {lean}`Fintype.card ι`. -/
theorem exists_sum_single_eq_iff {α ι : Type*} [Fintype ι] (l : α →₀ ℕ) :
    (∃ f : ι → α, ∑ t, single (f t) 1 = l) ↔ l.degree = Fintype.card ι := by
  classical
  refine ⟨?_, fun hl => ?_⟩
  · rintro ⟨f, rfl⟩
    simp
  · have hL : (toMultiset l).toList.length = Fintype.card ι := by
      rw [Multiset.length_toList, card_toMultiset_eq_degree, hl]
    let f (t : Fin (Fintype.card ι)) : α := (toMultiset l).toList.get (Fin.cast hL.symm t)
    have hf : ∑ t, single (f t) 1 = l := by
      refine Function.LeftInverse.injective toMultiset_toFinsupp ?_
      rw [toMultiset_sum_single_one, Fin.univ_val_map,
        ← List.ofFn_congr hL (toMultiset l).toList.get, List.ofFn_get, Multiset.coe_toList]
    exact ⟨f ∘ Fintype.equivFin ι, (Equiv.sum_comp (Fintype.equivFin ι) _).trans hf⟩

end Finsupp

namespace Multiset

/-- The finitely supported function of {lean}`k` copies of {lean}`i` is {lean}`Finsupp.single i k`.
-/
@[simp]
theorem toFinsupp_replicate {α : Type*} [DecidableEq α] (k : ℕ) (i : α) :
    toFinsupp (replicate k i) = Finsupp.single i k := by
  ext a
  simp only [toFinsupp_apply, count_replicate, Finsupp.single_apply, eq_comm]

/-- The product over the support that assigns weight {lean}`a` to multiplicity one and zero to
higher multiplicities is {lean}`a ^ s.card` when {lean}`s` has no duplicates and zero otherwise. -/
theorem toFinsupp_prod_ite_eq_one {α R : Type*} [DecidableEq α] [CommMonoidWithZero R]
    (s : Multiset α) (a : R) :
    s.toFinsupp.prod (fun _ c ↦ if c = 1 then a else 0) = if s.Nodup then a ^ s.card else 0 := by
  rw [Finsupp.prod, toFinsupp_support]
  by_cases h : s.Nodup
  · rw [ite_eq_left h, ← toFinset_card_of_nodup h, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [count_eq_one_of_mem h (mem_toFinset.mp hi)]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, 1 < s.count i := by
      simpa only [nodup_iff_count_le_one, not_forall, not_le] using h
    exact Finset.prod_eq_zero (mem_toFinset.mpr (count_pos.mp (zero_lt_one.trans hi)))
      (by simp [hi.ne'])

end Multiset

namespace List

variable {α R : Type*} [AddCommMonoidWithOne R]

/-- Summing the unit steps {forward_lean (ns := Finsupp)}`single k 1` along a list counts the
occurrences of each letter. -/
theorem sum_map_single_one_apply [DecidableEq α] (l : List α) (a : α) :
    (l.map fun k => Finsupp.single k (1 : R)).sum a = l.count a := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [map_cons, sum_cons, add_apply, ih, count_cons, Finsupp.single_apply]
    split_ifs <;> simp_all [add_comm]

/-- In characteristic zero, a list has sum of unit steps {lean}`m` times the unit step at {lean}`i`
exactly when it is the list of {lean}`m` copies of {lean}`i`. -/
theorem sum_map_single_one_eq_single_iff [CharZero R] {l : List α} {i : α} {m : ℕ} :
    (l.map fun k => Finsupp.single k (1 : R)).sum = Finsupp.single i (m : R) ↔
      l = replicate m i := by
  classical
  refine ⟨fun hl => ?_, ?_⟩
  · have hcount : ∀ j, (l.count j : R) = Finsupp.single i (m : R) j := fun j => by
      rw [← hl, sum_map_single_one_apply]
    have hall : ∀ j ∈ l, j = i := by
      intro j hj
      by_contra hji
      have := hcount j
      rw [Finsupp.single_eq_of_ne hji, Nat.cast_eq_zero] at this
      exact (count_pos_iff.2 hj).ne' this
    have hi := hcount i
    rw [Finsupp.single_eq_same, Nat.cast_inj,
      count_eq_length.2 fun j hj => (hall j hj).symm] at hi
    exact eq_replicate_iff.2 ⟨hi, hall⟩
  · rintro rfl
    simp [map_replicate, sum_replicate, Finsupp.smul_single]


/-- A list whose sum of unit steps in {lean}`α →₀ ℕ` is {lean}`ν` has length $`|\nu|`. -/
theorem length_eq_degree_of_sum_map_single_one {ν : α →₀ ℕ} {l : List α}
    (hl : (l.map fun k => Finsupp.single k 1).sum = ν) : l.length = ν.degree := by
  subst hl
  simp [map_list_sum, map_map, Function.comp_def, Finsupp.degree_single]

end List
