/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Int.Cast.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Single coefficients: integer casts, finite sums, and coordinate shifts

The integer cast commutes with evaluating a finitely supported function with one-point support: the
cast of {forward_lean}`Finsupp.single a n b` is {forward_lean}`Finsupp.single a (n : R) b` in any
additive group with one.

A finite sum {forward_lean}`∑ i ∈ s, Finsupp.single (a i) (m i)` collects the coefficients $`m(i)`
of equal points $`a(i)`. Its support lies in the image {name}`Finset.image` of $`s` under $`a`
({forward}`Finsupp.support_finsetSum_single_subset`); when $`a` is injective on $`s` its coefficient
at $`a(i)` is $`m(i)` ({forward}`Finsupp.finsetSum_single_apply_of_injOn`), and its coefficient at a
point which no $`a(i)` hits is $`0` ({forward}`Finsupp.finsetSum_single_apply_of_forall_ne`).
Summing or multiplying an additive function of the coefficients over it is summing or multiplying
over the family ({forward}`Finsupp.sum_finsetSum_single_index`,
{forward}`Finsupp.prod_finsetSum_single_index`). Over a finite index type, the sum
{forward_lean}`∑ i, Finsupp.single (f i) (a i)` is the image of $`a` under {name}`Finsupp.mapDomain`
along $`f` ({forward}`Finsupp.mapDomain_equivFunOnFinite_symm`).

For natural-valued exponents and distinct indices $`i \ne j`, adding
{forward_lean}`Finsupp.single i (d j)` makes the $`i`-coordinate at least the $`j`-coordinate
({forward}`Finsupp.apply_le_add_single_apply`), and subtracting
{forward_lean}`Finsupp.single i (e j)` on $`\{e \mid e(j) \le e(i)\}` provides its inverse
({forward}`Finsupp.add_single_apply_tsub_single_apply`,
{forward}`Finsupp.eq_tsub_single_apply_add_single_apply`), which the monomial chart substitution
coefficient formula uses. Marking a positive coordinate and removing one copy of it gives the
reindexing equivalence {forward}`Finsupp.sigmaSupportEquiv` used to sum recurrences on
multi-indices.
-/

public section

namespace Finsupp

/-- The cast of a value of {lean}`Finsupp.single a n` is the value of
{lean}`Finsupp.single a (n : R)`. -/
@[simp, norm_cast]
theorem intCast_single_apply {α R : Type*} [AddGroupWithOne R] (a : α) (n : ℤ) (b : α) :
    ((single a n b : ℤ) : R) = single a (n : R) b :=
  apply_single' Int.cast Int.cast_zero a n b

/-- The support of {lean}`∑ i ∈ s, Finsupp.single (a i) (m i)` lies in the image of {lean}`s` under
{lean}`a`. -/
theorem support_finsetSum_single_subset {ι α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset ι) (a : ι → α) (m : ι → M) :
    (∑ i ∈ s, single (a i) (m i)).support ⊆ s.image a :=
  support_finsetSum.trans fun r hr ↦ by
    obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
    rw [Finset.mem_singleton.mp (support_single_subset hr)]
    exact Finset.mem_image_of_mem a hi

/-- If {lean}`a` is injective on {lean}`s`, the coefficient of
{lean}`∑ j ∈ s, Finsupp.single (a j) (m j)` at the point {lean}`a i` of an index $`i \in s` is
{lean}`m i`. -/
theorem finsetSum_single_apply_of_injOn {ι α M : Type*} [AddCommMonoid M] {s : Finset ι}
    {a : ι → α} (ha : Set.InjOn a s) (m : ι → M) {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s, single (a j) (m j)) (a i) = m i := by
  rw [_root_.sum_apply, Finset.sum_eq_single_of_mem i hi fun j hj hji ↦
    single_eq_of_ne fun e ↦ hji (ha hj hi e.symm), single_eq_same]

/-- The coefficient of {lean}`∑ i ∈ s, Finsupp.single (a i) (m i)` at a point {lean}`b` different
from every $`a(i)` is $`0`. -/
theorem finsetSum_single_apply_of_forall_ne {ι α M : Type*} [AddCommMonoid M] {s : Finset ι}
    {a : ι → α} (m : ι → M) {b : α} (hb : ∀ i ∈ s, a i ≠ b) :
    (∑ i ∈ s, single (a i) (m i)) b = 0 := by
  rw [_root_.sum_apply]
  exact Finset.sum_eq_zero fun i hi ↦ single_eq_of_ne (hb i hi).symm

/-- Multiplying a function $`g(b)`, which turns sums of coefficients into products, over
{lean}`∑ i ∈ s, Finsupp.single (a i) (m i)` is multiplying $`g(a(i), m(i))` over $`i \in s`. -/
@[to_additive /-- Summing an additive function $`g(b)` of the coefficients over
{lean}`∑ i ∈ s, Finsupp.single (a i) (m i)` is summing $`g(a(i), m(i))` over $`i \in s`. -/]
theorem prod_finsetSum_single_index {ι α M N : Type*} [AddCommMonoid M] [CommMonoid N]
    {s : Finset ι} {a : ι → α} {m : ι → M} {g : α → M → N} (h_zero : ∀ b, g b 0 = 1)
    (h_add : ∀ b m₁ m₂, g b (m₁ + m₂) = g b m₁ * g b m₂) :
    (∑ i ∈ s, single (a i) (m i)).prod g = ∏ i ∈ s, g (a i) (m i) := by
  rw [← prod_finsetSum_index h_zero h_add]
  exact Finset.prod_congr rfl fun i _ ↦ prod_single_index (h_zero _)

/-- Pushing a function {lean}`a` on a finite type forward along {lean}`f` is the sum
{lean}`∑ i, Finsupp.single (f i) (a i)`. -/
theorem mapDomain_equivFunOnFinite_symm {ι α M : Type*} [Fintype ι] [AddCommMonoid M]
    (f : ι → α) (a : ι → M) :
    (equivFunOnFinite.symm a).mapDomain f = ∑ i, single (f i) (a i) := by
  rw [equivFunOnFinite_symm_eq_sum, mapDomain_finsetSum]
  simp only [mapDomain_single]

/-- Adding the {lean}`j`-coordinate to the distinct {lean}`i`-coordinate makes the latter at least
as large as the former. -/
theorem apply_le_add_single_apply {σ : Type*} (d : σ →₀ ℕ) {i j : σ} (hij : i ≠ j) :
    (d + single i (d j)) j ≤ (d + single i (d j)) i := by
  simp [hij.symm]

/-- Subtracting the {lean}`j`-coordinate from the {lean}`i`-coordinate inverts adding it to that
coordinate. -/
theorem add_single_apply_tsub_single_apply {σ : Type*} (d : σ →₀ ℕ) {i j : σ} (hij : i ≠ j) :
    d + single i (d j) - single i ((d + single i (d j)) j) = d := by
  rw [add_apply, single_eq_of_ne hij.symm, add_zero, add_tsub_cancel_right]

/-- Adding the {lean}`j`-coordinate back to the {lean}`i`-coordinate after subtracting it recovers
the original exponents, provided the subtraction was exact and the coordinates are distinct. -/
theorem eq_tsub_single_apply_add_single_apply {σ : Type*} {i j : σ} (hij : i ≠ j) {d : σ →₀ ℕ}
    (hji : d j ≤ d i) :
    d = (d - single i (d j)) + single i ((d - single i (d j)) j) := by
  rw [tsub_apply, single_eq_of_ne hij.symm, tsub_zero,
    tsub_add_cancel_of_le (single_le_iff.mpr hji)]

/-- Decreasing a positive exponent by one strictly decreases the multi-index. -/
theorem sub_single_one_lt {ι : Type*} {ν : ι →₀ ℕ} {i : ι} (hi : i ∈ ν.support) :
    ν - single i 1 < ν := by
  calc
    _ < ν - single i 1 + single i 1 := lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (by simp))
    _ = ν := sub_add_single_one_cancel (mem_support_iff.mp hi)

/-- A multi-index with a marked positive coordinate corresponds to that coordinate and
the predecessor obtained by lowering its exponent by one. -/
noncomputable def sigmaSupportEquiv (ι : Type*) :
    (Σ ν : ι →₀ ℕ, ↥ν.support) ≃ ι × (ι →₀ ℕ) where
  toFun x := (x.2.val, x.1 - single x.2.val 1)
  invFun y := ⟨y.2 + single y.1 1, y.1, mem_support_iff.mpr (by simp)⟩
  left_inv := by
    rintro ⟨ν, i, hi⟩
    exact Sigma.subtype_ext (sub_add_single_one_cancel (mem_support_iff.mp hi)) rfl
  right_inv := by rintro ⟨i, ν⟩; simp

@[simp]
theorem sigmaSupportEquiv_apply {ι : Type*} (x : Σ ν : ι →₀ ℕ, ↥ν.support) :
    sigmaSupportEquiv ι x = (x.2.val, x.1 - single x.2.val 1) := (rfl)

@[simp]
theorem sigmaSupportEquiv_symm_apply {ι : Type*} (y : ι × (ι →₀ ℕ)) :
    (sigmaSupportEquiv ι).symm y =
      ⟨y.2 + single y.1 1, y.1, mem_support_iff.mpr (by simp)⟩ := (rfl)

end Finsupp
