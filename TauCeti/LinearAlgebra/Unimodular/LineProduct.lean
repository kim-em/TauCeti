/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.LocalRing.Basic

import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.LocalRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unimodularity and fibre of the projective line-product map

Given scalars $`a : \iota \to A` whose pairwise differences $`a(i) - a(j)` ($`i \ne j`) are units, a
unimodular vector $`v : \iota \to A` (its entries generate the unit left ideal), and a unimodular
pair $`(u_0, u_1)` (generating the unit left ideal), consider the vector with coordinates
$`u_0 \cdot \sum_i v(i)` and $`(u_1 - a(i) \cdot u_0) \cdot v(i)` for $`i : \iota`. Over a
$`\mathbb{Q}`-algebra with {forward_lean}`ι = Fin (d + 1)` and $`a(i) = i`, this defines the
morphism $`\mathbb{P}^d \times \mathbb{P}^1 \to \mathbb{P}^{d + 1}` used in projective space
dimension induction.

We prove that:
* over a possibly noncommutative local ring, if $`(u_1 - a(i) \cdot u_0) \cdot v(i) = 0` for all
  $`i`, then for some $`j`, $`v(j)` and $`u_0` are units, $`a(j) \cdot u_0 = u_1`, and $`v(i) = 0`
  for $`i \ne j`;
* over any commutative ring with finite $`\iota`, the entries $`u_0 \cdot \sum_i v(i)` and
  $`(u_1 - a(i) \cdot u_0) \cdot v(i)` generate the unit ideal, and in particular
  $`u_0 \cdot \sum_i v(i)` is a unit whenever $`(u_1 - a(i) \cdot u_0) \cdot v(i) = 0` for all $`i`.

## Main results

* {forward}`TauCeti.LineProduct.exists_isUnit_of_mul_eq_zero_of_span_eq_top`: over a local ring,
  vanishing of all $`(u_1 - a(i) \cdot u_0) \cdot v(i)` forces $`v` to be supported at a single unit
  coordinate $`j` and $`a(j) \cdot u_0 = u_1` with $`u_0` a unit.
* {forward}`TauCeti.LineProduct.span_insert_mul_sum_eq_top`: over a commutative ring with finite
  $`\iota`, the line-product coordinates generate the unit ideal.
* {forward}`TauCeti.LineProduct.isUnit_mul_sum_of_mul_eq_zero_of_span_eq_top`: over a commutative
  ring with finite $`\iota`, vanishing of all $`(u_1 - a(i) \cdot u_0) \cdot v(i)` forces
  $`u_0 \cdot \sum_i v(i)` to be a unit.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
e4a38e1fd292c45690e455458c58cca52d646a87, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/Cohomology/PointClass/ProjectiveSpace.lean](https://github.com/lsernau/grh-lean/blob/e4a38e1fd292c45690e455458c58cca52d646a87/src/Lib/Cohomology/PointClass/ProjectiveSpace.lean)
({name (scope := "TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace")}`New.Variety.projSpace.exists_isUnit_coord_of_mul_eq_zero`,
{name (scope := "TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace")}`New.Variety.projSpace.isUnit_mul_sum_of_mul_eq_zero`,
{name (scope := "TauCeti.Algebra.Category.CommAlgCat.ProjectiveSpace")}`New.Variety.projSpace.span_range_cons_mul_eq_top`),
generalized from {forward_lean}`Fin (d + 1)` over a $`\mathbb{Q}`-algebra to an arbitrary family of
scalars with pairwise unit differences.
-/

public section

namespace TauCeti.LineProduct

open Ideal

/-- Over a possibly noncommutative local ring {lean}`A`, let $`a : \iota \to A` have pairwise unit
differences, and let $`v : \iota \to A` and {lean}`({u₀, u₁} : Set A)` each generate the unit left
ideal. If $`(u_1 - a(i) \cdot u_0) \cdot v(i) = 0` for every $`i`, then for some $`j`, $`v(j)` and
{lean}`u₀` are units, $`a(j) \cdot u_0 = u_1`, and $`v(i) = 0` for $`i \ne j`. -/
theorem exists_isUnit_of_mul_eq_zero_of_span_eq_top {A ι : Type*} [Ring A] [IsLocalRing A]
    {a v : ι → A} {u₀ u₁ : A} (ha : Pairwise fun i j ↦ IsUnit (a i - a j))
    (hv : span (Set.range v) = ⊤) (hu : span {u₀, u₁} = ⊤)
    (h : ∀ i, (u₁ - a i * u₀) * v i = 0) :
    ∃ j, IsUnit (v j) ∧ IsUnit u₀ ∧ a j * u₀ = u₁ ∧ ∀ i ≠ j, v i = 0 := by
  -- Some entry `v j` is a unit, since a finite left combination of the `v i` equals `1`.
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hv ▸ Submodule.mem_top : (1 : A) ∈ span (Set.range v))
  obtain ⟨j, -, hjc⟩ := IsLocalRing.exists_of_isUnit_sum (hc.symm ▸ isUnit_one)
  have hj : IsUnit (v j) := isUnit_of_mul_isUnit_right hjc
  have hu1 : a j * u₀ = u₁ := (sub_eq_zero.mp (hj.mul_left_eq_zero.mp (h j))).symm
  -- Since `u₁ = a j * u₀`, the left ideal `span {u₀, u₁}` is contained in `span {u₀}`.
  have hle : span ({u₀, u₁} : Set A) ≤ span {u₀} := by
    refine span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact subset_span rfl
    · exact Submodule.mem_span_singleton.mpr ⟨a j, hu1⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (eq_top_mono hle hu ▸ Submodule.mem_top : (1 : A) ∈ span {u₀})
  have hu0 : IsUnit u₀ := isUnit_of_mul_isUnit_right (hr.symm ▸ isUnit_one)
  refine ⟨j, hj, hu0, hu1, fun i hij ↦ ?_⟩
  -- Substituting `u₁ = a j * u₀` gives `(a j - a i) * (u₀ * v i) = 0` with `a j - a i` a unit.
  refine hu0.mul_right_eq_zero.mp ((ha hij.symm).mul_right_eq_zero.mp ?_)
  calc (a j - a i) * (u₀ * v i) = (a j * u₀ - a i * u₀) * v i := by
        rw [sub_mul, ← mul_assoc, ← mul_assoc, ← sub_mul]
    _ = (u₁ - a i * u₀) * v i := by rw [hu1]
    _ = 0 := h i

/-- Over a commutative ring {lean}`A` with finite {lean}`ι`, let $`a : \iota \to A` have pairwise
unit differences, and let $`v : \iota \to A` and {lean}`({u₀, u₁} : Set A)` each generate the unit
ideal. Then the line-product entries {lean}`u₀ * ∑ i, v i` and $`(u_1 - a(i) \cdot u_0) \cdot v(i)`
($`i : \iota`) generate the unit ideal. -/
theorem span_insert_mul_sum_eq_top {A ι : Type*} [CommRing A] [Fintype ι]
    {a v : ι → A} {u₀ u₁ : A} (ha : Pairwise fun i j ↦ IsUnit (a i - a j))
    (hv : span (Set.range v) = ⊤) (hu : span {u₀, u₁} = ⊤) :
    span (insert (u₀ * ∑ i, v i) (Set.range fun i ↦ (u₁ - a i * u₀) * v i)) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hne
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let q : A →+* A ⧸ m := Ideal.Quotient.mk m
  have hqa : Pairwise fun i j ↦ IsUnit (q (a i) - q (a j)) := fun i j hij ↦ by
    simpa only [← map_sub] using (ha hij).map q
  have hqv : span (Set.range fun i ↦ q (v i)) = ⊤ := by
    rw [Set.range_comp', ← map_span, hv, Ideal.map_top]
  have hqu : span ({q u₀, q u₁} : Set (A ⧸ m)) = ⊤ := by
    have : ({q u₀, q u₁} : Set (A ⧸ m)) = q '' {u₀, u₁} := by simp
    rw [this, ← map_span, hu, Ideal.map_top]
  have hq0 : ∀ i, (q u₁ - q (a i) * q u₀) * q (v i) = 0 := fun i ↦ by
    have hmem : (u₁ - a i * u₀) * v i ∈ m :=
      hle (subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
    simpa only [map_mul, map_sub] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  obtain ⟨j, hj, hu0, -, hzero⟩ :=
    exists_isUnit_of_mul_eq_zero_of_span_eq_top hqa hqv hqu hq0
  have hsum : q (u₀ * ∑ i, v i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (subset_span (Set.mem_insert _ _)))
  rw [map_mul, map_sum, Fintype.sum_eq_single j hzero] at hsum
  exact (hu0.mul hj).ne_zero hsum

/-- Over a commutative ring {lean}`A` with finite {lean}`ι`, let $`a : \iota \to A` have pairwise
unit differences, and let $`v : \iota \to A` and {lean}`({u₀, u₁} : Set A)` each generate the unit
ideal. If $`(u_1 - a(i) \cdot u_0) \cdot v(i) = 0` for every $`i`, then {lean}`u₀ * ∑ i, v i` is a
unit. -/
theorem isUnit_mul_sum_of_mul_eq_zero_of_span_eq_top {A ι : Type*} [CommRing A] [Fintype ι]
    {a v : ι → A} {u₀ u₁ : A} (ha : Pairwise fun i j ↦ IsUnit (a i - a j))
    (hv : span (Set.range v) = ⊤) (hu : span {u₀, u₁} = ⊤)
    (h : ∀ i, (u₁ - a i * u₀) * v i = 0) :
    IsUnit (u₀ * ∑ i, v i) := by
  have htop := span_insert_mul_sum_eq_top ha hv hu
  have hle : span (insert (u₀ * ∑ i, v i) (Set.range fun i ↦ (u₁ - a i * u₀) * v i)) ≤
      span {u₀ * ∑ i, v i} := by
    refine span_le.mpr ?_
    rintro x (rfl | ⟨i, rfl⟩)
    · exact subset_span rfl
    · simp [h i]
  exact span_singleton_eq_top.mp (eq_top_mono hle htop)

end TauCeti.LineProduct
