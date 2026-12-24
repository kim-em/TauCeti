/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import TauCeti.Algebra.AddCircle
public import TauCeti.Algebra.BigOperators.Group.List
public import TauCeti.Algebra.Order.Floor.Ring
public import TauCeti.Algebra.Order.Group.List
public import TauCeti.Data.Finset.Sort
public import TauCeti.Data.List.Sort
public import TauCeti.Data.List.Zip
public import TauCeti.NumberTheory.Real.Irrational
import scripts.DocRoles

set_option doc.verso true

/-!
# The fractional parts of an orbit of a rotation and the gaps between them

Fix a real number $`\alpha` and a natural number $`N`. The first $`N` points
$`0, \alpha, 2\alpha, \ldots, (N - 1)\alpha` of the orbit of $`0` under the rotation by $`\alpha` of
the circle $`\mathbb{R} / \mathbb{Z}` are recorded by their fractional parts, as the finite set
{forward_lean (ns := TauCeti.Rotation)}`orbitFract α N` of real numbers in $`[0, 1)`. These points
cut the circle into arcs. {forward_lean (ns := TauCeti.Rotation)}`gaps α N` is the multiset of the
lengths of these arcs: the gap from a point $`y` is the distance to the next point above it, and the
gap from the largest point reaches $`1`, which is the arc that wraps around to the point $`0`.

This file sets up the two objects and their basic API: how many points there are ($`N` for
irrational $`\alpha`, and {forward_lean (ns := TauCeti.Rotation)}`min N (q : ℚ).den` for a rational
$`\alpha = q`), that the gaps are positive, that there is one for each point, and that for $`0 < N`
they sum to $`1` (for $`N = 0` there is no point and no gap). It also names the two lengths that the
three-gap theorem is stated with: {forward_lean (ns := TauCeti.Rotation)}`etaPos α N`, the least
positive point, and {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N`, the gap from the largest
point to $`1`. The length {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` is a gap as soon as
$`0 < N`, and {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` is a gap when there are at least
two distinct points, {forward_lean (ns := TauCeti.Rotation)}`2 ≤ (orbitFract α N).card`; with fewer
points there is no positive point, and {forward_lean (ns := TauCeti.Rotation)}`etaPos α N = 0` is
not a gap.

The file then proves the three-gap theorem, for every real $`\alpha` and with no case split between
rational and irrational $`\alpha`: every gap is {forward_lean (ns := TauCeti.Rotation)}`etaPos α N`,
{forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` or their sum, so that at most three distinct gap
lengths occur.

Finally it describes the multiset of gaps through two return indices.
{forward_lean (ns := TauCeti.Rotation)}`returnPos α N` is the least natural number $`n` with
{forward_lean (ns := TauCeti.Rotation)}`Int.fract (n * α) = etaPos α N`, and
{forward_lean (ns := TauCeti.Rotation)}`returnNeg α N` is the least with
{forward_lean (ns := TauCeti.Rotation)}`Int.fract (n * α) = 1 - etaNeg α N`. For $`0 < N` they are
indices below $`N`: {forward_lean (ns := TauCeti.Rotation)}`returnNeg α N` is the least index of the
largest point, and {forward_lean (ns := TauCeti.Rotation)}`returnPos α N` is the least index of the
least positive point when there are at least two points. Write
{forward_lean (ns := TauCeti.Rotation)}`K = (orbitFract α N).card` for the number of points: the
first $`N` points are already the points of index below $`K`, and these are distinct ($`K = N` when
the first $`N` points are distinct, for instance for irrational $`\alpha`). When $`2 \le K`, the
multiset {forward_lean (ns := TauCeti.Rotation)}`gaps α N` is the sum of three blocks:
{forward_lean (ns := TauCeti.Rotation)}`K - returnPos α N` copies of
{forward_lean (ns := TauCeti.Rotation)}`etaPos α N`,
{forward_lean (ns := TauCeti.Rotation)}`K - returnNeg α N` copies of
{forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` and
{forward_lean (ns := TauCeti.Rotation)}`returnPos α N + returnNeg α N - K` copies of
{forward_lean (ns := TauCeti.Rotation)}`etaPos α N + etaNeg α N`. The sizes of the blocks are not
the multiplicities of the lengths in general, because the blocks of two equal lengths add: for
$`\alpha = 2 / 5` and $`N = 4`, both {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` and
{forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` are $`1 / 5`, a gap that occurs three times, in
blocks of sizes $`1` and $`2`. When moreover
{forward_lean (ns := TauCeti.Rotation)}`etaPos α N ≠ etaNeg α N`, the three lengths are distinct and
the sizes of the blocks are their multiplicities. This is the case for irrational $`\alpha` and
$`2 \le N`.

All declarations are in the namespace TauCeti.Rotation.

## Main definitions

* {forward (full := TauCeti.Rotation.orbitFract)}`orbitFract`: the fractional parts of
  $`n \cdot \alpha` for $`n < N`, as a {lean}`Finset ℝ`.
* {forward (full := TauCeti.Rotation.gaps)}`gaps`: the multiset of gaps between consecutive points,
  with the wrap-around gap.
* {forward (full := TauCeti.Rotation.etaPos)}`etaPos`,
  {forward (full := TauCeti.Rotation.etaNeg)}`etaNeg`: the least positive point and the wrap-around
  gap.
* {forward (full := TauCeti.Rotation.returnPos)}`returnPos`,
  {forward (full := TauCeti.Rotation.returnNeg)}`returnNeg`: the return indices, the least natural
  numbers $`n` with {forward_lean (ns := TauCeti.Rotation)}`Int.fract (n * α) = etaPos α N`,
  respectively {forward_lean (ns := TauCeti.Rotation)}`Int.fract (n * α) = 1 - etaNeg α N`.

## Main statements

* {forward (full := TauCeti.Rotation.fract_natCast_mul_mem_orbitFract)}`fract_natCast_mul_mem_orbitFract`:
  the point $`\operatorname{fract}(n \cdot \alpha)` of index $`n < N` belongs to
  {forward_lean (ns := TauCeti.Rotation)}`orbitFract α N`.
* {forward (full := TauCeti.Rotation.card_orbitFract_of_irrational)}`card_orbitFract_of_irrational`:
  for irrational $`\alpha` there are $`N` points.
* {forward (full := TauCeti.Rotation.card_orbitFract_ratCast)}`card_orbitFract_ratCast`: for
  $`\alpha = q` rational there are {forward_lean (ns := TauCeti.Rotation)}`min N (q : ℚ).den`
  points.
* {forward (full := TauCeti.Rotation.card_orbitFract_eq_iff)}`card_orbitFract_eq_iff`: there are
  $`N` points exactly when the points of index below $`N` are distinct.
* {forward (full := TauCeti.Rotation.orbitFract_card_orbitFract)}`orbitFract_card_orbitFract`,
  {forward (full := TauCeti.Rotation.card_orbitFract_card_orbitFract)}`card_orbitFract_card_orbitFract`:
  the first $`N` points are the points of index below
  {forward_lean (ns := TauCeti.Rotation)}`(orbitFract α N).card`, and these are distinct.
* {forward (full := TauCeti.Rotation.gaps_card_orbitFract)}`gaps_card_orbitFract`,
  {forward (full := TauCeti.Rotation.etaPos_card_orbitFract)}`etaPos_card_orbitFract`,
  {forward (full := TauCeti.Rotation.etaNeg_card_orbitFract)}`etaNeg_card_orbitFract`,
  {forward (full := TauCeti.Rotation.returnPos_card_orbitFract)}`returnPos_card_orbitFract`,
  {forward (full := TauCeti.Rotation.returnNeg_card_orbitFract)}`returnNeg_card_orbitFract`: the
  gaps, the two lengths and the two return indices at the number
  {forward_lean (ns := TauCeti.Rotation)}`(orbitFract α N).card` of distinct points are those at
  $`N`; as simp lemmas they rewrite the former to the latter.
* {forward (full := TauCeti.Rotation.card_gaps)}`card_gaps`: there are as many gaps as points.
* {forward (full := TauCeti.Rotation.sum_gaps)}`sum_gaps`: for $`0 < N` the gaps sum to $`1`.
* {forward (full := TauCeti.Rotation.mem_gaps_iff_exists)}`mem_gaps_iff_exists`: the gaps in terms
  of the points.
* {forward (full := TauCeti.Rotation.pos_of_mem_gaps)}`pos_of_mem_gaps`: every gap is positive.
* {forward (full := TauCeti.Rotation.isLeast_etaPos)}`isLeast_etaPos`: when
  {forward_lean (ns := TauCeti.Rotation)}`2 ≤ (orbitFract α N).card`, the length
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` is the least nonzero point.
* {forward (full := TauCeti.Rotation.isGreatest_one_sub_etaNeg)}`isGreatest_one_sub_etaNeg`: for
  $`0 < N`, the largest point is {forward_lean (ns := TauCeti.Rotation)}`1 - etaNeg α N`.
* {forward (full := TauCeti.Rotation.etaPos_mem_gaps)}`etaPos_mem_gaps`: when
  {forward_lean (ns := TauCeti.Rotation)}`2 ≤ (orbitFract α N).card`, the length
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` is a gap.
* {forward (full := TauCeti.Rotation.etaNeg_mem_gaps)}`etaNeg_mem_gaps`: for $`0 < N`, the length
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` is a gap.
* {forward (full := TauCeti.Rotation.etaPos_pos)}`etaPos_pos`,
  {forward (full := TauCeti.Rotation.etaNeg_pos)}`etaNeg_pos`:
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` is positive when
  {forward_lean (ns := TauCeti.Rotation)}`2 ≤ (orbitFract α N).card`, and
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` is always positive.
* {forward (full := TauCeti.Rotation.etaPos_le_of_mem)}`etaPos_le_of_mem`,
  {forward (full := TauCeti.Rotation.le_one_sub_etaNeg_of_mem)}`le_one_sub_etaNeg_of_mem`: a nonzero
  point is at least {forward_lean (ns := TauCeti.Rotation)}`etaPos α N`, and every point is at most
  {forward_lean (ns := TauCeti.Rotation)}`1 - etaNeg α N`.
* {forward (full := TauCeti.Rotation.etaPos_eq_of_forall_le)}`etaPos_eq_of_forall_le`,
  {forward (full := TauCeti.Rotation.etaNeg_eq_of_forall_le)}`etaNeg_eq_of_forall_le`: the two
  lengths are characterized by a point of index below $`N` that bounds the points of index below
  $`N`.
* {forward (full := TauCeti.Rotation.etaPos_le_fract_sub_fract)}`etaPos_le_fract_sub_fract`,
  {forward (full := TauCeti.Rotation.etaNeg_le_fract_sub_fract)}`etaNeg_le_fract_sub_fract`: for
  indices $`i \le j < N`, the points of index $`i` and $`j` are at least
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` apart when the point of index $`j` is the
  larger, and at least {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` apart when it is the
  smaller.
* {forward (full := TauCeti.Rotation.fract_returnPos_mul)}`fract_returnPos_mul`,
  {forward (full := TauCeti.Rotation.fract_returnNeg_mul)}`fract_returnNeg_mul`: the points of index
  {forward_lean (ns := TauCeti.Rotation)}`returnPos α N` and
  {forward_lean (ns := TauCeti.Rotation)}`returnNeg α N` are
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` and
  {forward_lean (ns := TauCeti.Rotation)}`1 - etaNeg α N`.
* {forward (full := TauCeti.Rotation.returnPos_le)}`returnPos_le`,
  {forward (full := TauCeti.Rotation.returnNeg_le)}`returnNeg_le`,
  {forward (full := TauCeti.Rotation.returnPos_lt)}`returnPos_lt`,
  {forward (full := TauCeti.Rotation.returnNeg_lt)}`returnNeg_lt`: the return indices are at most
  every index of their points, and for $`0 < N` they are below $`N`.
* {forward (full := TauCeti.Rotation.returnPos_lt_card_orbitFract)}`returnPos_lt_card_orbitFract`,
  {forward (full := TauCeti.Rotation.returnNeg_lt_card_orbitFract)}`returnNeg_lt_card_orbitFract`:
  for $`0 < N` they are below the number
  {forward_lean (ns := TauCeti.Rotation)}`(orbitFract α N).card` of distinct points.
* {forward (full := TauCeti.Rotation.returnPos_zero)}`returnPos_zero`,
  {forward (full := TauCeti.Rotation.returnNeg_zero)}`returnNeg_zero`,
  {forward (full := TauCeti.Rotation.returnPos_one)}`returnPos_one`,
  {forward (full := TauCeti.Rotation.returnNeg_one)}`returnNeg_one`: for $`N = 0` and $`N = 1` the
  return indices are $`0`.
* {forward (full := TauCeti.Rotation.eq_returnPos_iff)}`eq_returnPos_iff`,
  {forward (full := TauCeti.Rotation.eq_returnNeg_iff)}`eq_returnNeg_iff`: they are the only indices
  below {forward_lean (ns := TauCeti.Rotation)}`(orbitFract α N).card` of their points; when the
  first $`N` points are distinct, the only indices below $`N`.
* {forward (full := TauCeti.Rotation.returnPos_eq_of_irrational)}`returnPos_eq_of_irrational`,
  {forward (full := TauCeti.Rotation.returnNeg_eq_of_irrational)}`returnNeg_eq_of_irrational`: for
  irrational $`\alpha` they are the only indices of their points.
* {forward (full := TauCeti.Rotation.sub_eq_etaPos_of_add_lt)}`sub_eq_etaPos_of_add_lt`,
  {forward (full := TauCeti.Rotation.sub_eq_etaNeg_of_le)}`sub_eq_etaNeg_of_le`,
  {forward (full := TauCeti.Rotation.sub_eq_etaPos_add_etaNeg)}`sub_eq_etaPos_add_etaNeg`: the gap
  from the point of index $`n` to the next point above it. It is
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` when $`n + r < N` for an index $`r` of the
  least positive point, it is {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` when
  $`s \le n < N` for an index $`s` of the largest point, and it is
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N + etaNeg α N` when neither holds for any such
  index.
* {forward (full := TauCeti.Rotation.sub_eq_ite_of_isLeast)}`sub_eq_ite_of_isLeast`: the three cases
  through the return indices. The gap from the point of index $`n < N` to the next point above it is
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` if
  {forward_lean (ns := TauCeti.Rotation)}`n + returnPos α N < N`, otherwise
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` if
  {forward_lean (ns := TauCeti.Rotation)}`returnNeg α N ≤ n`, and otherwise
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N + etaNeg α N`.
* {forward (full := TauCeti.Rotation.sub_eq_etaPos_or_etaNeg_or_add)}`sub_eq_etaPos_or_etaNeg_or_add`:
  the gap from a point $`x` to the next point $`y` above it is
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N`,
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` or
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N + etaNeg α N`.
* {forward (full := TauCeti.Rotation.gaps_toFinset_subset)}`gaps_toFinset_subset`: *the three-gap
  theorem*, sharp form. Every gap is {forward_lean (ns := TauCeti.Rotation)}`etaPos α N`,
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` or
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N + etaNeg α N`.
* {forward (full := TauCeti.Rotation.card_toFinset_gaps_le_three)}`card_toFinset_gaps_le_three`:
  *the three-gap theorem*. For every real $`\alpha` and every $`N` there are at most three distinct
  gap lengths.
* {forward (full := TauCeti.Rotation.toFinset_gaps_eq_of_card_eq_three)}`toFinset_gaps_eq_of_card_eq_three`:
  when exactly three lengths occur, they are these three.
* {forward (full := TauCeti.Rotation.le_returnPos_add_returnNeg)}`le_returnPos_add_returnNeg`: with
  {forward_lean (ns := TauCeti.Rotation)}`K = (orbitFract α N).card` points and $`2 \le K`, the
  return indices add up to at least $`K`.
* {forward (full := TauCeti.Rotation.gaps_eq_map_range)}`gaps_eq_map_range`: when $`2 \le K`, the
  multiset of gaps is the image of the indices $`n < K` under the gap from the point of index $`n`,
  which is {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` if
  {forward_lean (ns := TauCeti.Rotation)}`n + returnPos α N < K`, otherwise
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` if
  {forward_lean (ns := TauCeti.Rotation)}`returnNeg α N ≤ n`, and otherwise
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N + etaNeg α N`.
* {forward (full := TauCeti.Rotation.gaps_eq_replicate_add)}`gaps_eq_replicate_add`: *the three
  blocks*. When $`2 \le K`, the multiset of gaps is the sum of
  {forward_lean (ns := TauCeti.Rotation)}`K - returnPos α N` copies of
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N`,
  {forward_lean (ns := TauCeti.Rotation)}`K - returnNeg α N` copies of
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` and
  {forward_lean (ns := TauCeti.Rotation)}`returnPos α N + returnNeg α N - K` copies of
  {forward_lean (ns := TauCeti.Rotation)}`etaPos α N + etaNeg α N`. The blocks of two equal lengths
  add.
* {forward (full := TauCeti.Rotation.etaPos_ne_etaNeg)}`etaPos_ne_etaNeg`: for irrational $`\alpha`,
  the lengths {forward_lean (ns := TauCeti.Rotation)}`etaPos α N` and
  {forward_lean (ns := TauCeti.Rotation)}`etaNeg α N` differ.
* {forward (full := TauCeti.Rotation.count_etaPos_gaps)}`count_etaPos_gaps`,
  {forward (full := TauCeti.Rotation.count_etaNeg_gaps)}`count_etaNeg_gaps`,
  {forward (full := TauCeti.Rotation.count_etaPos_add_etaNeg_gaps)}`count_etaPos_add_etaNeg_gaps`:
  *the multiplicities*. The three lengths occur
  {forward_lean (ns := TauCeti.Rotation)}`K - returnPos α N`,
  {forward_lean (ns := TauCeti.Rotation)}`K - returnNeg α N` and
  {forward_lean (ns := TauCeti.Rotation)}`returnPos α N + returnNeg α N - K` times; the first two
  need {forward_lean (ns := TauCeti.Rotation)}`etaPos α N ≠ etaNeg α N`, and the first and the last
  need $`2 \le K`.
* {forward (full := TauCeti.Rotation.count_etaPos_gaps_of_irrational)}`count_etaPos_gaps_of_irrational`,
  {forward (full := TauCeti.Rotation.count_etaNeg_gaps_of_irrational)}`count_etaNeg_gaps_of_irrational`,
  {forward (full := TauCeti.Rotation.count_etaPos_add_etaNeg_gaps_of_irrational)}`count_etaPos_add_etaNeg_gaps_of_irrational`:
  the three multiplicities for irrational $`\alpha`.

{forward (full := TauCeti.Rotation.mem_gaps_iff_exists)}`mem_gaps_iff_exists` describes the gaps
through the points alone: the gap from a point $`y` is $`z - y` for the least point $`z` above $`y`,
and $`1 - y` when $`y` is the largest point.
{forward (full := TauCeti.Rotation.gaps_eq_coe)}`gaps_eq_coe`,
{forward (full := TauCeti.Rotation.etaPos_def)}`etaPos_def` and
{forward (full := TauCeti.Rotation.etaNeg_def)}`etaNeg_def` are the defining equations. The gap
description rests on the general {name}`Finset.coe_zipWith_sub_sort_tail_append_singleton_eq_map`
(in {module}`TauCeti.Data.Finset.Sort`), stated for any finite set in a linear order with
subtraction. {forward (full := TauCeti.Rotation.gaps_eq_coe)}`gaps_eq_coe` and
{forward (full := TauCeti.Rotation.mem_gaps_iff)}`mem_gaps_iff` unfold
{forward (full := TauCeti.Rotation.gaps)}`gaps` to the list it is built from. The statements about
lists of consecutive differences that the proofs use are
{name}`List.sum_zipWith_sub_append_singleton_cons` and
{name}`List.pos_of_mem_zipWith_sub_tail_append_singleton` (in
{module}`TauCeti.Algebra.BigOperators.Group.List` and {module}`TauCeti.Algebra.Order.Group.List`),
and {name}`List.getElem_zipWith_sub_tail_append_singleton` (in {module}`TauCeti.Data.List.Zip`),
{name}`List.SortedLT.isLeast_inter_Ioi_getElem_succ` and
{name}`List.SortedLE.isGreatest_getElem_of_not_succ_lt` (in {module}`TauCeti.Data.List.Sort`).

The point of index $`j - i` or $`i + j` is computed from the points of index $`i` and $`j` by
{name}`Int.fract_natCast_sub_mul_of_le`, {name}`Int.fract_natCast_sub_mul_of_lt`,
{name}`Int.fract_natCast_add_mul_of_lt` and {name}`Int.fract_natCast_add_mul_of_le` (in
{module}`TauCeti.Algebra.Order.Floor.Ring`).

## References

* P. Alessandri and V. Berthé, _Three distance theorems and combinatorics on words_,
  Enseign. Math. 44 (1998), 103–132. The three multiplicities are those of the *Three distance
  theorem* of §3.
* F. M. Liang, _A short proof of the 3d distance theorem_, Discrete Math. 28 (1979), 325–326.
* D. Kunert, three-gap theorem formalization in Lean
  ([dkunert/three-gap-theorem-lean](https://github.com/dkunert/three-gap-theorem-lean), MIT). The
  shape of the definitions {forward (full := TauCeti.Rotation.orbitFract)}`orbitFract`,
  {forward (full := TauCeti.Rotation.gaps)}`gaps`,
  {forward (full := TauCeti.Rotation.etaPos)}`etaPos` and
  {forward (full := TauCeti.Rotation.etaNeg)}`etaNeg` (uniform in $`\alpha`, through
  {name}`Int.fract`, with a multiset of gaps) follows it.
-/

public section

open Finset

namespace TauCeti

namespace Rotation

variable {α : ℝ} {M N : ℕ}

/-! ### The points -/

/-- The fractional parts of the first {lean}`N` multiples $`0, \alpha, \ldots, (N - 1) \cdot \alpha`
of {lean}`α`: the first {lean}`N` points of the orbit of $`0` under the rotation by {lean}`α`, as
real numbers in $`[0, 1)`. -/
noncomputable def orbitFract (α : ℝ) (N : ℕ) : Finset ℝ :=
  (range N).image fun n : ℕ => Int.fract (n * α)

@[simp]
theorem mem_orbitFract {x : ℝ} : x ∈ orbitFract α N ↔ ∃ n < N, Int.fract (n * α) = x := by
  simp [orbitFract]

@[simp]
theorem orbitFract_zero (α : ℝ) : orbitFract α 0 = ∅ := by
  simp [orbitFract]

@[simp]
theorem orbitFract_one (α : ℝ) : orbitFract α 1 = {0} := by
  simp [orbitFract]

theorem orbitFract_mono (α : ℝ) (h : M ≤ N) : orbitFract α M ⊆ orbitFract α N :=
  image_subset_image (range_subset_range.2 h)

/-- The points of {lean}`orbitFract α N` lie in $`[0, 1)`. -/
theorem coe_orbitFract_subset_Ico (α : ℝ) (N : ℕ) : (orbitFract α N : Set ℝ) ⊆ Set.Ico 0 1 := by
  intro x hx
  obtain ⟨n, -, rfl⟩ := mem_orbitFract.1 (mem_coe.1 hx)
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The point of index $`n < N` belongs to {lean}`orbitFract α N`. -/
theorem fract_natCast_mul_mem_orbitFract (α : ℝ) {n : ℕ} (hn : n < N) :
    Int.fract (n * α) ∈ orbitFract α N :=
  mem_orbitFract.2 ⟨n, hn, rfl⟩

/-- The point $`0` belongs to {lean}`orbitFract α N` as soon as $`0 < N`. -/
theorem zero_mem_orbitFract (α : ℝ) (hN : 0 < N) : 0 ∈ orbitFract α N :=
  mem_orbitFract.2 ⟨0, hN, by simp⟩

theorem card_orbitFract_le (α : ℝ) (N : ℕ) : #(orbitFract α N) ≤ N :=
  card_image_le.trans_eq (card_range N)

/-- The orbit has {lean}`N` points exactly when the points of index below {lean}`N` are distinct. -/
theorem card_orbitFract_eq_iff :
    #(orbitFract α N) = N ↔ Set.InjOn (fun n : ℕ => Int.fract (n * α)) (Set.Iio N) := by
  rw [← coe_range, ← card_image_iff, card_range, orbitFract]

/-- For irrational {lean}`α`, the first {lean}`N` points of the orbit are distinct. -/
theorem card_orbitFract_of_irrational (hα : Irrational α) (N : ℕ) : #(orbitFract α N) = N := by
  rw [orbitFract, card_image_of_injective _ hα.injective_fract_natCast_mul, card_range]

/-- For a rational number {lean}`q`, the points of index below {lean}`min N q.den` are already all
the first {lean}`N` points, since the point of index $`n` is that of index
$`n \bmod \operatorname{den}(q)`. -/
private theorem orbitFract_ratCast_min_den (q : ℚ) (N : ℕ) :
    orbitFract (q : ℝ) (min N q.den) = orbitFract (q : ℝ) N := by
  refine Subset.antisymm (orbitFract_mono _ (min_le_left _ _)) (fun x hx => ?_)
  obtain ⟨n, hn, rfl⟩ := mem_orbitFract.1 hx
  exact mem_orbitFract.2 ⟨n % q.den,
    lt_min ((Nat.mod_le _ _).trans_lt hn) (Nat.mod_lt _ q.den_pos),
    (Int.fract_natCast_mul_ratCast_eq_iff q).2 (Nat.mod_modEq _ _)⟩

/-- For a rational number {lean}`q`, the orbit of $`0` under the rotation by {lean}`q` has
{lean}`q.den` points, so its first {lean}`N` points are {lean}`min N q.den` in number. -/
theorem card_orbitFract_ratCast (q : ℚ) (N : ℕ) : #(orbitFract (q : ℝ) N) = min N q.den := by
  rw [← orbitFract_ratCast_min_den, orbitFract, card_image_of_injOn, card_range]
  intro m hm n hn h
  have hm' : m < q.den := (mem_range.1 (mem_coe.1 hm)).trans_le (min_le_right _ _)
  have hn' : n < q.den := (mem_range.1 (mem_coe.1 hn)).trans_le (min_le_right _ _)
  exact ((Int.fract_natCast_mul_ratCast_eq_iff q).1 h).eq_of_lt_of_lt hm' hn'

/-- The first {lean}`N` points are already the points of index below {lean}`#(orbitFract α N)`.
Either the points of index below {lean}`N` are distinct, or two of them agree and {lean}`α` is
rational, and then the orbit repeats after its first {lean}`#(orbitFract α N)` points. -/
@[simp]
theorem orbitFract_card_orbitFract (α : ℝ) (N : ℕ) :
    orbitFract α #(orbitFract α N) = orbitFract α N := by
  by_cases h : #(orbitFract α N) = N
  · rw [h]
  -- Two indices `i ≠ j` below `N` have the same point, so `α = z / (i - j)` for an integer `z`.
  obtain ⟨i, -, j, -, hij, hne⟩ : ∃ i ∈ Set.Iio N, ∃ j ∈ Set.Iio N,
      Int.fract (i * α) = Int.fract (j * α) ∧ i ≠ j := by
    simpa [Set.InjOn] using mt card_orbitFract_eq_iff.2 h
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hij
  have hq : ((z / ((i : ℚ) - j) : ℚ) : ℝ) = α := by
    push_cast
    rw [div_eq_iff (sub_ne_zero.2 (Nat.cast_injective.ne hne))]
    linear_combination -hz
  rw [← hq, card_orbitFract_ratCast, orbitFract_ratCast_min_den]

/-- There are {lean}`#(orbitFract α N)` points of index below {lean}`#(orbitFract α N)`: these
points are distinct. -/
theorem card_orbitFract_card_orbitFract (α : ℝ) (N : ℕ) :
    #(orbitFract α #(orbitFract α N)) = #(orbitFract α N) := by
  rw [orbitFract_card_orbitFract]

/-- For $`0 < N`, the sorted list of the points starts with $`0`. -/
theorem sort_orbitFract (α : ℝ) (hN : 0 < N) :
    (orbitFract α N).sort (· ≤ ·) = 0 :: ((orbitFract α N).erase 0).sort (· ≤ ·) := by
  conv_lhs => rw [← insert_erase (zero_mem_orbitFract α hN)]
  exact sort_insert _ (fun b hb => (coe_orbitFract_subset_Ico α N (mem_of_mem_erase hb)).1)
    (notMem_erase _ _)

/-! ### The gaps -/

/-- The multiset of gaps between consecutive points of {lean}`orbitFract α N`: with $`s` the sorted
list of the points, the differences $`s[i + 1] - s[i]`, together with the wrap-around gap
$`1 - \max(s)` from the largest point to $`1`. The gap from a point $`y` is the distance to the next
point above $`y`, so on the circle $`\mathbb{R} / \mathbb{Z}` the gaps are the lengths of the arcs
between consecutive points. -/
noncomputable def gaps (α : ℝ) (N : ℕ) : Multiset ℝ :=
  let s := (orbitFract α N).sort (· ≤ ·)
  ((List.zipWith (· - ·) (s.tail ++ [1]) s : List ℝ) : Multiset ℝ)

/-- The multiset {lean}`gaps α N` is the list of the differences of consecutive entries of the
sorted list of the points, closed up by $`1`, read as a multiset. -/
theorem gaps_eq_coe (α : ℝ) (N : ℕ) :
    gaps α N = ((List.zipWith (· - ·) (((orbitFract α N).sort (· ≤ ·)).tail ++ [1])
      ((orbitFract α N).sort (· ≤ ·)) : List ℝ) : Multiset ℝ) := by
  rw [gaps]

/-- A real number is a gap exactly when it is one of the differences of consecutive entries of
the sorted list of the points, closed up by $`1`. -/
theorem mem_gaps_iff {g : ℝ} :
    g ∈ gaps α N ↔ g ∈ List.zipWith (· - ·) (((orbitFract α N).sort (· ≤ ·)).tail ++ [1])
      ((orbitFract α N).sort (· ≤ ·)) := by
  rw [gaps_eq_coe, Multiset.mem_coe]

/-- There are as many gaps as points. -/
theorem card_gaps (α : ℝ) (N : ℕ) : (gaps α N).card = #(orbitFract α N) := by
  simp [gaps_eq_coe]
  omega

@[simp]
theorem gaps_zero (α : ℝ) : gaps α 0 = 0 := by
  simp [gaps_eq_coe]

@[simp]
theorem gaps_one (α : ℝ) : gaps α 1 = {1} := by
  simp [gaps_eq_coe]

/-- The gaps of the first {lean}`N` points are those of the points of index below
{lean}`#(orbitFract α N)`. -/
@[simp]
theorem gaps_card_orbitFract (α : ℝ) (N : ℕ) : gaps α #(orbitFract α N) = gaps α N := by
  rw [gaps_eq_coe, gaps_eq_coe, orbitFract_card_orbitFract]

/-- For $`0 < N`, the gaps sum to $`1`, the length of the circle. -/
theorem sum_gaps (α : ℝ) (hN : 0 < N) : (gaps α N).sum = 1 := by
  rw [gaps_eq_coe, Multiset.sum_coe, sort_orbitFract α hN, List.tail_cons,
    List.sum_zipWith_sub_append_singleton_cons, sub_zero]

/-- The gaps in terms of the points: a real number {lean}`g` is a gap exactly when, for some point
$`y`, either $`g = z - y` for the least point $`z` above $`y`, or $`y` is the largest point and
$`g = 1 - y`. -/
theorem mem_gaps_iff_exists {g : ℝ} :
    g ∈ gaps α N ↔ ∃ y ∈ orbitFract α N,
      (∃ z, IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi y) z ∧ g = z - y) ∨
        (IsGreatest (orbitFract α N : Set ℝ) y ∧ g = 1 - y) := by
  -- The points above `y`, and the gap `F y` from `y`.
  let t : ℝ → Finset ℝ := fun y => (orbitFract α N).filter (y < ·)
  let F : ℝ → ℝ := fun y => if h : (t y).Nonempty then (t y).min' h - y else 1 - y
  have ht : ∀ y (h : (t y).Nonempty),
      IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi y) ((t y).min' h) := fun y h => by
    have hset : (t y : Set ℝ) = (orbitFract α N : Set ℝ) ∩ Set.Ioi y := by ext; simp [t]
    rw [← hset]
    exact isLeast_min' _ h
  have hF : ∀ y ∈ orbitFract α N,
      (∀ z, IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi y) z → F y = z - y) ∧
        (IsGreatest (orbitFract α N : Set ℝ) y → F y = 1 - y) := by
    refine fun y _ => ⟨fun z hz => ?_, fun hy => ?_⟩
    · have h : (t y).Nonempty := ⟨z, mem_filter.2 ⟨mem_coe.1 hz.1.1, hz.1.2⟩⟩
      simp only [F]
      rw [dite_eq_left h, (ht y h).unique hz]
    · exact dite_eq_right fun ⟨x, hx⟩ =>
        not_lt.2 (hy.2 (mem_coe.2 (mem_filter.1 hx).1)) (mem_filter.1 hx).2
  rw [gaps_eq_coe, coe_zipWith_sub_sort_tail_append_singleton_eq_map _ _ hF, Multiset.mem_map]
  refine exists_congr fun y => and_congr_right fun (hy : y ∈ orbitFract α N) => ⟨?_, ?_⟩
  · rintro rfl
    by_cases h : (t y).Nonempty
    · exact Or.inl ⟨_, ht y h, dite_eq_left h⟩
    · exact Or.inr ⟨⟨mem_coe.2 hy, fun x hx =>
        not_lt.1 fun hlt => h ⟨x, mem_filter.2 ⟨mem_coe.1 hx, hlt⟩⟩⟩, dite_eq_right h⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨hy', rfl⟩)
    exacts [(hF y hy).1 z hz, (hF y hy).2 hy']

/-- Every gap is positive. -/
theorem pos_of_mem_gaps {g : ℝ} (hg : g ∈ gaps α N) : 0 < g :=
  List.pos_of_mem_zipWith_sub_tail_append_singleton (sortedLT_sort _)
    (fun _ hx => (coe_orbitFract_subset_Ico α N (mem_coe.2 ((mem_sort _).1 hx))).2)
    (mem_gaps_iff.1 hg)

/-! ### The two return lengths -/

/-- The least positive point of {lean}`orbitFract α N`, written $`\eta^+`. It is meaningful when the
orbit has at least two points; otherwise there is no positive point and the value is $`0`. -/
noncomputable def etaPos (α : ℝ) (N : ℕ) : ℝ :=
  sInf (((orbitFract α N).erase 0 : Finset ℝ) : Set ℝ)

/-- The wrap-around gap from the largest point of {lean}`orbitFract α N` to $`1`, written $`\eta^-`.
-/
noncomputable def etaNeg (α : ℝ) (N : ℕ) : ℝ :=
  1 - sSup ((orbitFract α N : Finset ℝ) : Set ℝ)

theorem etaPos_def (α : ℝ) (N : ℕ) :
    etaPos α N = sInf (((orbitFract α N).erase 0 : Finset ℝ) : Set ℝ) := (rfl)

theorem etaNeg_def (α : ℝ) (N : ℕ) :
    etaNeg α N = 1 - sSup ((orbitFract α N : Finset ℝ) : Set ℝ) := (rfl)

/-- The value {lean}`etaPos α N` only depends on the distinct points of index below
{lean}`#(orbitFract α N)`. -/
@[simp]
theorem etaPos_card_orbitFract (α : ℝ) (N : ℕ) :
    etaPos α #(orbitFract α N) = etaPos α N := by
  rw [etaPos_def, etaPos_def, orbitFract_card_orbitFract]

/-- The value {lean}`etaNeg α N` only depends on the distinct points of index below
{lean}`#(orbitFract α N)`. -/
@[simp]
theorem etaNeg_card_orbitFract (α : ℝ) (N : ℕ) :
    etaNeg α #(orbitFract α N) = etaNeg α N := by
  rw [etaNeg_def, etaNeg_def, orbitFract_card_orbitFract]

/-- With fewer than two points there is no positive point, and {lean}`etaPos α N` is $`0`. -/
theorem etaPos_of_card_lt_two (h : #(orbitFract α N) < 2) : etaPos α N = 0 := by
  have he : (orbitFract α N).erase 0 = ∅ := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [← card_eq_zero, card_erase_of_mem (zero_mem_orbitFract α hN)]
      omega
  simp [etaPos, he]

@[simp]
theorem etaNeg_zero (α : ℝ) : etaNeg α 0 = 1 := by
  simp [etaNeg]

/-- When the orbit has at least two points, {lean}`etaPos α N` is the least of its nonzero points.
-/
theorem isLeast_etaPos (h : 2 ≤ #(orbitFract α N)) :
    IsLeast ((orbitFract α N : Set ℝ) \ {0}) (etaPos α N) := by
  have ht : ((orbitFract α N).erase 0).Nonempty :=
    card_pos.1 (lt_of_lt_of_le (by omega) pred_card_le_card_erase)
  rw [← coe_erase, etaPos, ht.csInf_eq_min']
  exact isLeast_min' _ ht

/-- For $`0 < N`, the largest point of the orbit is {lean}`1 - etaNeg α N`. -/
theorem isGreatest_one_sub_etaNeg (α : ℝ) (hN : 0 < N) :
    IsGreatest (orbitFract α N : Set ℝ) (1 - etaNeg α N) := by
  have hne : (orbitFract α N).Nonempty := ⟨0, zero_mem_orbitFract α hN⟩
  rw [etaNeg, sub_sub_cancel, hne.csSup_eq_max']
  exact isGreatest_max' _ hne

/-- When the orbit has at least two points, its least positive point is a gap: the gap from the
point $`0`. -/
theorem etaPos_mem_gaps (h : 2 ≤ #(orbitFract α N)) : etaPos α N ∈ gaps α N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  -- Since the points are nonnegative, the points above `0` are the nonzero points.
  have hset : (orbitFract α N : Set ℝ) ∩ Set.Ioi 0 = (orbitFract α N : Set ℝ) \ {0} := by
    ext x
    refine ⟨fun ⟨hx, hx0⟩ => ⟨hx, (Set.mem_Ioi.1 hx0).ne'⟩, fun ⟨hx, hx0⟩ => ⟨hx, ?_⟩⟩
    exact (coe_orbitFract_subset_Ico α N hx).1.lt_of_ne' fun h0 => hx0 (Set.mem_singleton_iff.2 h0)
  exact mem_gaps_iff_exists.2 ⟨0, zero_mem_orbitFract α hN,
    Or.inl ⟨etaPos α N, hset ▸ isLeast_etaPos h, (sub_zero _).symm⟩⟩

/-- For $`0 < N`, the wrap-around gap is a gap: the gap from the largest point. -/
theorem etaNeg_mem_gaps (α : ℝ) (hN : 0 < N) : etaNeg α N ∈ gaps α N :=
  have hmax := isGreatest_one_sub_etaNeg α hN
  mem_gaps_iff_exists.2 ⟨_, mem_coe.1 hmax.1, Or.inr ⟨hmax, (sub_sub_cancel _ _).symm⟩⟩

/-- The wrap-around gap is positive. -/
theorem etaNeg_pos (α : ℝ) (N : ℕ) : 0 < etaNeg α N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [etaNeg]
  · exact pos_of_mem_gaps (etaNeg_mem_gaps α hN)

/-- When the orbit has at least two points, its least positive point is positive. -/
theorem etaPos_pos (h : 2 ≤ #(orbitFract α N)) : 0 < etaPos α N := by
  obtain ⟨hmem, hne⟩ := (isLeast_etaPos h).1
  exact (coe_orbitFract_subset_Ico α N hmem).1.lt_of_ne' fun h0 => hne (Set.mem_singleton_iff.2 h0)

/-! ### Lower bounds for the distance between two points

Two indices below $`N` whose points differ have points at least {forward_lean}`etaPos α N` or at
least {forward_lean}`etaNeg α N` apart, according to whether the later point is the larger or the
smaller one. -/

/-- A nonzero point of the orbit is at least {lean}`etaPos α N`. -/
theorem etaPos_le_of_mem {x : ℝ} (hx : x ∈ orbitFract α N) (h0 : x ≠ 0) : etaPos α N ≤ x := by
  obtain ⟨n, hn, -⟩ := mem_orbitFract.1 hx
  have h2 : 2 ≤ #(orbitFract α N) :=
    one_lt_card.2 ⟨0, zero_mem_orbitFract α (by omega), x, hx, h0.symm⟩
  exact (isLeast_etaPos h2).2 ⟨mem_coe.2 hx, h0⟩

/-- A point of the orbit is at most {lean}`1 - etaNeg α N`. -/
theorem le_one_sub_etaNeg_of_mem {x : ℝ} (hx : x ∈ orbitFract α N) : x ≤ 1 - etaNeg α N := by
  obtain ⟨n, hn, -⟩ := mem_orbitFract.1 hx
  exact (isGreatest_one_sub_etaNeg α (by omega)).2 (mem_coe.2 hx)

/-- A characterization of {lean}`etaPos α N`: a nonzero point {lean}`x` of index below {lean}`N`
that is at most every point of positive index below {lean}`N` is {lean}`etaPos α N`. -/
theorem etaPos_eq_of_forall_le {x : ℝ} {n₀ : ℕ} (hn₀ : n₀ < N) (hx : Int.fract (n₀ * α) = x)
    (hx0 : x ≠ 0) (hle : ∀ n, 0 < n → n < N → x ≤ Int.fract (n * α)) : etaPos α N = x := by
  have hmem : x ∈ orbitFract α N := hx ▸ fract_natCast_mul_mem_orbitFract α hn₀
  have h2 : 2 ≤ #(orbitFract α N) :=
    one_lt_card.2 ⟨0, zero_mem_orbitFract α (by omega), x, hmem, hx0.symm⟩
  refine (isLeast_etaPos h2).unique ⟨⟨mem_coe.2 hmem, hx0⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  obtain ⟨n, hn, rfl⟩ := mem_orbitFract.1 (mem_coe.1 hy)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp at hy0
  · exact hle n hn0 hn

/-- A characterization of {lean}`etaNeg α N`: if $`1 - x` is a point of index below {lean}`N` and
every point of index below {lean}`N` is at most $`1 - x`, then {lean}`etaNeg α N = x`. -/
theorem etaNeg_eq_of_forall_le {x : ℝ} {n₀ : ℕ} (hn₀ : n₀ < N)
    (hx : Int.fract (n₀ * α) = 1 - x) (hle : ∀ n < N, Int.fract (n * α) ≤ 1 - x) :
    etaNeg α N = x := by
  have h := (isGreatest_one_sub_etaNeg α (N := N) (by omega)).unique
    ⟨mem_coe.2 (hx ▸ fract_natCast_mul_mem_orbitFract α hn₀), fun y hy => by
      obtain ⟨n, hn, rfl⟩ := mem_orbitFract.1 (mem_coe.1 hy)
      exact hle n hn⟩
  linarith

/-- If the later of two points of the orbit is the larger one, they are at least {lean}`etaPos α N`
apart. -/
theorem etaPos_le_fract_sub_fract {i j : ℕ} (hij : i ≤ j) (hj : j < N)
    (h : Int.fract (i * α) < Int.fract (j * α)) :
    etaPos α N ≤ Int.fract (j * α) - Int.fract (i * α) := by
  rw [← Int.fract_natCast_sub_mul_of_le hij h.le]
  refine etaPos_le_of_mem (mem_orbitFract.2 ⟨j - i, by omega, rfl⟩) ?_
  rw [Int.fract_natCast_sub_mul_of_le hij h.le]
  exact (sub_pos.2 h).ne'

/-- If the later of two points of the orbit is the smaller one, they are at least {lean}`etaNeg α N`
apart. -/
theorem etaNeg_le_fract_sub_fract {i j : ℕ} (hij : i ≤ j) (hj : j < N)
    (h : Int.fract (j * α) < Int.fract (i * α)) :
    etaNeg α N ≤ Int.fract (i * α) - Int.fract (j * α) := by
  have h1 : Int.fract (↑(j - i) * α) ≤ 1 - etaNeg α N :=
    le_one_sub_etaNeg_of_mem (mem_orbitFract.2 ⟨j - i, by omega, rfl⟩)
  rw [Int.fract_natCast_sub_mul_of_lt hij h] at h1
  linarith

/-! ### The return indices

The return index {forward_lean}`returnPos α N` is the least natural number $`n` with
{forward_lean}`Int.fract (n * α) = etaPos α N`, and {forward_lean}`returnNeg α N` is the least
natural number $`n` with {forward_lean}`Int.fract (n * α) = 1 - etaNeg α N`. For $`0 < N` both are
indices below $`N`: {forward_lean}`returnNeg α N` is then the least index of the largest point, and
{forward_lean}`returnPos α N` is the least index of the least positive point when the orbit has at
least two points. When the orbit has at most one point, {forward_lean}`etaPos α N = 0` and
{forward_lean}`returnPos α N = 0`. -/

/-- The return index $`r^+`: the least index $`n` with
{forward_lean}`Int.fract (n * α) = etaPos α N`. When the orbit has at least two points, it is the
least index of the least positive point. -/
noncomputable def returnPos (α : ℝ) (N : ℕ) : ℕ :=
  sInf {n : ℕ | Int.fract (n * α) = etaPos α N}

/-- The return index $`r^-`: the least index $`n` with
{forward_lean}`Int.fract (n * α) = 1 - etaNeg α N`. For $`0 < N`, it is the least index of the
largest point. -/
noncomputable def returnNeg (α : ℝ) (N : ℕ) : ℕ :=
  sInf {n : ℕ | Int.fract (n * α) = 1 - etaNeg α N}

/-- The value {lean}`returnPos α N` only depends on the distinct points of index below
{lean}`#(orbitFract α N)`. -/
@[simp]
theorem returnPos_card_orbitFract (α : ℝ) (N : ℕ) :
    returnPos α #(orbitFract α N) = returnPos α N := by
  rw [returnPos, returnPos, etaPos_card_orbitFract]

/-- The value {lean}`returnNeg α N` only depends on the distinct points of index below
{lean}`#(orbitFract α N)`. -/
@[simp]
theorem returnNeg_card_orbitFract (α : ℝ) (N : ℕ) :
    returnNeg α #(orbitFract α N) = returnNeg α N := by
  rw [returnNeg, returnNeg, etaNeg_card_orbitFract]

/-- The index {lean}`returnPos α N` is at most every index of the point {lean}`etaPos α N`. -/
theorem returnPos_le {n : ℕ} (h : Int.fract (n * α) = etaPos α N) : returnPos α N ≤ n := by
  rw [returnPos]
  exact Nat.sInf_le h

/-- The index {lean}`returnNeg α N` is at most every index of the point {lean}`1 - etaNeg α N`. -/
theorem returnNeg_le {n : ℕ} (h : Int.fract (n * α) = 1 - etaNeg α N) : returnNeg α N ≤ n := by
  rw [returnNeg]
  exact Nat.sInf_le h

/-- For $`0 < N`, the point {lean}`etaPos α N` has an index below {lean}`N`: an index of the least
positive point when the orbit has at least two points, and the index $`0` otherwise. -/
private theorem exists_lt_fract_eq_etaPos (α : ℝ) (hN : 0 < N) :
    ∃ n < N, Int.fract (n * α) = etaPos α N := by
  rcases lt_or_ge #(orbitFract α N) 2 with h | h
  · exact ⟨0, hN, by simp [etaPos_of_card_lt_two h]⟩
  · exact mem_orbitFract.1 (mem_coe.1 (isLeast_etaPos h).1.1)

/-- For $`0 < N`, the largest point {lean}`1 - etaNeg α N` has an index below {lean}`N`. -/
private theorem exists_lt_fract_eq_one_sub_etaNeg (α : ℝ) (hN : 0 < N) :
    ∃ n < N, Int.fract (n * α) = 1 - etaNeg α N :=
  mem_orbitFract.1 (mem_coe.1 (isGreatest_one_sub_etaNeg α hN).1)

/-- The point of index {lean}`returnPos α N` is {lean}`etaPos α N`. -/
@[simp]
theorem fract_returnPos_mul (α : ℝ) (N : ℕ) : Int.fract (returnPos α N * α) = etaPos α N := by
  rw [returnPos]
  refine Nat.sInf_mem (s := {n : ℕ | Int.fract (n * α) = etaPos α N}) ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, by simp [etaPos_of_card_lt_two (α := α) (N := 0) (by simp)]⟩
  · obtain ⟨n, -, hn⟩ := exists_lt_fract_eq_etaPos α hN
    exact ⟨n, hn⟩

/-- The point of index {lean}`returnNeg α N` is {lean}`1 - etaNeg α N`. -/
@[simp]
theorem fract_returnNeg_mul (α : ℝ) (N : ℕ) :
    Int.fract (returnNeg α N * α) = 1 - etaNeg α N := by
  rw [returnNeg]
  refine Nat.sInf_mem (s := {n : ℕ | Int.fract (n * α) = 1 - etaNeg α N}) ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, by simp⟩
  · obtain ⟨n, -, hn⟩ := exists_lt_fract_eq_one_sub_etaNeg α hN
    exact ⟨n, hn⟩

/-- For $`0 < N`, {lean}`returnPos α N` is an index below {lean}`N`. -/
theorem returnPos_lt (α : ℝ) (hN : 0 < N) : returnPos α N < N := by
  obtain ⟨n, hnN, hn⟩ := exists_lt_fract_eq_etaPos α hN
  exact (returnPos_le hn).trans_lt hnN

/-- For $`0 < N`, {lean}`returnNeg α N` is an index below {lean}`N`. -/
theorem returnNeg_lt (α : ℝ) (hN : 0 < N) : returnNeg α N < N := by
  obtain ⟨n, hnN, hn⟩ := exists_lt_fract_eq_one_sub_etaNeg α hN
  exact (returnNeg_le hn).trans_lt hnN

/-- For $`0 < N`, {lean}`returnPos α N` is an index below the number {lean}`#(orbitFract α N)` of
distinct points. -/
theorem returnPos_lt_card_orbitFract (α : ℝ) (hN : 0 < N) :
    returnPos α N < #(orbitFract α N) := by
  rw [← returnPos_card_orbitFract]
  exact returnPos_lt α (card_pos.2 ⟨_, fract_natCast_mul_mem_orbitFract α hN⟩)

/-- For $`0 < N`, {lean}`returnNeg α N` is an index below the number {lean}`#(orbitFract α N)` of
distinct points. -/
theorem returnNeg_lt_card_orbitFract (α : ℝ) (hN : 0 < N) :
    returnNeg α N < #(orbitFract α N) := by
  rw [← returnNeg_card_orbitFract]
  exact returnNeg_lt α (card_pos.2 ⟨_, fract_natCast_mul_mem_orbitFract α hN⟩)

@[simp]
theorem returnPos_zero (α : ℝ) : returnPos α 0 = 0 :=
  Nat.le_zero.1 (returnPos_le (n := 0)
    (by simp [etaPos_of_card_lt_two (α := α) (N := 0) (by simp)]))

@[simp]
theorem returnNeg_zero (α : ℝ) : returnNeg α 0 = 0 :=
  Nat.le_zero.1 (returnNeg_le (n := 0) (by simp))

@[simp]
theorem returnPos_one (α : ℝ) : returnPos α 1 = 0 :=
  Nat.lt_one_iff.1 (returnPos_lt α one_pos)

@[simp]
theorem returnNeg_one (α : ℝ) : returnNeg α 1 = 0 :=
  Nat.lt_one_iff.1 (returnNeg_lt α one_pos)

/-- For irrational {lean}`α`, the index {lean}`returnPos α N` is the only index of the point
{lean}`etaPos α N`. -/
theorem returnPos_eq_of_irrational (hα : Irrational α) {n : ℕ}
    (h : Int.fract (n * α) = etaPos α N) : returnPos α N = n :=
  hα.injective_fract_natCast_mul ((fract_returnPos_mul α N).trans h.symm)

/-- For irrational {lean}`α`, the index {lean}`returnNeg α N` is the only index of the point
{lean}`1 - etaNeg α N`. -/
theorem returnNeg_eq_of_irrational (hα : Irrational α) {n : ℕ}
    (h : Int.fract (n * α) = 1 - etaNeg α N) : returnNeg α N = n :=
  hα.injective_fract_natCast_mul ((fract_returnNeg_mul α N).trans h.symm)

/-- The index {lean}`returnPos α N` is the only index below {lean}`#(orbitFract α N)` of the point
{lean}`etaPos α N`. When the first {lean}`N` points are distinct, this is every index below
{lean}`N`. -/
theorem eq_returnPos_iff {n : ℕ} (hn : n < #(orbitFract α N)) :
    n = returnPos α N ↔ Int.fract (n * α) = etaPos α N := by
  refine ⟨fun h => h ▸ fract_returnPos_mul α N, fun h => ?_⟩
  have hinj := card_orbitFract_eq_iff.1 (card_orbitFract_card_orbitFract α N)
  rw [← returnPos_card_orbitFract]
  refine hinj (Set.mem_Iio.2 hn) (Set.mem_Iio.2 (returnPos_lt α (by omega))) ?_
  dsimp only
  rw [fract_returnPos_mul, etaPos_card_orbitFract, h]

/-- The index {lean}`returnNeg α N` is the only index below {lean}`#(orbitFract α N)` of the point
{lean}`1 - etaNeg α N`. When the first {lean}`N` points are distinct, this is every index below
{lean}`N`. -/
theorem eq_returnNeg_iff {n : ℕ} (hn : n < #(orbitFract α N)) :
    n = returnNeg α N ↔ Int.fract (n * α) = 1 - etaNeg α N := by
  refine ⟨fun h => h ▸ fract_returnNeg_mul α N, fun h => ?_⟩
  have hinj := card_orbitFract_eq_iff.1 (card_orbitFract_card_orbitFract α N)
  rw [← returnNeg_card_orbitFract]
  refine hinj (Set.mem_Iio.2 hn) (Set.mem_Iio.2 (returnNeg_lt α (by omega))) ?_
  dsimp only
  rw [fract_returnNeg_mul, etaNeg_card_orbitFract, h]

/-! ### The three-gap theorem

Let $`r` be an index of the least positive point {forward_lean}`etaPos α N`, and $`s` an index of
the largest point {forward_lean}`1 - etaNeg α N`. The gap from a point $`x` to the next point $`y`
above it is {forward_lean}`etaPos α N` if $`x` has an index $`n` with $`n + r < N`, and it is
{forward_lean}`etaNeg α N` if $`x` has an index $`n` with $`s \le n < N`. If neither holds for any
index of $`x` and any such $`r` and $`s`, the gap is {forward_lean}`etaPos α N + etaNeg α N`; no
index $`m < N` of $`y` then has {forward_lean}`returnPos α N ≤ m`, since $`x` would have the index
{forward_lean}`m - returnPos α N`. For an index $`n < N` of $`x` it is enough to test the two return
indices, which are the least such $`r` and $`s`: this is {forward}`sub_eq_ite_of_isLeast`. -/

/-- If a point has an index {lean}`n` such that $`n + r` is still an index below {lean}`N`, where
{lean}`r` is an index of the least positive point, then the gap from this point is
{lean}`etaPos α N`. -/
theorem sub_eq_etaPos_of_add_lt {n r : ℕ} {y : ℝ} (hr : Int.fract (r * α) = etaPos α N)
    (hnr : n + r < N)
    (hy : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi (Int.fract (n * α))) y) :
    y - Int.fract (n * α) = etaPos α N := by
  obtain ⟨m, hm, rfl⟩ := mem_orbitFract.1 (mem_coe.1 hy.1.1)
  have hxy : Int.fract (n * α) < Int.fract (m * α) := hy.1.2
  have ha : 0 < etaPos α N :=
    etaPos_pos (one_lt_card.2
      ⟨_, fract_natCast_mul_mem_orbitFract α (Nat.lt_of_add_right_lt hnr), _,
        fract_natCast_mul_mem_orbitFract α hm, hxy.ne⟩)
  have hm1 := Int.fract_lt_one (m * α)
  have hnr' := fract_natCast_mul_mem_orbitFract α hnr
  rcases lt_or_ge (Int.fract (n * α) + Int.fract (r * α)) 1 with h | h
  · -- The point of index `n + r` is `x + etaPos α N`, and `y` is not above it.
    have h2 := Int.fract_natCast_add_mul_of_lt h
    have h3 := hy.2 ⟨mem_coe.2 hnr', by rw [Set.mem_Ioi, h2]; linarith⟩
    rcases lt_or_ge n m with hnm | hmn
    · -- The point `y` comes later than `x`, so it is at least `etaPos α N` above it.
      have h1 := etaPos_le_fract_sub_fract hnm.le hm hxy
      linarith
    · have h4 := Int.fract_natCast_sub_mul_of_le (i := m) (j := n + r) (by omega) h3
      by_contra hne
      have h5 := etaPos_le_of_mem
        (fract_natCast_mul_mem_orbitFract α (N := N) (n := n + r - m) (by omega))
        (by rw [h4]; intro h0; apply hne; linarith)
      rw [h4] at h5
      linarith
  · -- The point of index `n + r` would be `0`.
    have h2 := Int.fract_natCast_add_mul_of_le h
    have h3 : Int.fract (↑(n + r) * α) = 0 := by
      by_contra h0
      have := etaPos_le_of_mem hnr' h0
      linarith
    rcases lt_or_ge n m with hnm | hmn
    · have h1 := etaPos_le_fract_sub_fract hnm.le hm hxy
      linarith
    · -- Then `1 - y` is a point below `etaPos α N`.
      have h4 := Int.fract_natCast_sub_mul_of_lt (i := m) (j := n + r) (by omega)
        (by rw [h3]; linarith [Int.fract_nonneg (n * α)])
      have h5 := etaPos_le_of_mem
        (fract_natCast_mul_mem_orbitFract α (N := N) (n := n + r - m) (by omega))
        (by rw [h4, h3]; intro h0; linarith)
      rw [h4, h3] at h5
      linarith

/-- If a point has an index {lean}`n` with $`s \le n`, where {lean}`s` is an index of the largest
point, and it is not the largest point, then the gap from this point is {lean}`etaNeg α N`. -/
theorem sub_eq_etaNeg_of_le {n s : ℕ} {y : ℝ} (hs : Int.fract (s * α) = 1 - etaNeg α N)
    (hsn : s ≤ n) (hn : n < N)
    (hy : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi (Int.fract (n * α))) y) :
    y - Int.fract (n * α) = etaNeg α N := by
  obtain ⟨m, hm, rfl⟩ := mem_orbitFract.1 (mem_coe.1 hy.1.1)
  have hxy : Int.fract (n * α) < Int.fract (m * α) := hy.1.2
  have hb := etaNeg_pos α N
  have h1 := le_one_sub_etaNeg_of_mem (fract_natCast_mul_mem_orbitFract α hm)
  -- The point of index `n - s` is `x + etaNeg α N`, and `y` is not below it.
  have h2 := Int.fract_natCast_sub_mul_of_lt (a := α) hsn (by linarith)
  have h3 := hy.2 ⟨mem_coe.2 (fract_natCast_mul_mem_orbitFract α (N := N) (n := n - s) (by omega)),
    by rw [Set.mem_Ioi, h2]; linarith⟩
  rcases lt_or_ge m n with hmn | hnm
  · have := etaNeg_le_fract_sub_fract hmn.le hn hxy
    linarith
  · by_contra hne
    have h4 : Int.fract (m * α) < Int.fract (↑(n - s) * α) :=
      lt_of_le_of_ne h3 (by rw [h2]; intro h0; apply hne; linarith)
    have := etaNeg_le_fract_sub_fract (i := n - s) (j := m) (by omega) hm h4
    linarith

/-- If the point $`y` next above the point {lean}`x` has an index {lean}`m` with $`r \le m`, where
{lean}`r` is an index of the least positive point, then {lean}`x` has the index $`m - r`. -/
private theorem fract_natCast_sub_mul_eq_of_isLeast {m r : ℕ} {x : ℝ}
    (hr : Int.fract (r * α) = etaPos α N) (hrm : r ≤ m) (hm : m < N) (hx : x ∈ orbitFract α N)
    (hy : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi x) (Int.fract (m * α))) :
    Int.fract (↑(m - r) * α) = x := by
  obtain ⟨n, hn, rfl⟩ := mem_orbitFract.1 hx
  have hxy : Int.fract (n * α) < Int.fract (m * α) := hy.1.2
  have hm' := fract_natCast_mul_mem_orbitFract α hm
  have ha : 0 < etaPos α N := etaPos_pos (one_lt_card.2 ⟨_, hx, _, hm', hxy.ne⟩)
  have h1 := etaPos_le_of_mem hm' (by intro h0; linarith [Int.fract_nonneg (n * α)])
  have h2 := Int.fract_natCast_sub_mul_of_le (a := α) hrm (by linarith)
  have h3 : Int.fract (↑(m - r) * α) ≤ Int.fract (n * α) := by
    by_contra h
    have := hy.2 ⟨mem_coe.2 (fract_natCast_mul_mem_orbitFract α (N := N) (n := m - r) (by omega)),
      not_le.1 h⟩
    linarith
  rcases lt_trichotomy n (m - r) with h | h | h
  · have := etaPos_le_fract_sub_fract (i := n) (j := m) (by omega) hm hxy
    linarith
  · rw [h]
  · by_contra hne
    have := etaPos_le_fract_sub_fract (i := m - r) (j := n) h.le hn (lt_of_le_of_ne h3 hne)
    linarith

/-- Let {lean}`r` be the least index of the least positive point and {lean}`s` an index of the
largest point. If a point has an index {lean}`n` with $`n < s` such that $`n + r` is not an index
below {lean}`N`, then the gap from this point is at most {lean}`etaPos α N + etaNeg α N`. -/
private theorem sub_le_etaPos_add_etaNeg {n r s : ℕ} {y : ℝ} (hr : Int.fract (r * α) = etaPos α N)
    (hrmin : ∀ j : ℕ, Int.fract (j * α) = etaPos α N → r ≤ j)
    (hs : Int.fract (s * α) = 1 - etaNeg α N) (hrN : r < N) (hsN : s < N) (hns : n < s)
    (hnr : N ≤ n + r)
    (hy : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi (Int.fract (n * α))) y) :
    y - Int.fract (n * α) ≤ etaPos α N + etaNeg α N := by
  have hxy : Int.fract (n * α) < y := hy.1.2
  have hyb := le_one_sub_etaNeg_of_mem (mem_coe.1 hy.1.1)
  have har := le_one_sub_etaNeg_of_mem (fract_natCast_mul_mem_orbitFract α hrN)
  have ha : 0 < etaPos α N :=
    etaPos_pos (one_lt_card.2 ⟨_, fract_natCast_mul_mem_orbitFract α (hns.trans hsN), _,
      mem_coe.1 hy.1.1, hxy.ne⟩)
  have hb := etaNeg_pos α N
  -- The point of index `n + r - s` is not `0`, since `r` is the least index of its point.
  have key : Int.fract (↑(n + r - s) * α) ≠ 0 := by
    intro h0
    have h1 := Int.fract_natCast_sub_mul_of_le (i := n + r - s) (j := r) (by omega)
      (by rw [h0]; exact Int.fract_nonneg _)
    have := hrmin _ (by rw [h1, h0, sub_zero, hr])
    omega
  have hmem := fract_natCast_mul_mem_orbitFract α (N := N) (n := n + r - s) (by omega)
  -- So it is `x + etaPos α N + etaNeg α N`, a point above `x`.
  rcases lt_or_ge (Int.fract (n * α) + Int.fract (r * α)) 1 with h | h
  · have h1 := Int.fract_natCast_add_mul_of_lt h
    rcases lt_or_ge (Int.fract (↑(n + r) * α)) (Int.fract (s * α)) with h2 | h2
    · have h3 := Int.fract_natCast_sub_mul_of_lt (i := s) (j := n + r) (by omega) h2
      have := hy.2 ⟨mem_coe.2 hmem, by rw [Set.mem_Ioi, h3]; linarith⟩
      linarith
    · have h3 := Int.fract_natCast_sub_mul_of_le (i := s) (j := n + r) (by omega) h2
      have := etaPos_le_of_mem hmem key
      linarith
  · have h1 := Int.fract_natCast_add_mul_of_le h
    have h3 := Int.fract_natCast_sub_mul_of_lt (a := α) (i := s) (j := n + r) (by omega)
      (by linarith)
    have := etaPos_le_of_mem hmem key
    linarith

/-- Let {lean}`r` and {lean}`s` be the least indices of the least positive point and of the largest
point. If the point of index $`n < s` is below the point of index $`m < r`, then the two points are
at least {lean}`etaPos α N + etaNeg α N` apart. -/
private theorem etaPos_add_etaNeg_le_fract_sub_fract {n m r s : ℕ}
    (hr : Int.fract (r * α) = etaPos α N)
    (hrmin : ∀ j : ℕ, Int.fract (j * α) = etaPos α N → r ≤ j)
    (hs : Int.fract (s * α) = 1 - etaNeg α N)
    (hsmin : ∀ j : ℕ, Int.fract (j * α) = 1 - etaNeg α N → s ≤ j) (hrN : r < N) (hsN : s < N)
    (hns : n < s) (hmr : m < r) (h : Int.fract (n * α) < Int.fract (m * α)) :
    etaPos α N + etaNeg α N ≤ Int.fract (m * α) - Int.fract (n * α) := by
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · -- The difference is the point of index `m - n`, which comes before the index `r`.
    have h1 := Int.fract_natCast_sub_mul_of_le hnm.le h.le
    rcases lt_or_ge (Int.fract (r * α)) (Int.fract (↑(m - n) * α)) with h2 | h2
    · have h3 := Int.fract_natCast_sub_mul_of_lt (i := m - n) (j := r) (by omega) h2
      have := le_one_sub_etaNeg_of_mem
        (fract_natCast_mul_mem_orbitFract α (N := N) (n := r - (m - n)) (by omega))
      linarith
    · have h3 := etaPos_le_fract_sub_fract (N := N) hnm.le (by omega) h
      have := hrmin (m - n) (by linarith)
      omega
  · exact absurd h (lt_irrefl _)
  · -- One minus the difference is the point of index `n - m`, which comes before the index `s`.
    have h1 := Int.fract_natCast_sub_mul_of_lt hmn.le h
    have h2 := le_one_sub_etaNeg_of_mem
      (fract_natCast_mul_mem_orbitFract α (N := N) (n := n - m) (by omega))
    have h3 := Int.fract_natCast_sub_mul_of_le (a := α) (i := n - m) (j := s) (by omega)
      (by linarith)
    rcases eq_or_ne (Int.fract (↑(s - (n - m)) * α)) 0 with h4 | h4
    · have := hsmin (n - m) (by linarith)
      omega
    · have := etaPos_le_of_mem
        (fract_natCast_mul_mem_orbitFract α (N := N) (n := s - (n - m)) (by omega)) h4
      linarith

/-- If a point has an index {lean}`n` such that $`n + r` is not an index below {lean}`N` for any
index $`r` of the least positive point, and such that $`n < s` for every index $`s` of the largest
point, then the gap from this point is {lean}`etaPos α N + etaNeg α N`. -/
theorem sub_eq_etaPos_add_etaNeg {n : ℕ} {y : ℝ}
    (hr : ∀ j : ℕ, Int.fract (j * α) = etaPos α N → N ≤ n + j)
    (hs : ∀ j : ℕ, Int.fract (j * α) = 1 - etaNeg α N → n < j)
    (hy : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi (Int.fract (n * α))) y) :
    y - Int.fract (n * α) = etaPos α N + etaNeg α N := by
  obtain ⟨m, hm, rfl⟩ := mem_orbitFract.1 (mem_coe.1 hy.1.1)
  have hN : 0 < N := Nat.zero_lt_of_lt hm
  -- The return indices are the least indices of the least positive point and of the largest
  -- point.
  have hr' := fract_returnPos_mul α N
  have hs' := fract_returnNeg_mul α N
  have hrN := returnPos_lt α hN
  have hsN := returnNeg_lt α hN
  have hns : n < returnNeg α N := hs _ hs'
  have hnr : N ≤ n + returnPos α N := hr _ hr'
  have hx := fract_natCast_mul_mem_orbitFract α (hns.trans hsN)
  -- The index `m < N` of `y` is below `returnPos α N` (indices of `y` from `N` on need not be):
  -- otherwise the point of index `n` would have the index `m - returnPos α N` too, and the point
  -- of index `returnNeg α N - (n - (m - returnPos α N))` would be the largest point.
  have hmr : m < returnPos α N := by
    by_contra hC
    have h := fract_natCast_sub_mul_eq_of_isLeast hr' (not_lt.1 hC) hm hx hy
    have h0 := Int.fract_natCast_sub_mul_of_le (a := α) (i := m - returnPos α N) (j := n)
      (by omega) h.le
    rw [h, sub_self] at h0
    have h1 := Int.fract_natCast_sub_mul_of_le (a := α) (i := n - (m - returnPos α N))
      (j := returnNeg α N) (by omega) (by rw [h0]; exact Int.fract_nonneg _)
    have := returnNeg_le (α := α) (N := N) (n := returnNeg α N - (n - (m - returnPos α N)))
      (by rw [h1, h0, sub_zero, hs'])
    omega
  exact le_antisymm
    (sub_le_etaPos_add_etaNeg hr' (fun _ => returnPos_le) hs' hrN hsN hns hnr hy)
    (etaPos_add_etaNeg_le_fract_sub_fract hr' (fun _ => returnPos_le) hs'
      (fun _ => returnNeg_le) hrN hsN hns hmr hy.1.2)

/-- The gap from the point of index $`n < N` to the next point {lean}`y` above it, through the
return indices: it is {lean}`etaPos α N` if {lean}`n + returnPos α N < N`, otherwise
{lean}`etaNeg α N` if {lean}`returnNeg α N ≤ n`, and otherwise {lean}`etaPos α N + etaNeg α N`. The
points of index below {lean}`N` need not be distinct. -/
theorem sub_eq_ite_of_isLeast {n : ℕ} {y : ℝ} (hn : n < N)
    (hy : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi (Int.fract (n * α))) y) :
    y - Int.fract (n * α) = if n + returnPos α N < N then etaPos α N
      else if returnNeg α N ≤ n then etaNeg α N else etaPos α N + etaNeg α N := by
  split_ifs with h1 h2
  · exact sub_eq_etaPos_of_add_lt (fract_returnPos_mul α N) h1 hy
  · exact sub_eq_etaNeg_of_le (fract_returnNeg_mul α N) h2 hn hy
  · -- The return indices are at most every index of their points.
    refine sub_eq_etaPos_add_etaNeg (fun j hj => ?_) (fun j hj => ?_) hy
    · have := returnPos_le hj
      omega
    · have := returnNeg_le hj
      omega

/-- The gap from a point {lean}`x` of the orbit to the next point {lean}`y` above it is
{lean}`etaPos α N`, {lean}`etaNeg α N` or {lean}`etaPos α N + etaNeg α N`. -/
theorem sub_eq_etaPos_or_etaNeg_or_add {x y : ℝ} (hx : x ∈ orbitFract α N)
    (hy : IsLeast ((orbitFract α N : Set ℝ) ∩ Set.Ioi x) y) :
    y - x = etaPos α N ∨ y - x = etaNeg α N ∨ y - x = etaPos α N + etaNeg α N := by
  obtain ⟨n, hn, rfl⟩ := mem_orbitFract.1 hx
  rw [sub_eq_ite_of_isLeast hn hy]
  split_ifs <;> simp

/-- *The three-gap theorem*, in its sharp form: every gap is one of {lean}`etaPos α N`,
{lean}`etaNeg α N` and {lean}`etaPos α N + etaNeg α N`. This holds for every real {lean}`α`,
rational or not, and for every {lean}`N`: when the orbit has a single point, the only gap is
{lean}`1 = etaNeg α N`. -/
theorem gaps_toFinset_subset (α : ℝ) (N : ℕ) :
    (gaps α N).toFinset ⊆ {etaPos α N, etaNeg α N, etaPos α N + etaNeg α N} := by
  intro g hg
  obtain ⟨y, hy, ⟨z, hz, rfl⟩ | ⟨hy', rfl⟩⟩ :=
    mem_gaps_iff_exists.1 (Multiset.mem_toFinset.1 hg)
  · simpa using sub_eq_etaPos_or_etaNeg_or_add hy hz
  · have hN' : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
    rw [hy'.unique (isGreatest_one_sub_etaNeg α hN'), sub_sub_cancel]
    simp

/-- *The three-gap theorem*: the points $`0, \alpha, \ldots, (N - 1) \cdot \alpha` cut the circle
$`\mathbb{R} / \mathbb{Z}` into arcs of at most three distinct lengths. -/
theorem card_toFinset_gaps_le_three (α : ℝ) (N : ℕ) : #(gaps α N).toFinset ≤ 3 :=
  (card_le_card (gaps_toFinset_subset α N)).trans card_le_three

/-- When exactly three gap lengths occur, they are {lean}`etaPos α N`, {lean}`etaNeg α N` and
{lean}`etaPos α N + etaNeg α N`. -/
theorem toFinset_gaps_eq_of_card_eq_three (h : #(gaps α N).toFinset = 3) :
    (gaps α N).toFinset = {etaPos α N, etaNeg α N, etaPos α N + etaNeg α N} :=
  eq_of_subset_of_card_le (gaps_toFinset_subset α N) (card_le_three.trans_eq h.symm)

/-! ### The multiplicities

Write {forward_lean}`K = #(orbitFract α N)` for the number of points; the points of index below $`K`
are distinct, and they are all the first $`N` points ({forward}`orbitFract_card_orbitFract`), so
that the gaps, the two lengths and the two return indices at $`N` are those at $`K`. Assume
$`2 \le K`. By {forward}`sub_eq_ite_of_isLeast` at $`K`, the gap from the point of index $`n < K` is
{forward_lean}`etaPos α N` for the {forward_lean}`K - returnPos α N` indices with
{forward_lean}`n + returnPos α N < K`, it is {forward_lean}`etaNeg α N` for the
{forward_lean}`K - returnNeg α N` indices with {forward_lean}`returnNeg α N ≤ n ∧ n < K`, and it is
{forward_lean}`etaPos α N + etaNeg α N` for the other
{forward_lean}`returnPos α N + returnNeg α N - K` indices $`n < K`. So the multiset of gaps is the
sum of three blocks of these sizes. Two of the three lengths can be equal, and their blocks then
add. When {forward_lean}`etaPos α N ≠ etaNeg α N`, as for irrational $`\alpha`, the three lengths
are distinct and the sizes of the blocks are their multiplicities. For irrational $`\alpha`,
$`K = N`.

The proofs are first made when the first $`N` points are distinct, $`K = N`, and then carried over
to every $`N` through $`K`. -/

private theorem le_returnPos_add_returnNeg_of_card_eq (hN : 2 ≤ N) (h : #(orbitFract α N) = N) :
    N ≤ returnPos α N + returnNeg α N := by
  have hcard : 2 ≤ #(orbitFract α N) := h.symm ▸ hN
  have hr := fract_returnPos_mul α N
  have hs := fract_returnNeg_mul α N
  have ha := etaPos_pos hcard
  have hb := etaNeg_pos α N
  by_contra hlt
  have hmem := fract_natCast_mul_mem_orbitFract α (N := N)
    (n := returnPos α N + returnNeg α N) (by omega)
  rcases lt_or_ge (Int.fract (returnPos α N * α) + Int.fract (returnNeg α N * α)) 1 with h1 | h1
  · -- The point of index `returnPos α N + returnNeg α N` would be above the largest point.
    have h2 := Int.fract_natCast_add_mul_of_lt h1
    have := le_one_sub_etaNeg_of_mem hmem
    linarith
  · -- It would be a point below `etaPos α N`, hence the point `0` of index `0`.
    have h2 := Int.fract_natCast_add_mul_of_le h1
    have h0 : Int.fract (↑(returnPos α N + returnNeg α N) * α) = 0 := by
      by_contra h0
      have := etaPos_le_of_mem hmem h0
      linarith
    have h3 : returnPos α N + returnNeg α N = 0 :=
      card_orbitFract_eq_iff.1 h (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
        (by simpa using h0)
    have h4 : returnPos α N = 0 := by omega
    rw [h4, Nat.cast_zero, zero_mul, Int.fract_zero] at hr
    linarith

/-- When there are at least two points, the two return indices add up to at least the number
{lean}`#(orbitFract α N)` of points. -/
theorem le_returnPos_add_returnNeg (hN : 2 ≤ #(orbitFract α N)) :
    #(orbitFract α N) ≤ returnPos α N + returnNeg α N := by
  have := le_returnPos_add_returnNeg_of_card_eq hN (card_orbitFract_card_orbitFract α N)
  rwa [returnPos_card_orbitFract, returnNeg_card_orbitFract] at this

private theorem gaps_eq_map_range_of_card_eq (hN : 2 ≤ N) (h : #(orbitFract α N) = N) :
    gaps α N = (Multiset.range N).map fun n =>
      if n + returnPos α N < N then etaPos α N
      else if returnNeg α N ≤ n then etaNeg α N else etaPos α N + etaNeg α N := by
  have hinj := card_orbitFract_eq_iff.1 h
  have hsN := returnNeg_lt α (N := N) (by omega)
  have hrs := le_returnPos_add_returnNeg_of_card_eq hN h
  -- The function `F` sends the point of index `n < N` to the gap `c n` from it.
  let c : ℕ → ℝ := fun n => if n + returnPos α N < N then etaPos α N
    else if returnNeg α N ≤ n then etaNeg α N else etaPos α N + etaNeg α N
  let F : ℝ → ℝ := fun y => c (Function.invFunOn (fun n : ℕ => Int.fract (n * α)) (Set.Iio N) y)
  have hF : ∀ n < N, F (Int.fract (n * α)) = c n := fun n hn =>
    congrArg c (hinj.leftInvOn_invFunOn (Set.mem_Iio.2 hn))
  refine (gaps_eq_coe α N |>.trans (coe_zipWith_sub_sort_tail_append_singleton_eq_map _ _
    (F := F) fun y hy => ?_)).trans ?_
  · obtain ⟨n, hn, rfl⟩ := mem_orbitFract.1 hy
    rw [hF n hn]
    refine ⟨fun z hz => (sub_eq_ite_of_isLeast hn hz).symm, fun hmax => ?_⟩
    -- The largest point has the index `returnNeg α N` only, which is in the second case.
    have hmax' := hmax.unique (isGreatest_one_sub_etaNeg α (N := N) (by omega))
    have hns : n = returnNeg α N :=
      hinj (Set.mem_Iio.2 hn) (Set.mem_Iio.2 hsN) (hmax'.trans (fract_returnNeg_mul α N).symm)
    have hnr : ¬n + returnPos α N < N := by omega
    simp only [c, ite_eq_right hnr, ite_eq_left hns.ge, hmax', sub_sub_cancel]
  · -- The points of index below `N` are distinct, so their multiset is the image of the indices.
    rw [orbitFract, image_val_of_injOn (by rwa [coe_range]), range_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun n hn => hF n (Multiset.mem_range.1 hn)

/-- When there are at least two points, the multiset of gaps is the image of the indices
{forward_lean}`n < #(orbitFract α N)` under the gap from the point of index $`n`: this gap is
{lean}`etaPos α N` if {forward_lean}`n + returnPos α N < #(orbitFract α N)`, otherwise
{lean}`etaNeg α N` if {forward_lean}`returnNeg α N ≤ n`, and otherwise
{lean}`etaPos α N + etaNeg α N`. When the first {lean}`N` points are distinct,
{lean}`#(orbitFract α N) = N`. -/
theorem gaps_eq_map_range (hN : 2 ≤ #(orbitFract α N)) :
    gaps α N = (Multiset.range #(orbitFract α N)).map fun n =>
      if n + returnPos α N < #(orbitFract α N) then etaPos α N
      else if returnNeg α N ≤ n then etaNeg α N else etaPos α N + etaNeg α N := by
  have := gaps_eq_map_range_of_card_eq hN (card_orbitFract_card_orbitFract α N)
  rwa [gaps_card_orbitFract, returnPos_card_orbitFract, returnNeg_card_orbitFract,
    etaPos_card_orbitFract, etaNeg_card_orbitFract] at this

private theorem gaps_eq_replicate_add_of_card_eq (hN : 2 ≤ N) (h : #(orbitFract α N) = N) :
    gaps α N = Multiset.replicate (N - returnPos α N) (etaPos α N) +
      Multiset.replicate (N - returnNeg α N) (etaNeg α N) +
        Multiset.replicate (returnPos α N + returnNeg α N - N) (etaPos α N + etaNeg α N) := by
  have hrN := returnPos_lt α (N := N) (by omega)
  have hsN := returnNeg_lt α (N := N) (by omega)
  have hrs := le_returnPos_add_returnNeg_of_card_eq hN h
  -- The endpoints of the middle interval of indices, and its size.
  have hmid : N - returnPos α N ≤ returnNeg α N := by omega
  have hsize : returnNeg α N - (N - returnPos α N) = returnPos α N + returnNeg α N - N := by omega
  set c : ℕ → ℝ := fun n => if n + returnPos α N < N then etaPos α N
    else if returnNeg α N ≤ n then etaNeg α N else etaPos α N + etaNeg α N
  -- The indices below `N`, as the multiset `Multiset.Ico 0 N`, split into the indices below
  -- `N - returnPos α N`, then those below `returnNeg α N`, then the others.
  have hrange : Multiset.range N = Multiset.Ico 0 N := congrArg Finset.val (range_eq_Ico N)
  have hsplit : Multiset.range N = Multiset.Ico 0 (N - returnPos α N) +
      Multiset.Ico (N - returnPos α N) (returnNeg α N) + Multiset.Ico (returnNeg α N) N := by
    rw [hrange, Multiset.Ico_add_Ico_eq_Ico (Nat.zero_le _) hmid,
      Multiset.Ico_add_Ico_eq_Ico (Nat.zero_le _) hsN.le]
  -- On an interval of indices where `c` is constant, its values form a block.
  have hblock : ∀ (a b : ℕ) (x : ℝ), (∀ n ∈ Multiset.Ico a b, c n = x) →
      (Multiset.Ico a b).map c = Multiset.replicate (b - a) x := fun a b x hx => by
    rw [Multiset.map_congr rfl hx, Multiset.map_const']
    exact congrArg (Multiset.replicate · x) (Nat.card_Ico a b)
  have hpos := hblock 0 (N - returnPos α N) (etaPos α N) fun n hn =>
    ite_eq_left (by have := Multiset.mem_Ico.1 hn; omega)
  have hsum := hblock (N - returnPos α N) (returnNeg α N) (etaPos α N + etaNeg α N) fun n hn =>
    (ite_eq_right (by have := Multiset.mem_Ico.1 hn; omega)).trans
      (ite_eq_right (by have := Multiset.mem_Ico.1 hn; omega))
  have hneg := hblock (returnNeg α N) N (etaNeg α N) fun n hn =>
    (ite_eq_right (by have := Multiset.mem_Ico.1 hn; omega)).trans
      (ite_eq_left (by have := Multiset.mem_Ico.1 hn; omega))
  rw [Nat.sub_zero] at hpos
  rw [hsize] at hsum
  calc gaps α N = (Multiset.range N).map c := gaps_eq_map_range_of_card_eq hN h
    _ = (Multiset.Ico 0 (N - returnPos α N)).map c +
          (Multiset.Ico (N - returnPos α N) (returnNeg α N)).map c +
            (Multiset.Ico (returnNeg α N) N).map c := by
      rw [congrArg (Multiset.map c) hsplit, Multiset.map_add, Multiset.map_add]
    -- The middle block is the last summand of the statement.
    _ = _ := by rw [hpos, hsum, hneg, add_right_comm]

/-- *The three blocks of gaps.* When there are at least two points, the multiset of gaps is the sum
of three blocks: {lean}`#(orbitFract α N) - returnPos α N` copies of {lean}`etaPos α N`,
{lean}`#(orbitFract α N) - returnNeg α N` copies of {lean}`etaNeg α N` and
{lean}`returnPos α N + returnNeg α N - #(orbitFract α N)` copies of {lean}`etaPos α N + etaNeg α N`.
When the first {lean}`N` points are distinct, {lean}`#(orbitFract α N) = N`. The size of a block is
the multiplicity of its length only when the other two lengths differ from it: the blocks of two
equal lengths add. -/
theorem gaps_eq_replicate_add (hN : 2 ≤ #(orbitFract α N)) :
    gaps α N = Multiset.replicate (#(orbitFract α N) - returnPos α N) (etaPos α N) +
      Multiset.replicate (#(orbitFract α N) - returnNeg α N) (etaNeg α N) +
        Multiset.replicate (returnPos α N + returnNeg α N - #(orbitFract α N))
          (etaPos α N + etaNeg α N) := by
  have := gaps_eq_replicate_add_of_card_eq hN (card_orbitFract_card_orbitFract α N)
  rwa [gaps_card_orbitFract, returnPos_card_orbitFract, returnNeg_card_orbitFract,
    etaPos_card_orbitFract, etaNeg_card_orbitFract] at this

/-- For irrational {lean}`α`, the two return lengths are different. -/
theorem etaPos_ne_etaNeg (hα : Irrational α) (N : ℕ) : etaPos α N ≠ etaNeg α N := by
  have h := card_orbitFract_of_irrational hα N
  rcases lt_or_ge N 2 with hN | hN
  · rw [etaPos_of_card_lt_two (h.trans_lt hN)]
    exact (etaNeg_pos α N).ne
  intro heq
  have hr := fract_returnPos_mul α N
  have hs := fract_returnNeg_mul α N
  have h2 := Int.fract_natCast_add_mul_of_le (a := α) (i := returnPos α N)
    (j := returnNeg α N) (by rw [hr, hs, heq, add_sub_cancel])
  rw [hr, hs, heq, add_sub_cancel, sub_self] at h2
  have h3 : returnPos α N + returnNeg α N = 0 :=
    hα.injective_fract_natCast_mul (by simpa using h2)
  have := le_returnPos_add_returnNeg (α := α) (N := N) (by omega)
  omega

/-- *Multiplicity of the gap {lean}`etaPos α N`*: when there are at least two points and
{lean}`etaPos α N ≠ etaNeg α N`, it occurs {lean}`#(orbitFract α N) - returnPos α N` times. -/
theorem count_etaPos_gaps (hN : 2 ≤ #(orbitFract α N)) (hne : etaPos α N ≠ etaNeg α N) :
    (gaps α N).count (etaPos α N) = #(orbitFract α N) - returnPos α N := by
  simp [gaps_eq_replicate_add hN, Multiset.count_replicate, hne.symm, (etaNeg_pos α N).ne']

/-- *Multiplicity of the gap {lean}`etaNeg α N`*: when {lean}`etaPos α N ≠ etaNeg α N`, it occurs
{lean}`#(orbitFract α N) - returnNeg α N` times. -/
theorem count_etaNeg_gaps (hne : etaPos α N ≠ etaNeg α N) :
    (gaps α N).count (etaNeg α N) = #(orbitFract α N) - returnNeg α N := by
  rcases lt_or_ge #(orbitFract α N) 2 with hN | hN
  · -- With at most one point, pass to the points of index below `#(orbitFract α N) ≤ 1`.
    rw [← gaps_card_orbitFract, ← etaNeg_card_orbitFract, ← returnNeg_card_orbitFract]
    obtain h | h : #(orbitFract α N) = 0 ∨ #(orbitFract α N) = 1 := by omega
    · rw [h]
      simp
    · rw [h]
      simp [etaNeg]
  · simp [gaps_eq_replicate_add hN, Multiset.count_replicate, hne, (etaPos_pos hN).ne']

/-- *Multiplicity of the gap {lean}`etaPos α N + etaNeg α N`*: when there are at least two points,
it occurs {lean}`returnPos α N + returnNeg α N - #(orbitFract α N)` times, also when
{lean}`etaPos α N` and {lean}`etaNeg α N` are equal. -/
theorem count_etaPos_add_etaNeg_gaps (hN : 2 ≤ #(orbitFract α N)) :
    (gaps α N).count (etaPos α N + etaNeg α N) =
      returnPos α N + returnNeg α N - #(orbitFract α N) := by
  simp [gaps_eq_replicate_add hN, Multiset.count_replicate, (etaPos_pos hN).ne',
    (etaNeg_pos α N).ne']

/-- For irrational {lean}`α` and $`2 \le N`, the gap {lean}`etaPos α N` occurs
{lean}`N - returnPos α N` times. -/
theorem count_etaPos_gaps_of_irrational (hα : Irrational α) (hN : 2 ≤ N) :
    (gaps α N).count (etaPos α N) = N - returnPos α N := by
  have h := card_orbitFract_of_irrational hα N
  have := count_etaPos_gaps (by omega) (etaPos_ne_etaNeg hα N)
  rwa [h] at this

/-- For irrational {lean}`α`, the gap {lean}`etaNeg α N` occurs {lean}`N - returnNeg α N` times. -/
theorem count_etaNeg_gaps_of_irrational (hα : Irrational α) (N : ℕ) :
    (gaps α N).count (etaNeg α N) = N - returnNeg α N := by
  have := count_etaNeg_gaps (etaPos_ne_etaNeg hα N)
  rwa [card_orbitFract_of_irrational hα N] at this

/-- For irrational {lean}`α` and $`2 \le N`, the gap {lean}`etaPos α N + etaNeg α N` occurs
{lean}`returnPos α N + returnNeg α N - N` times. -/
theorem count_etaPos_add_etaNeg_gaps_of_irrational (hα : Irrational α) (hN : 2 ≤ N) :
    (gaps α N).count (etaPos α N + etaNeg α N) = returnPos α N + returnNeg α N - N := by
  have h := card_orbitFract_of_irrational hα N
  have := count_etaPos_add_etaNeg_gaps (α := α) (N := N) (by omega)
  rwa [h] at this

end Rotation

end TauCeti
