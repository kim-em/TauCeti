/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Halves, rational casts, and linear forms on nonempty intervals

This file splits a nonempty closed interval $`[a, b]` of an ordered field at its midpoint, into
the lower half $`[a, (a + b) / 2]` and the upper half $`[(a + b) / 2, b]`. Each half lies in the
interval and has half its length. Repeated halving is the basic step of interval bisection.

It also shows that nested rational intervals span nested intervals of every ordered field.

Finally, for coefficients $`c` in a nonunital nonassociative ring with a linear order, not
necessarily compatible with the ring operations, and a finite family of intervals $`X`, there are
two points with coordinates in the intervals $`X(j)` at which the values of the linear form
$`x \mapsto \sum_j c(j) \cdot x(j)` differ by exactly
$`\sum_j |c(j)| \cdot (\operatorname{snd}(X(j)) - \operatorname{fst}(X(j)))`.

## Main definitions

* {forward}`NonemptyInterval.lowerHalf`, {forward}`NonemptyInterval.upperHalf`: the halves
  $`[a, (a + b) / 2]` and $`[(a + b) / 2, b]` of an interval $`[a, b]`.

## Main results

* {forward}`NonemptyInterval.lowerHalf_le`, {forward}`NonemptyInterval.upperHalf_le`: each half lies
  in the interval.
* {forward}`NonemptyInterval.length_lowerHalf`, {forward}`NonemptyInterval.length_upperHalf`: each
  half has half the length of the interval.
* {forward}`NonemptyInterval.abs_fst_add_snd_div_two_le_of_le`: the midpoint of an interval inside
  $`[a, b]` has absolute value at most $`|a| + |b|`.
* {forward}`NonemptyInterval.Icc_ratCast_subset_Icc_ratCast`: nested rational intervals span nested
  intervals of every ordered field.
* {forward}`TauCeti.exists_forall_mem_sum_abs_mul_eq_sub`: over a nonunital nonassociative ring with
  a linear order and a finite index type, two points with coordinates in the intervals $`X(j)` make
  the difference of the values of $`x \mapsto \sum_j c(j) \cdot x(j)` equal to
  $`\sum_j |c(j)| \cdot (\operatorname{snd}(X(j)) - \operatorname{fst}(X(j)))`.
-/

public section

/-- Nested rational intervals span nested intervals of every ordered field. -/
theorem NonemptyInterval.Icc_ratCast_subset_Icc_ratCast {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {I J : NonemptyInterval ℚ} (h : I ≤ J) :
    Set.Icc (I.fst : K) I.snd ⊆ Set.Icc (J.fst : K) J.snd :=
  Set.Icc_subset_Icc (Rat.cast_le.mpr (NonemptyInterval.le_def.mp h).1)
    (Rat.cast_le.mpr (NonemptyInterval.le_def.mp h).2)

namespace NonemptyInterval

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (I : NonemptyInterval K)

/-- The lower half $`[a, (a + b) / 2]` of an interval $`[a, b]`. -/
def lowerHalf : NonemptyInterval K :=
  ⟨(I.fst, (I.fst + I.snd) / 2), by dsimp only; linarith [I.fst_le_snd]⟩

/-- The upper half $`[(a + b) / 2, b]` of an interval $`[a, b]`. -/
def upperHalf : NonemptyInterval K :=
  ⟨((I.fst + I.snd) / 2, I.snd), by dsimp only; linarith [I.fst_le_snd]⟩

@[simp]
theorem lowerHalf_fst : I.lowerHalf.fst = I.fst :=
  (rfl)

@[simp]
theorem lowerHalf_snd : I.lowerHalf.snd = (I.fst + I.snd) / 2 :=
  (rfl)

@[simp]
theorem upperHalf_fst : I.upperHalf.fst = (I.fst + I.snd) / 2 :=
  (rfl)

@[simp]
theorem upperHalf_snd : I.upperHalf.snd = I.snd :=
  (rfl)

/-- The lower half of an interval lies in the interval. -/
theorem lowerHalf_le : I.lowerHalf ≤ I :=
  NonemptyInterval.le_def.mpr ⟨le_rfl, by simp only [lowerHalf_snd]; linarith [I.fst_le_snd]⟩

/-- The upper half of an interval lies in the interval. -/
theorem upperHalf_le : I.upperHalf ≤ I :=
  NonemptyInterval.le_def.mpr ⟨by simp only [upperHalf_fst]; linarith [I.fst_le_snd], le_rfl⟩

/-- The lower half of an interval has half its length. -/
@[simp]
theorem length_lowerHalf : I.lowerHalf.length = I.length / 2 := by
  simp only [length, lowerHalf_fst, lowerHalf_snd]
  ring

/-- The upper half of an interval has half its length. -/
@[simp]
theorem length_upperHalf : I.upperHalf.length = I.length / 2 := by
  simp only [length, upperHalf_fst, upperHalf_snd]
  ring

/-- The midpoint of an interval contained in $`[a, b]` has absolute value at most $`|a| + |b|`. -/
theorem abs_fst_add_snd_div_two_le_of_le {J : NonemptyInterval K} (h : I ≤ J) :
    |(I.fst + I.snd) / 2| ≤ |J.fst| + |J.snd| := by
  obtain ⟨h₁, h₂⟩ := NonemptyInterval.le_def.mp h
  have := I.fst_le_snd
  rw [abs_le]
  constructor <;> linarith [neg_abs_le J.fst, le_abs_self J.snd, abs_nonneg J.fst,
    abs_nonneg J.snd]

end NonemptyInterval

namespace TauCeti

/-- For coefficients {lean}`c` in a nonunital nonassociative ring with a linear order and a finite
family of intervals {lean}`X`, there are $`x` and $`y` with $`x j \in X j` and $`y j \in X j` for
every $`j` such that the difference of the linear-form values $`\sum_j c(j) \cdot x(j)` and
$`\sum_j c(j) \cdot y(j)` is {lean}`∑ j, |c j| * ((X j).snd - (X j).fst)`. No compatibility of the
order with the ring operations is needed, since $`|c(j)|` is $`c(j)` or $`-c(j)`. -/
theorem exists_forall_mem_sum_abs_mul_eq_sub {ι α : Type*} [Fintype ι] [NonUnitalNonAssocRing α]
    [LinearOrder α] (c : ι → α) (X : ι → NonemptyInterval α) :
    ∃ x : ι → α, (∀ j, x j ∈ X j) ∧ ∃ y : ι → α, (∀ j, y j ∈ X j) ∧
      ∑ j, |c j| * ((X j).snd - (X j).fst) = (∑ j, c j * x j) - ∑ j, c j * y j := by
  classical
  -- In each coordinate, `x` and `y` take opposite endpoints, in the order for which the difference
  -- of the `j`-th terms is `|c j|` times the width of `X j`.
  refine ⟨fun j ↦ if |c j| = c j then (X j).snd else (X j).fst, fun j ↦ ?_,
    fun j ↦ if |c j| = c j then (X j).fst else (X j).snd, fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp [NonemptyInterval.mem_def, (X j).fst_le_snd]
  · dsimp only
    split_ifs <;> simp [NonemptyInterval.mem_def, (X j).fst_le_snd]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  split_ifs with hj
  · rw [hj, mul_sub]
  · rw [(abs_choice (c j)).resolve_left hj, neg_mul, ← mul_neg, neg_sub, mul_sub]

end TauCeti
