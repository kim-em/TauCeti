/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Basic
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import scripts.DocRoles

set_option doc.verso true

/-!
# Zeros of simple exponential sums as unit-equation solutions

Let $`\alpha_1, \ldots, \alpha_k` be units of a field $`K` and let $`g_1, \ldots, g_k \in K`. When
$`K` has characteristic zero, the Skolem–Mahler–Lech theorem for the simple exponential sum
$`m \mapsto \sum_i g_i \alpha_i^m`, with $`g` not identically zero and no quotient
$`\alpha_i / \alpha_j` ($`i \ne j`) a root of unity, says that it has only finitely many zeros; this
fails in positive characteristic. Its classical proof reduces each zero to a nondegenerate solution
of a unit equation; this file proves that reduction over any field, with no hypothesis on $`\alpha`
or $`g` beyond $`g \ne 0`.

At a zero $`m`, choose $`i_0` with $`g_{i_0} \ne 0` and divide by $`-g_{i_0} \alpha_{i_0}^m`: the
unknowns $`(\alpha_i / \alpha_{i_0})^m`, for $`i \ne i_0`, solve the unit equation with coefficients
$`-g_i / g_{i_0}`. Removing a maximal vanishing subsum
({name}`TauCeti.exists_sum_eq_zero_and_isNondegenerateSolution_compl`) leaves a nondegenerate
solution over a set $`J` of indices.

The finiteness of nondegenerate solutions of unit equations in a finitely generated subgroup of
$`K^x` in characteristic zero (Evertse–Schlickewei–Schmidt) is not proved here. Once it is
available, it bounds the solutions for each of the finitely many choices of $`i_0` and $`J`, and for
$`j \in J` the coordinate $`(\alpha_j / \alpha_{i_0})^m` determines $`m` when
$`\alpha_j / \alpha_{i_0}` has infinite order
({name (scope := "Mathlib.GroupTheory.OrderOfElement")}`injective_zpow_iff_not_isOfFinOrder`).

## Main results

* {forward}`TauCeti.exists_isNondegenerateSolution_of_sum_mul_zpow_eq_zero`: every integer zero $`m`
  of $`\sum_i g_i \alpha_i^m` gives a nondegenerate solution
  $`((\alpha_i / \alpha_{i_0})^m)_{i \in J}` of the unit equation with coefficients
  $`-g_i / g_{i_0}`, for some $`i_0` and some set $`J` of indices other than $`i_0`.

## References

* J.-H. Evertse, _Diophantine Approximation_, lecture notes (2019), Chapter 8, §8.4,
  Theorem 8.18 and its proof.
* J.-H. Evertse, H. P. Schlickewei, W. M. Schmidt, *Linear equations in variables which lie in a
  multiplicative group*, Ann. of Math. 155 (2002), 807–836.
-/

public section

open Finset

namespace TauCeti

variable {K ι : Type*} [Field K] [Fintype ι]

/-- *Zeros of simple exponential sums as unit-equation solutions.* If $`\sum_i g_i \alpha_i^m = 0`
for units $`\alpha_i` of a field and $`g \ne 0`, then for some index $`i_0` and some set $`J` of
indices other than $`i_0`, the unknowns $`(\alpha_i / \alpha_{i_0})^m`, $`i \in J`, form a
nondegenerate solution of the unit equation $`\sum_{i \in J} (-g_i / g_{i_0}) x_i = 1`.

A nondegenerate solution has nonzero terms and sums to $`1`, so necessarily $`g_{i_0} \ne 0`, $`J`
is nonempty and $`g_i \ne 0` for $`i \in J`. This is the reduction in the proof of the
Skolem–Mahler–Lech theorem for simple exponential sums. -/
theorem exists_isNondegenerateSolution_of_sum_mul_zpow_eq_zero {α : ι → Kˣ} {g : ι → K}
    (hg : g ≠ 0) {m : ℤ} (hm : ∑ i, g i * (α i : K) ^ m = 0) :
    ∃ (i₀ : ι) (J : Finset {i // i ≠ i₀}), IsNondegenerateSolution
      (fun i : J ↦ -g i / g i₀) fun i ↦ (((α i / α i₀) ^ m : Kˣ) : K) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ 0 := Function.ne_iff.mp hg
  have hα₀ : (α i₀ : K) ^ m ≠ 0 := zpow_ne_zero _ (α i₀).ne_zero
  -- Dividing the sum by `-g i₀ * α i₀ ^ m` turns its terms with `i ≠ i₀` into a unit equation.
  have hterm (i : {i // i ≠ i₀}) : -g i / g i₀ * (((α i / α i₀) ^ m : Kˣ) : K) =
      g i * (α i : K) ^ m / -(g i₀ * (α i₀ : K) ^ m) := by
    simp only [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, div_zpow]
    field_simp
  have hone : ∑ i : {i // i ≠ i₀}, -g i / g i₀ * (((α i / α i₀) ^ m : Kˣ) : K) = 1 := by
    simp only [hterm, ← sum_div]
    rw [← sum_subtype (univ.erase i₀) (by simp) fun i ↦ g i * (α i : K) ^ m,
      div_eq_one_iff_eq (neg_ne_zero.mpr (mul_ne_zero hi₀ hα₀)), eq_neg_iff_add_eq_zero,
      add_comm]
    exact (add_sum_erase _ (fun i ↦ g i * (α i : K) ^ m) (mem_univ i₀)).trans hm
  -- The complement of a maximal vanishing subsum is a nondegenerate solution.
  obtain ⟨I, -, hI⟩ := exists_sum_eq_zero_and_isNondegenerateSolution_compl hone
  exact ⟨i₀, Iᶜ, hI⟩

end TauCeti
