/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.Combinatorics.ComparisonTree.Complexity
public import TauCeti.Combinatorics.ComparisonTree.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower bounds for comparison sorting

A comparison tree on $`n` items with outputs in {forward_lean}`Equiv.Perm (Fin n)` sorts when its
output on every ranking $`\sigma` is $`\sigma` itself, that is, when it solves the problem with all
rankings admissible and correctness relation {lean}`fun σ τ => τ = σ`. Such a tree gives $`n!`
pairwise different outputs on the $`n!` rankings, so the counting bounds for comparison trees apply:
some ranking costs at least $`\lceil\log_2 n!\rceil` comparisons, and the average cost over all
rankings is at least $`\log_2 n!`. With the logarithmic form of Stirling's lower bound for $`n!`,
both costs are at least $`n \log_2 n - n / ln 2`.

The counting step is {name}`TauCeti.CompTree.Solves.exists_clog_card_le_cost` and
{name}`TauCeti.CompTree.Solves.card_mul_logb_card_le_sum_cost` of
{module}`TauCeti.Combinatorics.ComparisonTree.Counting`, with all rankings admissible. Stirling's
bound enters through Mathlib's {name}`Real.le_sum_log_nat`.

## Main results

* {forward}`TauCeti.CompTree.exists_clog_factorial_le_cost`: a tree that sorts $`n` items costs at
  least $`\lceil\log_2 n!\rceil` comparisons on some ranking.
* {forward}`TauCeti.CompTree.logb_factorial_le_average_cost`: the average cost of a tree that sorts
  $`n` items is at least $`\log_2 n!`.
* {forward}`TauCeti.CompTree.exists_mul_logb_sub_div_log_le_cost`,
  {forward}`TauCeti.CompTree.mul_logb_sub_div_log_le_average_cost`: the bound
  $`n \log_2 n - n / ln 2` on some ranking and on average.

## References

* J. Erickson, _Algorithms_, lecture notes, Lecture 12, "Lower Bounds", §12.5 (revision of Fall
  2013).
* Lecture notes of the course 15-451, _Algorithms_, Carnegie Mellon University, Fall 2011,
  Lecture 5, "Comparison-based Lower Bounds for Sorting", Theorems 5.1 and 5.2.
-/

public section

open Finset

namespace TauCeti

namespace CompTree

variable {n : ℕ}

/-- *The lower bound for sorting.* A comparison tree that outputs the ranking of every input
makes at least $`\lceil\log_2 n!\rceil` comparisons on some input. -/
theorem exists_clog_factorial_le_cost (t : CompTree n (Equiv.Perm (Fin n)))
    (ht : t.Solves Set.univ fun σ τ => τ = σ) :
    ∃ σ : Equiv.Perm (Fin n), Nat.clog 2 n.factorial ≤ t.cost ⇑σ := by
  have ht' : t.Solves ↑(univ : Finset (Equiv.Perm (Fin n))) fun σ τ => τ = σ := by
    rwa [coe_univ]
  obtain ⟨σ, -, hσ⟩ :=
    ht'.exists_clog_card_le_cost (fun _ _ _ _ _ h h' => h.symm.trans h') univ_nonempty
  exact ⟨σ, by simpa [Fintype.card_perm] using hσ⟩

/-- *The average lower bound for sorting.* A comparison tree that outputs the ranking of every
input makes at least $`\log_2 n!` comparisons on average over the $`n!` rankings. -/
theorem logb_factorial_le_average_cost (t : CompTree n (Equiv.Perm (Fin n)))
    (ht : t.Solves Set.univ fun σ τ => τ = σ) :
    Real.logb 2 n.factorial ≤
      (∑ σ : Equiv.Perm (Fin n), (t.cost ⇑σ : ℝ)) / n.factorial := by
  have ht' : t.Solves ↑(univ : Finset (Equiv.Perm (Fin n))) fun σ τ => τ = σ := by
    rwa [coe_univ]
  have h := ht'.card_mul_logb_card_le_sum_cost fun _ _ _ _ _ h h' => h.symm.trans h'
  simp only [card_univ, Fintype.card_perm, Fintype.card_fin] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- The average cost of a comparison tree that outputs the ranking of every input is at least
$`n \log_2 n - n / ln 2`. -/
theorem mul_logb_sub_div_log_le_average_cost (t : CompTree n (Equiv.Perm (Fin n)))
    (ht : t.Solves Set.univ fun σ τ => τ = σ) :
    n * Real.logb 2 n - n / Real.log 2 ≤
      (∑ σ : Equiv.Perm (Fin n), (t.cost ⇑σ : ℝ)) / n.factorial := by
  refine le_trans ?_ (t.logb_factorial_le_average_cost ht)
  rw [Real.logb, Real.logb, mul_div_assoc', div_sub_div_same]
  exact div_le_div_of_nonneg_right (Real.sum_log_eq_log_factorial n ▸ Real.le_sum_log_nat n)
    (Real.log_pos one_lt_two).le

/-- A comparison tree that outputs the ranking of every input makes at least
$`n \log_2 n - n / ln 2` comparisons on some input. -/
theorem exists_mul_logb_sub_div_log_le_cost (t : CompTree n (Equiv.Perm (Fin n)))
    (ht : t.Solves Set.univ fun σ τ => τ = σ) :
    ∃ σ : Equiv.Perm (Fin n), n * Real.logb 2 n - n / Real.log 2 ≤ t.cost ⇑σ := by
  have h : ∑ _σ : Equiv.Perm (Fin n), (n * Real.logb 2 n - n / Real.log 2) ≤
      ∑ σ : Equiv.Perm (Fin n), (t.cost ⇑σ : ℝ) := by
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    exact (le_div_iff₀ (by positivity)).1 (t.mul_logb_sub_div_log_le_average_cost ht)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨σ, hσ⟩

end CompTree

end TauCeti
