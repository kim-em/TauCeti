/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Nat.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.Algebra.Order.BigOperators.Sum.Min
import TauCeti.Data.Finset.Max
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gale–Ryser theorem for conjugate column sums

Let $`\mu : \iota \to \mathbb{N}` and $`\nu : \kappa \to \mathbb{N}` be finite families of natural
numbers. A family of finite sets $`S : \kappa \to \operatorname{Finset}(\mathbb{N})` is a $`0`-$`1`
matrix with rows indexed by $`\kappa` and columns by $`\mathbb{N}`: row $`l` has its ones in the
columns $`S(l)`. This file characterizes when there is such a matrix with row sums
$`\#S(l) = \nu(l)` and column sums $`\#\{l \mid i \in S(l)\} = \#\{j \mid i < \mu(j)\}`, the column
lengths of the Young diagram with rows $`\mu`: this happens exactly when $`\mu` and $`\nu` have the
same total and every truncated sum $`\sum_j \min(k, \mu(j))` is at most $`\sum_l \min(k, \nu(l))`.

The truncated sum $`\sum_j \min(k, \mu(j))` counts the boxes in the first $`k` columns of the
diagram of $`\mu`, so the condition says that the column sums are dominated by the conjugate of the
row sums. This is the Gale–Ryser theorem for a sequence of column sums which is already the
conjugate of a partition. For partitions, the condition is dominance of $`\nu` by $`\mu`
({name (scope := "TauCeti.Combinatorics.Enumerative.Partition.Conjugate")}`Nat.Partition.ofSums_dominates_ofSums_iff`).

Necessity is a double count: the ones in the first $`k` columns number at most $`\min(k, \nu(l))` in
row $`l`. Sufficiency is the greedy construction: fill column $`0` with ones in the
$`\#\{j \mid 0 < \mu(j)\}` rows of largest $`\nu l`, then remove the first column of $`\mu` and
recurse.

For a discrete valuation ring with maximal ideal $`\mathfrak{m}`, such a matrix describes a
filtration of $`\prod_l A / \mathfrak{m}^{\nu(l)}` with semisimple graded pieces of dimensions
$`\#\{j \mid i < \mu(j)\}`, by the submodules
$`\prod_l \mathfrak{m}^{\#\{a \in S(l) \mid a < i\}} (A / \mathfrak{m}^{\nu(l)})`.

## Main results

* {forward}`TauCeti.sum_min_le_of_card_eq_card_filter_mem`,
  {forward}`TauCeti.sum_eq_of_card_eq_card_filter_mem`: the column sums of a $`0`-$`1` matrix are
  dominated by the conjugate of its row sums, with the same total.
* {forward}`TauCeti.exists_finset_card_eq_card_filter_mem`: the greedy construction of a $`0`-$`1`
  matrix with row sums $`\nu` and column sums the conjugate of $`\mu`.
* {forward}`TauCeti.exists_finset_card_eq_card_filter_mem_iff`: such a matrix exists if and only if
  the totals agree and the truncated sums of $`\mu` are at most those of $`\nu`.

## References

* D. Gale, _A theorem on flows in networks_, Pacific J. Math. 7 (1957), 1073–1082.
* H. J. Ryser, _Combinatorial properties of matrices of zeros and ones_, Canad. J. Math. 9
  (1957), 371–377.
-/

public section

open Finset

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- If the columns of a $`0`-$`1` matrix with rows $`S(l)` have the lengths
$`\#\{j \mid i < \mu(j)\}`, then the truncated sum {lean}`∑ j, min k (μ j)` counts the ones of the
matrix in its first {lean}`k` columns.
-/
private theorem sum_min_eq_sum_card_filter_mem {μ : ι → ℕ} {S : κ → Finset ℕ}
    (hcol : ∀ i, #{l | i ∈ S l} = #{j | i < μ j}) (k : ℕ) :
    ∑ j, min k (μ j) = ∑ l, #{i ∈ range k | i ∈ S l} := by
  classical
  simp_rw [sum_min_eq_sum_range_card_filter_lt, ← hcol]
  exact (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _).symm

/-- *Gale–Ryser, necessity.* If a $`0`-$`1` matrix with rows $`S(l)` has row sums $`\nu l` and
column sums $`\#\{j \mid i < \mu(j)\}`, then {lean}`∑ j, min k (μ j) ≤ ∑ l, min k (ν l)` for every
{lean}`k`: its first {lean}`k` columns contain at most $`\min(k, \nu(l))` ones of row $`l`. -/
theorem sum_min_le_of_card_eq_card_filter_mem {μ : ι → ℕ} {ν : κ → ℕ} {S : κ → Finset ℕ}
    (hS : ∀ l, #(S l) = ν l) (hcol : ∀ i, #{l | i ∈ S l} = #{j | i < μ j}) (k : ℕ) :
    ∑ j, min k (μ j) ≤ ∑ l, min k (ν l) := by
  rw [sum_min_eq_sum_card_filter_mem hcol]
  refine sum_le_sum fun l _ ↦ le_min ?_ ?_
  · exact (card_filter_le _ _).trans (card_range k).le
  · exact (hS l) ▸ card_le_card fun i hi ↦ (mem_filter.1 hi).2

/-- The totals of the row sums and of the column sums of a $`0`-$`1` matrix agree. -/
theorem sum_eq_of_card_eq_card_filter_mem {μ : ι → ℕ} {ν : κ → ℕ} {S : κ → Finset ℕ}
    (hS : ∀ l, #(S l) = ν l) (hcol : ∀ i, #{l | i ∈ S l} = #{j | i < μ j}) :
    ∑ j, μ j = ∑ l, ν l := by
  classical
  -- Truncate at a column `k` beyond every part of `μ` and every column used by `S`.
  obtain ⟨n, hn⟩ := exists_nat_subset_range (univ.biUnion S)
  set k := max n (univ.sup μ)
  have h := sum_min_eq_sum_card_filter_mem hcol k
  rw [sum_congr rfl fun j _ ↦ min_eq_right ((le_sup (mem_univ j)).trans (le_max_right _ _)),
    sum_congr rfl fun l _ ↦ (?_ : #{i ∈ range k | i ∈ S l} = ν l)] at h
  · exact h
  · rw [← hS l, filter_mem_eq_inter, inter_eq_right.2]
    exact fun i hi ↦ range_subset_range.2 (le_max_left _ _) (hn (mem_biUnion.2 ⟨l, mem_univ l, hi⟩))

section Sufficiency

/-! ### The greedy step

Column $`0` receives its ones in a set $`C` of $`\#\{j \mid 0 < \mu(j)\}` rows carrying the largest
values of $`\nu`. Removing that column leaves the families $`\mu j - 1` and $`\nu l - [l \in C]`. -/

variable {μ : ι → ℕ} {ν : κ → ℕ} {C : Finset κ} [DecidablePred (· ∈ C)]

/-- The greedy step preserves the truncated-sum inequalities: if the rows {lean}`C`, with
{lean}`#C = #{j | 0 < μ j}`, carry the largest positive values of {lean}`ν`, then the families
$`\mu j - 1` and $`\nu l - [l \in C]` again satisfy
$`\sum_j \min(k, \mu(j) - 1) \le \sum_l \min(k, \nu(l) - [l \in C])`. -/
private theorem sum_min_le_of_greedy (hCpos : ∀ l ∈ C, 0 < ν l)
    (htop : ∀ l, 0 < ν l → l ∉ C → ∀ l' ∈ C, ν l ≤ ν l') (hC : #C = #{j | 0 < μ j})
    (h : ∀ k, ∑ j, min k (μ j) ≤ ∑ l, min k (ν l)) (k : ℕ) :
    ∑ j, min k (μ j - 1) ≤ ∑ l, min k (if l ∈ C then ν l - 1 else ν l) := by
  classical
  by_cases hu : ∃ l ∉ C, k < ν l
  · -- Some row outside `C` exceeds `k`, so every row of `C` does: truncating at `k` does not see
    -- the boxes removed from `ν`.
    obtain ⟨l₀, hl₀C, hl₀⟩ := hu
    have hCk (l : κ) (hl : l ∈ C) : k < ν l := hl₀.trans_le (htop l₀ (by omega) hl₀C l hl)
    calc ∑ j, min k (μ j - 1) ≤ ∑ j, min k (μ j) :=
          sum_le_sum fun j _ ↦ min_le_min_left _ (Nat.sub_le _ _)
      _ ≤ ∑ l, min k (ν l) := h k
      _ = ∑ l, min k (if l ∈ C then ν l - 1 else ν l) := sum_congr rfl fun l _ ↦ by
          split_ifs with hl
          · have := hCk l hl
            omega
          · rfl
  · -- Every row outside `C` is at most `k`, so truncating at `k + 1` sees exactly one extra box in
    -- each row of `C`, and one extra box in each nonzero row of `μ`.
    simp only [not_exists, not_and, not_lt] at hu
    have hμ := sum_min_add_one_eq_sum_min_ite_add_card_filter univ μ (fun j ↦ 0 < μ j) (k := k)
      (fun _ _ h ↦ h) fun j _ h ↦ by omega
    have hν := sum_min_add_one_eq_sum_min_ite_add_card_filter univ ν (· ∈ C) (k := k)
      (fun l _ ↦ hCpos l) fun l _ ↦ hu l
    simp only [show ∀ j, (if 0 < μ j then μ j - 1 else μ j) = μ j - 1 from fun j ↦ by
      split_ifs <;> omega] at hμ
    have := h (k + 1)
    rw [hμ, hν, filter_mem_eq_inter, univ_inter, hC] at this
    omega

/-- The greedy step reversed: a $`0`-$`1` matrix for the families $`\mu j - 1` and
$`\nu l - [l \in C]`, shifted by one column and completed by ones in column $`0` on the rows
{lean}`C`, is a matrix for {lean}`μ` and {lean}`ν`. -/
private theorem exists_of_greedy (hCpos : ∀ l ∈ C, 0 < ν l) (hC : #C = #{j | 0 < μ j})
    {S' : κ → Finset ℕ} (hS' : ∀ l, #(S' l) = if l ∈ C then ν l - 1 else ν l)
    (hcol' : ∀ i, #{l | i ∈ S' l} = #{j | i < μ j - 1}) :
    ∃ S : κ → Finset ℕ, (∀ l, #(S l) = ν l) ∧ ∀ i, #{l | i ∈ S l} = #{j | i < μ j} := by
  classical
  let sh : ℕ ↪ ℕ := addRightEmbedding 1
  let S : κ → Finset ℕ := fun l ↦ if l ∈ C then insert 0 ((S' l).map sh) else (S' l).map sh
  have hzero (l : κ) : 0 ∈ S l ↔ l ∈ C := by
    by_cases hl : l ∈ C <;> simp [S, sh, hl]
  have hsucc (l : κ) (i : ℕ) : i + 1 ∈ S l ↔ i ∈ S' l := by
    by_cases hl : l ∈ C <;> simp [S, sh, hl]
  refine ⟨S, fun l ↦ ?_, fun i ↦ ?_⟩
  · have h := hS' l
    by_cases hl : l ∈ C
    · have := hCpos l hl
      simp only [S, hl, ↓reduceIte] at h ⊢
      rw [card_insert_of_notMem
        (disjoint_left.1 (disjoint_range_addRightEmbedding 1 (S' l)) (self_mem_range_succ 0)),
        card_map, h]
      omega
    · simp only [S, hl, ↓reduceIte] at h ⊢
      rw [card_map, h]
  · rcases i with _ | i
    · rw [filter_congr fun l _ ↦ hzero l, filter_mem_eq_inter, univ_inter, hC]
    · rw [filter_congr fun l _ ↦ hsucc l i, hcol' i]
      exact congrArg card (filter_congr fun j _ ↦ by omega)

end Sufficiency

/-- *Gale–Ryser, sufficiency.* If {lean}`μ` and {lean}`ν` have the same total and
$`\sum_j \min(k, \mu(j)) \le \sum_l \min(k, \nu(l))` for every $`k`, there is a $`0`-$`1` matrix
with rows $`S(l)` whose row sums are $`\nu l` and whose column sums are the column lengths
$`\#\{j \mid i < \mu(j)\}` of the Young diagram with rows {lean}`μ`. -/
theorem exists_finset_card_eq_card_filter_mem (μ : ι → ℕ) (ν : κ → ℕ)
    (hsum : ∑ j, μ j = ∑ l, ν l) (h : ∀ k, ∑ j, min k (μ j) ≤ ∑ l, min k (ν l)) :
    ∃ S : κ → Finset ℕ, (∀ l, #(S l) = ν l) ∧ ∀ i, #{l | i ∈ S l} = #{j | i < μ j} := by
  classical
  -- Induction on a bound `m` for the parts of `μ`, removing the first column at each step.
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, μ j ≤ m := ⟨univ.sup μ, fun j ↦ le_sup (mem_univ j)⟩
  induction m generalizing μ ν with
  | zero =>
    have hμ (j : ι) : μ j = 0 := Nat.le_zero.1 (hm j)
    have hν : ∀ l, ν l = 0 := by simpa [hμ, sum_eq_zero_iff] using hsum.symm
    exact ⟨fun _ ↦ ∅, fun l ↦ by simp [hν], fun i ↦ by simp [hμ]⟩
  | succ m ih =>
    -- Column `0` needs `#{j | 0 < μ j}` ones, at most the number of nonzero rows of `ν`.
    have hc : #{j | 0 < μ j} ≤ #{l | 0 < ν l} := by
      have h₁ := h 1
      rw [← zero_add 1, sum_min_add_one, sum_min_add_one] at h₁
      simpa using h₁
    obtain ⟨C, hCs, hC, htop⟩ := exists_subset_card_eq_forall_le _ (OrderDual.toDual ∘ ν) hc
    have hCpos (l : κ) (hl : l ∈ C) : 0 < ν l := (mem_filter.1 (hCs hl)).2
    -- Removing the first column lowers both totals by `#C`.
    have hsum' : ∑ j, (μ j - 1) = ∑ l, if l ∈ C then ν l - 1 else ν l := by
      have h₁ := sum_eq_sum_ite_add_card_filter univ μ (fun j ↦ 0 < μ j) fun _ _ h ↦ h
      have h₂ := sum_eq_sum_ite_add_card_filter univ ν (· ∈ C) fun l _ ↦ hCpos l
      simp only [show ∀ j, (if 0 < μ j then μ j - 1 else μ j) = μ j - 1 from fun j ↦ by
        split_ifs <;> omega] at h₁
      rw [filter_mem_eq_inter, univ_inter] at h₂
      omega
    obtain ⟨S', hS', hcol'⟩ := ih (fun j ↦ μ j - 1) (fun l ↦ if l ∈ C then ν l - 1 else ν l)
      hsum' (sum_min_le_of_greedy hCpos
        (fun l hl hlC l' hl' ↦ htop l' hl' l (mem_filter.2 ⟨mem_univ _, hl⟩) hlC) hC h)
      fun j ↦ by have := hm j; omega
    exact exists_of_greedy hCpos hC hS' hcol'

/-- *The Gale–Ryser theorem for conjugate column sums.* There is a $`0`-$`1` matrix with rows
$`S(l)`, row sums $`\nu l` and column sums the column lengths $`\#\{j \mid i < \mu(j)\}` of the
Young diagram with rows {lean}`μ` if and only if {lean}`μ` and {lean}`ν` have the same total and
$`\sum_j \min(k, \mu(j)) \le \sum_l \min(k, \nu(l))` for every $`k`. -/
theorem exists_finset_card_eq_card_filter_mem_iff (μ : ι → ℕ) (ν : κ → ℕ) :
    (∃ S : κ → Finset ℕ, (∀ l, #(S l) = ν l) ∧ ∀ i, #{l | i ∈ S l} = #{j | i < μ j}) ↔
      ∑ j, μ j = ∑ l, ν l ∧ ∀ k, ∑ j, min k (μ j) ≤ ∑ l, min k (ν l) :=
  ⟨fun ⟨_, hS, hcol⟩ ↦ ⟨sum_eq_of_card_eq_card_filter_mem hS hcol,
    sum_min_le_of_card_eq_card_filter_mem hS hcol⟩,
    fun ⟨hsum, h⟩ ↦ exists_finset_card_eq_card_filter_mem μ ν hsum h⟩

end TauCeti
