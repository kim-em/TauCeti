/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.SymmetricChainDecomposition.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Antichain

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Sperner-type consequences of a symmetric chain decomposition

Let $`\alpha` be a finite $`\mathbb{N}`-graded order with a symmetric chain decomposition $`P` of
total rank $`R`. Write $`N(k) = \#\{x : \alpha \mid \operatorname{grade}(\mathbb{N}, x) = k\}` for
the size of level $`k`. Since each part of $`P` meets each level at most once, $`N(k)` is the number
of parts meeting level $`k`; this turns statements about levels into statements about parts, whose
shape is known. We deduce:

* $`P` has exactly $`N(R / 2)` parts;
* *symmetry and unimodality* of the rank numbers: $`N(R - k) = N(k)` for $`k \le R`, and $`N` is
  monotone on $`[0, R / 2]`;
* the *strong Sperner property*: a set containing no chain of $`k + 1` elements has at most
  $`\sum_{j \in \operatorname{Icc}(1, k)} N((R + 1 - j) / 2)` elements, the total size of the $`k`
  largest levels when $`k \le R + 1`.

Together these say that $`\alpha` is a Peck order
({name (scope := "TauCeti.Order.Peck.Basic")}`Finpartition.IsSymmetricChainDecomposition.isPeck` in
{module -checked}`TauCeti.Order.Peck.Basic`), from which the Sperner property and the upper half of
unimodality follow.

## Main results

* {forward}`Finpartition.IsSymmetricChainDecomposition.card_filter_grade_eq`: the size of level $`k`
  is the number of parts meeting level $`k`.
* {forward}`Finpartition.IsSymmetricChainDecomposition.card_parts`: the number of parts is the size
  of the middle level.
* {forward}`Finpartition.IsSymmetricChainDecomposition.card_filter_grade_eq_sub`: symmetry of the
  rank numbers.
* {forward}`Finpartition.IsSymmetricChainDecomposition.monotoneOn_card_filter_grade_eq`: unimodality
  of the rank numbers, lower half.
* {forward}`Finpartition.IsSymmetricChainDecomposition.card_le_sum_of_forall_card_inter_le`: the
  bound assuming only a bound on the intersection with each part.
* {forward}`Finpartition.IsSymmetricChainDecomposition.card_le_sum_of_forall_isChain`: the strong
  Sperner property.

## References

* R. P. Stanley, _Algebraic Combinatorics: Walks, Trees, Tableaux, and More_, Springer, 2013,
  Chapter 4, Proposition 4.4 and Exercise 4.6.
* C. Greene, D. J. Kleitman, _Strong versions of Sperner's theorem_, J. Combin. Theory Ser. A 20
  (1976), 80–88.
-/

public section

open Finset

namespace Finpartition.IsSymmetricChainDecomposition

variable {α : Type*} [PartialOrder α] [GradeOrder ℕ α] [Fintype α] [DecidableEq α]
  {P : Finpartition (univ : Finset α)} {R : ℕ} (hP : P.IsSymmetricChainDecomposition R)
include hP

/-- The size of level {lean}`k` is the number of parts of a symmetric chain decomposition meeting
level {lean}`k`. -/
theorem card_filter_grade_eq (k : ℕ) :
    #{x : α | grade ℕ x = k} = #{c ∈ P.parts | ∃ x ∈ c, grade ℕ x = k} := by
  refine card_bij (fun x _ ↦ P.part x) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) fun c hc ↦ ?_
  · exact mem_filter.2 ⟨P.part_mem.2 (mem_univ x), x, P.mem_part_self.2 (mem_univ x),
      (mem_filter.1 hx).2⟩
  · have hxc : x ∈ P.part x := P.mem_part_self.2 (mem_univ x)
    have hyc : y ∈ P.part x := hxy ▸ P.mem_part_self.2 (mem_univ y)
    exact hP.injOn_grade (P.part_mem.2 (mem_univ x)) hxc hyc
      ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
  · obtain ⟨hc, x, hxc, hxk⟩ := mem_filter.1 hc
    exact ⟨x, mem_filter.2 ⟨mem_univ x, hxk⟩, P.part_eq_of_mem hc hxc⟩

/-- The number of parts of a symmetric chain decomposition of total rank {lean}`R` is the size of
the middle level $`R / 2`. -/
theorem card_parts : #P.parts = #{x : α | grade ℕ x = R / 2} := by
  rw [hP.card_filter_grade_eq, filter_true_of_mem fun c hc ↦
    (hP.existsUnique_mem_grade_eq_half hc).exists.imp fun _ ↦ id]

/-- *Symmetry of the rank numbers.* For $`k \le R`, the levels {lean}`k` and $`R - k` have the same
size. -/
theorem card_filter_grade_eq_sub {k : ℕ} (hk : k ≤ R) :
    #{x : α | grade ℕ x = R - k} = #{x : α | grade ℕ x = k} := by
  rw [hP.card_filter_grade_eq, hP.card_filter_grade_eq]
  refine congrArg card (filter_congr fun c hc ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩) <;>
    exact hP.exists_mem_grade_eq_of_mem_uIcc hc h (mem_uIcc.2 (by omega))

/-- *Unimodality of the rank numbers, lower half.* The size of level $`k` is monotone in $`k` for
$`k \le R / 2`. -/
theorem monotoneOn_card_filter_grade_eq :
    MonotoneOn (fun k ↦ #{x : α | grade ℕ x = k}) (Set.Iic (R / 2)) := by
  intro k _ l hl hkl
  simp only [hP.card_filter_grade_eq]
  refine card_le_card fun c hc ↦ ?_
  obtain ⟨hc, h⟩ := mem_filter.1 hc
  simp only [Set.mem_Iic] at hl
  exact mem_filter.2 ⟨hc, hP.exists_mem_grade_eq_of_mem_uIcc hc h (mem_uIcc.2 (by omega))⟩

/-- The parts with at least $`j \ge 1` elements are among the parts meeting level
$`(R + 1 - j) / 2`, so there are at most as many of them as elements of that level. -/
private theorem card_filter_le_card_le {j : ℕ} (hj : 1 ≤ j) :
    #{c ∈ P.parts | j ≤ #c} ≤ #{x : α | grade ℕ x = (R + 1 - j) / 2} := by
  rw [hP.card_filter_grade_eq]
  refine card_le_card fun c hc ↦ ?_
  obtain ⟨hc, hjc⟩ := mem_filter.1 hc
  obtain ⟨x, hx⟩ := hP.exists_isLeast hc
  rw [hP.card_of_mem_parts hc hx] at hjc
  exact mem_filter.2 ⟨hc, (hP.exists_mem_grade_eq_iff hc hx).2 (by omega)⟩

/-- If {lean}`s` meets each part of a symmetric chain decomposition in at most {lean}`k` elements,
its cardinality is bounded by the sum of the level sizes at $`(R + 1 - j) / 2` for $`1 \le j \le k`.
When $`k \le R + 1`, these sizes are the {lean}`k` largest rank numbers. -/
theorem card_le_sum_of_forall_card_inter_le {s : Finset α} {k : ℕ}
    (hs : ∀ c ∈ P.parts, #(s ∩ c) ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2} := by
  have hpart (c : Finset α) (hc : c ∈ P.parts) :
      #(s ∩ c) ≤ #{j ∈ Icc 1 k | j ≤ #c} := by
    have hcard : #(Icc 1 #(s ∩ c)) = #(s ∩ c) := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hsub : Icc 1 #(s ∩ c) ⊆ {j ∈ Icc 1 k | j ≤ #c} := by
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := mem_Icc.1 hj
      exact mem_filter.2 ⟨mem_Icc.2 ⟨hj₁, hj₂.trans (hs c hc)⟩,
        hj₂.trans (card_le_card inter_subset_right)⟩
    exact hcard ▸ card_le_card hsub
  -- Count the pairs of a part and an index by index instead of by part.
  calc #s = ∑ c ∈ P.parts, #(s ∩ c) := (P.sum_card_inter_parts (subset_univ s)).symm
    _ ≤ ∑ c ∈ P.parts, #{j ∈ Icc 1 k | j ≤ #c} := sum_le_sum hpart
    _ = ∑ j ∈ Icc 1 k, #{c ∈ P.parts | j ≤ #c} := by
        simp only [card_eq_sum_ones, sum_filter]
        exact sum_comm
    _ ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2} :=
        sum_le_sum fun j hj ↦ hP.card_filter_le_card_le (mem_Icc.1 hj).1

/-- *Strong Sperner property.* In a finite graded order with a symmetric chain decomposition of
total rank {lean}`R`, a set {lean}`s` containing no chain of $`k + 1` elements has at most
{lean}`∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2}` elements. For $`k \le R + 1` the
right-hand side is the total size of the {lean}`k` largest levels. -/
theorem card_le_sum_of_forall_isChain {s : Finset α} {k : ℕ}
    (hs : ∀ t ⊆ s, IsChain (· ≤ ·) (t : Set α) → #t ≤ k) :
    #s ≤ ∑ j ∈ Icc 1 k, #{x : α | grade ℕ x = (R + 1 - j) / 2} := by
  -- The intersection with each part is itself a chain.
  exact hP.card_le_sum_of_forall_card_inter_le fun c hc ↦
    hs (s ∩ c) inter_subset_left ((hP.isChain c hc).mono (coe_subset.2 inter_subset_right))

end Finpartition.IsSymmetricChainDecomposition
