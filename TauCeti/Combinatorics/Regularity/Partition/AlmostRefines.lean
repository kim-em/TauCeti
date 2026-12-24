/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Regularity.Partition.Equitabilise
import TauCeti.Order.Partition.Finpartition
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost-refinement of finite partitions

A finite partition $`P` of $`s` _almost refines_ a partition $`P_0` of $`s` up to $`\delta` when
every part $`A` of $`P_0` is covered, except for at most $`\delta \cdot \#A` of its elements, by
parts of $`P` contained in $`A`. Divisibility usually prevents an equipartition with a prescribed
number of parts from refining a given partition exactly, but {name}`Finpartition.equitabilise`
always produces one that almost refines it. Almost-refinement is preserved by passing to an exact
refinement, so iterated refinement procedures, such as the energy increment in Szemerédi's
regularity lemma, keep it.

## Main declarations

* {forward_lean}`Finpartition.AlmostRefines P P₀ δ`: $`P` almost refines $`P_0` up to $`\delta`.
* {forward}`Finpartition.almostRefines_iff`: the canonical cover is by all parts of $`P` contained
  in $`A`.
* {forward}`Finpartition.almostRefines_of_le`: an exact refinement almost refines up to any
  $`\delta \ge 0`.
* {forward}`Finpartition.AlmostRefines.mono_left`: almost-refinement passes to exact refinements.
* {forward}`Finpartition.IsEquipartition.exists_equipartition_card_eq_almostRefines`: an
  equipartition with $`k` parts is almost refined, up to $`\delta`, by an equipartition with any
  number $`n \ge 2k / \delta` of parts, provided $`n` is at most the size of the ground set.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α} {P P₀ Q : Finpartition s} {δ δ' : ℝ}

/-- {lean}`P` almost refines {lean}`P₀` up to {lean}`δ`: each part $`A` of {lean}`P₀` contains a
family of parts of {lean}`P` whose union misses at most {forward_lean}`δ * #A` elements of $`A`. -/
def AlmostRefines (P P₀ : Finpartition s) (δ : ℝ) : Prop :=
  ∀ A ∈ P₀.parts, ∃ T ⊆ P.parts, (∀ B ∈ T, B ⊆ A) ∧ (#(A \ T.biUnion id) : ℝ) ≤ δ * #A

/-- Almost-refinement only has to be checked on the largest admissible cover: the parts of {lean}`P`
contained in a given part of {lean}`P₀`. -/
theorem almostRefines_iff : P.AlmostRefines P₀ δ ↔
    ∀ A ∈ P₀.parts, (#(A \ {B ∈ P.parts | B ⊆ A}.biUnion id) : ℝ) ≤ δ * #A := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦
    ⟨_, filter_subset _ _, fun B hB ↦ (mem_filter.1 hB).2, h A hA⟩⟩
  obtain ⟨T, hTP, hTA, hT⟩ := h A hA
  refine le_trans ?_ hT
  gcongr
  exact fun B hB ↦ mem_filter.2 ⟨hTP hB, hTA B hB⟩

/-- Almost-refinement is monotone in the tolerance. -/
theorem AlmostRefines.mono (h : P.AlmostRefines P₀ δ) (hδ : δ ≤ δ') : P.AlmostRefines P₀ δ' := by
  intro A hA
  obtain ⟨T, hTP, hTA, hT⟩ := h A hA
  exact ⟨T, hTP, hTA, hT.trans (by gcongr)⟩

/-- An exact refinement almost refines up to any nonnegative tolerance. -/
theorem almostRefines_of_le (h : P ≤ P₀) (hδ : 0 ≤ δ) : P.AlmostRefines P₀ δ := by
  refine almostRefines_iff.2 fun A hA ↦ ?_
  rw [biUnion_filter_subset_eq_of_le h hA, Finset.sdiff_self, card_empty, Nat.cast_zero]
  positivity

/-- An exact refinement of a partition almost refining {lean}`P₀` almost refines {lean}`P₀` with the
same tolerance. -/
theorem AlmostRefines.mono_left (hQP : Q ≤ P) (h : P.AlmostRefines P₀ δ) :
    Q.AlmostRefines P₀ δ := by
  rw [almostRefines_iff] at h ⊢
  refine fun A hA ↦ le_trans ?_ (h A hA)
  have hcover : {B ∈ P.parts | B ⊆ A}.biUnion id ⊆ {C ∈ Q.parts | C ⊆ A}.biUnion id := by
    refine biUnion_subset.2 fun B hB ↦ ?_
    rw [mem_filter] at hB
    rw [id, ← biUnion_filter_subset_eq_of_le hQP hB.1]
    refine biUnion_subset_biUnion_of_subset_left _ fun C hC ↦ ?_
    rw [mem_filter] at hC ⊢
    exact ⟨hC.1, hC.2.trans hB.2⟩
  gcongr

/-- If {lean}`P` is an equipartition of {lean}`s` into $`k` parts and {lean}`0 < n ∧ n ≤ #s` with
$`2k \le \delta n`, then some equipartition of {lean}`s` into exactly {lean}`n` parts almost refines
{lean}`P` up to {lean}`δ`. It is obtained from {name}`Finpartition.equitabilise`, which leaves at
most {lean}`#s / n` elements of each part of {lean}`P` uncovered. -/
theorem IsEquipartition.exists_equipartition_card_eq_almostRefines (hP : P.IsEquipartition)
    {n : ℕ} (hn : n ≠ 0) (hns : n ≤ #s) (hδ : 2 * #P.parts ≤ δ * n) :
    ∃ Q : Finpartition s, Q.IsEquipartition ∧ #Q.parts = n ∧ Q.AlmostRefines P δ := by
  obtain ⟨a, b, hsum, hcard⟩ := P.exists_card_parts_equitabilise_eq hn hns
  refine ⟨P.equitabilise hsum, equitabilise_isEquipartition, hcard, almostRefines_iff.2 ?_⟩
  intro A hA
  have hk : 0 < #P.parts := card_pos.2 ⟨A, hA⟩
  -- An equipartition part is large: `#s ≤ 2 * #P.parts * #A`.
  have hA₁ : 1 ≤ #A := card_pos.2 (P.nonempty_of_mem_parts hA)
  have hAavg : #s / #P.parts ≤ #A := hP.average_le_card_part hA
  have hslt : #s < #P.parts * (#s / #P.parts + 1) := Nat.lt_mul_div_succ _ hk
  have hsA : (#s : ℝ) ≤ 2 * #P.parts * #A := by
    norm_cast
    nlinarith [Nat.mul_le_mul_left #P.parts hAavg, Nat.mul_le_mul_left #P.parts hA₁]
  calc (#(A \ {B ∈ (P.equitabilise hsum).parts | B ⊆ A}.biUnion id) : ℝ)
      ≤ (#s / n : ℕ) := mod_cast card_parts_equitabilise_subset_le _ _ hA
    _ ≤ #s / n := Nat.cast_div_le
    _ ≤ 2 * #P.parts * #A / n := by gcongr
    _ ≤ δ * n * #A / n := by gcongr
    _ = δ * #A := by field_simp

end Finpartition
