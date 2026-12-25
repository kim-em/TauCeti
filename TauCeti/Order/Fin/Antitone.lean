/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.SuccPred
import scripts.DocRoles

set_option doc.verso true

/-!
# Decreasing integer weights with prescribed equal adjacent values

For every set $`S` of adjacent positions {name}`Fin.castSucc` $`i`, {name}`Fin.succ` $`i` in
{forward_lean}`Fin (n + 1)` there is a decreasing integer function on {forward_lean}`Fin (n + 1)`
whose adjacent values agree exactly at the positions in $`S`: start at $`0` and subtract one at each
step not in $`S`. Such functions label the standard block-triangular subgroups of
$`\operatorname{GL}_{n+1}` by the adjacent coordinates lying in a common block.

## Main results

* {forward}`Fin.exists_antitone_castSucc_eq_succ_iff_mem`: a decreasing
  {forward_lean}`(w : Fin (n + 1) → ℤ)` with
  {forward_lean}`(w : Fin (n + 1) → ℤ) (i : Fin n).castSucc = w i.succ` exactly for $`i \in S`.
-/

public section

namespace Fin

/-- For every set {lean}`S` of adjacent positions there is a decreasing integer weight on
{lean}`Fin (n + 1)` whose adjacent values are equal exactly at {lean}`S`: subtract one at each step
not in {lean}`S`. -/
theorem exists_antitone_castSucc_eq_succ_iff_mem {n : ℕ} (S : Set (Fin n)) :
    ∃ w : Fin (n + 1) → ℤ, Antitone w ∧ ∀ i : Fin n, w i.castSucc = w i.succ ↔ i ∈ S := by
  classical
  let c (i : Fin (n + 1)) : Finset (Fin n) := Finset.univ.filter fun j ↦ (j : ℕ) < i ∧ j ∉ S
  have hc {i i' : Fin (n + 1)} (h : i ≤ i') : c i ⊆ c i' := fun j hj ↦ by
    simp only [c, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.trans_le (Fin.le_iff_val_le_val.mp h), hj.2⟩
  refine ⟨fun i ↦ -((c i).card : ℤ), fun i i' h ↦ by simpa using Finset.card_le_card (hc h),
    fun i ↦ ?_⟩
  simp only [neg_inj, Int.natCast_inj]
  constructor
  · -- If `i ∉ S`, then `i` is counted at `i.succ` but not at `i.castSucc`.
    intro h
    by_contra hi
    have hlt : c i.castSucc ⊂ c i.succ :=
      (Finset.ssubset_iff_of_subset (hc (Fin.castSucc_le_succ i))).mpr ⟨i, by simp [c, hi]⟩
    exact (Finset.card_lt_card hlt).ne h
  · intro hi
    congr 1
    ext j
    simp only [c, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
    refine ⟨fun ⟨_, hjS⟩ ↦ ⟨by omega, hjS⟩, fun ⟨_, hjS⟩ ↦ ⟨?_, hjS⟩⟩
    exact lt_of_le_of_ne (by omega) fun h ↦ hjS (Fin.ext h ▸ hi)

end Fin
