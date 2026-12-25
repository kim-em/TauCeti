/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
import TauCeti.Data.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Intervals inside the cells of a finite subdivision

A family $`s : \operatorname{Fin}(N + 1) \to \alpha` of points in a linear order cuts out the cells
$`[s(\operatorname{castSucc}(i)), s(\operatorname{succ}(i))]`, $`i : \operatorname{Fin}(N)`. If a
nondegenerate interval $`[c, d]` starts at or after $`s(0)`, ends at or before
$`s(\operatorname{last}(N))`, and no point of the family lies strictly between $`c` and $`d`, then
$`[c, d]` lies in a single cell. No monotonicity of $`s` is needed. For a monotone family from
$`a` to $`b`, every point of the family lies in $`[a, b]`.

Points in $`(\tau 0, \tau n]` likewise lie in one of the cells $`(\tau j, \tau (j + 1)]`, $`j < n`,
even when the sequence $`\tau` is not monotone.

## Main results

* {forward}`TauCeti.exists_lt_mem_Ioc_of_mem_Ioc`: a point between the first and last entries of a
  finite sequence lies in a successive half-open cell.
* {forward}`TauCeti.exists_Icc_subset_Icc_castSucc_succ`: an interval meeting no point of the family
  in its interior lies in a single cell;
* {forward}`TauCeti.ne_zero_of_map_zero_of_map_last`: a family from $`a` to $`b \ne a` has at least
  one cell;
* {forward}`TauCeti.exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last`: every point of $`[a, b]`
  lies in a cell of a family from $`a` to $`b \ne a`;
* {forward}`Monotone.mem_Icc_of_map_zero_of_map_last`: every point of a monotone subdivision from
  $`a` to $`b` lies in $`\operatorname{Icc}(a, b)`;
* {forward}`Monotone.mem_uIcc_of_map_zero_of_map_last`: every point of a monotone subdivision from
  $`a` to $`b` lies in $`\operatorname{uIcc}(a, b)`.
-/

public section

open Set

namespace TauCeti

/-- A point in $`(\tau 0, \tau n]` lies in a successive cell $`(\tau j, \tau (j + 1)]` with
$`j < n`. The sequence need not be monotone. -/
theorem exists_lt_mem_Ioc_of_mem_Ioc {α : Type*} [LinearOrder α] {τ : ℕ → α}
    {n : ℕ} {t : α} (ht : t ∈ Ioc (τ 0) (τ n)) :
    ∃ j < n, t ∈ Ioc (τ j) (τ (j + 1)) := by
  induction n with
  | zero => exact (ht.1.not_ge ht.2).elim
  | succ n ih =>
    by_cases htn : t ≤ τ n
    · obtain ⟨j, hj, htj⟩ := ih ⟨ht.1, htn⟩
      exact ⟨j, hj.trans (Nat.lt_succ_self n), htj⟩
    · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge htn, ht.2⟩

/-- Distinct successive cells of a sequence monotone up to {lean}`n` cannot contain the same point.
Repeated entries of the sequence are allowed. -/
theorem _root_.MonotoneOn.notMem_Ioc_of_mem_Ioc_of_ne {α : Type*} [Preorder α] {τ : ℕ → α}
    {n i j : ℕ} {t : α} (hτ : MonotoneOn τ (Iic n)) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (ht : t ∈ Ioc (τ j) (τ (j + 1))) : t ∉ Ioc (τ i) (τ (i + 1)) := by
  intro hit
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact (hit.2.trans (hτ (hij.trans hj) hj.le hij)).not_gt ht.1
  · exact (ht.2.trans (hτ (hij.trans hi) hi.le hij)).not_gt hit.1

/-- If {lean}`s 0 ≤ c ∧ c < d ∧ d ≤ s (Fin.last N)` and no point of the family {lean}`s` lies
strictly between {lean}`c` and {lean}`d`, then $`[c, d]` lies in a single cell
$`[s(\operatorname{castSucc}(i)), s(\operatorname{succ}(i))]`. -/
theorem exists_Icc_subset_Icc_castSucc_succ {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Fin (N + 1) → α} {c d : α} (h0 : s 0 ≤ c) (hcd : c < d) (hlast : d ≤ s (Fin.last N))
    (hdisj : ∀ i, s i ∉ Ioo c d) :
    ∃ i : Fin N, Icc c d ⊆ Icc (s i.castSucc) (s i.succ) := by
  -- The cell starts at the last point of the family at or below `c`.
  let S := Finset.univ.filter fun j : Fin (N + 1) ↦ s j ≤ c
  have hS : S.Nonempty := ⟨0, by simp [S, h0]⟩
  set j := S.max' hS
  have hj : s j ≤ c := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hjmax : ∀ k, s k ≤ c → k ≤ j := fun k hk ↦ S.le_max' k (by simp [S, hk])
  have hjlast : j ≠ Fin.last N := by
    intro h
    rw [h] at hj
    exact lt_irrefl d (hlast.trans_lt (hj.trans_lt hcd))
  have hci : c < s (j.castPred hjlast).succ := by
    by_contra! h
    have hlt : (j.castPred hjlast).castSucc < (j.castPred hjlast).succ := Fin.castSucc_lt_succ
    rw [Fin.castSucc_castPred] at hlt
    exact (hjmax _ h).not_gt hlt
  have hhi : d ≤ s (j.castPred hjlast).succ := by
    by_contra! h
    exact hdisj _ ⟨hci, h⟩
  refine ⟨j.castPred hjlast, fun t ht ↦ ⟨?_, ht.2.trans hhi⟩⟩
  rw [Fin.castSucc_castPred]
  exact hj.trans ht.1

/-- A family {lean}`s : Fin (N + 1) → α` from {lean}`a` to $`b \ne a` has at least one cell, that is
$`N \ne 0`. -/
theorem ne_zero_of_map_zero_of_map_last {α : Type*} {a b : α} {N : ℕ} {s : Fin (N + 1) → α}
    (hab : a ≠ b) (ha : s 0 = a) (hb : s (Fin.last N) = b) : N ≠ 0 := by
  rintro rfl
  exact hab (ha.symm.trans hb)

/-- Every point of $`[a, b]` lies in a cell
$`[s(\operatorname{castSucc}(i)), s(\operatorname{succ}(i))]` of a family {lean}`s` from {lean}`a`
to $`b \ne a`. No monotonicity of {lean}`s` is needed. -/
theorem exists_mem_Icc_castSucc_succ_of_map_zero_of_map_last {α : Type*} [LinearOrder α]
    {a b x : α} {N : ℕ} {s : Fin (N + 1) → α} (hab : a ≠ b) (ha : s 0 = a)
    (hb : s (Fin.last N) = b) (hx : x ∈ Icc a b) :
    ∃ i : Fin N, x ∈ Icc (s i.castSucc) (s i.succ) :=
  exists_mem_Icc_castSucc_succ s (ne_zero_of_map_zero_of_map_last hab ha hb) (ha ▸ hb ▸ hx)

/-- Every point of a monotone subdivision {lean}`s` from {lean}`a` to {lean}`b` lies in $`[a, b]`.
-/
theorem _root_.Monotone.mem_Icc_of_map_zero_of_map_last {α : Type*} [Preorder α]
    {a b : α} {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) (ha : s 0 = a)
    (hb : s (Fin.last N) = b) (i : Fin (N + 1)) : s i ∈ Icc a b :=
  ha ▸ hb ▸ ⟨hs (Fin.zero_le _), hs (Fin.le_last _)⟩

/-- Every point of a monotone subdivision {lean}`s` from {lean}`a` to {lean}`b` lies in
{lean}`uIcc a b`. -/
theorem _root_.Monotone.mem_uIcc_of_map_zero_of_map_last {α : Type*} [Lattice α]
    {a b : α} {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) (ha : s 0 = a)
    (hb : s (Fin.last N) = b) (i : Fin (N + 1)) : s i ∈ uIcc a b :=
  Icc_subset_uIcc (hs.mem_Icc_of_map_zero_of_map_last ha hb i)

end TauCeti
