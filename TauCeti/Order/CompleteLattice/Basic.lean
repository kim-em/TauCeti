/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Range

import Mathlib.Data.Fin.Basic
import TauCeti.Data.Fin.Rev
import scripts.DocRoles

set_option doc.verso true

/-!
# Suprema and infima in complete lattices

This file adds supremum and infimum identities for complete lattices that are not in Mathlib.

## Main declarations

* {forward}`TauCeti.iSup_comp_ne_top`: a supremum different from $`\top` stays different from
  $`\top` along any reindexing, for instance along a subsequence.
* {forward}`TauCeti.iSup_fin_succ`: a supremum over {forward_lean}`Fin (n + 1)` splits into its
  first member and the supremum of its tail.
* {forward}`TauCeti.iInf_ne_fin_two`: an infimum over the indices $`j \ne i` of {lean}`Fin 2` is the
  value at the other index {name}`Fin.rev` of $`i`.
* {forward}`TauCeti.iSup_int_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg`: for $`c \ne 0`, a supremum
  over the integers splits by the sign of $`n \cdot c` into the parts with $`n \cdot c` positive,
  $`n = 0`, and $`n \cdot c` negative.
* {forward}`TauCeti.iSup_mul_add_eq_iSup`: for $`k \ne 0`, a supremum over $`\mathbb{N}` is the
  supremum of its $`k` subsequences along the residues modulo $`k`.
* {forward}`TauCeti.biSup_Iic_ite_tsub_eq_biSup_Icc`: reversing the indices up to $`m` turns a
  supremum over $`k \le m - n` into one over $`i \in [n, m]`.
* {forward}`TauCeti.biSup_Ici_eq_biSup_Icc`: a supremum over $`i \ge k` of a family vanishing above
  $`m` is the supremum over $`i \in [k, m]`.
* {forward}`TauCeti.iInf_mem_range_succ_eq_iInf`: for a family with $`S j_0 \le S j` for all
  $`j \ge j_0`, the infimum of the first $`j_0 + 1` members is the infimum of all members.
-/

public section

namespace TauCeti

/-- A supremum different from $`\top` stays different from $`\top` along any reindexing {lean}`g`,
for instance along a subsequence. -/
theorem iSup_comp_ne_top {ι ι' α : Type*} [CompleteLattice α] {f : ι' → α} (hf : ⨆ y, f y ≠ ⊤)
    (g : ι → ι') : ⨆ x, f (g x) ≠ ⊤ :=
  ne_top_of_le_ne_top hf (iSup_comp_le f g)

/-- Splitting the supremum of a family indexed by {lean}`Fin (n + 1)` off its first member. -/
theorem iSup_fin_succ {α : Type*} [CompleteLattice α] {n : ℕ}
    (f : Fin (n + 1) → α) : (⨆ i, f i) = f 0 ⊔ ⨆ i : Fin n, f i.succ := by
  apply eq_of_forall_ge_iff
  intro a
  simp only [iSup_le_iff, Fin.forall_fin_succ, sup_le_iff]

/-- An infimum over the indices $`j \ne i` of {lean}`Fin 2` is the value at {lean}`i.rev`, the only
such index. -/
@[simp]
theorem iInf_ne_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) (i : Fin 2) :
    ⨅ (j) (_ : j ≠ i), f j = f i.rev := by
  have key (j : Fin 2) : j ≠ i ↔ j = i.rev :=
    ⟨(Fin.fin_two_eq_or_eq_rev i j).resolve_left, fun h ↦ h ▸ (Fin.ne_rev_of_even i even_two).symm⟩
  simp only [key, iInf_iInf_eq_left]

/-- *Splitting a supremum over $`\mathbb{Z}` by the sign of $`n \cdot c`.* For $`c \ne 0`, the
supremum of $`f(n)` over all integers $`n` is the join of the suprema over $`0 < n \cdot c` and over
$`0 < n \cdot -c` with the middle term {lean}`f 0`. -/
theorem iSup_int_eq_sup_pos_mul_sup_zero_sup_pos_mul_neg {α : Type*} [CompleteLattice α]
    (f : ℤ → α) {c : ℤ} (hc : c ≠ 0) :
    ⨆ n : ℤ, f n = (⨆ (n : ℤ) (_ : 0 < n * c), f n) ⊔ f 0 ⊔ ⨆ (n : ℤ) (_ : 0 < n * -c), f n := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (sup_le (sup_le (iSup₂_le fun n _ ↦ le_iSup f n)
    (le_iSup f 0)) (iSup₂_le fun n _ ↦ le_iSup f n))
  rcases lt_trichotomy (n * c) 0 with h | h | h
  · exact le_sup_of_le_right (le_iSup₂_of_le n (by rwa [mul_neg, neg_pos]) le_rfl)
  · obtain rfl : n = 0 := (mul_eq_zero.mp h).resolve_right hc
    exact le_sup_of_le_left le_sup_right
  · exact le_sup_of_le_left (le_sup_of_le_left (le_iSup₂_of_le n h le_rfl))

/-- A supremum over $`\mathbb{N}` is the supremum, over the residues $`r` modulo $`k \ne 0`, of its
subsequences $`n \mapsto f(k \cdot n + r)`. -/
theorem iSup_mul_add_eq_iSup {α : Type*} [CompleteLattice α] {k : ℕ} (hk : k ≠ 0) (f : ℕ → α) :
    ⨆ (r : Fin k) (n : ℕ), f (k * n + r) = ⨆ n, f n := by
  refine le_antisymm (iSup₂_le fun r n ↦ le_iSup f _) (iSup_le fun n ↦ ?_)
  -- `n = k * (n / k) + n % k`, with `n % k < k`.
  exact le_iSup₂_of_le (⟨n % k, Nat.mod_lt n (Nat.pos_of_ne_zero hk)⟩ : Fin k) (n / k)
    (by rw [Fin.val_mk, Nat.div_add_mod])

/-- *Reversing the indices up to {lean}`m`.* For $`n \le m`, the supremum over $`k \le m - n` of the
family $`k \mapsto f (m - k)`, extended by {lean}`(⊥ : α)` beyond {lean}`m`, is the supremum of
{lean}`f` over $`[n, m]`. -/
theorem biSup_Iic_ite_tsub_eq_biSup_Icc {α : Type*} [CompleteLattice α] (f : ℕ → α) {n m : ℕ}
    (hnm : n ≤ m) :
    ⨆ k ∈ Set.Iic (m - n), (if k ≤ m then f (m - k) else ⊥) = ⨆ i ∈ Set.Icc n m, f i := by
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · simp only [Set.mem_Iic] at hk
    simp only [show k ≤ m by omega, ↓reduceIte]
    exact le_biSup f (by simp only [Set.mem_Icc]; omega)
  · simp only [Set.mem_Icc] at hi
    have := le_biSup (fun k ↦ if k ≤ m then f (m - k) else ⊥)
      (show m - i ∈ Set.Iic (m - n) by simp only [Set.mem_Iic]; omega)
    simpa [show m - i ≤ m by omega, Nat.sub_sub_self hi.2] using this

/-- *Cutting a supremum over {lean}`Set.Ici k` at {lean}`m`.* If {lean}`f` vanishes above {lean}`m`,
its supremum over $`i \ge k` is its supremum over $`[k, m]`. -/
theorem biSup_Ici_eq_biSup_Icc {ι α : Type*} [LinearOrder ι] [CompleteLattice α] (f : ι → α)
    {k m : ι} (hf : ∀ i, m < i → f i = ⊥) : ⨆ i ∈ Set.Ici k, f i = ⨆ i ∈ Set.Icc k m, f i := by
  refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (biSup_mono fun i hi ↦ hi.1)
  rcases le_or_gt i m with him | him
  · exact le_biSup f ⟨hi, him⟩
  · rw [hf i him]
    exact bot_le

/-- If $`S j_0 \le S j` for all $`j \ge j_0`, then the infimum of the first $`j_0 + 1` members of
the family {lean}`S` is the infimum of all members. -/
theorem iInf_mem_range_succ_eq_iInf {α : Type*} [CompleteLattice α] (S : ℕ → α) (j₀ : ℕ)
    (hS : ∀ j, j₀ ≤ j → S j₀ ≤ S j) : ⨅ j ∈ Finset.range (j₀ + 1), S j = ⨅ j, S j := by
  refine le_antisymm (le_iInf fun j ↦ ?_) (le_iInf₂ fun j _ ↦ iInf_le S j)
  rcases le_total j j₀ with h | h
  · exact iInf₂_le j (Finset.mem_range.2 (by omega))
  · exact (iInf₂_le j₀ (Finset.mem_range.2 (by omega))).trans (hS j h)

end TauCeti
