/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Subsequences and finite families

A sequence of types with frequently finite, bounded cardinality admits a subsequence whose
members can be labeled by a common finite type {forward_lean}`Fin m`.

If finitely many sequences $`f \cdot i` tend to infinity, and so does a sequence of indices $`\psi`,
such as a subsequence, then after discarding the first $`N_0` indices every entry $`f(\psi(k), i)`
of every sequence is at least a given bound $`T`
({forward}`TauCeti.exists_forall_le_comp_add_of_tendsto_atTop`, and
{forward}`Filter.Tendsto.exists_forall_le_comp_add` for a single sequence). This discards finitely
many terms of a subsequence so that all the parameters it carries are large at once.
-/

public section

open Filter

/-- If $`X(i)` is frequently finite of cardinality at most {lean}`N`, some strictly increasing
subsequence consists of types equivalent to a common {forward_lean}`Fin m` with $`m \le N`. -/
theorem Filter.Frequently.exists_subseq_equivFin_of_natCard_le {X : ℕ → Type*} {N : ℕ}
    (h : ∃ᶠ i in atTop, Finite (X i) ∧ Nat.card (X i) ≤ N) :
    ∃ m ≤ N, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (∀ i, Fin m ≃ X (φ i)) := by
  have he : ∃ᶠ i in atTop, ∃ m : Fin (N + 1), Finite (X i) ∧ Nat.card (X i) = m :=
    h.mono fun i ⟨hfin, hi⟩ ↦ ⟨⟨Nat.card (X i), Nat.lt_succ_of_le hi⟩, hfin, rfl⟩
  obtain ⟨m, hm⟩ := Filter.frequently_exists.1 he
  obtain ⟨φ, hφ, hcard⟩ := Filter.extraction_of_frequently_atTop hm
  refine ⟨m, Nat.le_of_lt_succ m.isLt, φ, hφ, ⟨fun i ↦ ?_⟩⟩
  have := (hcard i).1
  exact (Finite.equivFinOfCardEq (hcard i).2).symm

/-- If {lean}`f` tends to infinity, and so does $`\psi : \mathbb{N} \to \mathbb{N}`, then past some
shift $`N_0` every term $`f (\psi (k + N_0))` is at least {lean}`T`. -/
theorem Filter.Tendsto.exists_forall_le_comp_add {β : Type*} [Preorder β] {f : ℕ → β}
    (hf : Tendsto f atTop atTop) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (T : β) :
    ∃ N₀, ∀ k, T ≤ f (ψ (k + N₀)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hψ.eventually (hf.eventually_ge_atTop T))
  exact ⟨N₀, fun k ↦ hN₀ _ (Nat.le_add_left _ _)⟩

namespace TauCeti

/-- If finitely many sequences $`f \cdot i` tend to infinity, and so does
$`\psi : \mathbb{N} \to \mathbb{N}`, then past some shift $`N_0` every entry $`f (\psi (k + N_0)) i`
is at least {lean}`T`. -/
theorem exists_forall_le_comp_add_of_tendsto_atTop {ι β : Type*} [Finite ι] [Preorder β]
    {f : ℕ → ι → β} (hf : ∀ i, Tendsto (fun k ↦ f k i) atTop atTop) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) (T : β) : ∃ N₀, ∀ k i, T ≤ f (ψ (k + N₀)) i := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hψ.eventually (eventually_all.2 fun i ↦ (hf i).eventually_ge_atTop T))
  exact ⟨N₀, fun k ↦ hN₀ _ (Nat.le_add_left _ _)⟩

end TauCeti
