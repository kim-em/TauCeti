/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.GroupTheory.Perm.Option
import TauCeti.GroupTheory.Perm.OrbitCount.Option
import scripts.DocRoles

set_option doc.verso true

/-!
# Permutations counted by their number of cycles

The permutations of an $`n`-element type with $`k` cycles, fixed points counted, number
$`\left[{n \atop k}\right]`, the unsigned Stirling number of the first kind
{forward_lean}`Nat.stirlingFirst n k`.

The proof is by induction on the number of points, through Mathlib's decomposition
{name}`Equiv.Perm.decomposeOption` of a permutation of {forward_lean}`Option α` into the image of
{name}`none` and a permutation of $`\alpha`. Inserting {name}`none` as a fixed point adds one cycle;
inserting it into a cycle of $`\tau` keeps the number of cycles. This is the recurrence
{name}`Nat.stirlingFirst_succ_succ`.

## Main results

* {forward}`Nat.card_orbitCount_option_succ` gives the recurrence for the count on
  {forward_lean}`Option α`.
* {forward}`Nat.card_orbitCount_eq_stirlingFirst`: the permutations of an $`n`-element type with
  $`k` cycles number {forward_lean}`Nat.stirlingFirst n k`.

## References

* R. P. Stanley, _Enumerative Combinatorics_, vol. 1, 2nd ed., Cambridge University Press, 2012,
  Lemma 1.3.6.
* R. L. Graham, D. E. Knuth, O. Patashnik, _Concrete Mathematics_, 2nd ed., Addison-Wesley, 1994,
  (6.8).
-/

public section

open Equiv TauCeti

namespace Nat

variable {α : Type*}

/-- The number of permutations of {lean}`Option α` with $`k + 1` cycles is the number of
permutations of {lean}`α` with {lean}`k` cycles plus {lean}`Fintype.card α` times the number with
$`k + 1` cycles. -/
theorem card_orbitCount_option_succ [Fintype α] (k : ℕ) :
    Nat.card {σ : Perm (Option α) // orbitCount σ = k + 1} =
      Nat.card {τ : Perm α // orbitCount τ = k} +
        Fintype.card α * Nat.card {τ : Perm α // orbitCount τ = k + 1} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  -- Sum over the image `i` of `none` and the induced permutation `τ` of `α`.
  rw [← (Perm.decomposeOption (α := α)).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option]
  simp [Perm.decomposeOption_symm_apply, ← Perm.one_def]

/-- *Permutations by number of cycles* (Stanley EC1, Lemma 1.3.6; Graham–Knuth–Patashnik
(6.8)): the permutations of an $`n`-element type with {lean}`k` cycles, fixed points counted, number
$`\left[{n \atop k}\right]`. -/
theorem card_orbitCount_eq_stirlingFirst [Fintype α] (k : ℕ) :
    Nat.card {σ : Perm α // orbitCount σ = k} = Nat.stirlingFirst (Fintype.card α) k := by
  classical
  refine Fintype.induction_empty_option (P := fun α _ ↦ ∀ k,
    Nat.card {σ : Perm α // orbitCount σ = k} = Nat.stirlingFirst (Fintype.card α) k)
    (fun α β _ e ih k ↦ ?_) (fun k ↦ ?_) (fun α _ ih k ↦ ?_) α k
  · let := Fintype.ofEquiv β e.symm
    rw [← Fintype.card_congr e, ← ih k]
    exact Nat.card_congr ((e.permCongr.subtypeEquiv fun σ ↦ by
      rw [orbitCount_permCongr])).symm
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun _ ↦ 0 = k) fun σ ↦ by
      rw [Subsingleton.elim σ 1, orbitCount_one, Nat.card_of_isEmpty])]
    cases k with
    | zero => simp
    | succ k => simp
  · rw [Fintype.card_option]
    cases k with
    | zero =>
      rw [Nat.stirlingFirst_succ_zero, Nat.card_eq_zero]
      exact Or.inl ⟨fun σ ↦ (Perm.orbitCount_pos σ.val).ne' σ.property⟩
    | succ k =>
      rw [card_orbitCount_option_succ, ih, ih, Nat.stirlingFirst_succ_succ, add_comm]

end Nat
