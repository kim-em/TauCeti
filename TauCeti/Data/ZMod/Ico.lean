/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Residues of half-open intervals

The natural numbers {forward_lean}`(k : ℕ) ∈ Finset.Ico 1 n` cast to nonzero residues in
{forward_lean}`ZMod n`. For a prime $`p` these residues are exactly the units of
{forward_lean}`ZMod p`, so a sum over {forward_lean}`(k : ℕ) ∈ Finset.Ico 1 p` of a function of the
residue {forward_lean}`(k : ZMod p)` is the sum over {forward_lean}`(ZMod p)ˣ`. This reindexing
turns the classical sums $`\sum_{k=1}^{p-1} f(k)` modulo $`p` into sums over the multiplicative
group of $`\mathbb{F}_p`. For positive $`n`, any interval of $`n` consecutive integers represents
all the residues modulo $`n`.

## Main results

* {forward}`ZMod.natCast_ne_zero_of_mem_Ico`: {forward_lean}`(k : ZMod n) ≠ 0` for
  {forward_lean}`(k : ℕ) ∈ Finset.Ico 1 n`.
* {forward}`ZMod.sum_Ico_one_natCast_eq_sum_units`:
  $`\sum_{k \in \operatorname{Ico}(1, p)} f(k) = \sum_{u \in (\operatorname{ZMod} p)^\times} f(u)`.
* {forward}`ZMod.sum_Ico_intCast_eq_sum`: sum over any $`n` consecutive integers modulo $`n`.
-/

public section

open Finset

namespace ZMod

/-- The residues $`1, \ldots, n - 1` are nonzero in {lean}`ZMod n`. -/
theorem natCast_ne_zero_of_mem_Ico {n k : ℕ} (hk : k ∈ Ico 1 n) : (k : ZMod n) ≠ 0 := by
  rw [mem_Ico] at hk
  rw [Ne, natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2

/-- A sum over the residues $`1, \ldots, p - 1` is a sum over the units of {lean}`ZMod p`. -/
theorem sum_Ico_one_natCast_eq_sum_units {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) : ∑ k ∈ Ico 1 p, f k = ∑ u : (ZMod p)ˣ, f u :=
  sum_bij' (fun k hk ↦ Units.mk0 (k : ZMod p) (natCast_ne_zero_of_mem_Ico hk))
    (fun u _ ↦ (u : ZMod p).val) (fun _ _ ↦ mem_univ _)
    (fun u _ ↦ mem_Ico.2 ⟨Nat.pos_of_ne_zero ((val_ne_zero _).2 u.ne_zero), val_lt _⟩)
    (fun k hk ↦ by simp [val_natCast, Nat.mod_eq_of_lt (mem_Ico.1 hk).2])
    (fun u _ ↦ Units.ext (natCast_zmod_val _)) fun _ _ ↦ rfl

/-- For positive {lean}`n`, summing a function of the residue over {lean}`n` consecutive integers is
the sum over {lean}`ZMod n`. -/
theorem sum_Ico_intCast_eq_sum {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (a : ℤ) (f : ZMod n → M) : ∑ k ∈ Ico a (a + n), f (k : ZMod n) = ∑ z, f z := by
  refine sum_nbij' (fun k : ℤ ↦ (k : ZMod n)) (fun z ↦ a + ((z - (a : ZMod n)).val : ℤ))
    (fun _ _ ↦ mem_univ _) (fun z _ ↦ ?_) (fun k hk ↦ ?_) (fun z _ ↦ ?_) (fun _ _ ↦ rfl)
  · exact mem_Ico.2 ⟨by omega, by have := val_lt (z - (a : ZMod n)); omega⟩
  · obtain ⟨h₁, h₂⟩ := mem_Ico.1 hk
    rw [← Int.cast_sub, val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · simp

end ZMod
