/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Module.Right.Ungraded
public import TauCeti.Data.Nat.SeqBlock
import scripts.DocRoles

set_option doc.verso true

/-!
# The terms of ungraded $`A_\infty` relations on blocks of a sequence

Identities between the relations of ungraded $`A_\infty` modules, bimodules and their morphisms
split a tuple of inputs into consecutive pieces in many ways at once. They are easiest to check on
inputs written as blocks $`(b_i, \ldots, b_{i+j-1})` of one sequence $`b : \mathbb{N} \to A`
({forward_lean}`TauCeti.seqBlock b i j`): every tuple is such a block
({name}`TauCeti.exists_eq_seqBlock`), splitting a block only moves the endpoints of blocks, and the
arities of the operations become natural numbers on which no tuple depends.

In this form the differential terms {name}`TauCeti.ungradedStasheffDiff` of a relation on a block
replace the entry $`b_{i+l}` of the sequence by its differential
({forward}`TauCeti.ungradedStasheffDiff_seqBlock`), and the product terms
{name}`TauCeti.ungradedStasheffMul` replace two adjacent entries by their product, the sequence
{name}`TauCeti.seqContract` of $`b` at $`i + l` ({forward}`TauCeti.ungradedStasheffMul_seqBlock`).

## Main results

* {forward}`TauCeti.ungradedStasheffDiff_seqBlock` and
  {forward}`TauCeti.ungradedStasheffMul_seqBlock`: the differential and product terms of a relation
  on a block.
-/

public section

open Finset

namespace TauCeti

variable {R A V : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V]
  (φ : (n : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin n => A) V)

/-- *The differential terms on a block*: the differential terms of the relation of length {lean}`s`
on the block of {lean}`b` starting at $`b_i` replace one entry $`b_{i+l}` of the sequence by its
differential. -/
theorem ungradedStasheffDiff_seqBlock (d : A →ₗ[R] A) (b : ℕ → A) (i s : ℕ) :
    ungradedStasheffDiff φ d s (seqBlock b i s) =
      ∑ l ∈ range s, φ s (seqBlock (Function.update b (i + l) (d (b (i + l)))) i s) := by
  rw [ungradedStasheffDiff_def, ← Fin.sum_univ_eq_sum_range
    (fun l => φ s (seqBlock (Function.update b (i + l) (d (b (i + l)))) i s))]
  refine sum_congr rfl fun l _ => congrArg (φ s) (funext fun t => ?_)
  by_cases ht : t = l
  · subst ht
    simp
  · have ht' : (t : ℕ) ≠ l := fun h => ht (Fin.ext h)
    rw [Function.update_of_ne ht, seqBlock_apply, seqBlock_apply,
      Function.update_of_ne (by omega)]

/-- *The product terms on a block*: the product terms of the relation of length {lean}`s` on the
block of {lean}`b` starting at $`b_i` replace two adjacent entries $`b_{i+l}` and $`b_{i+l+1}` of
the sequence by their product, leaving a block of length $`s - 1`. -/
theorem ungradedStasheffMul_seqBlock (b : ℕ → A) (i s : ℕ) :
    ungradedStasheffMul φ s (seqBlock b i s) =
      ∑ l ∈ range (s - 1), φ (s - 1) (seqBlock (seqContract b (i + l)) i (s - 1)) := by
  cases s with
  | zero => simp
  | succ s =>
    rw [ungradedStasheffMul_succ, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range
      (fun l => φ s (seqBlock (seqContract b (i + l)) i s))]
    refine sum_congr rfl fun l _ => congrArg (φ s) (funext fun t => ?_)
    rcases lt_trichotomy (t : ℕ) l with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply]
      rw [seqContract_of_lt (by omega)]
      simp
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply, h, seqContract_self]
      simp [add_assoc, h]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]
      simp only [seqBlock_apply]
      rw [seqContract_of_gt (by omega)]
      simp [add_assoc]

end TauCeti
