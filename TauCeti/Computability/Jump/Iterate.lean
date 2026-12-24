/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Jump.Low
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite iterates of the Turing jump

The $`n`-th jump $`Z^{(n)}` of a set $`Z \subseteq \mathbb{N}` is the iterate
{forward_lean}`Set.jump^[n] Z`, with $`Z^{(0)} = Z` and $`Z^{(n+1)} = (Z^{(n)})'`. These are the
oracles of the arithmetical hierarchy relative to $`Z`: Post's theorem, which is not proved here,
identifies the sets c.e. in $`Z^{(n)}` with the $`\Sigma^0_{n+1}(Z)` sets.

This file proves that the iterated jumps form a strictly increasing chain in the Turing order,
and that iterating the jump transports reductions. The reductions between iterated jumps are
one-one reductions: computable injective maps of indices, as in Mathlib's {name}`OneOneReducible`.
Beyond the first jump, a Turing reduction $`A \le_T B` is transported to a one-one reduction
$`A^{(n+1)} \le_1 B^{(n+1)}`. At level zero the transported reduction is the given Turing reduction
itself, which need not be one-one.

## Main results

* {forward}`Set.oneOneReducible_iterate_jump_of_le`,
  {forward}`Set.turingReducible_iterate_jump_iff`: $`Z^{(m)}` reduces one-one to $`Z^{(n)}` when
  $`m \le n`, and is Turing reducible to it only then.
* {forward}`Set.turingEquivalent_iterate_jump_iff`: distinct iterated jumps are Turing inequivalent.
* {forward}`Set.strictMono_degree_iterate_jump`: in Mathlib's degree quotient, the degrees
  represented by the iterated jumps are strictly increasing.
* {forward}`Set.turingReducible_iterate_jump_iterate_jump`,
  {forward}`Set.oneOneReducible_iterate_jump_iterate_jump`: if $`A \le_T B`, then
  $`A^{(n)} \le_T B^{(n)}`, and $`A^{(n+1)} \le_1 B^{(n+1)}`.
* {forward}`Set.turingEquivalent_iterate_jump_iterate_jump`,
  {forward}`Set.oneOneEquiv_iterate_jump_iterate_jump`: Turing equivalent sets have Turing
  equivalent iterated jumps, one-one equivalent from the first jump on.
* {forward}`Set.Low.turingEquivalent_iterate_jump`: a low set has the iterated jumps of the empty
  set from the first jump on.

## References

* R. I. Soare, _Recursively Enumerable Sets and Degrees_, Springer, 1987, Chapter III.2 and
  Chapter IV.2.
-/

public section

namespace Set

variable (Z : Set ℕ) {A B : Set ℕ} {m n : ℕ}

/-! ### The chain of iterated jumps of a fixed set -/

/-- Each iterated jump reduces one-one to the next one. -/
theorem oneOneReducible_iterate_jump_succ (n : ℕ) :
    OneOneReducible (· ∈ jump^[n] Z) (· ∈ jump^[n + 1] Z) := by
  rw [Function.iterate_succ_apply']
  exact oneOneReducible_jump _

/-- *The iterated jumps increase:* $`Z^{(m)}` reduces one-one to $`Z^{(n)}` when $`m \le n`. -/
theorem oneOneReducible_iterate_jump_of_le (h : m ≤ n) :
    OneOneReducible (· ∈ jump^[m] Z) (· ∈ jump^[n] Z) := by
  induction h with
  | refl => exact oneOneReducible_refl _
  | step _ ih => exact ih.trans (oneOneReducible_iterate_jump_succ Z _)

/-- $`Z^{(m)}` is Turing reducible to $`Z^{(n)}` when $`m \le n`. -/
theorem turingReducible_iterate_jump_of_le (h : m ≤ n) :
    TuringReducible (jump^[m] Z).oracle (jump^[n] Z).oracle :=
  (oneOneReducible_iterate_jump_of_le Z h).to_many_one.turingReducible_oracle

/-- *The iterated jumps increase strictly:* a later iterated jump is not computable relative
to an earlier one. -/
theorem not_iterate_jump_turingReducible_of_lt (h : m < n) :
    ¬TuringReducible (jump^[n] Z).oracle (jump^[m] Z).oracle := fun h' => by
  -- `Z⁽ᵐ⁾'` would be computable relative to `Z⁽ᵐ⁾`
  have h'' := (turingReducible_iterate_jump_of_le Z h).trans h'
  rw [Function.iterate_succ_apply'] at h''
  exact not_jump_turingReducible _ h''

/-- $`Z^{(m)}` is Turing reducible to $`Z^{(n)}` exactly when $`m \le n`. -/
@[simp]
theorem turingReducible_iterate_jump_iff :
    TuringReducible (jump^[m] Z).oracle (jump^[n] Z).oracle ↔ m ≤ n :=
  ⟨fun h => not_lt.1 fun hnm => not_iterate_jump_turingReducible_of_lt Z hnm h,
    turingReducible_iterate_jump_of_le Z⟩

/-- $`Z^{(m)}` and $`Z^{(n)}` are Turing equivalent exactly when $`m = n`. -/
@[simp]
theorem turingEquivalent_iterate_jump_iff :
    TuringEquivalent (jump^[m] Z).oracle (jump^[n] Z).oracle ↔ m = n :=
  ⟨fun h => le_antisymm ((turingReducible_iterate_jump_iff Z).1 h.1)
    ((turingReducible_iterate_jump_iff Z).1 h.2), fun h => h ▸ TuringEquivalent.refl _⟩

/-- In Mathlib's quotient of partial functions, the degrees represented by the iterated jumps
of {lean}`Z` are strictly increasing. -/
theorem strictMono_degree_iterate_jump :
    StrictMono fun n => toAntisymmetrization TuringReducible (jump^[n] Z).oracle := by
  intro m n h
  rw [lt_iff_le_not_ge, TauCeti.turingDegree_le_iff, TauCeti.turingDegree_le_iff,
    turingReducible_iterate_jump_iff, turingReducible_iterate_jump_iff]
  exact ⟨h.le, not_le.2 h⟩

/-! ### Transport of reductions along the iterated jump -/

/-- *Iterating the jump is monotone:* if $`A \le_T B`, then $`A^{(n)} \le_T B^{(n)}`. -/
theorem turingReducible_iterate_jump_iterate_jump (h : TuringReducible A.oracle B.oracle)
    (n : ℕ) : TuringReducible (jump^[n] A).oracle (jump^[n] B).oracle := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact turingReducible_jump_jump ih

/-- If $`A \le_T B`, then $`A^{(n+1)}` reduces one-one to $`B^{(n+1)}`. The first jump turns a
Turing reduction into a one-one reduction. -/
theorem oneOneReducible_iterate_jump_iterate_jump (h : TuringReducible A.oracle B.oracle)
    (n : ℕ) : OneOneReducible (· ∈ jump^[n + 1] A) (· ∈ jump^[n + 1] B) := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact oneOneReducible_jump_jump (turingReducible_iterate_jump_iterate_jump h n)

/-- Turing equivalent sets have Turing equivalent iterated jumps. -/
theorem turingEquivalent_iterate_jump_iterate_jump (h : TuringEquivalent A.oracle B.oracle)
    (n : ℕ) : TuringEquivalent (jump^[n] A).oracle (jump^[n] B).oracle :=
  ⟨turingReducible_iterate_jump_iterate_jump h.1 n,
    turingReducible_iterate_jump_iterate_jump h.2 n⟩

/-- Turing equivalent sets have one-one equivalent iterated jumps from the first jump on. -/
theorem oneOneEquiv_iterate_jump_iterate_jump (h : TuringEquivalent A.oracle B.oracle)
    (n : ℕ) : OneOneEquiv (· ∈ jump^[n + 1] A) (· ∈ jump^[n + 1] B) :=
  ⟨oneOneReducible_iterate_jump_iterate_jump h.1 n,
    oneOneReducible_iterate_jump_iterate_jump h.2 n⟩

/-- *A low set has the iterated jumps of the empty set* from the first jump on:
$`A^{(n+1)} \equiv_T \emptyset^{(n+1)}`. -/
theorem Low.turingEquivalent_iterate_jump (hA : A.Low) (n : ℕ) :
    TuringEquivalent (jump^[n + 1] A).oracle (jump^[n + 1] (∅ : Set ℕ)).oracle := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  exact turingEquivalent_iterate_jump_iterate_jump ((low_def A).1 hA) n

end Set
