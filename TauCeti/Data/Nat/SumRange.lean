/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over an initial segment of the natural numbers, for evaluation by the kernel

A statement about closed natural numbers that is checked by {tactic}`decide +kernel` is evaluated by
the kernel, and the cost of a loop is the number of reduction steps it takes per iteration. The sum
{forward_lean}`∑ k ∈ Finset.range n, (f : ℕ → ℕ) k` is expensive in this respect: the kernel has to
unfold the finite set, its underlying multiset and list, and the fold over that list.

{forward_lean}`Nat.sumRange f n` is the same sum written as the recursor of $`\mathbb{N}` applied to
$`n`, with the binary operation {name}`Nat.add` itself, which the kernel evaluates on binary
representations in one step. Each term then costs one unfolding of the recursor and one addition.
Use {forward}`Nat.sumRange` in terms that the kernel evaluates; {forward}`Nat.sumRange_eq_sum_range`
is a simp lemma that rewrites it to the sum over {forward_lean}`Finset.range n`, which is the form
to reason with.

## Main definitions

* {forward}`Nat.sumRange`: the sum $`f 0 + \cdots + f (n - 1)` of natural numbers, by recursion on
  $`n`.

## Main results

* {forward}`Nat.sumRange_eq_sum_range`:
  {forward_lean}`Nat.sumRange f n = ∑ k ∈ Finset.range n, f k`.
-/

public section

namespace Nat

/-- *The sum $`f(0) + \cdots + f(n - 1)`*, as the recursor of $`\mathbb{N}` applied to {lean}`n`
with {name}`Nat.add` in the step. This is {lean}`∑ k ∈ Finset.range n, f k`
({forward}`Nat.sumRange_eq_sum_range`) in a form that costs the kernel few reduction steps; use it
in terms the kernel evaluates, and the sum over {lean}`Finset.range n` everywhere else. -/
@[expose]
def sumRange (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k acc ↦ Nat.add acc (f k)) n

/-- The empty sum is zero. -/
theorem sumRange_zero (f : ℕ → ℕ) : sumRange f 0 = 0 :=
  (rfl)

/-- The sum of $`n + 1` terms is the sum of the first {lean}`n` terms plus the term {lean}`f n`. -/
theorem sumRange_succ (f : ℕ → ℕ) (n : ℕ) : sumRange f (n + 1) = sumRange f n + f n :=
  (rfl)

/-- {lean}`Nat.sumRange f n` is the sum of {lean}`f` over {lean}`Finset.range n`. -/
@[simp]
theorem sumRange_eq_sum_range (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rw [sumRange_zero, Finset.sum_range_zero]
  | succ n ih => rw [sumRange_succ, ih, Finset.sum_range_succ]

end Nat
