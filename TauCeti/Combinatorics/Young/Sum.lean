/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Sum
public import TauCeti.Combinatorics.Young.Diagram
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of Young diagrams

Let $`\mu`, $`\mu'` and $`\nu` be Young diagrams whose rows add up,
{forward_lean (ns := YoungDiagram)}`(ν : YoungDiagram).rowLen i = (μ : YoungDiagram).rowLen i + (μ' : YoungDiagram).rowLen i`
for every $`i`: $`\nu` is the sum $`\mu + \mu'` of the two partitions. Its columns are the columns
of $`\mu` and the columns of $`\mu'` together, sorted by height. This file records that matching in
the form used to split a product over the columns of $`\nu`: there is a bijection from the columns
of $`\mu` and those of $`\mu'` to the columns of $`\nu` that keeps the height of every column
({forward}`YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add`).

The bijection comes from counting: a Young diagram has
{forward_lean (ns := YoungDiagram)}`(μ : YoungDiagram).rowLen m - (μ : YoungDiagram).rowLen (m + 1)`
columns of height $`m + 1` ({name}`YoungDiagram.card_filter_colLen_eq_rowLen_sub`), namely the
columns $`j` with $`\operatorname{rowLen}(\mu, m + 1) \le j < \operatorname{rowLen}(\mu, m)`, and
this number is additive in the rows.

## Main results

* {forward}`YoungDiagram.le_of_rowLen_eq_add_left`,
  {forward}`YoungDiagram.le_of_rowLen_eq_add_right`: both summands are contained in the sum.
* {forward}`YoungDiagram.colLen_le_of_rowLen_eq_add_left`,
  {forward}`YoungDiagram.colLen_le_of_rowLen_eq_add_right`: the columns of both summands are at most
  as high as those of the sum.
* {forward}`YoungDiagram.exists_equiv_colLen_of_rowLen_eq_add`: the columns of the sum are the
  columns of the summands.
-/

public section

open Finset

namespace YoungDiagram

variable {μ μ' ν : YoungDiagram}

/-- If the rows of {lean}`ν` are those of {lean}`μ` and {lean}`μ'` added up, {lean}`μ` is contained
in {lean}`ν`. -/
theorem le_of_rowLen_eq_add_left (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) : μ ≤ ν :=
  le_of_forall_rowLen_le fun i => (h i).symm ▸ Nat.le_add_right _ _

/-- If the rows of {lean}`ν` are those of {lean}`μ` and {lean}`μ'` added up, {lean}`μ'` is contained
in {lean}`ν`. -/
theorem le_of_rowLen_eq_add_right (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) : μ' ≤ ν :=
  le_of_forall_rowLen_le fun i => (h i).symm ▸ Nat.le_add_left _ _

/-- If the rows of {lean}`ν` are those of {lean}`μ` and {lean}`μ'` added up, every column of
{lean}`μ` is at most as high as the same column of {lean}`ν`. -/
theorem colLen_le_of_rowLen_eq_add_left (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (j : ℕ) : μ.colLen j ≤ ν.colLen j :=
  colLen_le_of_le (le_of_rowLen_eq_add_left h) j

/-- If the rows of {lean}`ν` are those of {lean}`μ` and {lean}`μ'` added up, every column of
{lean}`μ'` is at most as high as the same column of {lean}`ν`. -/
theorem colLen_le_of_rowLen_eq_add_right (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i)
    (j : ℕ) : μ'.colLen j ≤ ν.colLen j :=
  colLen_le_of_le (le_of_rowLen_eq_add_right h) j

/-- *The columns of a sum of Young diagrams.* If the rows of {lean}`ν` are those of {lean}`μ` and
{lean}`μ'` added up, there is a bijection from the columns of {lean}`μ` and the columns of
{lean}`μ'` to the columns of {lean}`ν` keeping the height of every column. -/
theorem exists_equiv_colLen_of_rowLen_eq_add (h : ∀ i, ν.rowLen i = μ.rowLen i + μ'.rowLen i) :
    ∃ e : Fin (μ.rowLen 0) ⊕ Fin (μ'.rowLen 0) ≃ Fin (ν.rowLen 0),
      (∀ j, ν.colLen (e (.inl j)) = μ.colLen j) ∧ ∀ j, ν.colLen (e (.inr j)) = μ'.colLen j := by
  classical
  -- the columns of every height `k` of `ν` are as many as those of `μ` and `μ'` together
  have hcard : ∀ k, Fintype.card {j : Fin (μ.rowLen 0) // μ.colLen j = k} +
      Fintype.card {j : Fin (μ'.rowLen 0) // μ'.colLen j = k} =
      Fintype.card {c : Fin (ν.rowLen 0) // ν.colLen c = k} := fun k => by
    simp only [Fintype.card_subtype]
    rcases k with _ | m
    · simp only [card_filter_colLen_eq_zero]
    · simp only [card_filter_colLen_eq_rowLen_sub, h m, h (m + 1)]
      have := μ.rowLen_anti m (m + 1) (Nat.le_succ m)
      have := μ'.rowLen_anti m (m + 1) (Nat.le_succ m)
      omega
  -- glue equivalences of the fibres of the heights
  let f : Fin (μ.rowLen 0) ⊕ Fin (μ'.rowLen 0) → ℕ :=
    Sum.elim (fun j => μ.colLen j) (fun j => μ'.colLen j)
  let g : Fin (ν.rowLen 0) → ℕ := fun c => ν.colLen c
  let E : ∀ k, {x // f x = k} ≃ {c // g c = k} := fun k =>
    Equiv.subtypeSum.trans (Fintype.equivOfCardEq ((Fintype.card_sum ..).trans (hcard k)))
  exact ⟨Equiv.ofFiberEquiv E, fun j => Equiv.ofFiberEquiv_map E (Sum.inl j),
    fun j => Equiv.ofFiberEquiv_map E (Sum.inr j)⟩

end YoungDiagram
