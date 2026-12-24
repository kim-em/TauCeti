/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hales–Jewett numbers

Using Mathlib's {name}`Combinatorics.Line.exists_mono_in_high_dimension`, we show that
{forward (full := Combinatorics.IsHJBound)}`IsHJBound` holds exactly in dimensions at least
{forward (full := Combinatorics.hjNumber)}`hjNumber` for a nonempty alphabet and finitely many
colours. The coordinate reindexing operations specialize {name}`Combinatorics.Subspace.reindex` and
{name}`Combinatorics.Subspace.reindex_isMono` to lines;
{forward (full := Combinatorics.exists_isHJBound)}`exists_isHJBound` is the line analogue of
{name}`Combinatorics.Subspace.exists_mono_in_high_dimension_fin`. Along a line in
{forward_lean}`Fin n → Fin (k + 1)`, the sum of the letters of a point grows by the number of
coordinates where the line varies per step ({forward}`Combinatorics.Line.sum_val_apply`); this turns
lines into arithmetic progressions.
-/

public section

namespace Combinatorics

/-- Transport a combinatorial line along an equivalence of its coordinate types. -/
def Line.reindex {α ι ι' : Type*} (l : Line α ι) (e : ι ≃ ι') : Line α ι' where
  idxFun := l.idxFun ∘ e.symm
  proper := l.proper.elim fun i hi =>
    ⟨e i, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi⟩

/-- A point on a reindexed line is the corresponding point with its coordinates reindexed. -/
@[simp] theorem Line.reindex_apply {α ι ι' : Type*} (l : Line α ι) (e : ι ≃ ι') (x : α) :
    l.reindex e x = l x ∘ e.symm := (rfl)

/-- A reindexed line is monochromatic exactly when the original line is monochromatic
for the colouring pulled back along the coordinate equivalence. -/
@[simp] theorem Line.reindex_isMono {α ι ι' κ : Type*} (l : Line α ι) (e : ι ≃ ι')
    {C : (ι' → α) → κ} :
    (l.reindex e).IsMono C ↔ l.IsMono (fun w => C (w ∘ e.symm)) := by
  simp only [Line.IsMono, Line.reindex_apply]

open Finset in
/-- Along a combinatorial line in {lean}`Fin n → Fin (k + 1)`, the sum of the letters of the point
{lean}`x` is that of the point $`0` plus {lean}`x` times the number of coordinates where the line
varies, the $`i` with {name}`Combinatorics.Line.idxFun` of $`l` at $`i` being {name}`Option.none`.
-/
theorem Line.sum_val_apply {k n : ℕ} (l : Line (Fin (k + 1)) (Fin n)) (x : Fin (k + 1)) :
    ∑ i, (l x i : ℕ) = ∑ i, (l 0 i : ℕ) + x * #{i | l.idxFun i = none} := by
  rw [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases h : l.idxFun i with _ | c
  · simp [h]
  · simp [h]

/-- A dimension {lean}`n` is a Hales–Jewett bound if every colouring of words in
{lean}`Fin n → Fin k` with colours in {lean}`κ` has a monochromatic combinatorial line. -/
def IsHJBound (k : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ C : (Fin n → Fin k) → κ, ∃ l : Line (Fin k) (Fin n), l.IsMono C

/-- The defining condition for a Hales–Jewett bound.
Use this for explicit rewrites: simplification should preserve {name}`IsHJBound`. -/
theorem isHJBound_iff {k n : ℕ} {κ : Type*} :
    IsHJBound k κ n ↔ ∀ C : (Fin n → Fin k) → κ, ∃ l : Line (Fin k) (Fin n), l.IsMono C :=
  Iff.rfl

/-- The infimum of dimensions satisfying {name}`IsHJBound` for the given alphabet and colour type.
It is the least bound when a bound exists (in particular, for finitely many colours),
and defaults to $`0` otherwise. -/
noncomputable def hjNumber (k : ℕ) (κ : Type*) : ℕ := sInf {n | IsHJBound k κ n}

/-- The Hales–Jewett number is the infimum of the dimensions satisfying the bound predicate.
Use this for explicit rewrites: simplification should preserve {name}`hjNumber`. -/
theorem hjNumber_eq_sInf (k : ℕ) (κ : Type*) : hjNumber k κ = sInf {n | IsHJBound k κ n} := by
  rfl

variable {k n m : ℕ} {κ : Type*}

/-- Any Hales–Jewett bound is at least the Hales–Jewett number. -/
theorem IsHJBound.hjNumber_le (h : IsHJBound k κ n) : hjNumber k κ ≤ n :=
  (hjNumber_eq_sInf k κ).trans_le (Nat.sInf_le h)

/-- For a nonempty alphabet, increasing the dimension preserves a Hales–Jewett bound. -/
theorem IsHJBound.mono (h : IsHJBound k κ n) (hk : 1 ≤ k) (hnm : n ≤ m) : IsHJBound k κ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine isHJBound_iff.mpr fun C => ?_
  let e : Fin n ⊕ Fin d ≃ Fin (n + d) := finSumFinEquiv
  let v : Fin d → Fin k := fun _ => ⟨0, hk⟩
  obtain ⟨l, c, hc⟩ := isHJBound_iff.mp h (fun w => C (Sum.elim w v ∘ e.symm))
  refine ⟨(l.horizontal v).reindex e, (Line.reindex_isMono _ e).mpr ⟨c, fun x => ?_⟩⟩
  simpa only [Line.horizontal_apply] using hc x

/-- For finitely many colours, the Hales–Jewett theorem gives a bound in a dimension
indexed by {forward_lean}`Fin n`. -/
theorem exists_isHJBound (k : ℕ) (κ : Type*) [Finite κ] : ∃ n, IsHJBound k κ n := by
  obtain ⟨ι, hFin, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) κ
  refine ⟨Fintype.card ι, isHJBound_iff.mpr fun C => ?_⟩
  let e := Fintype.equivFin ι
  obtain ⟨l, hl⟩ := hι (fun w => C (w ∘ e.symm))
  exact ⟨l.reindex e, (Line.reindex_isMono l e).mpr hl⟩

/-- With finitely many colours and a nonempty alphabet, the Hales–Jewett bounds are exactly
the dimensions at least {name}`hjNumber`. -/
theorem isHJBound_iff_hjNumber_le [Finite κ] (hk : 1 ≤ k) : IsHJBound k κ n ↔ hjNumber k κ ≤ n := by
  rw [hjNumber_eq_sInf]
  have h : {m | IsHJBound k κ m} = Set.Ici (sInf {m | IsHJBound k κ m}) :=
    Nat.eq_Ici_of_nonempty_of_upward_closed (exists_isHJBound k κ)
      fun _ _ hnm hb => IsHJBound.mono hb hk hnm
  exact Set.ext_iff.mp h n
end Combinatorics
