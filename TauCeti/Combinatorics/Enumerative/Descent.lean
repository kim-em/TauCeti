/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.OrderDual
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent sets of words, the major index and the comajor index

A _descent_ of a word {forward_lean}`u : Fin n → L` is a position $`i`, counted from $`0`, at which
the next letter is smaller, $`u(i + 1) < u(i)`. The descents form the *descent set*
{forward}`TauCeti.descentSet` $`u`, a subset of $`\{0, \ldots, n - 2\}`.

For a set $`D` of positions, the *major index* is $`\operatorname{maj}(D) = \sum_{i \in D} (i + 1)`
({forward}`TauCeti.maj`), and for positions in a word of length $`n` the *comajor index* is
$`\operatorname{comaj}(D) = \sum_{i \in D} (n - 1 - i)` ({forward}`TauCeti.comaj`); the major and
comajor indices of a word are those of its descent set. With positions counted from $`1`, they are
the sums of $`s` and of $`n - s` over the positions $`s`. Reading a word backwards, with the order
of the letters reversed, exchanges the two ({forward}`TauCeti.comaj_descentSet_toDual_comp_rev`).

## Main definitions

* {forward}`TauCeti.descentSet` $`u`: the positions $`i` of a word {forward_lean}`u : Fin n → L`
  with $`u(i + 1) < u(i)`.
* {forward_lean}`TauCeti.maj D`: the major index $`\sum_{i \in D} (i + 1)` of a set $`D` of
  positions.
* {forward_lean}`TauCeti.comaj D n`: the comajor index $`\sum_{i \in D} (n - 1 - i)` of a set $`D`
  of positions in a word of length $`n`.

## Main results

* {forward}`TauCeti.mem_descentSet`, {forward}`TauCeti.mem_descentSet_iff_lt`: membership in the
  descent set.
* {forward}`StrictMono.descentSet_comp`: relabelling the letters along a strictly monotone map
  preserves the descent set.
* {forward}`TauCeti.lt_of_mem_descentSet`: a descent $`i` satisfies $`i + 1 < n`.
* {forward}`TauCeti.maj_add_comaj`: $`\operatorname{maj}(D) + \operatorname{comaj}(D) = n |D|` for
  positions below $`n`.
* {forward}`TauCeti.mem_descentSet_toDual_comp_rev`: reading a word backwards, with the order of the
  letters reversed, sends the descent $`j` to the descent $`n - 2 - j`.
* {forward}`TauCeti.comaj_descentSet_toDual_comp_rev`: the comajor index of the word read backwards,
  with the order of the letters reversed, is the major index of the word.
* {forward}`TauCeti.descentSet_toDual_comp`: reversing the order of the letters of an injective word
  replaces its descent set by the complementary set of positions.

## References

* R. P. Stanley, _Enumerative Combinatorics_, Volume 1, second edition, §1.4.
-/

public section

namespace TauCeti

variable {L : Type*} [LT L] [DecidableLT L]

/-- The *descent set* of a word {lean}`u : Fin n → L`: the positions $`i`, counted from $`0`, at
which the next letter is smaller, $`u(i + 1) < u(i)`. -/
def descentSet {n : ℕ} (u : Fin n → L) : Finset ℕ :=
  {i ∈ Finset.range n | ∃ h : i + 1 < n, u ⟨i + 1, h⟩ < u ⟨i, by omega⟩}

/-- A position {lean}`i` is a descent of {lean}`u` exactly when $`i + 1 < n` and $`u(i + 1) < u(i)`.
-/
@[simp]
theorem mem_descentSet {n : ℕ} {u : Fin n → L} {i : ℕ} :
    i ∈ descentSet u ↔ ∃ h : i + 1 < n, u ⟨i + 1, h⟩ < u ⟨i, by omega⟩ := by
  rw [descentSet, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun ⟨h, _⟩ => by omega

/-- A descent {lean}`i` of a word of length {lean}`n` satisfies $`i + 1 < n`. -/
theorem lt_of_mem_descentSet {n : ℕ} {u : Fin n → L} {i : ℕ} (hi : i ∈ descentSet u) :
    i + 1 < n :=
  (mem_descentSet.mp hi).1

/-- A position {lean}`i` of a word {lean}`u` is a descent exactly when {lean}`u j < u i` for the
next position $`j = i + 1`. -/
theorem mem_descentSet_iff_lt {n : ℕ} {u : Fin n → L} {i j : Fin n} (hij : (j : ℕ) = i + 1) :
    (i : ℕ) ∈ descentSet u ↔ u j < u i := by
  have hj : (⟨i + 1, hij ▸ j.isLt⟩ : Fin n) = j := Fin.ext hij.symm
  rw [mem_descentSet]
  exact ⟨fun ⟨_, h⟩ => by rwa [hj, Fin.eta] at h, fun h => ⟨hij ▸ j.isLt, by rwa [hj, Fin.eta]⟩⟩

/-- Relabelling the letters along a strictly monotone map {lean}`f` preserves the descent set of a
word. -/
theorem _root_.StrictMono.descentSet_comp {L L' : Type*} [LinearOrder L] [Preorder L']
    [DecidableLT L'] {n : ℕ} {f : L → L'} (hf : StrictMono f) (u : Fin n → L) :
    descentSet (f ∘ u) = descentSet u := by
  ext i
  simp only [mem_descentSet, Function.comp_apply, hf.lt_iff_lt]

/-- The *major index* of a set {lean}`D` of positions, counted from $`0`:
$`\operatorname{maj}(D) = \sum_{i \in D} (i + 1)`. The major index of a word $`u` is {name}`maj`
applied to {name}`descentSet` $`u`. -/
def maj (D : Finset ℕ) : ℕ :=
  ∑ i ∈ D, (i + 1)

/-- The major index of {lean}`D` is $`\sum_{i \in D} (i + 1)`. -/
theorem maj_def (D : Finset ℕ) : maj D = ∑ i ∈ D, (i + 1) := by
  rfl

/-- The *comajor index* of a set {lean}`D` of positions, counted from $`0`, in a word of length
{lean}`n`: $`\operatorname{comaj}(D) = \sum_{i \in D} (n - 1 - i)`. The comajor index of a word $`u`
is {name}`comaj` applied to {name}`descentSet` $`u` and {lean}`n`. -/
def comaj (D : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ D, (n - 1 - i)

/-- The comajor index of {lean}`D` in a word of length {lean}`n` is $`\sum_{i \in D} (n - 1 - i)`.
-/
theorem comaj_def (D : Finset ℕ) (n : ℕ) : comaj D n = ∑ i ∈ D, (n - 1 - i) := by
  rfl

/-- The major and comajor indices of a set {lean}`D` of positions in a word of length {lean}`n` add
up to $`n |D|`. -/
theorem maj_add_comaj {D : Finset ℕ} {n : ℕ} (hD : ∀ i ∈ D, i < n) :
    maj D + comaj D n = n * D.card := by
  rw [maj_def, comaj_def, ← Finset.sum_add_distrib, mul_comm]
  exact Finset.sum_const_nat fun i hi => by have := hD i hi; omega

/-- *Reading a word backwards, with the order of the letters reversed, mirrors its descents*: for
$`i + j + 2 = n`, the position {lean}`i` is a descent of the word $`u (n - 1), \ldots, u 0`,
compared in the reversed order of the letters, exactly when the position {lean}`j` is a descent of
{lean}`u`. -/
theorem mem_descentSet_toDual_comp_rev {n : ℕ} (u : Fin n → L) {i j : ℕ} (hij : i + j + 2 = n) :
    i ∈ descentSet (OrderDual.toDual ∘ u ∘ Fin.rev) ↔ j ∈ descentSet u := by
  have hi : Fin.rev (⟨i + 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  have hj : Fin.rev (⟨i, by omega⟩ : Fin n) = ⟨j + 1, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  simp only [mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual, hi, hj]
  exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨by omega, h⟩⟩

/-- *Reading a word backwards exchanges the major and comajor indices*: the comajor index of the
word $`u (n - 1), \ldots, u 0`, compared in the reversed order of the letters, is the major index of
{lean}`u`. -/
theorem comaj_descentSet_toDual_comp_rev {n : ℕ} (u : Fin n → L) :
    comaj (descentSet (OrderDual.toDual ∘ u ∘ Fin.rev)) n = maj (descentSet u) := by
  rw [comaj_def, maj_def]
  refine Finset.sum_nbij' (n - 2 - ·) (n - 2 - ·)
    (fun i hi => (mem_descentSet_toDual_comp_rev u ?_).mp hi)
    (fun i hi => (mem_descentSet_toDual_comp_rev u ?_).mpr hi) (fun i hi => ?_) (fun i hi => ?_)
    fun i hi => ?_
  all_goals
    have := lt_of_mem_descentSet hi
    omega

/-- *Reversing the order of the letters of an injective word exchanges its descents and its
ascents*: the descent set of {lean}`u`, compared in the reversed order of the letters, is the
complement of the descent set of {lean}`u` in the positions $`\{0, \ldots, n - 2\}`. -/
theorem descentSet_toDual_comp {L' : Type*} [LinearOrder L'] {n : ℕ} {u : Fin n → L'}
    (hu : Function.Injective u) :
    descentSet (OrderDual.toDual ∘ u) = Finset.range (n - 1) \ descentSet u := by
  ext i
  simp only [mem_descentSet, Function.comp_apply, OrderDual.toDual_lt_toDual, Finset.mem_sdiff,
    Finset.mem_range, not_exists, not_lt]
  refine ⟨fun ⟨_, hlt⟩ => ⟨by omega, fun _ => hlt.le⟩, fun ⟨_, hle⟩ => ⟨by omega, ?_⟩⟩
  exact (hle (by omega)).lt_of_ne (hu.ne (Fin.ne_of_val_ne (by simp)))

end TauCeti
