/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Basic
import Mathlib.Tactic.SplitIfs
import scripts.DocRoles

set_option doc.verso true

/-!
# The unique integer in a nonempty interval

The integers in a closed interval $`[a, b]` of an ordered floor ring are those from
$`\lceil a\rceil` to $`\lfloor b\rfloor`. So the interval contains exactly one integer precisely
when $`\lceil a\rceil = \lfloor b\rfloor`, and
{forward (full := NonemptyInterval.uniqueInteger)}`uniqueInteger` returns that integer in this case
and {name}`none` otherwise. For a rational interval this is an exact, finite test.

## Main definitions

* {forward_lean (ns := NonemptyInterval)}`NonemptyInterval.uniqueInteger I`: the unique integer in
  the interval $`I`, if there is exactly one.

## Main results

* {forward}`NonemptyInterval.uniqueInteger_def`: the definition, restated.
* {forward}`NonemptyInterval.uniqueInteger_eq_some_iff`:
  {forward_lean (ns := NonemptyInterval)}`NonemptyInterval.uniqueInteger I = some z` exactly when
  $`z` is the only integer in $`I`.
* {forward}`NonemptyInterval.uniqueInteger_eq_none_iff`:
  {forward_lean (ns := NonemptyInterval)}`NonemptyInterval.uniqueInteger I = none` exactly when
  $`I` does not contain exactly one integer.
* {forward}`NonemptyInterval.uniqueInteger_mem`: a returned integer lies in $`I`.
* {forward}`NonemptyInterval.uniqueInteger_pure_intCast`: the singleton interval at an integer
  returns that integer.
-/

public section

namespace NonemptyInterval

variable {α : Type*} [Ring α] [LinearOrder α] [FloorRing α]

/-- The unique integer in the closed interval {lean}`I`, if {lean}`I` contains exactly one integer:
this is {lean}`⌈I.fst⌉` when {lean}`⌈I.fst⌉ = ⌊I.snd⌋`, and {name}`none` otherwise. -/
def uniqueInteger (I : NonemptyInterval α) : Option ℤ :=
  if ⌈I.fst⌉ = ⌊I.snd⌋ then some ⌈I.fst⌉ else none

/-- {lean}`I.uniqueInteger` is {lean}`⌈I.fst⌉` when {lean}`⌈I.fst⌉ = ⌊I.snd⌋`, and {name}`none`
otherwise. -/
theorem uniqueInteger_def (I : NonemptyInterval α) :
    I.uniqueInteger = if ⌈I.fst⌉ = ⌊I.snd⌋ then some ⌈I.fst⌉ else none := (rfl)

/-- {lean}`I.uniqueInteger = some z` exactly when {lean}`z` is the only integer in {lean}`I`. -/
theorem uniqueInteger_eq_some_iff {I : NonemptyInterval α} {z : ℤ} :
    I.uniqueInteger = some z ↔ (z : α) ∈ I ∧ ∀ w : ℤ, (w : α) ∈ I → w = z := by
  have hmem (w : ℤ) : (w : α) ∈ I ↔ ⌈I.fst⌉ ≤ w ∧ w ≤ ⌊I.snd⌋ := by
    rw [NonemptyInterval.mem_def, Int.ceil_le, Int.le_floor]
  simp only [hmem, uniqueInteger]
  split_ifs with h
  · refine ⟨?_, fun ⟨_, hu⟩ ↦ congrArg some (hu _ ⟨le_rfl, h.le⟩)⟩
    rintro ⟨⟩
    exact ⟨⟨le_rfl, h.le⟩, fun w hw ↦ by omega⟩
  · refine ⟨nofun, fun ⟨hz, hu⟩ ↦ (h ?_).elim⟩
    exact (hu _ ⟨le_rfl, hz.1.trans hz.2⟩).trans (hu _ ⟨hz.1.trans hz.2, le_rfl⟩).symm

/-- {lean}`I.uniqueInteger = none` exactly when {lean}`I` does not contain exactly one integer. -/
theorem uniqueInteger_eq_none_iff {I : NonemptyInterval α} :
    I.uniqueInteger = none ↔ ¬ ∃! z : ℤ, (z : α) ∈ I := by
  rw [Option.eq_none_iff_forall_ne_some]
  simp only [ne_eq, uniqueInteger_eq_some_iff]
  exact ⟨fun h ⟨z, hz, hu⟩ ↦ h z ⟨hz, hu⟩, fun h z hz ↦ h ⟨z, hz.1, hz.2⟩⟩

/-- An integer returned by {name}`uniqueInteger` lies in the interval. -/
theorem uniqueInteger_mem {I : NonemptyInterval α} {z : ℤ} (h : I.uniqueInteger = some z) :
    (z : α) ∈ I :=
  (uniqueInteger_eq_some_iff.1 h).1

/-- The singleton interval at an integer {lean}`z` returns {lean}`z`. -/
@[simp]
theorem uniqueInteger_pure_intCast (z : ℤ) :
    (NonemptyInterval.pure (z : α)).uniqueInteger = some z := by
  simp [uniqueInteger]

end NonemptyInterval
