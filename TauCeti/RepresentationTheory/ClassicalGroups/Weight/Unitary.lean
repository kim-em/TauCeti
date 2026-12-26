/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary Levi weight rows

Using integer lists, {forward (full := TauCeti.unitaryLeviWeight)}`unitaryLeviWeight` forms the
unitary weight row from the rows at a chosen embedding and its conjugate, as in Allen et al.,
*Potential automorphy over CM fields*, §2.2.1, equation (2.2.2). The entry and recovery formulas use
the length of the conjugate row as the split point, so they also apply when the input rows have
different lengths.
-/

public section

namespace TauCeti

/-- The unitary row consists of the negated reverse of {lean}`conjugate`, followed by
{lean}`chosen`. -/
def unitaryLeviWeight (chosen conjugate : List ℤ) : List ℤ :=
  (conjugate.reverse.map fun x => -x) ++ chosen

/-- The defining equation of {name}`unitaryLeviWeight` as a concatenation of the two blocks. -/
theorem unitaryLeviWeight_eq (chosen conjugate : List ℤ) :
    unitaryLeviWeight chosen conjugate = (conjugate.reverse.map fun x => -x) ++ chosen := by
  rw [unitaryLeviWeight]

/-- Without a conjugate block, {name}`unitaryLeviWeight` is the chosen row. -/
@[simp]
theorem unitaryLeviWeight_nil_right (chosen : List ℤ) : unitaryLeviWeight chosen [] = chosen := by
  simp [unitaryLeviWeight_eq]

/-- The length of {name}`unitaryLeviWeight` is the sum of the two Levi row lengths. -/
@[simp]
theorem length_unitaryLeviWeight (chosen conjugate : List ℤ) :
    (unitaryLeviWeight chosen conjugate).length = conjugate.length + chosen.length := by
  simp [unitaryLeviWeight_eq]

/-- The zero-based entry in the first block of {name}`unitaryLeviWeight` is the negated
entry at the opposite end of the conjugate row. -/
@[simp]
theorem getElem_unitaryLeviWeight_left (chosen conjugate : List ℤ) {i : ℕ}
    (hi : i < conjugate.length) :
    (unitaryLeviWeight chosen conjugate)[i]'(by rw [length_unitaryLeviWeight]; lia) =
      -conjugate[conjugate.length - 1 - i]'(by lia) := by
  simp [unitaryLeviWeight_eq, List.getElem_append_left, List.getElem_reverse, hi]

/-- The entry at offset {lean}`i` in the second block of {name}`unitaryLeviWeight` is entry
{lean}`i` of the chosen row. -/
@[simp]
theorem getElem_unitaryLeviWeight_right (chosen conjugate : List ℤ) {i : ℕ}
    (hi : i < chosen.length) :
    (unitaryLeviWeight chosen conjugate)[conjugate.length + i]'(by
      rw [length_unitaryLeviWeight]
      lia) = chosen[i] := by
  simp [unitaryLeviWeight_eq, List.getElem_append_right]

/-- The first block of {name}`unitaryLeviWeight` is the negated reverse of the conjugate row. -/
@[simp]
theorem take_unitaryLeviWeight (chosen conjugate : List ℤ) :
    (unitaryLeviWeight chosen conjugate).take conjugate.length =
      conjugate.reverse.map (fun x => -x) := by
  rw [unitaryLeviWeight_eq]
  exact List.take_left' (by simp)

/-- Negating and reversing the first block of {name}`unitaryLeviWeight` recovers the conjugate row.
-/
@[simp]
theorem reverse_take_map_neg_unitaryLeviWeight (chosen conjugate : List ℤ) :
    (((unitaryLeviWeight chosen conjugate).map fun x => -x).take conjugate.length).reverse =
      conjugate := by
  rw [← List.map_take, take_unitaryLeviWeight]
  simp [Function.comp_def]

/-- Dropping the first block of {name}`unitaryLeviWeight` recovers the chosen row. -/
@[simp]
theorem drop_unitaryLeviWeight (chosen conjugate : List ℤ) :
    (unitaryLeviWeight chosen conjugate).drop conjugate.length = chosen := by
  rw [unitaryLeviWeight_eq]
  exact List.drop_left' (by simp)

end TauCeti
