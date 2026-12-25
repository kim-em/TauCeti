/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The validated indices of the untwisted exceptional family $`E_6(q)`

The classification list carries two families on the $`E_6` diagram: the untwisted $`E_6(q)` and the
graph-twisted $`{}^2E_6(q)`. This file cuts the untwisted family out of
{name}`TauCeti.ValidLieTypeIndex` via the constructor selector
{forward}`TauCeti.LieTypeIndex.IsTypeE6` and the subtype {forward}`TauCeti.TypeE6LieIndex`, and
records that every prime-power parameter is valid, its Dynkin type is $`E_6`, and its rank is six.

This file is diagram-level indexing data only: it attaches no carrier, no endomorphism, and no
group, and nothing here asserts that a named group is finite or simple. The minuscule carrier and
candidate group are attached in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeE6.Basic`, and the diagram permutation
in {module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.GraphTwisted`.

## Main definitions

* {forward}`TauCeti.LieTypeIndex.IsTypeE6`: the constructor selector for the untwisted family
  $`E_6(q)`.
* {forward}`TauCeti.TypeE6LieIndex`: the subtype of validated indices it cuts out, with introduction
  form {forward}`TauCeti.TypeE6LieIndex.of`.

## Main results

* {forward}`TauCeti.LieTypeIndex.valid_E6`: every $`E_6(q)` parameter is valid.
* {forward}`TauCeti.LieTypeIndex.not_usesHalfFrobenius_of_isTypeE6`: the family lies in
  {name}`TauCeti.GraphTwistedIndex`.
* {forward}`TauCeti.TypeE6LieIndex.exists_eq_of`, {forward}`TauCeti.TypeE6LieIndex.dynkinType_eq`,
  and {forward}`TauCeti.TypeE6LieIndex.rank_eq_six`: the eliminator, diagram, and rank.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §14, for the classification list this index ranges
  over.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the untwisted exceptional family $`E_6(q)`.

This is a constructor selector, not a mathematical property of a group. It is false on the
graph-twisted family $`{}^2E_6(q)`, which shares the $`E_6` diagram but takes a different Steinberg
map, and it asserts no finiteness or simplicity. -/
def IsTypeE6 : LieTypeIndex → Prop
  | .E6 _ => True
  | _ => False

/-- Characterization of the untwisted type-$`E_6` constructor. -/
@[simp] theorem isTypeE6_iff (d : LieTypeIndex) : d.IsTypeE6 ↔
    match d with
    | .E6 _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeE6 := fun d => by
  cases d <;> rw [isTypeE6_iff] <;> infer_instance

/-- The untwisted family $`E_6(q)` does not use a half-Frobenius, so it carries a diagram
automorphism. -/
theorem not_usesHalfFrobenius_of_isTypeE6 {d : LieTypeIndex} (h : d.IsTypeE6) :
    ¬ d.UsesHalfFrobenius := by
  cases d <;> simp_all [usesHalfFrobenius_iff]

/-- *Every $`E_6(q)` index is valid.* The $`E_6` row of {name}`InStandardRange` is unrestricted, and
no $`E_6` parameter is a duplicate representative, so the family contributes one classification
entry for each prime power. -/
theorem valid_E6 (q : PrimePower) : (E6 q).Valid := by simp

end LieTypeIndex

/-- A validated index in the untwisted exceptional family $`E_6(q)`.

Every $`E_6(q)` is valid, by {name}`TauCeti.LieTypeIndex.valid_E6`, so the outer subtype excludes
nothing here; it is retained so that this family sits inside {name}`TauCeti.ValidLieTypeIndex`,
which the carrier-valued constructions take. The graph-twisted family $`{}^2E_6(q)`, which shares
the diagram, is not of this subtype. -/
abbrev TypeE6LieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeE6}

namespace TypeE6LieIndex

/-- Introduce the index $`E_6(q)`. No validity hypothesis is taken: every $`E_6` parameter is valid
by {name}`TauCeti.LieTypeIndex.valid_E6`. -/
abbrev of (q : PrimePower) : TypeE6LieIndex :=
  ⟨⟨.E6 q, LieTypeIndex.valid_E6 q⟩, (LieTypeIndex.isTypeE6_iff _).mpr trivial⟩

/-- Every untwisted type-$`E_6` index is of the introduction form. This is the eliminator matching
{name}`of`, so a consumer never repeats the case split over the other constructors. -/
theorem exists_eq_of (d : TypeE6LieIndex) : ∃ q : PrimePower, d = of q := by
  obtain ⟨⟨d, hvalid⟩, hd⟩ := d
  revert hvalid hd
  cases d
  case E6 q => exact fun _ _ => ⟨q, rfl⟩
  all_goals exact fun _ hd => ((LieTypeIndex.isTypeE6_iff _).mp hd).elim

/-- The untwisted family $`E_6(q)` is built on the diagram $`E_6`. -/
@[simp] theorem dynkinType_eq (d : TypeE6LieIndex) : d.val.dynkinType = .E6 := by
  obtain ⟨q, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.dynkinType_E6 q

/-- The untwisted family $`E_6(q)` has rank six, that being the rank of $`E_6`. -/
@[simp] theorem rank_eq_six (d : TypeE6LieIndex) : d.val.rank = 6 :=
  congrArg DynkinType.rank d.dynkinType_eq

end TypeE6LieIndex

end TauCeti
