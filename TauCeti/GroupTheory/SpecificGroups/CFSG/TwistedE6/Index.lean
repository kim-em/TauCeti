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
# The validated indices of the graph-twisted exceptional family $`{}^2E_6(q)`

The classification list carries two families on the $`E_6` diagram: the untwisted $`E_6(q)` and the
graph-twisted $`{}^2E_6(q)`. This file cuts the graph-twisted family out of
{name}`TauCeti.ValidLieTypeIndex` via the constructor selector
{forward}`TauCeti.LieTypeIndex.IsTypeTwistedE6` and the subtype
{forward}`TauCeti.TypeTwistedE6LieIndex`, and records that every prime-power parameter is valid, its
Dynkin type is $`E_6`, and its rank is six.

This file is diagram-level indexing data only: it attaches no carrier, no endomorphism, and no
group, and nothing here asserts that a named group is finite or simple. The doubled minuscule
carrier and candidate group are attached in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TwistedE6.Basic`, and the diagram
permutation in {module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.GraphTwisted`.

## Main definitions

* {forward}`TauCeti.LieTypeIndex.IsTypeTwistedE6`: the constructor selector for the graph-twisted
  family $`{}^2E_6(q)`.
* {forward}`TauCeti.TypeTwistedE6LieIndex`: the subtype of validated indices it cuts out, with
  introduction form {forward}`TauCeti.TypeTwistedE6LieIndex.of`.

## Main results

* {forward}`TauCeti.LieTypeIndex.valid_twistedE6`: every $`{}^2E_6(q)` parameter is valid.
* {forward}`TauCeti.LieTypeIndex.not_usesHalfFrobenius_of_isTypeTwistedE6`: the family lies in
  {name}`TauCeti.GraphTwistedIndex`.
* {forward}`TauCeti.TypeTwistedE6LieIndex.exists_eq_of`,
  {forward}`TauCeti.TypeTwistedE6LieIndex.dynkinType_eq`, and
  {forward}`TauCeti.TypeTwistedE6LieIndex.rank_eq_six`: the eliminator, diagram, and rank.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §14, for the classification list this index ranges
  over.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the graph-twisted exceptional family $`{}^2E_6(q)`.

This is a constructor selector, not a mathematical property of a group. It is false on the
untwisted family $`E_6(q)`, which shares the $`E_6` diagram but takes the plain Frobenius as its
Steinberg map, and it asserts no finiteness or simplicity. -/
def IsTypeTwistedE6 : LieTypeIndex → Prop
  | .twistedE6 _ => True
  | _ => False

/-- Characterization of the graph-twisted type-$`E_6` constructor. -/
@[simp] theorem isTypeTwistedE6_iff (d : LieTypeIndex) : d.IsTypeTwistedE6 ↔
    match d with
    | .twistedE6 _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsTypeTwistedE6 := fun d => by
  cases d <;> rw [isTypeTwistedE6_iff] <;> infer_instance

/-- The family $`{}^2E_6(q)` does not use a half-Frobenius: it twists the Frobenius by a diagram
automorphism instead. -/
theorem not_usesHalfFrobenius_of_isTypeTwistedE6 {d : LieTypeIndex} (h : d.IsTypeTwistedE6) :
    ¬ d.UsesHalfFrobenius := by
  cases d <;> simp_all [usesHalfFrobenius_iff]

/-- *Every $`{}^2E_6(q)` index is valid.* The $`{}^2E_6` row of {name}`InStandardRange` is
unrestricted, and no $`{}^2E_6` parameter is a duplicate representative, so the family contributes
one classification entry for each prime power. -/
theorem valid_twistedE6 (q : PrimePower) : (twistedE6 q).Valid := by simp

end LieTypeIndex

/-- A validated index in the graph-twisted exceptional family $`{}^2E_6(q)`.

Every $`{}^2E_6(q)` is valid, by {name}`TauCeti.LieTypeIndex.valid_twistedE6`, so the outer subtype
excludes nothing here; it is retained so that this family sits inside
{name}`TauCeti.ValidLieTypeIndex`, which the carrier-valued constructions take. The untwisted family
$`E_6(q)`, which shares the diagram, is not of this subtype: the two differ by the diagram
automorphism their Steinberg maps compose with, and they are built on different carriers, since the
$`E_6` diagram symmetry does not act on the $`27`-dimensional minuscule one. -/
abbrev TypeTwistedE6LieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsTypeTwistedE6}

namespace TypeTwistedE6LieIndex

/-- Introduce the index $`{}^2E_6(q)`. No validity hypothesis is taken: every $`{}^2E_6` parameter
is valid by {name}`TauCeti.LieTypeIndex.valid_twistedE6`. -/
abbrev of (q : PrimePower) : TypeTwistedE6LieIndex :=
  ⟨⟨.twistedE6 q, LieTypeIndex.valid_twistedE6 q⟩,
    (LieTypeIndex.isTypeTwistedE6_iff _).mpr trivial⟩

/-- Every graph-twisted type-$`E_6` index is of the introduction form. This is the eliminator
matching {name}`of`, so a consumer never repeats the case split over the other constructors. -/
theorem exists_eq_of (d : TypeTwistedE6LieIndex) : ∃ q : PrimePower, d = of q := by
  obtain ⟨⟨d, hvalid⟩, hd⟩ := d
  revert hvalid hd
  cases d
  case twistedE6 q => exact fun _ _ => ⟨q, rfl⟩
  all_goals exact fun _ hd => ((LieTypeIndex.isTypeTwistedE6_iff _).mp hd).elim

/-- The graph-twisted family $`{}^2E_6(q)` is built on the diagram $`E_6`. -/
@[simp] theorem dynkinType_eq (d : TypeTwistedE6LieIndex) : d.val.dynkinType = .E6 := by
  obtain ⟨q, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.dynkinType_twistedE6 q

/-- The graph-twisted family $`{}^2E_6(q)` has rank six, that being the rank of $`E_6`. -/
@[simp] theorem rank_eq_six (d : TypeTwistedE6LieIndex) : d.val.rank = 6 :=
  congrArg DynkinType.rank d.dynkinType_eq

end TypeTwistedE6LieIndex

end TauCeti
