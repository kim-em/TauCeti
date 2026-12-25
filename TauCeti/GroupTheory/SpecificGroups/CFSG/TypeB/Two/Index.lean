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
# The validated indices on the rank-two diagram $`B_2`

Two classification-list families sit on the rank-two diagram $`B_2`: the untwisted family $`B_2(q)`
and the Suzuki family $`{}^2B_2(2^{2m+1})`. No rank-two $`C` index appears, because $`C` starts at
rank three in {name}`TauCeti.LieTypeIndex.InStandardRange`, so $`B_2(q) = C_2(q)` is always named in
the $`B` family.

This file defines {forward}`TauCeti.RankTwoBLieIndex`, the subtype of
{name}`TauCeti.ValidLieTypeIndex` whose underlying Dynkin type is $`B_2`, and
{forward}`TauCeti.TypeB2LieIndex`, its untwisted sub-branch excluding the Suzuki family. The small
isomorphisms excluding $`B_2(2)`, $`B_2(3)`, and $`{}^2B_2(2)` are inherited from
{name}`TauCeti.ValidLieTypeIndex`, so every
{forward (full := TauCeti.TypeB2LieIndex)}`TypeB2LieIndex` has field order at least four.

This file is diagram-level indexing data only: the carrier shared by both branches is attached in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Basic`, and nothing here asserts
that a named group is finite or simple.

## Main definitions

* {forward}`TauCeti.RankTwoBLieIndex`: a validated index on the $`B_2` diagram, with introduction
  forms {forward}`TauCeti.RankTwoBLieIndex.ofB` and {forward}`TauCeti.RankTwoBLieIndex.ofSuzuki`.
* {forward}`TauCeti.TypeB2LieIndex`: a validated index in the untwisted branch $`B_2(q)`, with
  introduction form {forward}`TauCeti.TypeB2LieIndex.of`.

## Main results

* {forward}`TauCeti.LieTypeIndex.exists_eq_of_dynkinType_eq_B_two` and
  {forward}`TauCeti.LieTypeIndex.exists_eq_B_of_dynkinType_eq_B_two_of_not_usesHalfFrobenius`: the
  constructors naming the $`B_2` diagram.
* {forward}`TauCeti.RankTwoBLieIndex.exists_eq_ofB_or_exists_eq_ofSuzuki` and
  {forward}`TauCeti.RankTwoBLieIndex.ofB_ne_ofSuzuki`: the two branches partition
  {forward (full := TauCeti.RankTwoBLieIndex)}`RankTwoBLieIndex`.
* {forward}`TauCeti.TypeB2LieIndex.exists_eq_of` and
  {forward}`TauCeti.TypeB2LieIndex.four_le_fieldOrder`: the eliminator and field-order lower bound
  on $`B_2(q)`.

## References

For the two families on the rank-two diagram $`B_2`, the names $`B_2(q)` and $`{}^2B_2(2^{2m+1})`,
the retention of the rank-two symplectic family under the $`B` name, and the isomorphisms that
exclude $`B_2(2)`, $`B_2(3)` and $`{}^2B_2(2)` are those of Gorenstein--Lyons--Solomon, *The
Classification of the Finite Simple Groups*, Number 1, §2.2, and of Conway et al., _Atlas of Finite
Groups_; the diagram itself is N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate II
at rank two.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- *The two families on the rank-two diagram $`B_2`.* They are the untwisted $`B_2(q)` and the
Suzuki family $`{}^2B_2(2^{2m+1})`; the converse inclusions are {name}`dynkinType_B` and
{name}`dynkinType_suzuki`. No rank-two {name}`C` index appears: the {name}`C` family starts at rank
three in {name}`InStandardRange`, so $`B_2(q) = C_2(q)` is always named in the {name}`B` family. -/
theorem exists_eq_of_dynkinType_eq_B_two {d : LieTypeIndex} (hd : d.dynkinType = .B 2) :
    (∃ q : PrimePower, d = .B 2 q) ∨ ∃ m : ℕ, d = .suzuki m := by
  cases d <;> simp_all

/-- *The one untwisted family on the rank-two diagram $`B_2`.* Removing the Suzuki constructor, the
one of the two families of {name}`exists_eq_of_dynkinType_eq_B_two` using a half-Frobenius, leaves
$`B_2(q)`. -/
theorem exists_eq_B_of_dynkinType_eq_B_two_of_not_usesHalfFrobenius {d : LieTypeIndex}
    (hd : d.dynkinType = .B 2) (hf : ¬d.UsesHalfFrobenius) :
    ∃ q : PrimePower, d = .B 2 q := by
  cases d <;> simp_all

end LieTypeIndex

/-- A validated index built on the rank-two diagram $`B_2`: the untwisted family $`B_2(q)` and the
Suzuki family $`{}^2B_2(2^{2m+1})`.

The condition constrains the diagram and not the Steinberg map, so it holds both of the untwisted
family, whose Steinberg map is the $`q`-power Frobenius, and of the Suzuki family, whose Steinberg
map is an odd power of a half-Frobenius. No rank-two $`C` index appears: the $`C` family starts at
rank three in {forward_lean (ns := TauCeti.LieTypeIndex)}`InStandardRange`, so $`B_2(q) = C_2(q)` is
always named in the $`B` family.

This is diagram-level indexing data only; the carrier both branches share is attached in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Basic`. The outer subtype is
important: $`B_2(2)`, $`B_2(3)` and $`{}^2B_2(2)` are excluded from the classification list and are
not indices of this subtype; those exclusions are the small isomorphisms of
Gorenstein--Lyons--Solomon, Number 1, §2.2.
-/
abbrev RankTwoBLieIndex : Type _ := {d : ValidLieTypeIndex // d.val.dynkinType = .B 2}

/-- A validated index in the untwisted rank-two family $`B_2(q)`. The Suzuki family, which shares
the diagram, is excluded by the outer predicate. -/
abbrev TypeB2LieIndex : Type _ := {d : RankTwoBLieIndex // ¬d.val.val.UsesHalfFrobenius}

namespace RankTwoBLieIndex

/-- An index on the $`B_2` diagram names the Dynkin type
{forward_lean (ns := TauCeti.LieTypeIndex)}`B 2`. -/
@[simp] theorem dynkinType_eq (d : RankTwoBLieIndex) : d.val.dynkinType = .B 2 := d.property

/-- An index on the $`B_2` diagram has rank two, that being the rank of $`B_2`. -/
@[simp] theorem rank_eq_two (d : RankTwoBLieIndex) : d.val.rank = 2 :=
  congrArg DynkinType.rank d.dynkinType_eq

/-- Introduce the untwisted branch $`B_2(q)`. -/
abbrev ofB (q : PrimePower) (hvalid : (LieTypeIndex.B 2 q).Valid) : RankTwoBLieIndex :=
  ⟨⟨.B 2 q, hvalid⟩, by simp⟩

/-- Introduce the Suzuki branch $`{}^2B_2(2^{2m+1})`. -/
abbrev ofSuzuki (m : ℕ) (hvalid : (LieTypeIndex.suzuki m).Valid) : RankTwoBLieIndex :=
  ⟨⟨.suzuki m, hvalid⟩, by simp⟩

/-- Every index on the $`B_2` diagram is one of the two introduction forms. This is the eliminator
matching {name}`ofB` and {name}`ofSuzuki`, so a consumer never repeats the case split over the other
constructors. -/
theorem exists_eq_ofB_or_exists_eq_ofSuzuki (d : RankTwoBLieIndex) :
    (∃ (q : PrimePower) (hvalid : (LieTypeIndex.B 2 q).Valid), d = ofB q hvalid) ∨
      ∃ (m : ℕ) (hvalid : (LieTypeIndex.suzuki m).Valid), d = ofSuzuki m hvalid := by
  obtain ⟨⟨e, hvalid⟩, hdiag⟩ := d
  rcases LieTypeIndex.exists_eq_of_dynkinType_eq_B_two hdiag with ⟨q, rfl⟩ | ⟨m, rfl⟩
  · exact .inl ⟨q, hvalid, rfl⟩
  · exact .inr ⟨m, hvalid, rfl⟩

/-- The two branches are disjoint, so the eliminator above splits every index on the $`B_2` diagram
into exactly one of them. -/
theorem ofB_ne_ofSuzuki (q : PrimePower) (hq : (LieTypeIndex.B 2 q).Valid) (m : ℕ)
    (hm : (LieTypeIndex.suzuki m).Valid) : ofB q hq ≠ ofSuzuki m hm := by
  simp [Subtype.ext_iff]

end RankTwoBLieIndex

namespace TypeB2LieIndex

/-- Introduce a valid untwisted index $`B_2(q)`. Validity forces {lean}`4 ≤ q.card`, by
{forward}`four_le_fieldOrder` below. -/
abbrev of (q : PrimePower) (hvalid : (LieTypeIndex.B 2 q).Valid) : TypeB2LieIndex :=
  ⟨RankTwoBLieIndex.ofB q hvalid, by simp [LieTypeIndex.usesHalfFrobenius_iff]⟩

/-- Every untwisted rank-two type-$`B` index is of the introduction form. -/
theorem exists_eq_of (d : TypeB2LieIndex) :
    ∃ (q : PrimePower) (hvalid : (LieTypeIndex.B 2 q).Valid), d = of q hvalid := by
  obtain ⟨⟨⟨e, hvalid⟩, hdiag⟩, hhalf⟩ := d
  obtain ⟨q, rfl⟩ :=
    LieTypeIndex.exists_eq_B_of_dynkinType_eq_B_two_of_not_usesHalfFrobenius hdiag hhalf
  exact ⟨q, hvalid, rfl⟩

/-- The field order of an untwisted rank-two type-$`B` index is at least four. The two smaller prime
powers are excluded from the classification list as duplicate representatives. -/
theorem four_le_fieldOrder (d : TypeB2LieIndex) : 4 ≤ d.val.val.fieldOrder := by
  obtain ⟨q, hvalid, rfl⟩ := d.exists_eq_of
  rw [LieTypeIndex.valid_iff, LieTypeIndex.inStandardRange_iff,
    LieTypeIndex.isDuplicateRepresentative_iff] at hvalid
  have h2 := q.isPrimePow_card.two_le
  simp only [ValidLieTypeIndex.fieldOrder, LieTypeIndex.fieldOrder_B]
  omega

end TypeB2LieIndex

end TauCeti
