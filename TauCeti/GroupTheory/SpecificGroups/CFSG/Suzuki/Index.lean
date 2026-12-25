/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# The validated indices of the Suzuki family $`{}^2B_2(2^{2m+1})`

{name}`TauCeti.LieTypeIndex` names the Suzuki family by its constructor
{forward_lean (ns := TauCeti.LieTypeIndex)}`suzuki m`, whose field order is $`2^{2m + 1}`. This file
selects that constructor and validates it, giving the restricted index domain
{forward}`TauCeti.SuzukiLieIndex` on which the family's Steinberg endomorphism and candidate group
are built, together with its diagram ($`B_2`), rank ($`2`), characteristic ($`2`), and embeddings
into {name}`TauCeti.SuzukiReeIndex` and {name}`TauCeti.RankTwoBLieIndex`.

The selector is a constructor test, not a mathematical property of a group. Nothing here asserts
that a named group is finite or simple; the exclusion of $`{}^2B_2(2)` ($`m = 0`) comes from the
enclosing {name}`TauCeti.ValidLieTypeIndex`.

## Main definitions

* {forward}`TauCeti.LieTypeIndex.IsSuzuki`: the constructor selector for the Suzuki family.
* {forward}`TauCeti.SuzukiLieIndex`: a validated index in the Suzuki family, with introduction form
  {forward}`TauCeti.SuzukiLieIndex.of` and embeddings
  {forward}`TauCeti.SuzukiLieIndex.toSuzukiReeIndex` and
  {forward}`TauCeti.SuzukiLieIndex.toRankTwoBLieIndex`.

## Main results

* {forward}`TauCeti.LieTypeIndex.usesHalfFrobenius_of_isSuzuki`: every Suzuki index lies in
  {name}`TauCeti.SuzukiReeIndex`.
* {forward}`TauCeti.SuzukiLieIndex.exists_eq_of`, {forward}`TauCeti.SuzukiLieIndex.dynkinType_eq`,
  {forward}`TauCeti.SuzukiLieIndex.rank_eq_two`, and
  {forward}`TauCeti.SuzukiLieIndex.characteristic_eq_two`: the eliminator, diagram, rank, and
  characteristic.

## References

* D. Gorenstein, R. Lyons and R. Solomon, _The Classification of the Finite Simple Groups_,
  Number 1, §2.2, and J. H. Conway et al., _Atlas of Finite Groups_, for the family name,
  parameter convention, and exclusion of $`{}^2B_2(2)`.
-/

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the Suzuki family $`{}^2B_2(2^{2m+1})`.

This is a constructor selector, not a mathematical property of a group. The exclusion of
$`{}^2B_2(2)` comes from the enclosing {name}`TauCeti.ValidLieTypeIndex`; no finiteness or
simplicity is asserted here. -/
def IsSuzuki : LieTypeIndex → Prop
  | .suzuki _ => True
  | _ => False

/-- Characterization of the Suzuki constructor. -/
@[simp] theorem isSuzuki_iff (d : LieTypeIndex) : d.IsSuzuki ↔
    match d with
    | .suzuki _ => True
    | _ => False :=
  Iff.rfl

instance : DecidablePred IsSuzuki := fun d => by
  cases d <;> rw [isSuzuki_iff] <;> infer_instance

/-- The Suzuki family uses a half-Frobenius, so it carries no diagram automorphism. -/
theorem usesHalfFrobenius_of_isSuzuki {d : LieTypeIndex} (h : d.IsSuzuki) :
    d.UsesHalfFrobenius := by
  cases d <;> simp_all [usesHalfFrobenius_iff]

end LieTypeIndex

/-- A validated index in the Suzuki family $`{}^2B_2(2^{2m+1})`.

The outer subtype is important: $`{}^2B_2(2)`, the parameter $`m = 0`, is excluded from the
classification list. It is itself the Frobenius group of order twenty, whose derived subgroup is
cyclic of order five and is its own centre, so the derived-subgroup recipe collapses to the trivial
group rather than a simple one, and $`{}^2B_2(2)` is not a {name}`SuzukiLieIndex`. The Suzuki--Ree
relatives $`{}^2G_2`, $`{}^2F_4` and the Tits group are excluded too; they are the other three
constructors of {name}`TauCeti.SuzukiReeIndex`. -/
abbrev SuzukiLieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsSuzuki}

namespace SuzukiLieIndex

/-- Introduce a valid Suzuki index $`{}^2B_2(2^{2m+1})`. Validity forces $`1 \le m`. -/
abbrev of (m : ℕ) (hvalid : (LieTypeIndex.suzuki m).Valid) : SuzukiLieIndex :=
  ⟨⟨.suzuki m, hvalid⟩, (LieTypeIndex.isSuzuki_iff _).mpr trivial⟩

/-- Every Suzuki index is of the introduction form. This is the eliminator matching {name}`of`, so a
consumer never repeats the case split over the other constructors. -/
theorem exists_eq_of (d : SuzukiLieIndex) :
    ∃ (m : ℕ) (hvalid : (LieTypeIndex.suzuki m).Valid), d = of m hvalid := by
  obtain ⟨⟨d, hvalid⟩, hs⟩ := d
  revert hvalid hs
  cases d
  case suzuki m => exact fun hvalid _ => ⟨m, hvalid, rfl⟩
  all_goals exact fun _ hs => ((LieTypeIndex.isSuzuki_iff _).mp hs).elim

/-- The Suzuki family is built on the rank-two diagram $`B_2`. -/
@[simp] theorem dynkinType_eq (d : SuzukiLieIndex) : d.val.dynkinType = .B 2 := by
  obtain ⟨m, hvalid, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.dynkinType_suzuki m

/-- The Suzuki family has rank two, that being the rank of $`B_2`. -/
@[simp] theorem rank_eq_two (d : SuzukiLieIndex) : d.val.rank = 2 :=
  congrArg DynkinType.rank d.dynkinType_eq

/-- The Suzuki family lives in characteristic two. -/
@[simp] theorem characteristic_eq_two (d : SuzukiLieIndex) : d.val.characteristic = 2 := by
  obtain ⟨m, hvalid, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.characteristic_suzuki m

/-- A Suzuki index is a Suzuki--Ree index: its Steinberg map is an odd power of a
half-Frobenius. -/
abbrev toSuzukiReeIndex (d : SuzukiLieIndex) : SuzukiReeIndex :=
  ⟨d.val, LieTypeIndex.usesHalfFrobenius_of_isSuzuki d.property⟩

/-- A Suzuki index is an index on the rank-two diagram $`B_2`. This is the reading through which the
Suzuki family reaches the carrier data that
{module -checked}`TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Two.Basic` attaches to that diagram
and that it shares with the untwisted family $`B_2(q)`, the two differing only in the endomorphism
taken of it. -/
abbrev toRankTwoBLieIndex (d : SuzukiLieIndex) : RankTwoBLieIndex :=
  ⟨d.val, d.dynkinType_eq⟩

end SuzukiLieIndex

end TauCeti
