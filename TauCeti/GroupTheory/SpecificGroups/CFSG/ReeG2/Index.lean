/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.SuzukiRee
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the Ree family of type $`G_2`

{name}`TauCeti.LieTypeIndex` names the Ree family of type $`G_2` by its constructor
{forward_lean (ns := TauCeti.LieTypeIndex)}`reeG2 m`, whose field order is $`3^{2m+1}`. This file
selects that constructor and validates it, giving the restricted index domain
{forward}`TauCeti.ReeG2LieIndex` on which the family's carrier, Steinberg endomorphism and candidate
group are built, together with the numerical facts a consumer of that domain needs: its diagram is
$`G_2`, its rank is two, and its characteristic is three.

The selector is a constructor test, not a mathematical property of a group. Nothing here asserts
that a named group is finite or simple.

## Main definitions

* {forward}`TauCeti.LieTypeIndex.IsReeG2`: the constructor selector, with
  {forward}`TauCeti.LieTypeIndex.isReeG2_iff_exists` naming the constructor and its parameter.
* {forward}`TauCeti.ReeG2LieIndex`: a validated index in the family.

## Main results

* {forward}`TauCeti.ReeG2LieIndex.exists_eq_of`: the eliminator matching the introduction form.
* {forward}`TauCeti.ReeG2LieIndex.dynkinType_eq`, {forward}`TauCeti.ReeG2LieIndex.rank_eq_two` and
  {forward}`TauCeti.ReeG2LieIndex.characteristic_eq_three`: the diagram, rank and characteristic.
* {forward}`TauCeti.ReeG2LieIndex.fieldOrder_eq_three_pow`: the field order is three to the recorded
  exponent.
## References

The family name, its parameter convention and the exclusion of $`{}^2G_2(3)` follow
Gorenstein--Lyons--Solomon, _The Classification of the Finite Simple Groups_, Number 1, §2.2, and
Conway et al., _Atlas of Finite Groups_. The diagram numbering is the Bourbaki one of
{name}`TauCeti.DynkinType`.
-/

-- Adapted from `TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Index`,
-- with the same declaration order.

public section

namespace TauCeti

namespace LieTypeIndex

/-- Whether a Lie-type index names the Ree family of type $`G_2`, $`{}^2G_2(3^{2m+1})`.

This is a constructor selector, not a mathematical property of a group. The exclusion of
$`{}^2G_2(3)` comes from the enclosing {name}`TauCeti.ValidLieTypeIndex`; no finiteness or
simplicity is asserted here. -/
def IsReeG2 (d : LieTypeIndex) : Prop := ∃ m, d = .reeG2 m

/-- *The selector names the Ree type-$`G_2` constructor*: an index satisfies it exactly when it is
{forward_lean}`reeG2 m` for a parameter $`m`, which is the form a consumer holding an abstract index
needs. -/
@[simp] theorem isReeG2_iff_exists (d : LieTypeIndex) : d.IsReeG2 ↔ ∃ m, d = .reeG2 m := by
  exact Iff.rfl

instance : DecidablePred IsReeG2 := fun d => by
  rw [isReeG2_iff_exists]
  cases d <;>
    simp only [reduceCtorEq, exists_const, reeG2.injEq, exists_eq'] <;>
    infer_instance

/-- The Ree family of type $`G_2` uses a half-Frobenius, so it carries no diagram automorphism. -/
theorem usesHalfFrobenius_of_isReeG2 {d : LieTypeIndex} (h : d.IsReeG2) :
    d.UsesHalfFrobenius := by
  obtain ⟨m, rfl⟩ := (isReeG2_iff_exists d).mp h
  simp [usesHalfFrobenius_iff]

end LieTypeIndex

/-- A validated index in the Ree family of type $`G_2`, $`{}^2G_2(3^{2m+1})`.

The outer subtype is important: $`{}^2G_2(3)`, the parameter $`m = 0`, is excluded from the
classification list; its derived subgroup has index three and is isomorphic to a group already named
in another family, so the derived-subgroup recipe does not produce a new simple group there, and
$`{}^2G_2(3)` is not a {name}`ReeG2LieIndex`. The Suzuki--Ree relatives $`{}^2B_2`, $`{}^2F_4` and
the Tits group are excluded too; they are the other three constructors of
{name}`TauCeti.SuzukiReeIndex`. -/
abbrev ReeG2LieIndex : Type _ := {d : ValidLieTypeIndex // d.val.IsReeG2}

namespace ReeG2LieIndex

/-- Introduce a valid Ree index of type $`G_2`, $`{}^2G_2(3^{2m+1})`. Validity forces $`1 \le m`. -/
abbrev of (m : ℕ) (hvalid : (LieTypeIndex.reeG2 m).Valid) : ReeG2LieIndex :=
  ⟨⟨.reeG2 m, hvalid⟩, (LieTypeIndex.isReeG2_iff_exists _).mpr ⟨m, rfl⟩⟩

/-- Every Ree index of type $`G_2` is of the introduction form. This is the eliminator matching
{name}`of`, so a consumer never repeats the case split over the other constructors. -/
theorem exists_eq_of (d : ReeG2LieIndex) :
    ∃ (m : ℕ) (hvalid : (LieTypeIndex.reeG2 m).Valid), d = of m hvalid := by
  obtain ⟨⟨d, hvalid⟩, hs⟩ := d
  revert hvalid hs
  cases d
  case reeG2 m => exact fun hvalid _ => ⟨m, hvalid, rfl⟩
  all_goals exact fun _ hs => by simp at hs

/-- The Ree family of type $`G_2` is built on the rank-two diagram $`G_2`. -/
@[simp] theorem dynkinType_eq (d : ReeG2LieIndex) : d.val.dynkinType = .G2 := by
  obtain ⟨m, hvalid, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.dynkinType_reeG2 m

/-- The Ree family of type $`G_2` has rank two, that being the rank of $`G_2`. -/
@[simp] theorem rank_eq_two (d : ReeG2LieIndex) : d.val.rank = 2 :=
  congrArg DynkinType.rank d.dynkinType_eq

/-- The Ree family of type $`G_2` lives in characteristic three. -/
@[simp] theorem characteristic_eq_three (d : ReeG2LieIndex) : d.val.characteristic = 3 := by
  obtain ⟨m, hvalid, rfl⟩ := d.exists_eq_of
  exact LieTypeIndex.characteristic_reeG2 m

/-- *The field order of a Ree index of type $`G_2` is the recorded power of three.* This is the
characteristic-three reading of {name}`TauCeti.ValidLieTypeIndex.fieldOrder_eq_characteristic_pow`.
It is the form a construction on a carrier defined over $`\mathbb{F}_3` needs. -/
theorem fieldOrder_eq_three_pow (d : ReeG2LieIndex) :
    d.val.fieldOrder = 3 ^ d.val.fieldExponent := by
  rw [d.val.fieldOrder_eq_characteristic_pow, d.characteristic_eq_three]

/-- A Ree index of type $`G_2` is a Suzuki--Ree index: its Steinberg map is an odd power of a
half-Frobenius. -/
abbrev toSuzukiReeIndex (d : ReeG2LieIndex) : SuzukiReeIndex :=
  ⟨d.val, LieTypeIndex.usesHalfFrobenius_of_isReeG2 d.property⟩

/-- The indexed length permutation is the node swap in the short-root carrier. -/
theorem finCongr_lengthPerm (d : ReeG2LieIndex) (i : Fin d.val.rank) :
    finCongr d.rank_eq_two (d.toSuzukiReeIndex.lengthPerm i) =
      Equiv.swap 0 1 (finCongr d.rank_eq_two i) := by
  obtain ⟨m, hvalid, rfl⟩ := d.exists_eq_of
  have hswap : lengthPermRankTwo = Equiv.swap 0 1 := by
    ext j
    rw [lengthPermRankTwo_apply]
    fin_cases j <;> decide
  simp [toSuzukiReeIndex, SuzukiReeIndex.lengthPerm_reeG2, Equiv.permCongr_def, hswap]

end ReeG2LieIndex

end TauCeti
