/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The level of a descent pair and its character

For a set $`P` of basis indices of the definite unitary group over $`\iota`, chosen places $`C` and
twist places $`Q`, the descent level {forward}`TauCeti.ThetaLift.descentLevel` applied to $`C`, $`Q`
and $`P` is the integral level whose reductions fix the standard basis vectors indexed by $`P` at
the chosen places, and preserve the span of the other basis vectors at the twist places. It is the
column-fixing level {name}`TauCeti.ThetaLift.columnFixingLevel` applied to $`C`, $`Q` and $`P` for
the indicator of $`P` ({forward}`TauCeti.ThetaLift.descentLabel` applied to $`P`), a labelling of
blocks with the block of $`P` last, whose block upper triangular matrices are those preserving the
span of the basis vectors outside $`P`. Given residue characters at the twist places, the descent
character {forward (full := TauCeti.ThetaLift.descentLevelChar)}`ThetaLift.descentLevelChar`
evaluates them on the determinants of the diagonal blocks indexed by $`P`; taking the inverses of
the tame characters $`\psi_w` gives the character $`\prod_w \psi_w^{-1}(\det j_{w,00})` of a descent
pair.

For $`P` the whole basis the descent level is the last level
({forward (full := TauCeti.ThetaLift.descentLevel_univ)}`ThetaLift.descentLevel_univ`). Every last
level for the indicator of $`P` lies in the descent level
({forward (full := TauCeti.ThetaLift.lastLevel_le_descentLevel)}`ThetaLift.lastLevel_le_descentLevel`),
and there the descent character is the last-level character of the block of $`P`
({forward (full := TauCeti.ThetaLift.descentLevelChar_inclusion_lastLevel)}`ThetaLift.descentLevelChar_inclusion_lastLevel`).

The level and character follow the source's descent residue level (New.descentResidueLevel), the
source's level group of a descent pair (New.DescentPair.levelGroup), the source's residue level
character of a descent pair (New.DescentPair.residueLevelChar) and the source's level character of a
descent pair (New.DescentPair.levelChar) in
[grh/src/New/UpperBound/Objects/AuxiliaryPair.lean][AuxiliaryPair] of
[lsernau/grh-lean][short-proof], with the image of the embedding of a smaller space generalized to
any set $`P` of basis indices.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean

[AuxiliaryPair]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField

namespace TauCeti.ThetaLift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*}

/-- The indicator of a set {lean}`P` of basis indices, as a labelling of blocks with the block of
{lean}`P` last. -/
def descentLabel (P : Set ι) [DecidablePred (· ∈ P)] (i : ι) : Bool := decide (i ∈ P)

@[simp] theorem descentLabel_eq_true_iff {P : Set ι} [DecidablePred (· ∈ P)] {i : ι} :
    descentLabel P i = true ↔ i ∈ P := decide_eq_true_iff

variable [Fintype ι] [DecidableEq ι]

/-- The descent level. Its points are integral, their reductions fix the standard basis vectors
indexed by {lean}`P` at the chosen places {lean}`C`, and preserve the span of the other standard
basis vectors at the twist places {lean}`Q`. -/
abbrev descentLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (P : Set ι)
    [DecidablePred (· ∈ P)] : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  columnFixingLevel C Q P (descentLabel P)

variable {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} [DecidablePred (· ∈ P)]

/-- The last level for the indicator of {lean}`P` lies in the descent level. -/
theorem lastLevel_le_descentLevel : lastLevel C Q (descentLabel P) ≤ descentLevel C Q P :=
  lastLevel_le_columnFixingLevel P _

/-- For $`P` the whole basis, the descent level is the last level. -/
theorem descentLevel_univ :
    descentLevel C Q (Set.univ : Set ι) = lastLevel C Q (descentLabel (Set.univ : Set ι)) :=
  (lastLevel_eq_columnFixingLevel C Q _).symm

/-- The descent character: the product over the twist places of the given residue characters
evaluated on the determinant of the diagonal block indexed by {lean}`P`. Taking $`\chi w` to be the
inverse of the tame character $`\psi_w` gives the character $`\prod_w \psi_w^{-1}(\det j_{w,00})` of
a descent pair. -/
def descentLevelChar {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A) :
    descentLevel C Q P →* A :=
  columnFixingLevelChar {true} fun w _ ↦ χ w

/-- The value of the descent character is a product over the twist places. -/
@[simp] theorem descentLevelChar_apply {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : descentLevel C Q P) :
    descentLevelChar χ g = ∏ w : Q, χ w (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentLabel P) true (columnFixingLevelResidue w g))) := by
  simp only [descentLevelChar, columnFixingLevelChar_apply, Finset.univ_unique,
    Finset.prod_singleton]
  -- the element of the singleton `{true}` is `true`
  rfl

/-- On the last level for the indicator of {lean}`P`, the descent character is the last-level
character of the block of {lean}`P`. -/
theorem descentLevelChar_inclusion_lastLevel {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : lastLevel C Q (descentLabel P)) :
    descentLevelChar χ (Subgroup.inclusion lastLevel_le_descentLevel g) =
      lastLevelChar {true} (fun w _ ↦ χ w) g :=
  columnFixingLevelChar_inclusion_lastLevel _ _ g

end TauCeti.ThetaLift
