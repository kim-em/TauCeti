/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Support
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
import TauCeti.NumberTheory.ModularForms.ThetaLift.WeilIdele.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# The auxiliary idele and the levels at the chosen places

Let $`\varpi` be the auxiliary level factor of admissible data, the conjugate of the stored
quadratic norm witness, viewed in the host $`E`; the chosen places are the primes dividing it. The
_auxiliary idele_ $`\varpi_M` is the finite idele with component $`\varpi` at the chosen places and
$`1` elsewhere. It has the valuations of $`\varpi` at every finite place, and its fractional ideal
is $`(\varpi)`.

The level $`J_M` is the principal unitary level of $`(\varpi)`, the integral points reducing to $`1`
at the chosen places. An element of $`J_M` that is $`1` at the places of a finite set $`Q` lies in
the principal level of the product of the primes of the chosen places and of $`Q`, that is, it
reduces to $`1` at all these places.

## Main definitions and results

* {forward}`TauCeti.OneSidedBound.AdmissibleData.auxiliaryIdele`: the idele $`\varpi_M`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.valued_auxiliaryIdele`: $`\varpi_M` has the
  valuations of $`\varpi`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.toFractionalIdeal_auxiliaryIdele`: the fractional
  ideal of $`\varpi_M` is $`(\varpi)`.
* {forward}`TauCeti.OneSidedBound.AdmissibleData.principalUnitaryLevel_inf_supportedOn_compl_le`: an
  element of $`J_M` that is $`1` at the places of $`Q` reduces to $`1` at the chosen places and at
  $`Q`.

The norm of the ideal of {forward_lean (ns := TauCeti.OneSidedBound.AdmissibleData)}`πM` (the
conjugate of $`(\varpi)`) is
{name (scope := "TauCeti.NumberTheory.ModularForms.ThetaLift.AuxiliaryModulus")}`TauCeti.OneSidedBound.AdmissibleData.absNorm_auxiliaryIdeal`;
$`(\varpi)` has the same norm by conjugation.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/UpperBound/Seesaw/LevelIdeles.lean][LevelIdeles], declarations the source's lemma on
the valuations of the chosen idele and the source's lemma bounding the chosen level by the infimum
of levels on which the idele is trivial.

[LevelIdeles]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/LevelIdeles.lean
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing Ideal
open NumberField
open scoped NNReal NumberField nonZeroDivisors

namespace TauCeti.OneSidedBound.AdmissibleData

open GlobalNumberFields finiteAdelicUnitaryGroup

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The auxiliary idele $`\varpi_M`: the finite idele with component the auxiliary level factor at
the chosen places, the primes containing that factor, and $`1` elsewhere. -/
def auxiliaryIdele : (FiniteAdeleRing (𝓞 E) E)ˣ :=
  (finiteWeilIdele E D.auxiliaryLevelFactor D.auxiliaryLevelFactor_ne_zero)⁻¹

open Classical in
/-- The component of the auxiliary idele at a finite place. -/
@[simp]
theorem auxiliaryIdele_apply (w : HeightOneSpectrum (𝓞 E)) :
    (D.auxiliaryIdele : FiniteAdeleRing (𝓞 E) E) w = if D.auxiliaryLevelFactor ∈ w.asIdeal then
      (algebraMap (𝓞 E) E D.auxiliaryLevelFactor : w.adicCompletion E) else 1 := by
  rw [auxiliaryIdele, inv_finiteWeilIdele_apply]

/-- At every finite place the auxiliary idele has the valuation of the auxiliary level factor. -/
theorem valued_auxiliaryIdele (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v ((D.auxiliaryIdele : FiniteAdeleRing (𝓞 E) E) w) =
      w.intValuation D.auxiliaryLevelFactor :=
  valued_inv_finiteWeilIdele_self E D.auxiliaryLevelFactor_ne_zero w

/-- The fractional ideal of the auxiliary idele is the ideal of the auxiliary level factor. -/
theorem toFractionalIdeal_auxiliaryIdele :
    (toFractionalIdeal D.auxiliaryIdele : FractionalIdeal (𝓞 E)⁰ E) =
      (span {D.auxiliaryLevelFactor} : Ideal (𝓞 E)) :=
  toFractionalIdeal_inv_finiteWeilIdele_self D.auxiliaryLevelFactor_ne_zero

variable [IsCMField (P.hostField (22 * D.e))]

open Classical in
/-- An element of the principal level of the auxiliary level factor that is $`1` at the places of a
finite set {lean}`Q` reduces to $`1` at the chosen places and at the places of {lean}`Q`: it lies in
the principal level of the product of their primes. -/
theorem principalUnitaryLevel_inf_supportedOn_compl_le (ι : Type*) [Fintype ι] [DecidableEq ι]
    (Q : Finset (HeightOneSpectrum (𝓞 E))) :
    principalUnitaryLevel E ι (span {D.auxiliaryLevelFactor}) ⊓ supportedOn E ι (↑Q)ᶜ ≤
      principalUnitaryLevel E ι (∏ w ∈ D.auxiliaryPrimePlaces ∪ Q, w.asIdeal) := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff,
    D.prod_asIdeal_eq_span_auxiliaryLevelFactor fun _ ↦ D.mem_auxiliaryPrimePlaces_iff]
  refine le_trans (inf_le_inf_left _ (supportedOn_mono ?_))
    (finiteAdelicUnitaryGroup.principalUnitaryLevel_inf_supportedOn_compl_le _ _)
  exact Set.compl_subset_compl.mpr (Finset.coe_subset.mpr Finset.sdiff_subset)

end TauCeti.OneSidedBound.AdmissibleData
