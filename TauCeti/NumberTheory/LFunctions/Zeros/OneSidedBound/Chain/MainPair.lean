/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.ModularForms.ThetaLift.CriticalPair

import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Main pairs are ramified

Let $`D` be admissible data, with $`m = 2^{e}` lifts, $`r = 3^{e'}` the rank of the spaces of the
chain and cutoff $`5 r`, and let $`\kappa_j` given by
{name}`TauCeti.OneSidedBound.AdmissibleData.liftWeight` of $`D` at $`j` be the lift-weight parameter
of the $`j`-th lift, so that the character of the $`j`-th lift has weight $`-\kappa_j`. The critical
pairs of $`D` have tame support the set of chosen places
{name (full := TauCeti.OneSidedBound.AdmissibleData.auxiliaryPrimePlaces)}`AdmissibleData.auxiliaryPrimePlaces`
of $`D`; their cutoff $`t` and weight bound $`B` are arbitrary here, and the cutoff $`5 r` of the
data enters only through the lower weight bound. A critical pair $`p = (\nu, z)` of $`D` is a
_main pair_ for $`j`
({forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair)}`AdmissibleData.IsMainPair`) if
$`1 \le j \le m`, $`m < z \le r`, $`\nu` has tame part $`\omega^j` for the residue characters
$`\omega` of the chosen places, and the weight $`-c` of $`\nu` satisfies
$`\kappa_j + r - 5 r \le c \le \kappa_j` at every infinite place.

The bound $`10 \le z` follows from $`m < z`
({forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair.ten_le_point)}`AdmissibleData.IsMainPair.ten_le_point`),
and lowering the point of a main pair to any $`z` with $`m < z` gives a main pair
({forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair.lowerPoint)}`AdmissibleData.IsMainPair.lowerPoint`).

Since $`\omega` has order $`q_2 > m` at every chosen place, $`\omega^j` is nontrivial there for
$`1 \le j \le m`, and no chosen place is conjugate to a chosen place, so a main pair is ramified
({forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair.isRamified)}`AdmissibleData.IsMainPair.isRamified`,
for {name}`TauCeti.CriticalPair.IsRamified`). Ramification makes the character tame for the moduli
built from the chosen places, which is what lets the L-value product identity for twists of ramified
pairs apply to the critical pairs of the individual lifts.

## Main definitions

* {forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair)}`AdmissibleData.IsMainPair`:
  main pairs for $`j`.

## Main results

* {forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair.isRamified)}`AdmissibleData.IsMainPair.isRamified`:
  a main pair is ramified.
* {forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair.ten_le_point)}`AdmissibleData.IsMainPair.ten_le_point`,
  {forward (full := TauCeti.OneSidedBound.AdmissibleData.IsMainPair.lowerPoint)}`AdmissibleData.IsMainPair.lowerPoint`:
  the point bound, and lowering the point.

## Provenance

the source's main-pair predicate on critical pairs and the source's lemma that a main pair is
ramified in [New/Determinant/Twist/FitTwists.lean][fit-twists] of grh-lean (Apache 2.0, Copyright
2026 Anthropic PBC), with the order argument of
[New.Data.chiMLocal\_zpow\_ne\_one\_iff\_isChosen][LiftChains-577] in
[New/UpperBound/Objects/LiftChains.lean][lift-chains]. There a pair carries its tame part as data
and the point condition $`10 \le z` is the source's lift-rank condition at the rank-one index of
$`z`; here the bound is derived from $`m < z`, and the tame part is given by a presentation, as in
{name}`TauCeti.CriticalPair`.

[fit-twists]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/FitTwists.lean
[lift-chains]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
[LiftChains-577]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean#L577
-/

public section

open NumberField IsDedekindDomain
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  {t B : ℕ}

local notation "s" => 22 * D.e
local notation "E" => P.hostField s

/-- A critical pair $`p = (\nu, z)` of {lean}`D` is a *main pair* for {lean}`j`: with $`m = 2^{e}`
and $`r = 3^{e'}` with $`e'` the field {name}`TauCeti.OneSidedBound.AdmissibleData.e'` of $`D`, we
have $`1 \le j \le m`, $`m < z \le r`, $`\nu` has tame part $`\omega^j` for the residue characters
$`\omega` of the chosen places, and the weight $`-c` of $`\nu` satisfies
$`\kappa_j + r - 5 r \le c \le \kappa_j` at every infinite place, $`\kappa_j` given by
{name}`TauCeti.OneSidedBound.AdmissibleData.liftWeight` of $`D` at $`j`. -/
structure IsMainPair (p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B) (j : ℕ) :
    Prop where
  /-- The index satisfies $`1 \le j`. -/
  one_le_index : 1 ≤ j
  /-- The index satisfies $`j \le m`. -/
  index_le_two_pow : j ≤ 2 ^ D.e
  /-- The point satisfies $`m < z`. -/
  two_pow_lt_point : 2 ^ D.e < p.point
  /-- The point satisfies $`z \le r`. -/
  point_le_three_pow : p.point ≤ 3 ^ D.e'
  /-- $`\nu` has tame part $`\omega^j`. -/
  hasWeightTamePart : (P.hostCMType s).HasWeightTamePart (fun w ↦ -(p.negWeight w : ℤ))
    (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j) p.character
  /-- The upper bound $`c \le \kappa_j` at each infinite place. -/
  negWeight_le (w : InfinitePlace E) : p.negWeight w ≤ D.liftWeight j (P.hostPlaceEquiv s w)
  /-- The lower bound $`\kappa_j + r - 5 r \le c` at each infinite place, written without
  subtraction. -/
  le_negWeight (w : InfinitePlace E) :
    D.liftWeight j (P.hostPlaceEquiv s w) + 3 ^ D.e' ≤ p.negWeight w + 5 * 3 ^ D.e'

variable {D} in
/-- The point of a main pair satisfies $`10 \le z`: $`m^2 \ge x \ge 3^8`, so $`m \ge 81`. -/
theorem IsMainPair.ten_le_point {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B}
    {j : ℕ} (hp : D.IsMainPair p j) : 10 ≤ p.point := by
  have hx : x ≤ (2 ^ D.e) ^ 2 := D.chainLength_sq_mem.1
  have h8 : 6561 ≤ x := by simpa using D.three_pow_eight_le_cutoff
  have hz := hp.two_pow_lt_point
  by_contra h
  have hm : 2 ^ D.e ≤ 9 := by omega
  have h9 : (2 ^ D.e) ^ 2 ≤ 9 ^ 2 := Nat.pow_le_pow_left hm 2
  omega

variable {D} in
/-- Lowering the point of a main pair for {lean}`j` to any {lean}`z` with $`m < z` gives a main pair
for {lean}`j`. -/
theorem IsMainPair.lowerPoint {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B}
    {j : ℕ} (hp : D.IsMainPair p j) {z : ℕ} (hz : 0 < z)
    (hzp : z ≤ p.point) (hmz : 2 ^ D.e < z) : D.IsMainPair (p.lowerPoint z hz hzp) j where
  one_le_index := hp.one_le_index
  index_le_two_pow := hp.index_le_two_pow
  two_pow_lt_point := by rw [CriticalPair.lowerPoint_point]; exact hmz
  point_le_three_pow := by
    rw [CriticalPair.lowerPoint_point]; exact hzp.trans hp.point_le_three_pow
  hasWeightTamePart := by simpa using hp.hasWeightTamePart
  negWeight_le w := by simpa using hp.negWeight_le w
  le_negWeight w := by simpa using hp.le_negWeight w

variable {D} in
/-- *A main pair is ramified.* No chosen place is conjugate to a chosen place, and the tame
part $`\omega^j` is nontrivial at every chosen place, since $`\omega` has order $`q_2` there and
$`1 \le j \le m < q_2`. -/
theorem IsMainPair.isRamified {p : CriticalPair (P.hostCMType s) D.auxiliaryPrimePlaces t B}
    {j : ℕ} (hp : D.IsMainPair p j) : p.IsRamified := by
  refine p.isRamified_iff.2 ⟨fun w hw ↦ D.conjPlace_notMem_auxiliaryPrimePlaces hw,
    _, hp.hasWeightTamePart, fun w ↦ (D.completedAuxiliaryResidueChar_pow_ne_one_iff w j).2
      ⟨w.property, fun hd ↦ ?_⟩⟩
  -- `q₂ ≤ j ≤ 2 ^ e < 8 * 2 ^ e < q₂`
  have hq : 8 * 2 ^ D.e < P.q₂ s := P.eight_mul_two_pow_lt_q₂ (by omega)
  have hle := Nat.le_of_dvd hp.one_le_index hd
  have hj := hp.index_le_two_pow
  omega

end TauCeti.OneSidedBound.AdmissibleData
