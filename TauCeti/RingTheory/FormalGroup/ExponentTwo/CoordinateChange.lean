/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.ExponentTwo.Universal
public import TauCeti.RingTheory.PowerSeries.Coordinate.Universal
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict coordinate changes of formal group laws of exponent two

Write $`MO` = {name}`TauCeti.ExponentTwoLazardRing` = $`\mathbb{F}_2[a_i : i \ne 2^k - 1]` for the
universal ring of commutative formal group laws $`F` with $`[2]_F = 0`. Changing the coordinate of
such an $`F` by a strict coordinate $`\varphi = X + \sum b_i X^{i + 1}` gives again a law of
exponent two, $`\varphi \cdot F = \varphi(F(\varphi^{-1}(X), \varphi^{-1}(Y)))`
({name}`FormalGroup.nsmulSeries_smul_eq_zero_iff`), and the coefficients $`b_i` of $`\varphi` are
arbitrary ({name}`TauCeti.FormalCoordinate.strictLift`). Hence pairs $`(F, \varphi)` over $`R`, that
is strict isomorphisms $`\varphi : F \to \varphi \cdot F` between formal group laws of exponent two,
are the ring homomorphisms to $`R` from the polynomial ring

  $`MO[b_1, b_2, \ldots]` = {lean}`MvPolynomial ℕ+ TauCeti.ExponentTwoLazardRing`.

All $`b_i` occur, including those with $`i = 2^k - 1`: the normalisation of the logarithm restricts
the coefficients of a formal group law of exponent two, not those of an isomorphism between two of
them.

The source $`F` and the target $`\varphi \cdot F` are classified by the inclusion of constants
$`\eta_L` = {name}`MvPolynomial.C` and by the *right unit* $`\eta_R`, which classifies the change of
coordinate of the universal formal group law of exponent two by the universal strict coordinate. The
*counit* $`\varepsilon`, classifying the identity coordinate, is a retraction of both. Through
Quillen's identification of $`MO` with the unoriented bordism ring $`MO_*`, the ring
$`MO[b_1, b_2, \ldots]` corresponds to the cooperations $`MO_*MO`, with $`b_i` in degree $`i`; the
grading is not treated here.

The construction follows the one for the Lazard ring in
{module -checked}`TauCeti.RingTheory.FormalGroup.CoordinateChange.Lazard`
({name (scope := "TauCeti.RingTheory.FormalGroup.CoordinateChange.Lazard")}`TauCeti.LazardRing.coordinateChangeLift`,
{name (scope := "TauCeti.RingTheory.FormalGroup.CoordinateChange.Lazard")}`TauCeti.LazardRing.rightUnit`,
{name (scope := "TauCeti.RingTheory.FormalGroup.CoordinateChange.Lazard")}`TauCeti.LazardRing.counit`
and their lemmas), with
{name (scope := "TauCeti.RingTheory.FormalGroup.CoordinateChange.Lazard")}`TauCeti.LazardRing`
replaced by {forward_lean (ns := TauCeti.ExponentTwoLazardRing)}`ExponentTwoLazardRing` and the
condition $`[2]_F = 0` carried along.

## Main definitions

* {forward}`TauCeti.ExponentTwoLazardRing.coordinateChangeLift`: the bijection between pairs of a
  commutative formal group law of exponent two and a strict coordinate over $`R` and ring
  homomorphisms $`MO[b_1, b_2, \ldots] \to R`.
* {forward}`TauCeti.ExponentTwoLazardRing.rightUnit`: the right unit $`\eta_R`, a ring homomorphism
  from $`MO` to $`MO[b_1, b_2, \ldots]`.
* {forward}`TauCeti.ExponentTwoLazardRing.counit`: the counit $`\varepsilon`, a ring homomorphism
  from $`MO[b_1, b_2, \ldots]` to $`MO`.

## Main results

* {forward}`TauCeti.ExponentTwoLazardRing.coordinateChangeLift_comp_C`: $`\eta_L` classifies the
  source $`F`.
* {forward}`TauCeti.ExponentTwoLazardRing.coordinateChangeLift_comp_rightUnit`: $`\eta_R` classifies
  the target $`\varphi \cdot F`.
* {forward}`TauCeti.ExponentTwoLazardRing.counit_comp_C`,
  {forward}`TauCeti.ExponentTwoLazardRing.counit_comp_rightUnit`: $`\varepsilon` is a retraction of
  both units.

## References

* D. Quillen, _On the formal group laws of unoriented and complex cobordism theory_, Bull. Amer.
  Math. Soc. 75 (1969).
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A2.1.
-/

public section

noncomputable section

namespace TauCeti

namespace ExponentTwoLazardRing

variable {R : Type*} [CommRing R]

open MvPolynomial
open FormalCoordinate (universalStrictCoordinate)

/-- *Strict coordinate changes of formal group laws of exponent two are representable*: pairs of a
commutative formal group law $`F` over {lean}`R` with $`[2]_F = 0` and a strict coordinate
$`\varphi` over {lean}`R` correspond to ring homomorphisms $`MO[b_1, b_2, \ldots] \to R`. The
homomorphism attached to $`(F, \varphi)` restricts to the homomorphism from $`MO` to $`R`
classifying $`F` and sends $`b_i` to the coefficient of $`X^{i + 1}` in $`\varphi`. -/
def coordinateChangeLift :
    {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0} ×
        (FormalCoordinate.linearCoeff (R := R)).ker ≃
      (MvPolynomial ℕ+ ExponentTwoLazardRing →+* R) :=
  (lift.prodCongr (Equiv.refl _)).trans FormalCoordinate.strictLift

/-- The formal group law classified by $`f`, a ring homomorphism from $`MO[b_1, b_2, \ldots]` to
$`R`, is the one classified by its restriction along $`\eta_L = C`. -/
@[simp]
theorem coordinateChangeLift_symm_apply_fst (f : MvPolynomial ℕ+ ExponentTwoLazardRing →+* R) :
    (coordinateChangeLift.symm f).1 = lift.symm (f.comp C) := by
  simp [coordinateChangeLift]

/-- The strict coordinate classified by $`f`, a ring homomorphism from $`MO[b_1, b_2, \ldots]` to
$`R`, has coefficients $`f (b_i)`. -/
@[simp]
theorem coordinateChangeLift_symm_apply_snd (f : MvPolynomial ℕ+ ExponentTwoLazardRing →+* R) :
    (coordinateChangeLift.symm f).2 = FormalCoordinate.strictCoeffsEquiv (f ∘ X) := by
  simp [coordinateChangeLift]

/-- The homomorphism classifying $`(F, \varphi)` restricts along $`\eta_L = C` to the homomorphism
classifying the source $`F`. -/
@[simp]
theorem coordinateChangeLift_comp_C
    (p : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0} ×
      (FormalCoordinate.linearCoeff (R := R)).ker) :
    (coordinateChangeLift p).comp C = lift p.1 :=
  FormalCoordinate.strictLift_comp_C _

/-- The homomorphism classifying $`(F, \varphi)` agrees on constants with the homomorphism
classifying the source $`F`. -/
@[simp]
theorem coordinateChangeLift_C
    (p : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0} ×
      (FormalCoordinate.linearCoeff (R := R)).ker)
    (r : ExponentTwoLazardRing) :
    coordinateChangeLift p (C r) = lift p.1 r :=
  FormalCoordinate.strictLift_C _ r

/-- The homomorphism classifying $`(F, \varphi)` sends $`b_i` to the coefficient of $`X^{i + 1}` in
$`\varphi`. -/
@[simp]
theorem coordinateChangeLift_X
    (p : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0} ×
      (FormalCoordinate.linearCoeff (R := R)).ker)
    (i : ℕ+) :
    coordinateChangeLift p (X i) = PowerSeries.coeff (i + 1) p.2.val.toPowerSeries :=
  FormalCoordinate.strictLift_X _ i

/-- The homomorphism classifying $`(F, \varphi)` specializes the universal strict coordinate to
$`\varphi`. -/
@[simp]
theorem map_coordinateChangeLift_universalStrictCoordinate
    (p : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0} ×
      (FormalCoordinate.linearCoeff (R := R)).ker) :
    FormalCoordinate.map (coordinateChangeLift p) universalStrictCoordinate = p.2.val :=
  FormalCoordinate.map_strictLift_universalStrictCoordinate _

/-- The *right unit* $`\eta_R`, a ring homomorphism from $`MO` to $`MO[b_1, b_2, \ldots]`: the
homomorphism classifying the change of coordinate of the universal formal group law of exponent two
by the universal strict coordinate $`X + \sum b_i X^{i + 1}`. -/
def rightUnit : ExponentTwoLazardRing →+* MvPolynomial ℕ+ ExponentTwoLazardRing :=
  lift ⟨universalStrictCoordinate (A := ExponentTwoLazardRing) • formalGroup.map C, inferInstance,
    by simp⟩

/-- The base change of the universal formal group law of exponent two along $`\eta_R` is the change
of coordinate of its base change along $`\eta_L` by the universal strict coordinate. -/
@[simp]
theorem map_rightUnit :
    formalGroup.map rightUnit =
      universalStrictCoordinate (A := ExponentTwoLazardRing) • formalGroup.map C :=
  map_lift _

/-- The homomorphism classifying $`(F, \varphi)` restricts along $`\eta_R` to the homomorphism
classifying the target $`\varphi \cdot F` of the strict isomorphism $`\varphi`. -/
@[simp]
theorem coordinateChangeLift_comp_rightUnit
    (p : {F : FormalGroup R // F.IsComm ∧ F.nsmulSeries 2 = 0} ×
      (FormalCoordinate.linearCoeff (R := R)).ker) :
    (coordinateChangeLift p).comp rightUnit =
      lift ⟨p.2.val • p.1.val, have := p.1.property.1; inferInstance,
        (FormalGroup.nsmulSeries_smul_eq_zero_iff _ _).mpr p.1.property.2⟩ :=
  hom_ext <| by
    rw [← FormalGroup.map_comp, map_rightUnit, FormalGroup.map_smul,
      map_coordinateChangeLift_universalStrictCoordinate, FormalGroup.map_comp,
      coordinateChangeLift_comp_C, map_lift, map_lift]

/-- A ring homomorphism {lean}`f` out of $`MO[b_1, b_2, \ldots]` restricts along $`\eta_R` to the
homomorphism classifying the target of the strict isomorphism classified by {lean}`f`: the base
change of the universal formal group law along $`f \circ \eta_R` is the base change of the universal
strict coordinate along {lean}`f` acting on the base change along $`f \circ \eta_L`. -/
theorem map_comp_rightUnit (f : MvPolynomial ℕ+ ExponentTwoLazardRing →+* R) :
    formalGroup.map (f.comp rightUnit) =
      FormalCoordinate.map f universalStrictCoordinate • formalGroup.map (f.comp C) := by
  rw [← FormalGroup.map_comp, map_rightUnit, FormalGroup.map_smul, FormalGroup.map_comp]

/-- The *counit* $`\varepsilon`, a ring homomorphism from $`MO[b_1, b_2, \ldots]` to $`MO`,
classifying the universal formal group law of exponent two with the identity coordinate. It sends
every $`b_i` to $`0`. -/
def counit : MvPolynomial ℕ+ ExponentTwoLazardRing →+* ExponentTwoLazardRing :=
  FormalCoordinate.strictLift (RingHom.id _, 1)

@[simp]
theorem counit_X (i : ℕ+) : counit (X i) = 0 := by
  simp [counit, PowerSeries.coeff_X]

/-- The counit classifies the identity coordinate. -/
@[simp]
theorem map_counit_universalStrictCoordinate :
    FormalCoordinate.map counit universalStrictCoordinate = 1 :=
  FormalCoordinate.map_strictLift_universalStrictCoordinate _

/-- The counit is a retraction of the left unit $`\eta_L = C`. -/
@[simp]
theorem counit_comp_C : counit.comp C = RingHom.id ExponentTwoLazardRing :=
  FormalCoordinate.strictLift_comp_C _

/-- The counit is the identity on constants. -/
@[simp]
theorem counit_C (r : ExponentTwoLazardRing) : counit (C r) = r :=
  FormalCoordinate.strictLift_C _ r

/-- The counit is a retraction of the right unit $`\eta_R`: changing the coordinate by the identity
does not change a formal group law. -/
@[simp]
theorem counit_comp_rightUnit : counit.comp rightUnit = RingHom.id ExponentTwoLazardRing :=
  hom_ext <| by
    rw [map_comp_rightUnit, map_counit_universalStrictCoordinate, counit_comp_C, one_smul]

end ExponentTwoLazardRing

end TauCeti
