/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.FormalGroup.LazardRing.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Universal
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict coordinate changes of formal group laws are represented by $`L[b_1, b_2, \ldots]`

A strict formal coordinate over a commutative ring $`R` is a series
$`\varphi(X) = X + \sum_{i \ge 1} b_i X^{i + 1}`, determined by the arbitrary family $`(b_i)` of its
coefficients ({name}`TauCeti.FormalCoordinate.strictCoeffsEquiv`). Together with the universal
property of the Lazard ring $`L` and the universal strict coordinate
({name}`TauCeti.FormalCoordinate.strictLift`), this shows that pairs $`(F, \varphi)` of a
commutative formal group law $`F` over $`R` and a strict coordinate $`\varphi` over $`R` are the
ring homomorphisms to $`R` from the polynomial ring

  $`L[b_1, b_2, \ldots]` = {lean}`MvPolynomial ℕ+ TauCeti.LazardRing`.

Such a pair is a strict isomorphism $`\varphi : F \to \varphi \cdot F` of formal group laws, where
$`\varphi \cdot F = \varphi(F(\varphi^{-1}(X), \varphi^{-1}(Y)))` is the change of coordinate. Its
source $`F` and target $`\varphi \cdot F` are classified by two ring homomorphisms
$`L \to L[b_1, b_2, \ldots]`: the inclusion of constants $`\eta_L` = {name}`MvPolynomial.C` for the
source, and the *right unit* $`\eta_R` for the target, which classifies the change of coordinate of
the universal formal group law by the universal strict coordinate $`X + \sum b_i X^{i + 1}`. The
*counit* $`\varepsilon : L[b_1, b_2, \ldots] \to L`, classifying the universal formal group law with
the identity coordinate, sends every $`b_i` to $`0`, and
$`\varepsilon \circ \eta_L = \varepsilon \circ \eta_R = id`.

These are the unit and counit maps of the Hopf algebroid $`(L, L[b_1, b_2, \ldots])` that represents
the groupoid of commutative formal group laws and their strict isomorphisms; through Quillen's
theorem it is the Hopf algebroid $`(MU_*, MU_*MU)` of complex cobordism. Its coproduct and
conjugation, and the remaining Hopf algebroid equations, are in
{module -checked}`TauCeti.RingTheory.FormalGroup.CoordinateChange.HopfAlgebroid`.

## Main definitions

* {forward}`TauCeti.LazardRing.coordinateChangeLift`: the bijection between pairs of a commutative
  formal group law and a strict coordinate over $`R` and ring homomorphisms from
  $`L[b_1, b_2, \ldots]` to $`R`.
* {forward}`TauCeti.LazardRing.rightUnit`: the right unit $`\eta_R`, a ring homomorphism from $`L`
  to $`L[b_1, b_2, \ldots]`.
* {forward}`TauCeti.LazardRing.counit`: the counit $`\varepsilon`, a ring homomorphism from
  $`L[b_1, b_2, \ldots]` to $`L`.

## Main results

* {forward}`TauCeti.LazardRing.coordinateChangeLift_comp_C`: $`\eta_L` classifies the source $`F`.
* {forward}`TauCeti.LazardRing.coordinateChangeLift_comp_rightUnit`: $`\eta_R` classifies the target
  $`\varphi \cdot F`.
* {forward}`TauCeti.LazardRing.counit_comp_C`, {forward}`TauCeti.LazardRing.counit_comp_rightUnit`:
  $`\varepsilon` is a retraction of both units.
* {forward}`TauCeti.LazardRing.map_comp_rightUnit`: the target of the strict isomorphism classified
  by any $`f`, a ring homomorphism from $`L[b_1, b_2, \ldots]` to $`R`, is classified by
  $`f \circ \eta_R`.

## References

* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A2.1.
* J. Lurie, _Chromatic Homotopy Theory_ (Harvard lecture notes, 2010), Lecture 3.
-/

public section

noncomputable section

namespace TauCeti

namespace LazardRing

variable {R : Type*} [CommRing R]

open MvPolynomial
open FormalCoordinate (universalStrictCoordinate)

/-- *Strict coordinate changes of commutative formal group laws are representable*: pairs of a
commutative formal group law $`F` and a strict coordinate $`\varphi` over {lean}`R` correspond to
ring homomorphisms from $`L[b_1, b_2, \ldots]` to $`R`. The homomorphism attached to $`(F, \varphi)`
restricts to the homomorphism from $`L` to $`R` classifying $`F` and sends $`b_i` to the coefficient
of $`X^{i + 1}` in $`\varphi`. -/
def coordinateChangeLift :
    {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker ≃
      (MvPolynomial ℕ+ LazardRing →+* R) :=
  (lift.prodCongr (Equiv.refl _)).trans FormalCoordinate.strictLift

/-- The commutative formal group law classified by $`f`, a ring homomorphism from
$`L[b_1, b_2, \ldots]` to $`R`, is the one classified by its restriction along $`\eta_L = C`. -/
@[simp]
theorem coordinateChangeLift_symm_apply_fst (f : MvPolynomial ℕ+ LazardRing →+* R) :
    (coordinateChangeLift.symm f).1 = lift.symm (f.comp C) := by
  simp [coordinateChangeLift]

/-- The strict coordinate classified by $`f`, a ring homomorphism from $`L[b_1, b_2, \ldots]` to
$`R`, has coefficients $`f (b_i)`. -/
@[simp]
theorem coordinateChangeLift_symm_apply_snd (f : MvPolynomial ℕ+ LazardRing →+* R) :
    (coordinateChangeLift.symm f).2 = FormalCoordinate.strictCoeffsEquiv (f ∘ X) := by
  simp [coordinateChangeLift]

/-- The homomorphism classifying $`(F, \varphi)` restricts along $`\eta_L = C` to the homomorphism
classifying the source $`F`. -/
@[simp]
theorem coordinateChangeLift_comp_C
    (p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker) :
    (coordinateChangeLift p).comp C = lift p.1 :=
  FormalCoordinate.strictLift_comp_C _

/-- The homomorphism classifying $`(F, \varphi)` agrees on constants with the homomorphism
classifying the source $`F`. -/
@[simp]
theorem coordinateChangeLift_C
    (p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker)
    (r : LazardRing) :
    coordinateChangeLift p (C r) = lift p.1 r :=
  FormalCoordinate.strictLift_C _ r

/-- The homomorphism classifying $`(F, \varphi)` sends $`b_i` to the coefficient of $`X^{i + 1}` in
$`\varphi`. -/
@[simp]
theorem coordinateChangeLift_X
    (p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker)
    (i : ℕ+) :
    coordinateChangeLift p (X i) = PowerSeries.coeff (i + 1) p.2.val.toPowerSeries :=
  FormalCoordinate.strictLift_X _ i

/-- The homomorphism classifying $`(F, \varphi)` specializes the universal strict coordinate to
$`\varphi`. -/
@[simp]
theorem map_coordinateChangeLift_universalStrictCoordinate
    (p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker) :
    FormalCoordinate.map (coordinateChangeLift p) universalStrictCoordinate = p.2.val :=
  FormalCoordinate.map_strictLift_universalStrictCoordinate _

/-- The *right unit* $`\eta_R`, a ring homomorphism from $`L` to $`L[b_1, b_2, \ldots]`: the
homomorphism classifying the change of coordinate of the universal formal group law by the universal
strict coordinate $`X + \sum b_i X^{i + 1}`. -/
def rightUnit : LazardRing →+* MvPolynomial ℕ+ LazardRing :=
  lift ⟨universalStrictCoordinate (A := LazardRing) • formalGroup.map C, inferInstance⟩

/-- The base change of the universal formal group law along $`\eta_R` is the change of coordinate of
its base change along $`\eta_L` by the universal strict coordinate. -/
@[simp]
theorem map_rightUnit :
    formalGroup.map rightUnit = universalStrictCoordinate (A := LazardRing) • formalGroup.map C :=
  map_lift _

/-- The homomorphism classifying $`(F, \varphi)` restricts along $`\eta_R` to the homomorphism
classifying the target $`\varphi \cdot F` of the strict isomorphism $`\varphi`. -/
@[simp]
theorem coordinateChangeLift_comp_rightUnit
    (p : {F : FormalGroup R // F.IsComm} × (FormalCoordinate.linearCoeff (R := R)).ker) :
    (coordinateChangeLift p).comp rightUnit =
      lift ⟨p.2.val • p.1.val, have := p.1.property; inferInstance⟩ :=
  hom_ext <| by
    rw [← FormalGroup.map_comp, map_rightUnit, FormalGroup.map_smul,
      map_coordinateChangeLift_universalStrictCoordinate, FormalGroup.map_comp,
      coordinateChangeLift_comp_C, map_lift, map_lift]

/-- A ring homomorphism {lean}`f` out of $`L[b_1, b_2, \ldots]` restricts along $`\eta_R` to the
homomorphism classifying the target of the strict isomorphism classified by {lean}`f`: the base
change of the universal formal group law along $`f \circ \eta_R` is the base change of the universal
strict coordinate along {lean}`f` acting on the base change along $`f \circ \eta_L`. -/
theorem map_comp_rightUnit (f : MvPolynomial ℕ+ LazardRing →+* R) :
    formalGroup.map (f.comp rightUnit) =
      FormalCoordinate.map f universalStrictCoordinate • formalGroup.map (f.comp C) := by
  rw [← FormalGroup.map_comp, map_rightUnit, FormalGroup.map_smul, FormalGroup.map_comp]

/-- The *counit* $`\varepsilon`, a ring homomorphism from $`L[b_1, b_2, \ldots]` to $`L`,
classifying the universal formal group law with the identity coordinate. It sends every $`b_i` to
$`0`. -/
def counit : MvPolynomial ℕ+ LazardRing →+* LazardRing :=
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
theorem counit_comp_C : counit.comp C = RingHom.id LazardRing :=
  FormalCoordinate.strictLift_comp_C _

/-- The counit is the identity on constants. -/
@[simp]
theorem counit_C (r : LazardRing) : counit (C r) = r :=
  FormalCoordinate.strictLift_C _ r

/-- The counit is a retraction of the right unit $`\eta_R`: changing the coordinate by the identity
does not change a formal group law. -/
@[simp]
theorem counit_comp_rightUnit : counit.comp rightUnit = RingHom.id LazardRing :=
  hom_ext <| by
    rw [map_comp_rightUnit, map_counit_universalStrictCoordinate, counit_comp_C, one_smul]

end LazardRing

end TauCeti
