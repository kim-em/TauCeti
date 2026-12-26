/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.HomogeneousUnits
public import TauCeti.RingTheory.Polynomial.Resultant.GenericDepressed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Homogeneous units away from the generic depressed discriminant

Let $`\Delta = \operatorname{depressedDiscr}(R, m)` be the discriminant of the generic depressed
polynomial $`X^m + a_2 X^{m-2} + \cdots + a_m` over $`R[a_2, \ldots, a_m]`, where $`a_j` has weight
$`j`. It is weighted homogeneous of weight $`m(m - 1)`, and prime over a domain in which $`2 \ne 0`
and $`m \ge 2` is invertible, for instance over a field of characteristic $`0`. So the degrees of
the homogeneous units of $`R[a_2, \ldots, a_m]_{\Delta}` are the multiples of $`m(m - 1)`
({forward (full := TauCeti.homogeneousUnitDegrees_awayGrading_depressedDiscr)}`homogeneousUnitDegrees_awayGrading_depressedDiscr`),
and its shift classes form {forward_lean}`ZMod (m * (m - 1))`
({forward (full := TauCeti.shiftClassGroupAwayGradingDepressedDiscrEquiv)}`shiftClassGroupAwayGradingDepressedDiscrEquiv`).

Geometrically, $`\mathbb{G}_m` acts on the monic polynomials of degree $`m` with roots of sum zero
by scaling the roots, $`x \mapsto t x`, which multiplies $`a_j` by $`t^j`. The polynomials with
distinct roots are the invariant open subscheme $`\{\Delta \ne 0\}`, whose graded ring is
$`R[a_2, \ldots, a_m]_{\Delta}`. For $`m = 2` the degrees are $`2\mathbb{Z}` and for $`m = 3` they
are $`6\mathbb{Z}`.

The case $`m = 3` with doubled weights is the graded ring of the short Weierstrass equations: the
curve $`y^2 = x^3 + a x + b` is invariant under
$`(x, y, a, b) \mapsto (t^2 x, t^3 y, t^4 a, t^6 b)`, and its discriminant $`-16 (4 a^3 + 27 b^2)`
is $`16` times $`\operatorname{depressedDiscr}(R, 3) = -4 a^3 - 27 b^2`, a unit multiple when $`2`
is invertible. With $`a, b` of weights $`4, 6`, the discriminant has weight $`12`
({name (full := TauCeti.depressedDiscr_three_mem_four_six)}`depressedDiscr_three_mem_four_six`), and
when $`2 \ne 0` and $`3` is invertible, for instance over a field of characteristic neither $`2` nor
$`3`, the degrees of the homogeneous units of $`R[a, b]_{\Delta}` are the multiples of $`12`
({forward (full := TauCeti.homogeneousUnitDegrees_awayGrading_depressedDiscr_three_four_six)}`homogeneousUnitDegrees_awayGrading_depressedDiscr_three_four_six`),
so its shift classes form {lean}`ZMod 12`
({forward (full := TauCeti.shiftClassGroupAwayGradingDepressedDiscrThreeFourSixEquiv)}`shiftClassGroupAwayGradingDepressedDiscrThreeFourSixEquiv`).
This is the graded ring behind Mumford's computation
$`\operatorname{Pic} M_{1,1} \cong \mathbb{Z}/12`.

## Main results

* {forward}`TauCeti.homogeneousUnitDegrees_awayGrading_depressedDiscr`: the homogeneous unit degrees
  of $`R[a_2, \ldots, a_m]_{\Delta}` are the multiples of $`m(m - 1)`.
* {forward}`TauCeti.shiftClassGroupAwayGradingDepressedDiscrEquiv`: the shift classes of
  $`R[a_2, \ldots, a_m]_{\Delta}` form {forward_lean}`ZMod (m * (m - 1))`.
* {forward}`TauCeti.homogeneousUnitDegrees_awayGrading_depressedDiscr_three_four_six`,
  {forward}`TauCeti.shiftClassGroupAwayGradingDepressedDiscrThreeFourSixEquiv`: for the weights
  $`4, 6`, the homogeneous unit degrees of $`R[a, b]_{\Delta}` are the multiples of $`12`, and its
  shift classes form {lean}`ZMod 12`.

## References

* D. Mumford, _Picard groups of moduli problems_, in _Arithmetical Algebraic Geometry_ (Purdue,
  1963), Harper & Row (1965), 33–81.
-/

public section

open MvPolynomial

namespace TauCeti

attribute [local instance] WeightedHomogeneousSubmodule.gradedMonoid

variable {R : Type*} [CommRing R]

/-- *Homogeneous units away from the generic depressed discriminant.* Over a domain in which
$`2 \ne 0` and $`m \ge 2` is invertible, the degrees of the homogeneous units of
$`R[a_2, \ldots, a_m]_{\Delta}`, with $`a_j` of weight $`j` and
$`\Delta = \operatorname{depressedDiscr}(R, m)`, are the multiples of $`m(m - 1)`. -/
theorem homogeneousUnitDegrees_awayGrading_depressedDiscr [IsDomain R] {m : ℕ} (h2 : (2 : R) ≠ 0)
    (hm : IsUnit (m : R)) (hm2 : 2 ≤ m) :
    homogeneousUnitDegrees (GradedAlgebra.awayGrading
        (weightedHomogeneousSubmodule R (depressedWeight m)) (depressedDiscr_mem R m)) =
      AddSubgroup.zmultiples (m * (m - 1) : ℤ) :=
  have hp := depressedDiscr_prime h2 hm hm2
  homogeneousUnitDegrees_awayGrading_weightedHomogeneousSubmodule_of_prime _ _ hp
    (IsRegular.of_ne_zero hp.ne_zero).left

/-- Over a domain in which $`2 \ne 0` and $`m \ge 2` is invertible, the shift classes of
$`R[a_2, \ldots, a_m]_{\Delta}`, with $`a_j` of weight $`j` and
$`\Delta = \operatorname{depressedDiscr}(R, m)`, form {forward_lean}`ZMod (m * (m - 1))`. -/
noncomputable def shiftClassGroupAwayGradingDepressedDiscrEquiv [IsDomain R] {m : ℕ}
    (h2 : (2 : R) ≠ 0) (hm : IsUnit (m : R)) (hm2 : 2 ≤ m) :
    ShiftClassGroup (GradedAlgebra.awayGrading
        (weightedHomogeneousSubmodule R (depressedWeight m)) (depressedDiscr_mem R m)) ≃+
      ZMod (m * (m - 1)) :=
  (shiftClassGroupAwayGradingWeightedEquiv _ (depressedDiscr_mem R m)
    (depressedDiscr_prime h2 hm hm2)
    (IsRegular.of_ne_zero (depressedDiscr_prime h2 hm hm2).ne_zero).left).trans
    (ZMod.ringEquivCongr (by rw [Int.natAbs_mul, Int.natAbs_natCast]; congr 1; omega)).toAddEquiv

/-- The identification of the shift classes of $`R[a_2, \ldots, a_m]_{\Delta}` with
{forward_lean}`ZMod (m * (m - 1))` sends the class of a shift {lean}`c` to $`c \bmod m(m - 1)`. -/
@[simp]
theorem shiftClassGroupAwayGradingDepressedDiscrEquiv_mk [IsDomain R] {m : ℕ} (h2 : (2 : R) ≠ 0)
    (hm : IsUnit (m : R)) (hm2 : 2 ≤ m) (c : ℤ) :
    shiftClassGroupAwayGradingDepressedDiscrEquiv h2 hm hm2 c = c := by
  simp [shiftClassGroupAwayGradingDepressedDiscrEquiv]

/-- *Homogeneous units away from the discriminant of the short Weierstrass equation.* Over a domain
in which $`2 \ne 0` and $`3` is invertible, the degrees of the homogeneous units of
$`R[a, b]_{\Delta}`, with $`a, b` of weights $`4, 6` and $`\Delta = -4 a^3 - 27 b^2`, are the
multiples of $`12`. -/
theorem homogeneousUnitDegrees_awayGrading_depressedDiscr_three_four_six [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : IsUnit (3 : R)) :
    homogeneousUnitDegrees (GradedAlgebra.awayGrading
        (weightedHomogeneousSubmodule R (![4, 6] : Fin 2 → ℤ))
        (depressedDiscr_three_mem_four_six R)) =
      AddSubgroup.zmultiples 12 :=
  have hp := depressedDiscr_prime h2 (by exact_mod_cast h3) (by norm_num : 2 ≤ 3)
  homogeneousUnitDegrees_awayGrading_weightedHomogeneousSubmodule_of_prime _ _ hp
    (IsRegular.of_ne_zero hp.ne_zero).left

/-- Over a domain in which $`2 \ne 0` and $`3` is invertible, the shift classes of
$`R[a, b]_{\Delta}`, with $`a, b` of weights $`4, 6` and $`\Delta = -4 a^3 - 27 b^2`, form
{lean}`ZMod 12`. -/
noncomputable def shiftClassGroupAwayGradingDepressedDiscrThreeFourSixEquiv [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : IsUnit (3 : R)) :
    ShiftClassGroup (GradedAlgebra.awayGrading
        (weightedHomogeneousSubmodule R (![4, 6] : Fin 2 → ℤ))
        (depressedDiscr_three_mem_four_six R)) ≃+
      ZMod 12 :=
  -- The index `(12 : ℤ).natAbs` of `shiftClassGroupAwayGradingWeightedEquiv` reduces to `12`.
  shiftClassGroupAwayGradingWeightedEquiv _ _ (depressedDiscr_prime h2 (by exact_mod_cast h3)
    (by norm_num)) (IsRegular.of_ne_zero (depressedDiscr_prime h2 (by exact_mod_cast h3)
      (by norm_num)).ne_zero).left

/-- The identification of the shift classes of $`R[a, b]_{\Delta}` with {lean}`ZMod 12` sends the
class of a shift {lean}`c` to $`c \bmod 12`. -/
@[simp]
theorem shiftClassGroupAwayGradingDepressedDiscrThreeFourSixEquiv_mk [IsDomain R]
    (h2 : (2 : R) ≠ 0) (h3 : IsUnit (3 : R)) (c : ℤ) :
    shiftClassGroupAwayGradingDepressedDiscrThreeFourSixEquiv h2 h3 c = c :=
  shiftClassGroupAwayGradingWeightedEquiv_mk _ _ _ _ c

end TauCeti
