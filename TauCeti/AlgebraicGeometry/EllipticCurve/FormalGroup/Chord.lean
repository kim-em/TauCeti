/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.WExpansion
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Inverse
public import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.MvPowerSeries.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The chord through two points of a Weierstrass curve near the origin

The $`w`-expansion of {name}`WeierstrassCurve.formalW` lives in the coordinates $`z = -x/y`,
$`w = -1/y` obtained from the affine coordinates of $`W` by $`x = z / w`, $`y = -1 / w`. In those
coordinates the point at infinity is the origin, and the curve is parametrised near it by
$`z \mapsto (z, w(z))`, where $`w(z)` solves the transformed Weierstrass equation. The $`(z, w)`
here are therefore _not_ the affine coordinates of $`W`; everything below happens in the transformed
chart.

The substitution turns an affine line of $`W` into a relation $`w = \lambda z + \nu`, so the chord
through the two parameters $`z_1` and $`z_2` is described by a slope and an intercept, as power
series in $`R[[z_1, z_2]]` — variables indexed by {lean}`Unit ⊕ Unit`, as in Mathlib's
formal-group-law conventions. Substituting $`w = \lambda z + \nu` into the transformed equation
leaves a cubic in $`z`, whose three roots are the parameters of the three points in which the chord
meets the curve; the third of them is
{forward (full := WeierstrassCurve.formalThirdRoot)}`formalThirdRoot`.

Together these are the data of the chord construction: the formal group law of $`W` is obtained from
{forward (full := WeierstrassCurve.formalThirdRoot)}`formalThirdRoot` by composing with the formal
inverse, which is left to a later file.

## Main definitions

* {forward}`WeierstrassCurve.formalSlope`: the slope
  $`\lambda(z_1, z_2) = (w(z_2) - w(z_1)) / (z_2 - z_1)` of the chord, defined through its
  coefficients rather than as a quotient.
* {forward}`WeierstrassCurve.formalIntercept`: the intercept
  $`\nu(z_1, z_2) = w(z_1) - \lambda(z_1, z_2) z_1`.
* {forward}`WeierstrassCurve.formalThirdRoot`: the parameter $`z_3(z_1, z_2)` of the third point in
  which the chord meets the curve, obtained from Vieta's formulas.

## Main results

* {forward}`WeierstrassCurve.coeff_formalSlope`, {forward}`WeierstrassCurve.formalIntercept_def` and
  {forward}`WeierstrassCurve.formalThirdRoot_def`: the defining formulas, as named lemmas. Rewrite
  with these rather than unfolding the definitions.
* {forward}`WeierstrassCurve.subst_X_formalSlope`: on the diagonal the chord slope is the derivative
  of the $`w`-expansion, so the chord specializes to the tangent.
* {forward}`WeierstrassCurve.formalSlope_mul_X_add`: the defining property
  $`\lambda z_2 + w(z_1) = \lambda z_1 + w(z_2)` of the slope over a commutative semiring. Over a
  ring this becomes $`\lambda \cdot (z_2 - z_1) = w(z_2) - w(z_1)`, which justifies calling it a
  divided difference.
* {forward}`WeierstrassCurve.rename_swap_formalSlope`,
  {forward}`WeierstrassCurve.rename_swap_formalIntercept` and
  {forward}`WeierstrassCurve.rename_swap_formalThirdRoot`: all three series are invariant
  under exchanging the two parameters, so the chord depends on the two points and not on their
  order. This is what makes the eventual group law commutative.
* {forward}`WeierstrassCurve.formalIntercept_eq_inr`: the intercept computed from the second point.
* {forward}`WeierstrassCurve.constantCoeff_formalSlope`,
  {forward}`WeierstrassCurve.constantCoeff_formalIntercept` and
  {forward}`WeierstrassCurve.constantCoeff_formalThirdRoot`: all three series vanish at the origin.
* {forward}`WeierstrassCurve.subst_formalThirdRoot_formalW`: the third point really lies on the
  chord — reading the $`w`-expansion at
  {forward (full := WeierstrassCurve.formalThirdRoot)}`formalThirdRoot` returns the chord line read
  there. This is what makes the third root the parameter of an intersection point rather than merely
  a root of the cubic.

## Implementation notes

{forward (full := WeierstrassCurve.formalSlope)}`formalSlope` is defined by the coefficient formula
rather than as a quotient of power series: $`z_2 - z_1` is not a unit in $`R[[z_1, z_2]]`, so the
divided difference has to be written down directly and
{forward (full := WeierstrassCurve.formalSlope_mul_X_add)}`formalSlope_mul_X_add` recovers the
property that names it.

The slope, its defining relation and the constant coefficient of the third-root denominator need no
subtraction, so they are stated over a {name}`CommSemiring`, matching
{name (full := WeierstrassCurve.formalW)}`formalW`. The intercept and third-root constructions use
subtraction and are stated over a {name}`CommRing`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1.

## Provenance

Adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, revision
[66889eada51a][EllipticCurves-66889ea]), [EllipticCurves/WeierstrassFormalGroup/Chord.lean][Chord],
its Chord section down to the third-root series together with the swap-invariance block —
declarations [slopeSeries][Chord-237], [coeff\_slopeSeries][Chord-240],
[slopeSeries\_mul\_sub][Chord-271], [interceptSeries][Chord-303],
[interceptSeries\_eq][Chord-308], [constantCoeff\_slopeSeries][Chord-316],
[constantCoeff\_interceptSeries][Chord-328], [thirdRootSeries][Chord-336],
[constantCoeff\_thirdRootSeries][Chord-346], [rename\_swap\_slopeSeries][Chord-497],
[rename\_swap\_interceptSeries][Chord-524] and [rename\_swap\_thirdRootSeries][Chord-549]. The
source's [rename\_swap\_invOfUnit][Chord-529] is not ported: it is the general
{name}`MvPowerSeries.map_invOfUnit` specialised to {name}`MvPowerSeries.rename` along
{name}`Sum.swap`, and is used as such.

The source's [wSeries][Chord-106] and [vSeries][Chord-188] are
{name (full := WeierstrassCurve.formalW)}`formalW` and
{name (full := WeierstrassCurve.formalU)}`formalU`, so neither is re-ported and everything here is
stated over the existing $`w`-expansion API. Where the source writes {name}`MvPowerSeries.rename`
along the constant map $`\_ \mapsto i`, this file uses the equal Mathlib map
{name}`PowerSeries.toMvPowerSeries` at $`i`.

The on-line section is adapted from the same project's
[EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean][GroupLaw], its Domain section — declarations
{forward}`WeierstrassCurve.line_at_thirdRoot` and
[subst\_thirdRootSeries\_wSeries][GroupLaw-97]. Four of that section's steps are not ported.
[X\_inl\_ne\_X\_inr][GroupLaw-39] is not needed at all: the cancellation runs through
{name}`MvPowerSeries.X_sub_X_mem_nonZeroDivisors`, which never separates the two variables. The
other three this repository already has — [line\_left][ThirdPoint-656] and
[line\_right][ThirdPoint-662] are
{forward (full := WeierstrassCurve.formalIntercept_def)}`formalIntercept_def` and
{forward (full := WeierstrassCurve.formalIntercept_eq_inr)}`formalIntercept_eq_inr` with the terms
moved across the equals sign, and [wsAt\_rename][ThirdPoint-668] is
{name (full := WeierstrassCurve.subst_formalW_wEquation)}`subst_formalW_wEquation` read through
Mathlib's {name}`PowerSeries.toMvPowerSeries_eq_subst`; all three are inlined at their single use
site. The source's [LowVanish][ThirdPoint-231] hypotheses have no counterpart here at all, since
{name (full := WeierstrassCurve.eq_of_wEquation_mvPowerSeries)}`eq_of_wEquation_mvPowerSeries` takes
vanishing constant coefficients directly.

The source guards {forward}`WeierstrassCurve.line_at_thirdRoot` with
{lit}`set_option maxRecDepth 4000 in`. That is not ported: TauCeti's CI forbids {tactic}`set_option`
under the TauCeti directory, and the proof elaborates at the default depth here, so the guard was
never load-bearing for this statement.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Chord]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean
[GroupLaw]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean
[Chord-106]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L106
[Chord-188]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L188
[Chord-237]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L237
[Chord-240]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L240
[Chord-271]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L271
[Chord-303]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L303
[Chord-308]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L308
[Chord-316]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L316
[Chord-328]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L328
[Chord-336]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L336
[Chord-346]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L346
[Chord-497]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L497
[Chord-524]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L524
[Chord-529]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L529
[Chord-549]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L549
[GroupLaw-39]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean#L39
[GroupLaw-97]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/GroupLaw.lean#L97
[ThirdPoint-231]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean#L231
[ThirdPoint-656]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean#L656
[ThirdPoint-662]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean#L662
[ThirdPoint-668]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/ThirdPoint.lean#L668
-/

public section

namespace WeierstrassCurve

open MvPowerSeries

section CommSemiring

variable {R : Type*} [CommSemiring R] (W : WeierstrassCurve R)

/-! ### The slope of the chord -/

/-- The slope of the chord through the points with parameters $`z_1` and $`z_2`, that is, the
divided difference $`\lambda(z_1, z_2) = (w(z_2) - w(z_1)) / (z_2 - z_1)`.

It is defined through its coefficients: the coefficient of $`z_1^i \cdot z_2^j` is the coefficient
of $`z^{i + j + 1}` in $`w(z)`. See {forward}`formalSlope_mul_X_add` for the property this encodes.
-/
noncomputable def formalSlope : MvPowerSeries (Unit ⊕ Unit) R :=
  fun d => PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) (formalW W)

/-- The defining formula for {name}`formalSlope`: the coefficient of $`z_1^i \cdot z_2^j` in the
slope is the coefficient of $`z^{i + j + 1}` in $`w(z)`. -/
@[simp]
theorem coeff_formalSlope (d : Unit ⊕ Unit →₀ ℕ) :
    coeff d (formalSlope W) =
      PowerSeries.coeff (d (Sum.inl ()) + d (Sum.inr ()) + 1) (formalW W) :=
  (rfl)

/-- The slope of the chord vanishes at the origin. -/
@[simp]
theorem constantCoeff_formalSlope : constantCoeff (formalSlope W) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalSlope]
  simp

/-- The slope is unchanged by exchanging the two parameters: it depends on the pair of points
and not on their order. -/
theorem rename_swap_formalSlope : rename Sum.swap (formalSlope W) = formalSlope W := by
  ext d
  obtain ⟨d, rfl⟩ := (Finsupp.equivCongrLeft (Equiv.sumComm Unit Unit)).surjective d
  rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
    ← Equiv.coe_toEmbedding, ← Finsupp.embDomain_eq_mapDomain]
  calc
    _ = coeff d (formalSlope W) := by
      simpa only [Equiv.coe_toEmbedding, Equiv.sumComm_apply] using
        coeff_embDomain_rename (Equiv.sumComm Unit Unit).toEmbedding (formalSlope W) d
    _ = _ := by
      rw [coeff_formalSlope, coeff_formalSlope, Finsupp.embDomain_eq_mapDomain,
        Equiv.coe_toEmbedding, Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
      simp [add_comm]

/-- The defining property of the slope, without subtraction:
$`\lambda(z_1, z_2) \cdot z_2 + w(z_1) = \lambda(z_1, z_2) \cdot z_1 + w(z_2)`.

Over a ring this is the divided-difference identity
$`\lambda(z_1, z_2) \cdot (z_2 - z_1) = w(z_2) - w(z_1)`. -/
theorem formalSlope_mul_X_add :
    formalSlope W * X (Sum.inr ()) + (formalW W).toMvPowerSeries (Sum.inl ()) =
      formalSlope W * X (Sum.inl ()) + (formalW W).toMvPowerSeries (Sum.inr ()) := by
  ext d
  simp only [map_add, X_def, coeff_mul_monomial, PowerSeries.coeff_toMvPowerSeries,
    mul_one, Finsupp.single_le_iff, coeff_formalSlope]
  simp only [Finsupp.ext_iff, Sum.forall, Unique.forall_iff,
    Finsupp.tsub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, and_true, true_and]
  split_ifs <;> simp_all
  congr 1
  omega

/-- The denominator $`1 + a_2\lambda + a_4\lambda^2 + a_6\lambda^3` of Vieta's formula for the third
root is $`1` at the origin. Over a commutative ring this makes it a unit, allowing
{forward}`formalThirdRoot` to divide by it. -/
@[simp]
theorem constantCoeff_formalThirdRootDenom :
    constantCoeff (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) = 1 := by
  simp

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- On the diagonal, the chord slope is the tangent slope, namely the derivative of the
$`w`-expansion. -/
theorem subst_X_formalSlope :
    subst (fun _ : Unit ⊕ Unit => (PowerSeries.X : PowerSeries R)) W.formalSlope =
    PowerSeries.derivative W.formalW := by
  have h := congrArg (pderiv (Sum.inr ())) W.formalSlope_mul_X_add
  simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X,
    PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.pderiv_subst (.X _)] at h
  simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h
  have hs : HasSubst (fun _ : Unit ⊕ Unit => (PowerSeries.X : PowerSeries R)) :=
    hasSubst_of_constantCoeff_zero fun _ => PowerSeries.constantCoeff_X
  have h' := congrArg (substAlgHom hs) h
  simp only [map_add, map_mul, coe_substAlgHom, subst_X hs] at h'
  simp only [PowerSeries.subst_def] at h'
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.X (Sum.inr ())).const hs] at h'
  simp only [subst_X hs] at h'
  rw [← PowerSeries.subst_def, PowerSeries.X_subst] at h'
  linear_combination h'

/-! ### The intercept of the chord -/

/-- The intercept $`\nu(z_1, z_2) = w(z_1) - \lambda(z_1, z_2) z_1` of the chord through the points
with parameters $`z_1` and $`z_2`. -/
noncomputable def formalIntercept : MvPowerSeries (Unit ⊕ Unit) R :=
  (formalW W).toMvPowerSeries (Sum.inl ()) - formalSlope W * X (Sum.inl ())

/-- The defining formula for {name}`formalIntercept`, in terms of the first point. -/
theorem formalIntercept_def :
    formalIntercept W =
      (formalW W).toMvPowerSeries (Sum.inl ()) - formalSlope W * X (Sum.inl ()) :=
  (rfl)

/-- The intercept computed from the second point is the same series. -/
theorem formalIntercept_eq_inr :
    formalIntercept W =
      (formalW W).toMvPowerSeries (Sum.inr ()) - formalSlope W * X (Sum.inr ()) := by
  have h := formalSlope_mul_X_add W
  rw [formalIntercept_def]
  linear_combination h

/-- The intercept of the chord vanishes at the origin. -/
@[simp]
theorem constantCoeff_formalIntercept : constantCoeff (formalIntercept W) = 0 := by
  -- `constantCoeff_formalW` is stated for the `PowerSeries` spelling of the same map, so it is
  -- transported here by definitional equality rather than by a public restatement.
  have hW : constantCoeff (formalW W) = 0 := constantCoeff_formalW W
  rw [formalIntercept_def]
  simp [PowerSeries.toMvPowerSeries_apply, constantCoeff_rename, hW]

/-- The intercept is unchanged by exchanging the two parameters. -/
theorem rename_swap_formalIntercept :
    rename Sum.swap (formalIntercept W) = formalIntercept W := by
  rw [formalIntercept_def, map_sub, map_mul, rename_swap_formalSlope,
    MvPowerSeries.rename_toMvPowerSeries, rename_X]
  exact (formalIntercept_eq_inr W).symm

/-! ### The third point of the chord -/

/-- The parameter $`z_3(z_1, z_2)` of the third point in which the chord through the points with
parameters $`z_1` and $`z_2` meets the curve.

Substituting $`w = \lambda z + \nu` into the transformed Weierstrass equation gives a cubic in $`z`
whose roots are the three parameters, so by Vieta's formulas
$`z_3 = -z_1 - z_2 - (a_1\lambda + a_2\nu + a_3\lambda^2 + 2a_4\lambda\nu + 3a_6\lambda^2\nu) / (1 + a_2\lambda + a_4\lambda^2 + a_6\lambda^3)`,
the denominator being a unit because $`\lambda` has vanishing constant coefficient. -/
noncomputable def formalThirdRoot : MvPowerSeries (Unit ⊕ Unit) R :=
  -X (Sum.inl ()) - X (Sum.inr ()) -
    (C W.a₁ * formalSlope W + C W.a₂ * formalIntercept W + C W.a₃ * formalSlope W ^ 2 +
        2 * C W.a₄ * formalSlope W * formalIntercept W +
        3 * C W.a₆ * formalSlope W ^ 2 * formalIntercept W) *
      invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
        C W.a₆ * formalSlope W ^ 3) 1

/-- The defining formula for {name}`formalThirdRoot`, as read off Vieta's formulas. -/
theorem formalThirdRoot_def :
    formalThirdRoot W =
      -X (Sum.inl ()) - X (Sum.inr ()) -
        (C W.a₁ * formalSlope W + C W.a₂ * formalIntercept W + C W.a₃ * formalSlope W ^ 2 +
            2 * C W.a₄ * formalSlope W * formalIntercept W +
            3 * C W.a₆ * formalSlope W ^ 2 * formalIntercept W) *
          invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
            C W.a₆ * formalSlope W ^ 3) 1 :=
  (rfl)

/-- The parameter of the third point of the chord vanishes at the origin. -/
@[simp]
theorem constantCoeff_formalThirdRoot : constantCoeff (formalThirdRoot W) = 0 := by
  rw [formalThirdRoot_def]
  simp

/-- The third point of the chord is unchanged by exchanging the two parameters. This is what
makes the formal group law commutative. -/
theorem rename_swap_formalThirdRoot :
    rename Sum.swap (formalThirdRoot W) = formalThirdRoot W := by
  have hD := constantCoeff_formalThirdRootDenom W
  have hD' : constantCoeff (rename Sum.swap (1 + C W.a₂ * formalSlope W +
      C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3)) = 1 := by
    rw [constantCoeff_rename]; exact hD
  rw [formalThirdRoot_def]
  simp only [map_sub, map_neg, map_add, map_mul, map_pow, map_one, map_ofNat, rename_X,
    rename_C, rename_swap_formalSlope, rename_swap_formalIntercept,
    MvPowerSeries.map_invOfUnit (u := 1) (v := 1) (rename Sum.swap) hD hD']
  simp only [show Sum.swap (Sum.inl () : Unit ⊕ Unit) = Sum.inr () from rfl,
    show Sum.swap (Sum.inr () : Unit ⊕ Unit) = Sum.inl () from rfl]
  ring

/-- The two-variable family that substitutes {name}`formalThirdRoot` for the single variable of a
one-variable series. Stated here, beside {name}`formalThirdRoot` itself, because the substitution it
witnesses is used from this file onwards. -/
theorem hasSubst_formalThirdRoot :
    HasSubst (fun _ : Unit ↦ formalThirdRoot W) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_formalThirdRoot W

/-! ### The third point lies on the chord

Vieta's formulas produce {forward}`formalThirdRoot` from the coefficients of the chord cubic, which
by itself says nothing about where the curve meets that chord: it is an identity between series, not
a statement that the point with parameter $`z_3` lies on the line $`w = \lambda z + \nu`. It does,
and the argument is the classical one — the cubic already has $`z_1` and $`z_2` among its roots, so
cancelling $`z_1 - z_2` from the difference of the two identities pins the third.

That cancellation needs no hypothesis on $`R`. The difference of two distinct variables is a
non-zero-divisor of {forward_lean}`MvPowerSeries (Unit ⊕ Unit) R` over an arbitrary commutative ring
({name}`MvPowerSeries.X_sub_X_mem_nonZeroDivisors`), because the coefficient recursion behind it
never cancels anything in $`R`.
-/

/-- The chord line, read at the third root, satisfies the $`w`-equation at that parameter.

This is Vieta's formula in the form the uniqueness of the $`w`-expansion can consume: the third
root is characterised here by _solving the equation_, not by its coefficient formula. -/
private theorem line_at_thirdRoot :
    formalSlope W * formalThirdRoot W + formalIntercept W =
      wEquationRHS W (formalThirdRoot W)
        (formalSlope W * formalThirdRoot W + formalIntercept W) := by
  -- The curve meets the chord at each of the two given parameters. Both are the `w`-equation at
  -- a variable, which is `subst_formalW_wEquation` read through `toMvPowerSeries`.
  have hline : ∀ i : Unit ⊕ Unit,
      (formalW W).toMvPowerSeries i =
        wEquationRHS W (X i) ((formalW W).toMvPowerSeries i) := by
    intro i
    rw [PowerSeries.toMvPowerSeries_eq_subst]
    exact subst_formalW_wEquation W (PowerSeries.HasSubst.X i)
  -- The chord passes through both of its own endpoints. `Unit ⊕ Unit` has exactly the two
  -- elements `inl ()` and `inr ()`, so the case split is exhaustive and the two endpoints share
  -- one argument: `formalIntercept` is defined from the first point and `formalIntercept_eq_inr`
  -- says the second point gives the same series.
  have hchord : ∀ i : Unit ⊕ Unit,
      formalSlope W * X i + formalIntercept W = (formalW W).toMvPowerSeries i := by
    rintro (⟨⟩ | ⟨⟩)
    · rw [formalIntercept_def]; ring
    · rw [formalIntercept_eq_inr]; ring
  have hC : ∀ i : Unit ⊕ Unit, formalSlope W * X i + formalIntercept W =
      wEquationRHS W (X i) (formalSlope W * X i + formalIntercept W) := fun i =>
    (hchord i).trans ((hline i).trans (by rw [hchord i]))
  have hC1 := hC (Sum.inl ())
  have hC2 := hC (Sum.inr ())
  have hAd : (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
      C W.a₆ * formalSlope W ^ 3) *
      invOfUnit (1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 +
        C W.a₆ * formalSlope W ^ 3) 1 = 1 :=
    mul_invOfUnit _ 1 (by simp)
  simp only [wEquationRHS_def, ← c_eq_algebraMap] at hC1 hC2 ⊢
  rw [formalThirdRoot_def]
  set Λ := formalSlope W
  set N := formalIntercept W
  set t₁ := (X (Sum.inl ()) : MvPowerSeries (Unit ⊕ Unit) R) with ht₁
  set t₂ := (X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) R) with ht₂
  set d := invOfUnit (1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3) 1
  -- Cancel `t₁ - t₂` from the difference of the two identities: what survives is the linear
  -- coefficient of the chord cubic, which is what Vieta's formula divides by the leading one.
  have hsub : (t₁ - t₂) * (-(1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) -
      (C W.a₁ * Λ + C W.a₂ * N + C W.a₃ * Λ ^ 2 + 2 * C W.a₄ * Λ * N +
        3 * C W.a₆ * Λ ^ 2 * N) * (t₁ + t₂) +
      (Λ - (C W.a₁ * N + 2 * C W.a₃ * Λ * N + C W.a₄ * N ^ 2 +
        3 * C W.a₆ * Λ * N ^ 2))) = 0 := by
    linear_combination hC1 - hC2
  have hreg : ∀ x : MvPowerSeries (Unit ⊕ Unit) R, (t₁ - t₂) * x = 0 → x = 0 := by
    rw [ht₁, ht₂]
    exact (X_sub_X_mem_nonZeroDivisors (by simp)).1
  have hE1 := hreg _ hsub
  clear_value Λ N t₁ t₂ d
  set B := C W.a₁ * Λ + C W.a₂ * N + C W.a₃ * Λ ^ 2 + 2 * C W.a₄ * Λ * N +
    3 * C W.a₆ * Λ ^ 2 * N with hB
  set T := -t₁ - t₂ - B * d with hT
  clear_value B T
  linear_combination hC1 + (T - t₁) * hE1 + ((T - t₁) * (T - t₂) * B) * hAd -
    ((T - t₁) * (T - t₂) * (1 + C W.a₂ * Λ + C W.a₄ * Λ ^ 2 + C W.a₆ * Λ ^ 3)) * hT +
    (T ^ 2 - t₁ ^ 2) * hB

/-- *The third intersection point lies on the chord.* Reading the $`w`-expansion at the third root
gives the chord line read there:
$`w(z_3(z_1, z_2)) = \lambda(z_1, z_2) \cdot z_3(z_1, z_2) + \nu(z_1, z_2)`.

This is what makes {name}`formalThirdRoot` the parameter of an actual third intersection point
rather than merely the third root of a cubic, and it is the identity the addition series is built
on. -/
@[simp]
theorem subst_formalThirdRoot_formalW :
    subst (fun _ : Unit ↦ formalThirdRoot W) (formalW W) =
      formalSlope W * formalThirdRoot W + formalIntercept W := by
  refine eq_of_wEquation_mvPowerSeries W ?_ ?_ ?_ (line_at_thirdRoot W)
  · exact constantCoeff_subst_eq_zero (hasSubst_formalThirdRoot W)
      (fun _ ↦ constantCoeff_formalThirdRoot W) (constantCoeff_formalW W)
  · simp
  · exact subst_formalW_wEquation W (PowerSeries.HasSubst.of_constantCoeff_zero
      (constantCoeff_formalThirdRoot W))


/-! ### Base change

The chord data is built from {name}`formalW` and the coefficients by ring operations, so it commutes
with base change; {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.WExpansion` has the
corresponding statement for the $`w`-expansion itself.
-/

section BaseChange

variable {S : Type*} [CommRing S] (φ : R →+* S)

/-- The slope of the chord commutes with base change. -/
@[simp]
theorem map_formalSlope :
    formalSlope (W.map φ) = MvPowerSeries.map φ (formalSlope W) := by
  ext d
  rw [MvPowerSeries.coeff_map, coeff_formalSlope, coeff_formalSlope, map_formalW W φ,
    PowerSeries.coeff_map]

/-- The intercept of the chord commutes with base change. -/
@[simp]
theorem map_formalIntercept :
    formalIntercept (W.map φ) = MvPowerSeries.map φ (formalIntercept W) := by
  rw [formalIntercept_def, formalIntercept_def, map_sub, map_mul, MvPowerSeries.map_X,
    map_formalSlope W φ, map_formalW W φ, PowerSeries.map_toMvPowerSeries]

/-- The parameter of the third point of the chord commutes with base change. -/
@[simp]
theorem map_formalThirdRoot :
    formalThirdRoot (W.map φ) = MvPowerSeries.map φ (formalThirdRoot W) := by
  have hinv := MvPowerSeries.map_invOfUnit (σ := Unit ⊕ Unit) (τ := Unit ⊕ Unit)
    (MvPowerSeries.map φ)
    (D := 1 + C W.a₂ * formalSlope W + C W.a₄ * formalSlope W ^ 2 + C W.a₆ * formalSlope W ^ 3)
    (u := 1) (v := 1) (constantCoeff_formalThirdRootDenom W)
    (by rw [MvPowerSeries.constantCoeff_map, constantCoeff_formalThirdRootDenom]; simp)
  rw [formalThirdRoot_def, formalThirdRoot_def]
  simp only [map_sub, map_neg, map_add, map_one, map_mul, map_pow, map_ofNat,
    MvPowerSeries.map_X, MvPowerSeries.map_C, map_formalSlope W φ, map_formalIntercept W φ,
    hinv, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]

end BaseChange

end CommRing

end WeierstrassCurve
