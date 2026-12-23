/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The addition series of a Weierstrass curve

{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord` produces
{name (full := WeierstrassCurve.formalThirdRoot)}`formalThirdRoot`, the parameter of the third point
in which the chord through the points with parameters $`z_1` and $`z_2` meets the curve, and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Inverse` produces
{name (full := WeierstrassCurve.formalInverse)}`formalInverse`, the parameter of the negative of a
point. The group law is the composite: the sum of two points is the _negative_ of the third point of
their chord, so its parameter is

$`F(z_1, z_2) = \iota(z_3(z_1, z_2))`.

That series is {forward (full := WeierstrassCurve.formalAdd)}`formalAdd`, and it is the series
underlying the elliptic formal group law.

## Main definitions

* {forward}`WeierstrassCurve.formalAdd`: the addition series $`F(z_1, z_2)` of $`W`, in
  $`R[\![z_1, z_2]\!]`.

## Main results

* {forward}`WeierstrassCurve.constantCoeff_formalAdd`: $`F(0, 0) = 0`, so $`F` may itself be
  substituted into a power series, which every later statement about the group law needs. Mathlib's
  {name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup` carries this as its
  {name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup.zero_constantCoeff` field.
* {forward}`WeierstrassCurve.rename_swap_formalAdd`: $`F(z_2, z_1) = F(z_1, z_2)`. The chord does
  not depend on the order of its two points, so the group law is commutative.
* {forward}`WeierstrassCurve.map_formalAdd`: $`F` commutes with base change along a ring
  homomorphism, completing the base-change block that
  {module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord` and
  {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Inverse` already carry
  for the two series $`F` is built from.

## Implementation notes

{forward (full := WeierstrassCurve.formalAdd)}`formalAdd` is a substitution of the two-variable
{name (full := WeierstrassCurve.formalThirdRoot)}`formalThirdRoot` into the one-variable
{name (full := WeierstrassCurve.formalInverse)}`formalInverse`, so it lands in
{forward_lean}`MvPowerSeries (Unit ⊕ Unit) R` — the indexing
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord` uses. Mathlib's
{module -checked}`Mathlib.RingTheory.FormalGroup.Basic` indexes by {lean}`Fin 2` instead; the
bridge between the two belongs with the
{name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup` instance itself and is
deliberately not built here, so that this file stays a statement about the chord construction.

The commutativity proof reassociates the substitution rather than computing coefficients: renaming
along {name}`Sum.swap` commutes past the outer substitution, and what is left is the swap-invariance
of {name (full := WeierstrassCurve.formalThirdRoot)}`formalThirdRoot` already proved in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Chord`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1.

## Provenance

Adapted from Michael Stoll's EllipticCurves project
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0, at
[66889eada51a][EllipticCurves-66889ea]), [EllipticCurves/WeierstrassFormalGroup/Chord.lean][Chord] —
declarations [addSeries][Chord-482], [hasSubst\_thirdRootSeries][Chord-485],
[constantCoeff\_addSeries][Chord-490], [rename\_swap\_addSeries][Chord-563] and
[map\_addSeries][Chord-935].

The source's addSeries is named {forward (full := WeierstrassCurve.formalAdd)}`formalAdd` here,
continuing the renaming this repository already applies to the rest of that file: the source's
wSeries, vSeries, slopeSeries, interceptSeries, thirdRootSeries and inverseSeries are
{name (full := WeierstrassCurve.formalW)}`formalW`,
{name (full := WeierstrassCurve.formalU)}`formalU`,
{name (full := WeierstrassCurve.formalSlope)}`formalSlope`,
{name (full := WeierstrassCurve.formalIntercept)}`formalIntercept`,
{name (full := WeierstrassCurve.formalThirdRoot)}`formalThirdRoot` and
{name (full := WeierstrassCurve.formalInverse)}`formalInverse`.
{forward (full := WeierstrassCurve.formalAdd)}`formalAdd` pairs with
{name (full := WeierstrassCurve.formalInverse)}`formalInverse` as the two operations of the formal
group.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Chord]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean
[Chord-482]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L482
[Chord-485]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L485
[Chord-490]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L490
[Chord-563]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L563
[Chord-935]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeierstrassFormalGroup/Chord.lean#L935
-/

public section

namespace WeierstrassCurve

open MvPowerSeries

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The *addition series* of the chord construction: $`F(z_1, z_2) = \iota(z_3(z_1, z_2))`, the
parameter of the sum of the points with parameters $`z_1` and $`z_2`.

This is the series underlying the elliptic formal group law: the sum of two points is the
negative of the third point of the chord through them. -/
noncomputable def formalAdd : MvPowerSeries (Unit ⊕ Unit) R :=
  subst (fun _ : Unit ↦ formalThirdRoot W) (formalInverse W)

/-- The defining formula for {name}`formalAdd`. -/
theorem formalAdd_def :
    formalAdd W = subst (fun _ : Unit ↦ formalThirdRoot W) (formalInverse W) :=
  (rfl)

/-- The addition series vanishes at the origin: $`F(0, 0) = 0`, so $`O + O = O`. This is what
allows {name}`formalAdd` to be substituted into a power series in its turn. -/
@[simp]
theorem constantCoeff_formalAdd : constantCoeff (formalAdd W) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_formalThirdRoot W)
    (fun _ ↦ constantCoeff_formalThirdRoot W) (constantCoeff_formalInverse W)

/-- *The addition series is symmetric*: $`F(z_2, z_1) = F(z_1, z_2)`. The chord through two points
does not depend on their order, so the formal group law is commutative. -/
@[simp]
theorem rename_swap_formalAdd : rename Sum.swap (formalAdd W) = formalAdd W := by
  rw [formalAdd_def, rename_eq_subst,
    subst_comp_subst_apply (hasSubst_formalThirdRoot W) (HasSubst.X_comp _)]
  congr 1
  funext u
  rw [← rename_eq_subst, rename_swap_formalThirdRoot W]

section BaseChange

variable {S : Type*} [CommRing S] (φ : R →+* S)

/-- *The addition series commutes with base change.* -/
@[simp]
theorem map_formalAdd :
    formalAdd (W.map φ) = MvPowerSeries.map φ (formalAdd W) := by
  rw [formalAdd_def, formalAdd_def, MvPowerSeries.map_subst (hasSubst_formalThirdRoot W)]
  congr 1
  · funext _
    exact map_formalThirdRoot W φ
  · exact map_formalInverse W φ

end BaseChange

end WeierstrassCurve
