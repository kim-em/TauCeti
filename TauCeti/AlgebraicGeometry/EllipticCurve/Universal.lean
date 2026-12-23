/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.DeriveFintype
import TauCeti.RingTheory.Noetherian.ULift
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal elliptic curve

This file defines the universal Weierstrass curve
({forward (full := WeierstrassCurve.Universal.curve)}`Universal.curve`) over the polynomial ring
$`\mathbb{Z}[A_1,A_2,A_3,A_4,A_6]`, and its base change
{forward (full := WeierstrassCurve.Universal.pointedCurve)}`Universal.pointedCurve`, an elliptic
curve with distinguished point $`(X,Y)`, over the field of fractions
({forward (full := WeierstrassCurve.Universal.Field)}`Universal.Field`) of
$`\mathbb{Z}[A_1,A_2,A_3,A_4,A_6,X,Y]/\langle P\rangle` (where $`P` is the Weierstrass
polynomial). {forward (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring` classifies
Weierstrass curves together with an affine point
({forward (full := WeierstrassCurve.Universal.ringEval)}`ringEval`), and
{forward (full := WeierstrassCurve.Universal.pointedCurve)}`pointedCurve` is the generic such curve
over its fraction field.

It also defines the universal elliptic Weierstrass curve
({forward (full := WeierstrassCurve.Universal.ellipticCurve)}`Universal.ellipticCurve`) over
$`\mathbb{Z}[A_1,A_2,A_3,A_4,A_6][\Delta^{-1}]`, the polynomial ring localised away from the
discriminant $`\Delta` of the universal curve, and the classifying homomorphism
({forward}`WeierstrassCurve.specializeElliptic`) along which an elliptic Weierstrass curve over any
commutative ring is the base change of that curve.

## Main definitions

* {forward}`WeierstrassCurve.coefficientWeight`: the weights $`1, 2, 3, 4, 6` of
  $`A_1, A_2, A_3, A_4, A_6`.
* {forward}`WeierstrassCurve.Universal.curve`: the universal Weierstrass curve, over
  $`\mathbb{Z}[A_1,\cdots,A_6]`.
* {forward}`WeierstrassCurve.Universal.Poly`, {forward}`WeierstrassCurve.Universal.Ring`,
  {forward}`WeierstrassCurve.Universal.Field`: the polynomial ring
  $`\mathbb{Z}[A_1,\cdots,A_6,X,Y]`, its quotient by the Weierstrass polynomial, and that quotient's
  field of fractions; {forward (full := WeierstrassCurve.Universal.polyToField)}`polyToField` is the
  composite from {forward (full := WeierstrassCurve.Universal.Poly)}`Poly` to
  {forward (full := WeierstrassCurve.Universal.Field)}`Field`.
* {forward}`WeierstrassCurve.Universal.pointedCurve`: the universal curve over
  {forward (full := WeierstrassCurve.Universal.Field)}`Universal.Field`. It is an elliptic curve,
  and carries the distinguished point
  {forward (full := WeierstrassCurve.Universal.Affine.point)}`Universal.Affine.point`
  ({forward (full := WeierstrassCurve.Universal.Jacobian.point)}`Universal.Jacobian.point` in
  Jacobian coordinates).
* {forward}`WeierstrassCurve.specialize`: for a Weierstrass curve $`W` over a commutative ring $`R`,
  the specialization homomorphism from $`\mathbb{Z}[A_1,\cdots,A_6]` to $`R` substituting $`W`'s
  coefficients.
* {forward}`WeierstrassCurve.Universal.polyEval`, {forward}`WeierstrassCurve.Universal.ringEval`:
  the homomorphism from {forward (full := WeierstrassCurve.Universal.Poly)}`Universal.Poly` to $`R`
  induced by a point $`(x,y)` of the affine plane, and its factorisation from
  {forward (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring` to $`R` through the
  Weierstrass polynomial when $`(x,y)` lies on $`W`.
* {forward}`WeierstrassCurve.Universal.EllipticRing`: the ring
  $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]`, a Noetherian integral domain.
* {forward}`WeierstrassCurve.Universal.ellipticCurve`: the universal curve over
  {forward (full := WeierstrassCurve.Universal.EllipticRing)}`Universal.EllipticRing`. It is an
  elliptic curve.
* {forward}`WeierstrassCurve.specializeElliptic`: for an elliptic Weierstrass curve $`W` over a
  commutative ring $`R`, the classifying homomorphism from
  $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]` to $`R` extending
  {forward}`WeierstrassCurve.specialize` of $`W`.

## Main results

* {forward}`WeierstrassCurve.Universal.polyToField_polynomial`: the Weierstrass polynomial vanishes
  in {forward (full := WeierstrassCurve.Universal.Field)}`Universal.Field` — the relation
  {forward (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring` is the quotient by.
* {forward}`WeierstrassCurve.Universal.equation_point`: $`(X,Y)` satisfies the affine Weierstrass
  equation of {forward (full := WeierstrassCurve.Universal.pointedCurve)}`pointedCurve` — the
  universal curve really is pointed.
* {forward}`WeierstrassCurve.map_specialize`: every Weierstrass curve is a specialization of the
  universal one.
* {forward}`WeierstrassCurve.specialize_map`,
  {forward}`WeierstrassCurve.Universal.specialize_curve`: specialization is natural in the base
  ring, and is the identity at the universal curve; so a homomorphism out of
  $`\mathbb{Z}[A_1, \cdots, A_6]` is determined by the curve it classifies
  ({forward}`WeierstrassCurve.Universal.map_curve_injective`).
* {forward}`WeierstrassCurve.specialize_Δ`,
  {forward (full := WeierstrassCurve.specialize_c₄)}`specialize_c₄`,
  {forward (full := WeierstrassCurve.specialize_c₆)}`specialize_c₆`:
  {forward (full := WeierstrassCurve.specialize)}`specialize` sends the discriminant and the
  invariants $`c_4`, $`c_6` of the universal curve to those of $`W`.
* {forward}`WeierstrassCurve.specialize_mk_smul`: the scaling $`(u, 0, 0, 0)` multiplies the
  coordinate $`a_i` by $`u^{-i}`, where $`i` is the weight
  {forward (full := WeierstrassCurve.coefficientWeight)}`coefficientWeight` of $`A_i`.
* {forward}`WeierstrassCurve.Universal.map_ringEval`: pushing the universal curve over
  {forward (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring` along
  {forward (full := WeierstrassCurve.Universal.ringEval)}`ringEval` returns $`W`, so one identity
  *over {forward (full := WeierstrassCurve.Universal.curveRing)}`curveRing`* is the same identity
  for every curve and every point on it. Note the restriction:
  {forward (full := WeierstrassCurve.Universal.ringEval)}`ringEval` maps out of
  {forward (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring`, so it transports identities
  over {forward (full := WeierstrassCurve.Universal.curveRing)}`curveRing`, not over
  {forward (full := WeierstrassCurve.Universal.pointedCurve)}`pointedCurve`, which lives over
  {forward (full := WeierstrassCurve.Universal.Field)}`Universal.Field`. An identity stated there
  needs its denominators cleared into
  {forward (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring` first.
* {forward}`WeierstrassCurve.Universal.map_polyToField`:
  {forward (full := WeierstrassCurve.Universal.curvePoly)}`curvePoly` pushed along
  {forward (full := WeierstrassCurve.Universal.polyToField)}`polyToField` is
  {forward (full := WeierstrassCurve.Universal.pointedCurve)}`pointedCurve`, so a Jacobian formula
  transported from {forward (full := WeierstrassCurve.Universal.Poly)}`Poly` lands on
  {forward (full := WeierstrassCurve.Universal.pointedCurve)}`pointedCurve` rather than on an
  unreduced base change.
* {forward}`WeierstrassCurve.map_specializeElliptic`: every elliptic Weierstrass curve is the base
  change of {forward (full := WeierstrassCurve.Universal.ellipticCurve)}`Universal.ellipticCurve`
  along its classifying homomorphism.
* {forward}`WeierstrassCurve.specializeElliptic_map_ellipticCurve`: a homomorphism out of
  {forward (full := WeierstrassCurve.Universal.EllipticRing)}`Universal.EllipticRing` is the
  classifying homomorphism of the curve it produces, so the classifying homomorphism is unique.
  {forward}`WeierstrassCurve.Universal.EllipticRing.ringHom_ext` is the extensionality behind it:
  the images of the five indeterminates determine the homomorphism.
* {forward}`WeierstrassCurve.specializeElliptic_map`: the classifying homomorphism is natural in the
  base ring.
* {forward}`WeierstrassCurve.exists_map_eq_of_isElliptic`: an elliptic Weierstrass curve over a
  commutative ring in {forward_lean}`Type u` is the base change of an elliptic Weierstrass curve
  over a Noetherian integral domain in {forward_lean}`Type u`.
* {forward}`WeierstrassCurve.exists_map_eq_and_map_eq_of_isElliptic`: the same holds for an elliptic
  Weierstrass curve together with a change of variables.

## Implementation notes

The cusp curve $`Y^2 = X^3` carries the rational point $`(1,1)`, with the nice property that
$`\psi_n(1,1) = n`. Specializing along it is therefore the cheap route to nonvanishing of the
universal $`\psi_n` for $`n \ne 0`, which shows that $`(X,Y)` is a point of infinite order on
{forward (full := WeierstrassCurve.Universal.pointedCurve)}`pointedCurve`. The
{forward_lean (ns := WeierstrassCurve.Universal.EllipticRing)}`CharZero Universal.Ring` instance is
the first use of that argument.

## Provenance

Ported from J. Xu's [LutzNagell/Universal.lean][Universal] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache 2.0, the main branch at
[1c1c7466][AINTLIB-1c1c746], [projects/NagellLutz/LutzNagell/Universal.lean][Universal]), whose
header credits the author as “Junyan Xu”. *Most* declarations here come from that file: the
{forward (full := WeierstrassCurve.Coeff)}`Coeff` index type and the bulk of the Universal namespace
({forward (full := WeierstrassCurve.Universal.curve)}`curve`,
{forward (full := WeierstrassCurve.Universal.Poly)}`Poly`, {name}`Ring`, {name}`Field`,
{forward (full := WeierstrassCurve.Universal.polyToField)}`polyToField`,
{forward (full := WeierstrassCurve.Universal.pointedCurve)}`pointedCurve`,
{forward (full := WeierstrassCurve.Universal.Affine.point)}`Affine.point`,
{forward (full := WeierstrassCurve.Universal.Jacobian.point)}`Jacobian.point`,
{forward (full := WeierstrassCurve.Universal.curvePoly)}`curvePoly` and
{forward (full := WeierstrassCurve.Universal.curveRing)}`curveRing` with their lemmas), and the
specialization API ({forward (full := WeierstrassCurve.specialize)}`specialize`,
{forward (full := WeierstrassCurve.Universal.polyEval)}`polyEval`,
{forward (full := WeierstrassCurve.Universal.ringEval)}`ringEval` with their compatibility lemmas).
{forward (full := WeierstrassCurve.Universal.map_polyToField)}`map_polyToField`,
{forward (full := WeierstrassCurve.coefficientWeight)}`coefficientWeight`,
{forward (full := WeierstrassCurve.specialize_c₄)}`specialize_c₄`,
{forward (full := WeierstrassCurve.specialize_c₆)}`specialize_c₆` and
{forward (full := WeierstrassCurve.specialize_mk_smul)}`specialize_mk_smul` are new; upstream that
identity is definitional. The
{forward_lean (ns := WeierstrassCurve.Universal.EllipticRing)}`CharZero Universal.Ring` instance
replaces the source's lemma that $`2 \ne 0` in
{forward (full := WeierstrassCurve.Universal.Poly)}`Poly` and its counterpart in
{forward (full := WeierstrassCurve.Universal.Field)}`Field`, and Mathlib derives
{forward_lean (ns := WeierstrassCurve.Universal.EllipticRing)}`CharZero Universal.Field` from it
through {name}`IsFractionRing.charZero`. The source's three opening lemmas, the injectivity of the
algebra map from the polynomial ring into the coordinate ring, the injectivity of the algebra map
from the base ring into the coordinate ring and the characterisation of equality of two affine
points given by coordinates, are not ported: the first two are
{name}`FaithfulSMul.algebraMap_injective` for Mathlib's {name}`FaithfulSMul` instances on the
coordinate ring, and the third is the {name}`Iff` form of the auto-generated
{name (full := WeierstrassCurve.Affine.Point.some.injEq)}`some.injEq`.

The section on the universal elliptic Weierstrass curve has a second source: the ModularCurves
project of AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache 2.0, commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], under
[projects/ModularCurves/ModularCurves/](https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves)).
Adapted from it are the source's atlas ring (here
{forward}`WeierstrassCurve.Universal.EllipticRing`) with its {name}`IsDomain` and
{name}`IsNoetherianRing` instances and the source's localised universal curve (here
{forward}`WeierstrassCurve.Universal.ellipticCurve`) with its
{name (full := WeierstrassCurve.IsElliptic)}`IsElliptic` instance
([Moduli/WeierstrassAtlas.lean][WeierstrassAtlas]), the source's classifying homomorphism (here
{forward}`WeierstrassCurve.specializeElliptic`) and the lemma that the localised curve maps to the
given curve along it ([EllipticCurve/WeierstrassAtlasBundle.lean][WeierstrassAtlasBundle]), the
compatibility of the classifying homomorphism with base change and the computation of the
classifying homomorphism of the localised universal curve
([EllipticCurve/AdditionBaseChange.lean][AdditionBaseChange]), and the source's lemma that a
homomorphism is the classifying homomorphism of the curve it produces
([Moduli/MellWeierstrass.lean][MellWeierstrass]). Those headers credit the author as
“Chris Birkbeck”, except that of [WeierstrassAtlasBundle.lean][WeierstrassAtlasBundle], which
credits “The AINTLIB Authors”.

The source builds these on a second universal curve, defined over {lean}`MvPolynomial (Fin 5) ℤ`,
with its own coefficient maps one for classifying and one for specialising. Here they are built on
this file's {forward (full := WeierstrassCurve.Universal.curve)}`Universal.curve` and
{forward (full := WeierstrassCurve.specialize)}`specialize`, so there is one universal curve and
{forward (full := WeierstrassCurve.specializeElliptic)}`specializeElliptic` extends
{forward (full := WeierstrassCurve.specialize)}`specialize`.
{forward (full := WeierstrassCurve.Universal.EllipticRing.ringHom_ext)}`EllipticRing.ringHom_ext` is
new: the source repeats {name}`IsLocalization.ringHom_ext` and {name}`MvPolynomial.ringHom_ext`
inside each proof.
{forward (full := WeierstrassCurve.specializeElliptic_map)}`specializeElliptic_map` and
{forward (full := WeierstrassCurve.specializeElliptic_ellipticCurve)}`specializeElliptic_ellipticCurve`
are corollaries of
{forward (full := WeierstrassCurve.specializeElliptic_map_ellipticCurve)}`specializeElliptic_map_ellipticCurve`
rather than separate computations, and
{forward (full := WeierstrassCurve.specializeElliptic_map)}`specializeElliptic_map` takes the
ellipticity of the base-changed curve ({name}`WeierstrassCurve.map`) from Mathlib's instance
instead of a second hypothesis. The Noetherian instance is not declared: instance search derives
it from Mathlib's instances once {forward (full := WeierstrassCurve.Coeff)}`Coeff` is a
{name}`Fintype`. The source's {name}`ULift`
copies in higher universes (the source's lifted atlas ring, the source's lifted localised curve and
the source's lifted classifying homomorphism, in
[EllipticCurve/AdditionBaseChange.lean](https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionBaseChange.lean))
are not ported as declarations. In their place,
{forward (full := WeierstrassCurve.exists_map_eq_of_isElliptic)}`exists_map_eq_of_isElliptic` states
only that such a ring, curve and homomorphism exist. It is adapted from those three, from the
{name}`IsDomain` instance on the source's lifted atlas ring and the lemma that the lifted curve maps
to the given curve along the lifted classifying homomorphism (same file), and from the
{name}`IsNoetherianRing` instance on the source's lifted atlas ring
([EllipticCurve/GroupLawAxioms.lean](https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/GroupLawAxioms.lean),
whose header credits “The AINTLIB Authors”).

[Universal]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/Universal.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[WeierstrassAtlas]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/Moduli/WeierstrassAtlas.lean
[WeierstrassAtlasBundle]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/WeierstrassAtlasBundle.lean
[AdditionBaseChange]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionBaseChange.lean
[MellWeierstrass]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/Moduli/MellWeierstrass.lean
-/

public section

noncomputable section

/-! ## The universal Weierstrass curve -/

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

/-- A type whose elements represent the five coefficients {name}`a₁`, {name}`a₂`, {name}`a₃`,
{name}`a₄` and {name}`a₆` of the Weierstrass polynomial. It indexes the variables of
$`\operatorname{MvPolynomial}(\operatorname{Coeff}, \mathbb{Z}) = \mathbb{Z}[A_1,\cdots,A_6]`, the
ring the universal curve is defined over. There is no $`A_5` — the subscripts are weights, not
positions — and the constructors are uppercase as names of indeterminates: {forward}`specialize`
sends {forward (full := WeierstrassCurve.Coeff.A₁)}`A₁` to {name}`WeierstrassCurve.a₁` of $`W`. -/
inductive Coeff : Type | A₁ : Coeff | A₂ : Coeff | A₃ : Coeff | A₄ : Coeff | A₆ : Coeff

-- `deriving Fintype` fails on this enumeration, so the instance comes from `derive_fintype%`.
/-- The five coefficient indices form a finite type, so $`\mathbb{Z}[A_1,\cdots,A_6]` and its
localisations are Noetherian rings. -/
instance : Fintype Coeff := derive_fintype% _

/-- The weight of a coefficient of a Weierstrass curve: $`a_i` has weight $`i`, so that {name}`a₁`,
{name}`a₂`, {name}`a₃`, {name}`a₄`, {name}`a₆` have weights $`1`, $`2`, $`3`, $`4`, $`6`. The
scaling $`(x, y) \mapsto (u^2x, u^3y)` divides $`a_i` by $`u^i`, and the invariants {name}`c₄`,
{name}`c₆`, {name}`Δ` are weighted homogeneous of weights $`4`, $`6`, $`12` for these weights. -/
def coefficientWeight : Coeff → ℕ
  | .A₁ => 1
  | .A₂ => 2
  | .A₃ => 3
  | .A₄ => 4
  | .A₆ => 6

@[simp] lemma coefficientWeight_A₁ : coefficientWeight .A₁ = 1 := (rfl)

@[simp] lemma coefficientWeight_A₂ : coefficientWeight .A₂ = 2 := (rfl)

@[simp] lemma coefficientWeight_A₃ : coefficientWeight .A₃ = 3 := (rfl)

@[simp] lemma coefficientWeight_A₄ : coefficientWeight .A₄ = 4 := (rfl)

@[simp] lemma coefficientWeight_A₆ : coefficientWeight .A₆ = 6 := (rfl)

namespace Universal

open Coeff

open MvPolynomial (X) in
/-- The universal Weierstrass curve: the curve over $`\mathbb{Z}[A_1,\cdots,A_6] =`
{lean}`MvPolynomial Coeff ℤ` (the *universal polynomial ring* for Weierstrass curves) whose five
coefficients are the five indeterminates. Every Weierstrass curve is one of its specializations
({forward}`map_specialize`); its base changes are {forward}`curvePoly`, {forward}`curveRing` and
{forward}`pointedCurve`. -/
def curve : Affine (MvPolynomial Coeff ℤ) :=
  { a₁ := X A₁, a₂ := X A₂, a₃ := X A₃, a₄ := X A₄, a₆ := X A₆ }

open MvPolynomial (X) in
/-- The {name}`a₁` coefficient of the universal curve is the indeterminate {name}`A₁`, and likewise
for {name}`A₂` through {name}`A₆`. The definition body is unexposed, so these are how a consumer
normalises a coefficient of {name}`curve` inside a polynomial identity. -/
@[simp] lemma curve_a₁ : curve.a₁ = X A₁ := (rfl)
open MvPolynomial (X) in
/-- The {name}`a₂` coefficient of the universal curve is the indeterminate {name}`A₂`. -/
@[simp] lemma curve_a₂ : curve.a₂ = X A₂ := (rfl)
open MvPolynomial (X) in
/-- The {name}`a₃` coefficient of the universal curve is the indeterminate {name}`A₃`. -/
@[simp] lemma curve_a₃ : curve.a₃ = X A₃ := (rfl)
open MvPolynomial (X) in
/-- The {name}`a₄` coefficient of the universal curve is the indeterminate {name}`A₄`. -/
@[simp] lemma curve_a₄ : curve.a₄ = X A₄ := (rfl)
open MvPolynomial (X) in
/-- The {name}`a₆` coefficient of the universal curve is the indeterminate {name}`A₆`. -/
@[simp] lemma curve_a₆ : curve.a₆ = X A₆ := (rfl)

/-- The discriminant of the universal Weierstrass curve is a nonzero polynomial in
$`\mathbb{Z}[A_1,\cdots,A_6]`, i.e. a Weierstrass equation is not singular _identically_ in its
coefficients. Transported along the injective {name}`algebraMap` into {forward}`Universal.Field`,
this is what makes {forward}`pointedCurve` elliptic over {forward}`Universal.Field`. -/
lemma curve_Δ_ne_zero : curve.Δ ≠ 0 :=
  -- specialize `A₆ ↦ 1` and the rest to `0`: the curve `Y² = X³ + 1`, whose `Δ` is `-432`
  ne_of_apply_ne (MvPolynomial.eval (Coeff.rec 0 0 0 0 1)) <| by simp [Δ, b₂, b₄, b₆, b₈, curve]

/-- The polynomial ring $`\mathbb{Z}[A_1,A_2,A_3,A_4,A_6,X,Y]`: two variables adjoined to the
universal polynomial ring $`\mathbb{Z}[A_1,\cdots,A_6]`, in Mathlib's iterated form $`R[X][Y]`, so
$`Y` is the outer variable. The Weierstrass polynomial {lean}`curve.polynomial` lives here;
{forward}`Universal.Ring` is the quotient by it. -/
abbrev Poly : Type := (MvPolynomial Coeff ℤ)[X][Y]
/-- The universal ring for *pointed* Weierstrass curves:
$`\mathbb{Z}[A_1,\cdots,A_6,X,Y]/\langle P\rangle`, for $`P` the Weierstrass polynomial. A
Weierstrass curve over $`R` together with an affine point on it determines a ring homomorphism out
of it — {forward}`ringEval` — and determines it uniquely, since the coefficients and the two
coordinates generate (Mathlib's {name}`AdjoinRoot.ringHom_ext`, through which {tactic}`ext` reduces
to them). Being an {lit}`abbrev` for {lean}`curve.CoordinateRing`, it inherits Mathlib's
{name}`Affine.CoordinateRing` API. -/
protected abbrev Ring : Type := curve.CoordinateRing
/-- The field of fractions of the universal ring {name}`Universal.Ring`, over which
{forward}`pointedCurve` is defined. -/
protected abbrev Field : Type := FractionRing Universal.Ring

/-- The ring homomorphism from $`\mathbb{Z}[A_1,\cdots,A_6,X,Y]` to {name}`Universal.Field`: reduce
modulo the Weierstrass polynomial, then include the universal ring into its fraction field. Every
statement about {forward}`pointedCurve` is ultimately about the images of $`X` and $`Y` under this
map. -/
def polyToField : Poly →+* Universal.Field :=
  (algebraMap Universal.Ring _).comp <| AdjoinRoot.mk _

/-- {name}`polyToField` is reduction modulo the Weierstrass polynomial followed by the inclusion
into the fraction field. -/
@[simp]
lemma polyToField_apply (p : Poly) :
    polyToField p = algebraMap Universal.Ring _ (AdjoinRoot.mk _ p) := (rfl)

/-- *The Weierstrass polynomial vanishes in {name}`Universal.Field`.* It is exactly the element
{name}`Universal.Ring` quotients out, so {name}`polyToField` kills it — which is how an identity
over {forward}`pointedCurve` discards the multiples of {lean}`curve.polynomial` that clearing
denominators throws up. -/
-- Not `@[simp]`, unlike upstream: `polyToField_apply` is `@[simp]` here, so `simp` already reaches
-- `0` on its own and a full-library `lint-env` run rejects the tag as a simpNF duplicate.
lemma polyToField_polynomial : polyToField curve.polynomial = 0 := by
  rw [polyToField_apply, AdjoinRoot.mk_self, map_zero]

/-- The structure map of {name}`Universal.Field` over the coefficient ring factors through
{name}`Poly`: the coefficients $`A_1,\cdots,A_6` reach {name}`Universal.Field` by the same route as
$`X` and $`Y` do. Rewriting with this turns a statement about {name}`algebraMap` into one about
{name}`polyToField`. -/
lemma algebraMap_field_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Universal.Field = polyToField.comp (algebraMap _ _) := (rfl)

/-- The {name}`Universal.Ring` counterpart of {name}`algebraMap_field_eq_comp`: the structure map
from the coefficient ring is the inclusion of $`\mathbb{Z}[A_1,\cdots,A_6]` into {name}`Poly`
followed by the quotient map. -/
lemma algebraMap_ring_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Universal.Ring = (AdjoinRoot.mk _).comp (algebraMap _ _) :=
  (rfl)

/-- The generic pointed Weierstrass curve: the universal curve base-changed to
{name}`Universal.Field`, over which it is an elliptic curve (instance below) carrying the
distinguished point $`(X, Y)` ({forward}`equation_point`, packaged as {forward}`Affine.point`).
Pointed curves are classified by {name}`Universal.Ring` ({forward}`ringEval`): an identity over
{name}`pointedCurve` reaches other curves once its denominators are cleared into
{name}`Universal.Ring`. It is the third of the base changes {forward}`curvePoly`,
{forward}`curveRing`, {name}`pointedCurve`. -/
abbrev pointedCurve : WeierstrassCurve Universal.Field := baseChange curve Universal.Field

/-- The discriminant of {name}`pointedCurve` is the image of {lean}`curve.Δ`. Rewrite with this in
place of Mathlib's {name}`map_Δ`, which {tactic}`simp` and {tactic}`rw` do not apply to
{lean}`pointedCurve.Δ` on their own, since neither unfolds {name}`baseChange`. -/
@[simp]
lemma pointedCurve_Δ : pointedCurve.Δ = algebraMap _ Universal.Field curve.Δ :=
  map_Δ curve (algebraMap _ Universal.Field)

/-- {name}`pointedCurve` is an elliptic curve: its discriminant is a unit, because {name}`Δ` of the
universal curve is a nonzero polynomial and the coefficient ring embeds in {name}`Universal.Field`.
-/
instance : pointedCurve.IsElliptic where
  isUnit := by
    rw [pointedCurve_Δ]
    exact ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr curve_Δ_ne_zero).isUnit

open Polynomial in
/-- The pair $`(X, Y)` — the images of the two adjoined variables in {name}`Universal.Field` —
satisfies the affine Weierstrass equation of {name}`pointedCurve`. This is what makes
{name}`pointedCurve` _pointed_; {forward}`Affine.point` packages it as an element of the point
group. -/
lemma equation_point : pointedCurve.toAffine.Equation (polyToField (C X)) (polyToField Y) := by
  -- Two steps at once, and neither is a rewrite: unfold `Equation` to its defining
  -- `evalEval _ _ polynomial = 0` (Mathlib's `equation_iff'` expands to the coefficient form
  -- instead, which is not what the argument below needs), and present `pointedCurve` as
  -- `curve.map (algebraMap _ _)` so that `Affine.map_polynomial` applies. The two curves are
  -- definitionally equal — `pointedCurve` is `baseChange curve Universal.Field` — so `change`
  -- is the step, not a `rw`.
  change evalEval (polyToField (C X)) (polyToField Y)
    ((curve.map (algebraMap _ Universal.Field)).toAffine.polynomial) = 0
  have h : (evalEvalRingHom (polyToField (C X)) (polyToField Y)).comp
      (mapRingHom <| mapRingHom (algebraMap _ Universal.Field)) = polyToField := by
    ext <;> simp [polyToField, algebraMap_field_eq_comp, single_eq_monomial]
  have : ∀ p, evalEval (polyToField (C X)) (polyToField Y)
      (p.map (mapRingHom (algebraMap _ Universal.Field))) = polyToField p :=
    fun p ↦ congr($h p)
  -- The Weierstrass polynomial vanishes at `(X, Y)`: it is exactly what was quotiented out.
  rw [Affine.map_polynomial, this, polyToField_polynomial]

/-- The distinguished point $`(X, Y)` on {name}`pointedCurve`. -/
def Affine.point : (curve.baseChange Universal.Field).toAffine.Point :=
  .mk equation_point

/-- The affine distinguished point is {name}`equation_point` packaged as a point of the group. The
definition body is not exposed, so this equation lemma is how a consumer recovers it. -/
@[simp]
theorem Affine.point_def : Affine.point = .mk equation_point := (rfl)

/-- The distinguished point $`(X, Y)` on {name}`pointedCurve`, in Jacobian coordinates. -/
def Jacobian.point : Jacobian.Point (curve.baseChange Universal.Field) :=
  Jacobian.Point.fromAffine Affine.point

/-- The Jacobian distinguished point is the affine one, moved along
{name (full := WeierstrassCurve.Jacobian.Point.fromAffine)}`fromAffine`. -/
@[simp]
theorem Jacobian.point_def : Jacobian.point = Jacobian.Point.fromAffine Affine.point := (rfl)

open Polynomial (CC)

/-- The {name}`a₁` coefficient of {name}`pointedCurve` is the image of the indeterminate {name}`A₁`
in {name}`Universal.Field`, read through {name}`polyToField`; likewise {forward}`pointedCurve_a₂`
through {forward}`pointedCurve_a₆`. -/
-- None of the five is `@[simp]`: `simp` already rewrites `pointedCurve.a₁` to
-- `algebraMap _ _ curve.a₁` with Mathlib's `WeierstrassCurve.Affine.baseChange_a₁`, so these
-- left-hand sides are not in simp normal form.
lemma pointedCurve_a₁ : pointedCurve.a₁ = polyToField (CC curve.a₁) := (rfl)
/-- The {name}`a₂` coefficient of {name}`pointedCurve` is the image of the indeterminate {name}`A₂`.
-/
lemma pointedCurve_a₂ : pointedCurve.a₂ = polyToField (CC curve.a₂) := (rfl)
/-- The {name}`a₃` coefficient of {name}`pointedCurve` is the image of the indeterminate {name}`A₃`.
-/
lemma pointedCurve_a₃ : pointedCurve.a₃ = polyToField (CC curve.a₃) := (rfl)
/-- The {name}`a₄` coefficient of {name}`pointedCurve` is the image of the indeterminate {name}`A₄`.
-/
lemma pointedCurve_a₄ : pointedCurve.a₄ = polyToField (CC curve.a₄) := (rfl)
/-- The {name}`a₆` coefficient of {name}`pointedCurve` is the image of the indeterminate {name}`A₆`.
-/
lemma pointedCurve_a₆ : pointedCurve.a₆ = polyToField (CC curve.a₆) := (rfl)

/-- The base change of the universal curve from $`\mathbb{Z}[A_1,\cdots,A_6]` to
$`\mathbb{Z}[A_1,\cdots,A_6,X,Y]`. -/
abbrev curvePoly : WeierstrassCurve Poly := curve.baseChange Poly
/-- The base change of the universal curve from $`\mathbb{Z}[A_1,\cdots,A_6]` to
$`\mathbb{Z}[A_1,\cdots,A_6,X,Y]/\langle P\rangle` (the universal ring), where $`P` is the
Weierstrass polynomial. -/
abbrev curveRing : WeierstrassCurve Universal.Ring := curve.baseChange Universal.Ring

/-- Pushing {name}`curvePoly` along {name}`polyToField` gives {name}`pointedCurve`: the base change
of the universal curve to $`\mathbb{Z}[A_1,\cdots,A_6,X,Y]` and its base change to
{name}`Universal.Field` agree along {name}`polyToField`.

The *curve-dependent* Jacobian transports state their left-hand side over
{name}`WeierstrassCurve.map` of $`W` along $`f`, so pushing one from {name}`Poly` to
{name}`Universal.Field` produces {lean}`curvePoly.map polyToField` and needs this lemma to land on
{name}`pointedCurve`: {name (full := WeierstrassCurve.Jacobian.map_dblZ)}`map_dblZ`,
{name (full := WeierstrassCurve.Jacobian.map_dblXYZ)}`map_dblXYZ`,
{name (full := WeierstrassCurve.Jacobian.map_addX)}`map_addX`,
{name (full := WeierstrassCurve.Jacobian.map_addY)}`map_addY`,
{name (full := WeierstrassCurve.Jacobian.map_addXYZ)}`map_addXYZ`.
{name (full := WeierstrassCurve.Jacobian.map_addZ)}`map_addZ` is *not* among them —
{name (full := WeierstrassCurve.Jacobian.addZ)}`addZ` takes no curve argument, so its transport is
curve-free. -/
-- Upstream this identity is `rfl` and is never named. It has to be named here — not because it
-- fails to be definitional in this file, where `algebraMap_field_eq_comp` is itself proved
-- `(rfl)`, but because `polyToField`'s body is unexposed, so no consumer outside this file can
-- compare the two coefficient families by unfolding. The proof is `congrArg` of that equation.
@[simp] lemma map_polyToField : curvePoly.map polyToField = pointedCurve :=
  (congrArg (WeierstrassCurve.map curve) algebraMap_field_eq_comp).symm

end Universal

open Universal
variable {R} [CommRing R] (W : WeierstrassCurve R)

/-- The specialization homomorphism from $`\mathbb{Z}[A_1, \cdots, A_6]`
to the ring of definition of the Weierstrass curve. -/
def specialize : MvPolynomial Coeff ℤ →+* R :=
  (MvPolynomial.aeval <| Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆).toRingHom

open MvPolynomial (X) in
/-- {name}`specialize` sends each indeterminate to the corresponding coefficient of {lean}`W`. With
{name}`curve_a₁`‥{name}`curve_a₆` this normalises coefficient evaluation inside a polynomial
identity, without unfolding either definition. -/
@[simp]
lemma specialize_X (i : Coeff) :
    W.specialize (X i) = Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆ i := by
  simp [specialize]

/-- Every Weierstrass curve is a specialization of the universal Weierstrass curve. -/
@[simp]
lemma map_specialize : Universal.curve.map W.specialize = W := by ext <;> simp

open MvPolynomial in
/-- Specialization commutes with base change: specializing at {lean}`W.map φ` is specializing at
{lean}`W` and then applying {lean}`φ`. -/
@[simp]
lemma specialize_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (W.map φ).specialize = φ.comp W.specialize :=
  ringHom_ext (fun n ↦ by rw [eq_intCast C, map_intCast, map_intCast]) fun i ↦ by cases i <;> simp

/-- Specialization commutes with base change to an {lean}`R`-algebra {lean}`A`: specializing at
{lean}`W.baseChange A` is specializing at {lean}`W` and then applying {lean}`algebraMap R A`. -/
@[simp]
lemma specialize_baseChange (A : Type*) [CommRing A] [Algebra R A] (p : MvPolynomial Coeff ℤ) :
    (W.baseChange A).specialize p = algebraMap R A (W.specialize p) := by
  rw [baseChange, specialize_map, RingHom.comp_apply]

open MvPolynomial in
/-- Specializing at the universal curve itself is the identity. -/
@[simp]
lemma Universal.specialize_curve : Universal.curve.specialize = RingHom.id _ :=
  ringHom_ext (fun n ↦ by rw [eq_intCast C, map_intCast, map_intCast]) fun i ↦ by cases i <;> simp

/-- A homomorphism out of $`\mathbb{Z}[A_1, \cdots, A_6]` is determined by the Weierstrass curve it
classifies: the specialization at that curve. -/
lemma Universal.map_curve_injective :
    Function.Injective fun f : MvPolynomial Coeff ℤ →+* R ↦
      WeierstrassCurve.map Universal.curve f :=
  fun f g h ↦ by simpa using congrArg specialize h

/-- {name}`specialize` sends the discriminant of the universal curve to the discriminant of
{lean}`W`. -/
@[simp]
lemma specialize_Δ : W.specialize Universal.curve.Δ = W.Δ := by
  simp only [← map_Δ, map_specialize]

/-- {name}`specialize` sends the invariant {name}`c₄` of the universal curve to the invariant
{name}`c₄` of {lean}`W`. -/
@[simp]
lemma specialize_c₄ : W.specialize Universal.curve.c₄ = W.c₄ := by
  simp only [← map_c₄, map_specialize]

/-- {name}`specialize` sends the invariant {name}`c₆` of the universal curve to the invariant
{name}`c₆` of {lean}`W`. -/
@[simp]
lemma specialize_c₆ : W.specialize Universal.curve.c₆ = W.c₆ := by
  simp only [← map_c₆, map_specialize]

open MvPolynomial in
/-- The scaling $`(x, y) \mapsto (u^2x, u^3y)`, the change of variables $`(u, 0, 0, 0)`, multiplies
the coordinate $`a_i` by $`u^{-i}`. -/
theorem specialize_mk_smul (u : Rˣ) (f : MvPolynomial Coeff ℤ) :
    ((⟨u, 0, 0, 0⟩ : VariableChange R) • W).specialize f =
      aeval (fun i ↦ ↑u⁻¹ ^ coefficientWeight i * W.specialize (X i)) f := by
  refine congrFun (congrArg DFunLike.coe (ringHom_ext (fun n ↦ ?_) fun i ↦ ?_)) f
  · rw [eq_intCast C, map_intCast, map_intCast]
  · cases i <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]

namespace Universal

variable (x y : R)

open Polynomial (eval₂RingHom) in
/-- A point in the affine plane over {lean}`R` induces an evaluation homomorphism
from $`\mathbb{Z}[A_1, \cdots, A_6, X, Y]` to {lean}`R`. -/
def polyEval : Poly →+* R := eval₂RingHom (eval₂RingHom W.specialize x) y

open Polynomial in
/-- {name}`polyEval` computes in the expected order: substitute {lean}`W`'s coefficients for the
indeterminates $`A_1,\cdots,A_6`, then evaluate the resulting bivariate polynomial at $`(x, y)`. -/
@[simp]
lemma polyEval_apply (p : Poly) :
    polyEval W x y p = (p.map <| mapRingHom W.specialize).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _

variable {W x y} (eqn : Affine.Equation W x y)

open Polynomial in
/-- A point on a Weierstrass curve over {lean}`R` induces a specialization homomorphism
from the universal ring to {lean}`R`. -/
def ringEval : Universal.Ring →+* R :=
  AdjoinRoot.lift (eval₂RingHom W.specialize x) y <| by
    simp_rw [← coe_eval₂RingHom, eval₂RingHom_eval₂RingHom, RingHom.comp_apply, coe_mapRingHom]
    rwa [← Affine.map_polynomial, map_specialize]

/-- {name}`ringEval` is {name}`polyEval` read on the quotient: evaluating a representative {lean}`p`
gives the same answer as evaluating {lean}`p` in {name}`Poly`. The pointwise form of
{forward}`ringEval_comp_mk`. -/
@[simp]
lemma ringEval_mk (p : Poly) : ringEval eqn (AdjoinRoot.mk _ p) = polyEval W x y p :=
  AdjoinRoot.lift_mk _ p

/-- The homomorphism-level form of {name}`ringEval_mk`: {lean}`ringEval eqn` is the factorisation of
{lean}`polyEval W x y` through the quotient by the Weierstrass polynomial. Use this shape when
composing ring maps and {name}`ringEval_mk` when rewriting underneath an application. -/
@[simp]
lemma ringEval_comp_mk : (ringEval eqn).comp (AdjoinRoot.mk _) = polyEval W x y :=
  RingHom.ext (ringEval_mk eqn)

/-- {name}`ringEval` sends the distinguished $`X` to the abscissa of the point. Together with
{forward}`ringEval_root` this is the coordinate-level content of the universal property: the pair
$`(X, Y)` of {name}`Universal.Ring` goes to the chosen point $`(x, y)` of {lean}`W`. -/
@[simp]
lemma ringEval_of_X : ringEval eqn (AdjoinRoot.of _ Polynomial.X) = x := by
  rw [← AdjoinRoot.mk_C, ringEval_mk, polyEval_apply]
  simp [Polynomial.evalEval]

/-- {name}`ringEval` sends the distinguished $`Y` to the ordinate of the point. -/
@[simp]
lemma ringEval_root : ringEval eqn (AdjoinRoot.root _) = y := by
  rw [← AdjoinRoot.mk_X, ringEval_mk, polyEval_apply]
  simp [Polynomial.evalEval]

/-- Restricted to the coefficient ring, {lean}`polyEval W x y` is just {lean}`W.specialize`:
evaluating at a point does not disturb the substitution of {lean}`W`'s coefficients. -/
@[simp]
lemma polyEval_comp_eq_specialize : (polyEval W x y).comp (algebraMap _ _) = W.specialize := by
  ext <;> simp [polyEval, Polynomial.single_eq_monomial]

/-- The {name}`Universal.Ring` counterpart of {name}`polyEval_comp_eq_specialize`:
{lean}`ringEval eqn` also restricts to {lean}`W.specialize` on the coefficient ring. This is the
compatibility that makes {forward}`map_ringEval`, and with it every specialization argument, go
through. -/
@[simp]
lemma ringEval_comp_eq_specialize : (ringEval eqn).comp (algebraMap _ _) = W.specialize := by
  rw [algebraMap_ring_eq_comp, ← RingHom.comp_assoc, ringEval_comp_mk, polyEval_comp_eq_specialize]

/-- The universal ring has characteristic zero: specializing to the cusp curve at $`(1, 1)` retracts
it onto $`\mathbb{Z}`. This is the first use of that specialization argument, and it is what gives
{lean}`(2 : Universal.Ring) ≠ 0` — needed by the halving steps of the group law and of the
division-polynomial recursion. -/
instance : CharZero Universal.Ring :=
  RingHom.charZero (ringEval (equation_cusp_one_one ℤ))

/-- Specialization is compatible with base change: pushing the universal curve over
{name}`Universal.Ring` along {lean}`ringEval eqn` returns {lean}`W` itself. This is the mechanism
the whole file exists for — an identity proved once for {name}`curveRing` and its distinguished
point becomes the same identity for every Weierstrass curve {lean}`W` and every point $`(x, y)` on
it. -/
@[simp]
lemma map_ringEval : curveRing.map (ringEval eqn) = W := by
  simp only [baseChange, map_map, ringEval_comp_eq_specialize, map_specialize]

end Universal

/-! ## The universal elliptic Weierstrass curve over $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]` -/

namespace Universal

/-- The universal ring for *elliptic* Weierstrass curves:
$`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]`, the universal polynomial ring
$`\mathbb{Z}[A_1,\cdots,A_6]` localised away from the discriminant of the universal curve. Being an
{lit}`abbrev` for {lean}`Localization.Away curve.Δ`, it inherits Mathlib's localisation API, and
with it the Noetherian instance. -/
abbrev EllipticRing : Type := Localization.Away curve.Δ

/-- $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]` is an integral domain, since the universal
discriminant is nonzero ({name}`curve_Δ_ne_zero`). -/
instance : IsDomain EllipticRing := Localization.Away.isDomain curve_Δ_ne_zero

/-- The universal *elliptic* Weierstrass curve: the universal curve base-changed to
$`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]`, over which its discriminant ({forward}`ellipticCurve_Δ`)
is a unit. Every elliptic Weierstrass curve is its base change along exactly one ring homomorphism
({forward}`map_specializeElliptic`, {forward}`specializeElliptic_map_ellipticCurve`). -/
abbrev ellipticCurve : WeierstrassCurve EllipticRing := curve.baseChange EllipticRing

/-- The discriminant of {name}`ellipticCurve` is the image of {lean}`curve.Δ` in
$`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]`. Rewrite with this in place of Mathlib's {name}`map_Δ`,
which {tactic}`simp` and {tactic}`rw` do not apply to {lean}`ellipticCurve.Δ` on their own, since
neither unfolds {name}`baseChange`. -/
@[simp]
lemma ellipticCurve_Δ : ellipticCurve.Δ = algebraMap _ EllipticRing curve.Δ := by
  simp only [baseChange, map_Δ]

/-- The universal elliptic Weierstrass curve is an elliptic curve: its discriminant is the image of
{lean}`curve.Δ` in the localisation away from {lean}`curve.Δ`, hence a unit. -/
instance : ellipticCurve.IsElliptic where
  isUnit := ellipticCurve_Δ ▸ IsLocalization.Away.algebraMap_isUnit _

open MvPolynomial (X) in
/-- *Extensionality for homomorphisms out of $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]`.* Two ring
homomorphisms out of {name}`Universal.EllipticRing` are equal as soon as they agree on the images of
the five indeterminates $`A_1,\cdots,A_6` — the coefficients of {name}`ellipticCurve`. So a
homomorphism out of {name}`Universal.EllipticRing` is determined by the Weierstrass curve it
produces from {name}`ellipticCurve`. -/
-- `high`, as for Mathlib's `Localization.algHom_ext`, so that `ext` tries this lemma before the
-- other extensionality lemmas for ring homomorphisms, such as `RingHom.ext`, which compares the two
-- homomorphisms on every element.
@[ext high]
lemma EllipticRing.ringHom_ext {S : Type*} [Semiring S] {f g : EllipticRing →+* S}
    (h : ∀ i, f (algebraMap (MvPolynomial Coeff ℤ) EllipticRing (X i)) =
      g (algebraMap (MvPolynomial Coeff ℤ) EllipticRing (X i))) : f = g :=
  IsLocalization.ringHom_ext (.powers curve.Δ) <|
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i ↦ by
      simpa only [RingHom.comp_apply] using h i

/-- The coefficient ring $`\mathbb{Z}[A_1,\cdots,A_6]` embeds in
$`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]`, since the universal discriminant is a nonzero element of
an integral domain. -/
lemma algebraMap_ellipticRing_injective :
    Function.Injective (algebraMap (MvPolynomial Coeff ℤ) EllipticRing) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors curve_Δ_ne_zero)

end Universal

section SpecializeElliptic

variable [W.IsElliptic]

/-- The *classifying homomorphism* of an elliptic Weierstrass curve {lean}`W` over {lean}`R`: the
ring homomorphism from $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]` to $`R` extending
{lean}`W.specialize`, which substitutes the coefficients of {lean}`W` for the indeterminates
({forward}`specializeElliptic_comp_algebraMap`). The universal elliptic Weierstrass curve maps to
{lean}`W` along it ({forward}`map_specializeElliptic`), and it is the only homomorphism with that
property ({forward}`specializeElliptic_map_ellipticCurve`). -/
def specializeElliptic : Universal.EllipticRing →+* R :=
  IsLocalization.Away.lift Universal.curve.Δ (g := W.specialize) <| by
    simpa only [specialize_Δ] using W.isUnit_Δ

/-- Restricted to the coefficient ring $`\mathbb{Z}[A_1,\cdots,A_6]`, the classifying homomorphism
of {lean}`W` is {lean}`W.specialize`. Use this shape when composing ring maps and
{forward}`specializeElliptic_algebraMap` when rewriting underneath an application. -/
@[simp]
lemma specializeElliptic_comp_algebraMap :
    W.specializeElliptic.comp (algebraMap _ _) = W.specialize :=
  IsLocalization.Away.lift_comp ..

/-- The classifying homomorphism of {lean}`W` sends the image of a polynomial {lean}`p` in the
coefficients to {lean}`W.specialize p`; with {name}`specialize_X`, it sends the image of each
indeterminate to the corresponding coefficient of {lean}`W`. The pointwise form of
{name}`specializeElliptic_comp_algebraMap`. -/
@[simp]
lemma specializeElliptic_algebraMap (p : MvPolynomial Coeff ℤ) :
    W.specializeElliptic (algebraMap _ _ p) = W.specialize p :=
  IsLocalization.Away.lift_eq ..

/-- The classifying homomorphism of {lean}`W` sends the inverse $`\Delta^{-1}` of the universal
discriminant in $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]` to the inverse of the discriminant of
{lean}`W`. -/
@[simp]
theorem specializeElliptic_invSelf :
    W.specializeElliptic (IsLocalization.Away.invSelf Universal.curve.Δ) = ↑W.Δ'⁻¹ := by
  have h := congrArg W.specializeElliptic
    (IsLocalization.Away.mul_invSelf (S := Universal.EllipticRing) Universal.curve.Δ)
  rw [map_mul, specializeElliptic_algebraMap, specialize_Δ, ← coe_Δ', map_one] at h
  exact (Units.inv_eq_of_mul_eq_one_right h).symm

/-- Every elliptic Weierstrass curve is the base change of the universal elliptic Weierstrass curve
along its classifying homomorphism. An identity that is compatible with base change, proved once for
{name}`Universal.ellipticCurve` over the integral domain {name}`Universal.EllipticRing`, thereby
holds for every elliptic Weierstrass curve over every commutative ring. See {name}`map_specialize`
for Weierstrass curves that need not be elliptic. -/
@[simp]
lemma map_specializeElliptic : Universal.ellipticCurve.map W.specializeElliptic = W := by
  simp only [baseChange, map_map, specializeElliptic_comp_algebraMap, map_specialize]

/-- A ring homomorphism {lean}`f` out of $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]` is the
classifying homomorphism of the Weierstrass curve {lean}`ellipticCurve.map f` it produces. With
{name}`map_specializeElliptic`, this makes
{lean}`fun (f : Universal.EllipticRing →+* R) ↦ ellipticCurve.map f` and
{lean}`fun (W : WeierstrassCurve R) [W.IsElliptic] ↦ W.specializeElliptic` mutually inverse: ring
homomorphisms from $`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]` to $`R` correspond exactly to elliptic
Weierstrass curves over {lean}`R`. -/
@[simp]
lemma specializeElliptic_map_ellipticCurve (f : Universal.EllipticRing →+* R) :
    (Universal.ellipticCurve.map f).specializeElliptic = f := by
  ext i
  cases i <;> simp

/-- The classifying homomorphism is natural in the base ring: the classifying homomorphism of the
base change {lean}`W.map f` is that of {lean}`W` followed by {lean}`f`. -/
-- Not `@[simp]`: with this lemma in the simp set, `simp` proves
-- `specializeElliptic_map_ellipticCurve` from it and `specializeElliptic_ellipticCurve`, and
-- `simpNF` then rejects the tag on that lemma as a duplicate. Tagging this lemma instead of that
-- one passes `simpNF`, but `simp` then rewrites `(W.map f).specializeElliptic` first and
-- `map_specializeElliptic` no longer applies to `ellipticCurve.map (W.map f).specializeElliptic`.
lemma specializeElliptic_map {S : Type*} [CommRing S] (f : R →+* S) :
    (W.map f).specializeElliptic = f.comp W.specializeElliptic := by
  simpa only [← map_map, map_specializeElliptic] using
    specializeElliptic_map_ellipticCurve (f.comp W.specializeElliptic)

/-- The universal elliptic Weierstrass curve is classified by the identity homomorphism of
$`\mathbb{Z}[A_1,\cdots,A_6][\Delta^{-1}]`. -/
@[simp]
lemma specializeElliptic_ellipticCurve :
    Universal.ellipticCurve.specializeElliptic = RingHom.id _ := by
  simpa only [map_id] using specializeElliptic_map_ellipticCurve (RingHom.id Universal.EllipticRing)

end SpecializeElliptic

section Universe

universe u

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]

/-- Every elliptic Weierstrass curve {lean}`W` over a commutative ring {lean}`R` in {lean}`Type u`
is the base change $`W_0` mapped along $`f` of an elliptic Weierstrass curve $`W_0` over a
Noetherian integral domain $`R_0` in the same universe {lean}`Type u`, along a ring homomorphism
$`f` from $`R_0` to $`R`. Compare {name}`map_specializeElliptic`, whose base ring
{name}`Universal.EllipticRing` is a Noetherian integral domain in {lean}`Type`. -/
theorem exists_map_eq_of_isElliptic :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsDomain R₀) (_ : IsNoetherianRing R₀)
      (W₀ : WeierstrassCurve R₀) (_ : W₀.IsElliptic) (f : R₀ →+* R), W₀.map f = W :=
  -- the copy `ULift.{u} Universal.EllipticRing` of the universal ring in `Type u`
  ⟨ULift.{u} Universal.EllipticRing, inferInstance,
    ULift.ringEquiv.toMulEquiv.isDomain Universal.EllipticRing,
    inferInstance,
    Universal.ellipticCurve.map ULift.ringEquiv.symm.toRingHom, inferInstance,
    W.specializeElliptic.comp ULift.ringEquiv.toRingHom, by
      rw [map_map, RingHom.comp_assoc, RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id,
        map_specializeElliptic]⟩

variable (C : VariableChange R)

/-- Every pair of an elliptic Weierstrass curve {lean}`W` and a change of variables {lean}`C` over a
commutative ring {lean}`R` in {lean}`Type u` is the base change $`(W_1, C_1)` mapped along $`g` of
such a pair over a Noetherian integral domain $`R_1` in the same universe {lean}`Type u`, along a
ring homomorphism $`g` from $`R_1` to $`R`. The ring $`R_1` is $`R_0[u, r, s, t][u^{-1}]`, for the
ring $`R_0` of {name}`exists_map_eq_of_isElliptic`, and $`C_1` is the change of variables
$`(u, r, s, t)`. -/
theorem exists_map_eq_and_map_eq_of_isElliptic :
    ∃ (R₁ : Type u) (_ : CommRing R₁) (_ : IsDomain R₁) (_ : IsNoetherianRing R₁)
      (W₁ : WeierstrassCurve R₁) (_ : W₁.IsElliptic) (C₁ : VariableChange R₁) (g : R₁ →+* R),
      W₁.map g = W ∧ C₁.map g = C := by
  obtain ⟨R₀, _, _, _, W₀, _, f, rfl⟩ := W.exists_map_eq_of_isElliptic
  -- the ring `R₀[u, r, s, t][u⁻¹]`, a Noetherian integral domain
  set x : MvPolynomial (Fin 4) R₀ := MvPolynomial.X 0
  have : IsDomain (Localization.Away x) := Localization.Away.isDomain (MvPolynomial.X_ne_zero 0)
  -- the specialization `u, r, s, t ↦ C.u, C.r, C.s, C.t`
  set φ : MvPolynomial (Fin 4) R₀ →+* R :=
    MvPolynomial.eval₂Hom f ![(C.u : R), C.r, C.s, C.t]
  have hφ : IsUnit (φ x) := by simp [φ, x]
  refine ⟨Localization.Away x, inferInstance, inferInstance, inferInstance,
    W₀.map (algebraMap R₀ (Localization.Away x)), inferInstance,
    ⟨(IsLocalization.Away.algebraMap_isUnit x).unit,
      algebraMap (MvPolynomial (Fin 4) R₀) _ (.X 1), algebraMap (MvPolynomial (Fin 4) R₀) _ (.X 2),
      algebraMap (MvPolynomial (Fin 4) R₀) _ (.X 3)⟩,
    IsLocalization.Away.lift x hφ, ?_, ?_⟩
  · rw [map_map]
    congr 1
    ext r
    simp [IsScalarTower.algebraMap_apply R₀ (MvPolynomial (Fin 4) R₀) (Localization.Away x), φ]
  · ext <;> simp [VariableChange.map, φ, x]

end Universe

end WeierstrassCurve
