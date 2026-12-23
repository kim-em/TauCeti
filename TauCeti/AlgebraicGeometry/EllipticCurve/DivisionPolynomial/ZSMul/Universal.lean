/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Universal
-- Proof-only: `Affine.sub_negY_injective`, which recovers `smulY` from its vertical gap in the
-- induction step of `zsmul_point_eq_smulX_smulY`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar multiplication on the universal curve through the division polynomials

The Nagell–Lutz route expresses $`n \cdot (X, Y)` on the universal curve through the division
polynomials: the affine $`X`-coordinate is $`\varphi_n/\psi_n^2` and the $`Y`-coordinate is
$`\omega_n/\psi_n^3`, as elements of
{name (full := WeierstrassCurve.Universal.Field)}`Universal.Field`. This file defines those two
rational functions, {forward (full := WeierstrassCurve.Universal.Affine.smulX)}`smulX` and
{forward (full := WeierstrassCurve.Universal.Affine.smulY)}`smulY`, develops the
{forward (full := WeierstrassCurve.Universal.Affine.smulX)}`smulX` calculus — values at $`0`, $`1`
and $`2`, the offset $`\psi_{n+1}\psi_{n-1}/\psi_n^2` from the $`X`-coordinate, evenness in $`n`,
nonvanishing, the difference
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulX m - smulX n` as a single quotient,
and the separation statement
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulX m = smulX n ↔ m = n ∨ m = -n` — and
then *proves the identification itself*:
{forward (full := WeierstrassCurve.Universal.Affine.zsmul_point_eq_smulX_smulY)}`zsmul_point_eq_smulX_smulY`
says that {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`(smulX n, smulY n)` really are
the affine coordinates of $`n \cdot (X, Y)`, for every $`n \ne 0`.
{forward (full := WeierstrassCurve.Universal.Affine.smulY)}`smulY`'s own sign rule is here too:
negating a nonzero index negates the point, so
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulY (-n)` is the
{name (full := WeierstrassCurve.Affine.negY)}`negY` of
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`(smulX n, smulY n)`.

The middle of the file turns that calculus on the pair
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`(smulX 1, smulY 1)`, which is the
distinguished point $`(X, Y)` itself. For $`n \ne 0` the vertical gap
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n)`
is $`\psi_{2n}/\psi_n^4`, hence nonzero, so
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulY n` never equals the
{name (full := WeierstrassCurve.Affine.negY)}`negY` of its own pair. The quotient formula genuinely
needs $`n \ne 0`, since $`\psi_0 = 0` leaves it meaningless;
{forward (full := WeierstrassCurve.Universal.Affine.smulY_ne_negY)}`smulY_ne_negY` carries no such
hypothesis, since at $`n = 0` it reads $`0 \ne -a_3`, which holds. At $`n = 1` the gap is $`\psi_2`,
which selects the tangent branch of Mathlib's
{name (full := WeierstrassCurve.Affine.slope)}`Affine.slope` and gives the tangent slope
{forward (full := WeierstrassCurve.Universal.Affine.slopeOne)}`slopeOne` the closed form
$`-W_x/\psi_2`. Feeding that slope to Mathlib's affine addition formula sends
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`(smulX 1, smulY 1)` to
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`(smulX 2, smulY 2)`:
{name (full := WeierstrassCurve.Affine.addX)}`addX` of that pair is
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulX 2` and
{name (full := WeierstrassCurve.Affine.addY)}`addY` of that pair is
{forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulY 2`. Those two are the $`n = 2` base
case of the induction; {forward (full := WeierstrassCurve.Universal.Affine.smulX_add)}`smulX_add`
and {forward (full := WeierstrassCurve.Universal.Affine.smulY_add_sub_negY)}`smulY_add_sub_negY`,
the chord formulas relating the values at $`n + m`, $`n - m`, $`n` and $`m`, are its step.

With the identification in hand the geometric consequences are immediate: the distinguished point is
not torsion ({forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`zsmul_point_ne_zero`), and
{forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`fun n : ℤ ↦ n • point` is injective
({forward (full := WeierstrassCurve.Universal.Jacobian.zsmul_point_injective)}`Jacobian.zsmul_point_injective`).
Next comes the Jacobian form of the identification, where the three division polynomials appear as
honest homogeneous coordinates $`(\varphi_n : \omega_n : \psi_n)` and the statement needs no
hypothesis on $`n` at all: at $`n = 0` the triple is the point at infinity.

That Jacobian form is what lets Mathlib's doubling and addition formulas be run on the triple
directly. {forward (full := WeierstrassCurve.Universal.Jacobian.dblXYZ_smulField)}`dblXYZ_smulField`
and {forward (full := WeierstrassCurve.Universal.Jacobian.addXYZ_smulField)}`addXYZ_smulField` say
that {name (full := WeierstrassCurve.Jacobian.dblXYZ)}`dblXYZ` and
{name (full := WeierstrassCurve.Jacobian.addXYZ)}`addXYZ` carry $`(\varphi_n : \omega_n : \psi_n)`
to $`(\varphi_{2n} : \omega_{2n} : \psi_{2n})` and $`(\varphi_m : \omega_m : \psi_m)`,
$`(\varphi_n : \omega_n : \psi_n)` to $`(\varphi_{n+m} : \omega_{n+m} : \psi_{n+m})` scaled by
$`\psi_{n-m}` — as equalities of triples, not merely of the points they represent, which is what
makes them usable as rewrite rules. Both descend to
{name (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring`, where they are identities between
polynomials modulo the Weierstrass polynomial.
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul` specializes them
to a point of a concrete curve.

## Main definitions

* {forward}`WeierstrassCurve.Universal.Affine.smulX`: the rational function $`\varphi_n/\psi_n^2`.
* {forward}`WeierstrassCurve.Universal.Affine.smulY`: the rational function $`\omega_n/\psi_n^3`.
* {forward}`WeierstrassCurve.Universal.Affine.slopeOne`: the slope of the tangent at $`(X, Y)`.
* {forward}`WeierstrassCurve.Universal.Jacobian.smulPoly`,
  {forward}`WeierstrassCurve.Universal.Jacobian.smulRing`,
  {forward}`WeierstrassCurve.Universal.Jacobian.smulField`: the triple
  $`(\varphi_n, \omega_n, \psi_n)` as a {lean}`Fin 3 → _`, over the polynomial ring, the universal
  ring and the universal field respectively.

## Main results

* {forward}`WeierstrassCurve.Universal.Affine.smulX_eq`:
  $`\operatorname{smulX}(n) = \operatorname{smulX}(1) - \psi_{n+1}\psi_{n-1}/\psi_n^2` for
  $`n \ne 0`, the offset from the $`X`-coordinate that
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_two)}`smulX_two` and
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_sub_smulX)}`smulX_sub_smulX` both run
  through.
* {forward}`WeierstrassCurve.Universal.Affine.smulX_sub_smulX`: for $`m \ne 0` and $`n \ne 0`,
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulX m - smulX n` as a single quotient,
  by the elliptic-sequence relation of the universal $`\psi` family.
* {forward}`WeierstrassCurve.Universal.Affine.smulX_ne_zero`:
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulX n ≠ 0` for $`n \ne 0`.
* {forward}`WeierstrassCurve.Universal.Affine.smulX_eq_smulX_iff`:
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulX m = smulX n ↔ m = n ∨ m = -n`, the
  field-level form of the fact that $`x`-coordinates separate multiples up to sign.
* {forward}`WeierstrassCurve.Universal.Affine.smulY_neg`: for $`n \ne 0`,
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulY (-n)` is the
  {name (full := WeierstrassCurve.Affine.negY)}`negY` of the coordinates at $`n` — the
  long-Weierstrass correction that {name (full := WeierstrassCurve.ω_neg)}`ω_neg` carries, in the
  universal field.
* {forward}`WeierstrassCurve.Universal.Affine.smulY_sub_negY`: for $`n \ne 0`, the gap
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n)`
  is $`\psi_{2n}/\psi_n^4`.
* {forward}`WeierstrassCurve.Universal.Affine.smulY_ne_negY`: for every $`n`, the gap is nonzero;
  for $`n \ne 0` by the quotient above, and at $`n = 0` because it reads $`0 \ne -a_3`.
* {forward}`WeierstrassCurve.Universal.Affine.slopeOne_eq_neg_div`: the tangent slope at $`(X, Y)`
  is $`-W_x/\psi_2`, the ratio of the two partial derivatives of the Weierstrass polynomial.
* {forward}`WeierstrassCurve.Universal.Affine.addX_smul_one_smul_one`,
  {forward}`WeierstrassCurve.Universal.Affine.addY_smul_one_smul_one`: doubling $`(X, Y)` along that
  tangent with Mathlib's affine addition formula returns
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`(smulX 2, smulY 2)` — the base case of
  the scalar-multiplication induction.
* {forward}`WeierstrassCurve.Universal.Affine.smulX_add`,
  {forward}`WeierstrassCurve.Universal.Affine.smulY_add_sub_negY`: the chord formulas, giving
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulX (n + m)` and the vertical gap at
  $`n + m` in terms of the values at $`n`, $`m` and $`n - m`, whenever $`m`, $`n`, $`n + m` and
  $`n - m` are all nonzero — the induction step.
* {forward}`WeierstrassCurve.Universal.Affine.zsmul_point_eq_smulX_smulY`: *the identification*. For
  $`n \ne 0` the pair {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`(smulX n, smulY n)`
  is nonsingular and $`n \cdot (X, Y)` is the affine point it names.
* {forward}`WeierstrassCurve.Universal.Affine.zsmul_point_ne_zero` and
  {forward}`WeierstrassCurve.Universal.Jacobian.zsmul_point_ne_zero`: the distinguished point is not
  torsion, in affine and in Jacobian coordinates; whence
  {forward (full := WeierstrassCurve.Universal.Jacobian.zsmul_point_injective)}`Jacobian.zsmul_point_injective`,
  that {forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`fun n : ℤ ↦ n • point` is
  injective.
* {forward}`WeierstrassCurve.Universal.Jacobian.zsmul_point_eq_smulField`: the Jacobian
  identification, the Jacobian point of $`n \cdot \operatorname{point}` equals the class
  $`[(\varphi_n : \omega_n : \psi_n)]`, with no hypothesis on $`n`.
* {forward}`WeierstrassCurve.Universal.Jacobian.dblXYZ_smulField`,
  {forward}`WeierstrassCurve.Universal.Jacobian.addXYZ_smulField`: Mathlib's Jacobian doubling and
  addition formulas evaluated on the universal triples, as equalities of triples.
  {forward}`WeierstrassCurve.Universal.Jacobian.dblXYZ_smulRing` and
  {forward}`WeierstrassCurve.Universal.Jacobian.addXYZ_smulRing` are the same over
  {name (full := WeierstrassCurve.Universal.Ring)}`Universal.Ring`.
* {forward}`WeierstrassCurve.Universal.Jacobian.dblZ_smulPoly`,
  {forward}`WeierstrassCurve.Universal.Jacobian.addZ_smulPoly`: the $`Z`-coordinates of those two
  formulas, $`\psi_{2n}` and $`\psi_{n+m}\psi_{n-m}`, already in the polynomial ring — no reduction
  modulo the Weierstrass polynomial is needed for the third coordinate.
* {forward}`WeierstrassCurve.Universal.Jacobian.smulPoly_neg`,
  {forward}`WeierstrassCurve.Universal.Jacobian.smulRing_neg`,
  {forward}`WeierstrassCurve.Universal.Jacobian.smulField_neg`: negating the index is Mathlib's
  Jacobian negation rescaled by $`-1`.

## Provenance

Ported from J. Xu and D. K. Angdinata's [projects/NagellLutz/LutzNagell/ZSMul.lean][ZSMul] in
AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, branch main at commit
1c1c74664e40071c2c2165bc55ca2616a67ccd6b). This file ports the source up to [:533][ZSMul-533]; the
rest, from
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul")}`WeierstrassCurve.Universal.Affine.smulEval`
([:560][ZSMul-560]) on, is ported in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul`. The
declarations ported here, with their source lines:

* {forward (full := WeierstrassCurve.Universal.Affine.smulX)}`smulX` ([:164][ZSMul-164]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulY)}`smulY` ([:168][ZSMul-168]), the value
  lemmas ([:171][ZSMul-171]–[:174][ZSMul-174]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_eq)}`smulX_eq` ([:176][ZSMul-176]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_two)}`smulX_two` ([:183][ZSMul-183]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_sub_smulX)}`smulX_sub_smulX`
  ([:186][ZSMul-186]), {forward (full := WeierstrassCurve.Universal.Affine.smulX_neg)}`smulX_neg`
  ([:201][ZSMul-201]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_ne_zero)}`smulX_ne_zero`
  ([:203][ZSMul-203]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_ne_smulX)}`smulX_ne_smulX`
  ([:206][ZSMul-206]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulX_eq_smulX_iff)}`smulX_eq_smulX_iff`
  ([:217][ZSMul-217]) and {forward (full := WeierstrassCurve.Universal.Affine.smulY_neg)}`smulY_neg`
  ([:290][ZSMul-290]);
* {forward (full := WeierstrassCurve.Universal.Affine.smulY_sub_negY)}`smulY_sub_negY`
  ([:227][ZSMul-227]), {forward (full := WeierstrassCurve.Universal.Affine.slopeOne)}`slopeOne`
  ([:241][ZSMul-241]),
  {forward (full := WeierstrassCurve.Universal.Affine.slopeOne_eq_neg_div)}`slopeOne_eq_neg_div`
  ([:244][ZSMul-244]),
  {forward (full := WeierstrassCurve.Universal.Affine.addX_smul_one_smul_one)}`addX_smul_one_smul_one`
  ([:261][ZSMul-261]) and
  {forward (full := WeierstrassCurve.Universal.Affine.addY_smul_one_smul_one)}`addY_smul_one_smul_one`
  ([:277][ZSMul-277]);
* {forward (full := WeierstrassCurve.Universal.Affine.smulX_add)}`smulX_add` ([:300][ZSMul-300]),
  {forward (full := WeierstrassCurve.Universal.Affine.smulY_add_sub_negY)}`smulY_add_sub_negY`
  ([:324][ZSMul-324]),
  {forward (full := WeierstrassCurve.Universal.Affine.zsmul_point_eq_smulX_smulY)}`zsmul_point_eq_smulX_smulY`
  ([:353][ZSMul-353]),
  {forward (full := WeierstrassCurve.Universal.Affine.zsmul_point_ne_zero)}`Affine.zsmul_point_ne_zero`
  ([:398][ZSMul-398]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.zsmul_point_ne_zero)}`Jacobian.zsmul_point_ne_zero`
  ([:411][ZSMul-411]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.zsmul_point_injective)}`Jacobian.zsmul_point_injective`
  ([:416][ZSMul-416]), {forward (full := WeierstrassCurve.Universal.Jacobian.smulPoly)}`smulPoly`,
  {forward (full := WeierstrassCurve.Universal.Jacobian.smulRing)}`smulRing` and
  {forward (full := WeierstrassCurve.Universal.Jacobian.smulField)}`smulField`
  ([:423][ZSMul-423]–[:427][ZSMul-427]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.algebraMap_comp_smulRing)}`algebraMap_comp_smulRing`
  ([:429][ZSMul-429]) and
  {forward (full := WeierstrassCurve.Universal.Jacobian.zsmul_point_eq_smulField)}`Jacobian.zsmul_point_eq_smulField`
  ([:433][ZSMul-433]);
* {forward (full := WeierstrassCurve.Universal.Jacobian.dblZ_smulPoly)}`dblZ_smulPoly`
  ([:446][ZSMul-446]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.nonsingular_smulField)}`nonsingular_smulField`
  ([:454][ZSMul-454]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.dblXYZ_smulField)}`dblXYZ_smulField`
  ([:469][ZSMul-469]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.dblXYZ_smulRing)}`dblXYZ_smulRing`
  ([:480][ZSMul-480]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.addZ_smulPoly)}`addZ_smulPoly`
  ([:484][ZSMul-484]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.smulPoly_neg)}`smulPoly_neg`
  ([:496][ZSMul-496]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.smulRing_neg)}`smulRing_neg`
  ([:499][ZSMul-499]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.smulField_neg)}`smulField_neg`
  ([:502][ZSMul-502]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.smulPoly_zero)}`smulPoly_zero` and
  {forward (full := WeierstrassCurve.Universal.Jacobian.smulField_zero)}`smulField_zero`
  ([:505][ZSMul-505]–[:506][ZSMul-506]),
  {forward (full := WeierstrassCurve.Universal.Jacobian.addXYZ_smulField)}`addXYZ_smulField`
  ([:508][ZSMul-508]) and
  {forward (full := WeierstrassCurve.Universal.Jacobian.addXYZ_smulRing)}`addXYZ_smulRing`
  ([:533][ZSMul-533]).

The source's eq\_of\_sub\_negY\_eq ([:345][ZSMul-345]) is
{name}`WeierstrassCurve.Affine.sub_negY_injective` in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.TwoTorsion`, stated over any
commutative ring in which $`2` is left-regular. The source's $`\psi_u` abbreviation is spelt
{forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`polyToField (curve.ψ n)`, the
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Universal` convention, and its
curveField is {forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`pointedCurve.toAffine`.
The equation lemmas {forward (full := WeierstrassCurve.Universal.Affine.smulX_def)}`smulX_def`,
{forward (full := WeierstrassCurve.Universal.Affine.smulY_def)}`smulY_def` and
{forward (full := WeierstrassCurve.Universal.Affine.slopeOne_def)}`slopeOne_def` are added, since
the definition bodies are not exposed to other modules. {attr}`@[simp]` is added to
{forward (full := WeierstrassCurve.Universal.Affine.smulX_neg)}`smulX_neg`,
{forward (full := WeierstrassCurve.Universal.Affine.smulY_neg)}`smulY_neg`,
{forward (full := WeierstrassCurve.Universal.Affine.smulX_ne_zero)}`smulX_ne_zero` and
{forward (full := WeierstrassCurve.Universal.Affine.smulX_eq_smulX_iff)}`smulX_eq_smulX_iff`; the
source tags only the four value lemmas.

Statements that differ from the source:

* {forward (full := WeierstrassCurve.Universal.Affine.smulY_ne_negY)}`smulY_ne_negY` holds for every
  $`n`, where the source proves only smulY\_one\_ne\_negY ([:237][ZSMul-237]). The source's
  smulY\_one\_ne\_negY and smulY\_one\_sub\_negY ([:233][ZSMul-233]) are therefore not ported: they
  are {forward (full := WeierstrassCurve.Universal.Affine.smulY_ne_negY)}`smulY_ne_negY` and
  {forward_lean (ns := WeierstrassCurve.Universal.Affine)}`smulY_sub_negY one_ne_zero` at $`n = 1`.
* {forward (full := WeierstrassCurve.Universal.Jacobian.zsmul_point_injective)}`Jacobian.zsmul_point_injective`
  is the source's pairwise zsmul\_point\_ne
  ({forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`(m : ℤ) ≠ n → m • point ≠ n • point`)
  in the form
  {forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`Function.Injective fun n : ℤ ↦ n • point`.
* {forward (full := WeierstrassCurve.Universal.Affine.smulY_add_sub_negY)}`smulY_add_sub_negY` needs
  the elliptic-net relation at a nonzero shift, so it uses
  {name (full := WeierstrassCurve.Universal.isEllipticNet_polyToField_ψ)}`isEllipticNet_polyToField_ψ`,
  the source's net\_ψᵤ ([:140][ZSMul-140]), rather than the elliptic-sequence form isEllSequence\_ψᵤ
  ([:139][ZSMul-139]).

Not ported:

* the private field-level auxiliaries smulY\_sub\_negY\_aux
  ([:222][EllipticDivisibilitySequence-222]), addX\_smul\_one\_smul\_one\_aux
  ([:252][EllipticDivisibilitySequence-252]), addX\_smul\_ring\_identity
  ([:257][EllipticDivisibilitySequence-257]), addY\_smul\_one\_smul\_one\_aux
  ([:271][EllipticDivisibilitySequence-271]), smulX\_add\_aux
  ([:295][EllipticDivisibilitySequence-295]) and smulY\_add\_sub\_negY\_aux
  ([:317][EllipticDivisibilitySequence-317]), whose content is closed in place;
* the source's some\_eq\_some\_iff, which is Mathlib's
  {name (full := WeierstrassCurve.Affine.Point.some.injEq)}`Affine.Point.some.injEq`;
* the source's point\_point ([:420][EllipticDivisibilitySequence-420]), which restates
  {name (full := WeierstrassCurve.Universal.Jacobian.point_def)}`Jacobian.point_def`,
  {name (full := WeierstrassCurve.Universal.Affine.point_def)}`Affine.point_def` and
  {name (full := WeierstrassCurve.Jacobian.Point.fromAffine_some)}`Point.fromAffine_some`;
* the source's ω\_neg\_eq\_neg\_negY ([:489][EllipticDivisibilitySequence-489]), which is
  {name (full := WeierstrassCurve.ω_neg)}`ω_neg` followed by
  {name (full := WeierstrassCurve.Jacobian.negY_eq)}`negY_eq`;
* the private helpers two\_zsmul\_point\_eq\_dblXYZ ([:458][EllipticDivisibilitySequence-458]) and
  add\_point\_of\_ne\_eq\_addXYZ ([:463][EllipticDivisibilitySequence-463]), and the source's
  net\_add\_sub\_iff from
  [LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence], each used once and
  inlined as a local {tactic}`have` at its call site;
* the {name}`AddGroup` instance cache ([:341][EllipticDivisibilitySequence-341]) and the local
  {name}`Classical.propDecidable` instances ([:159][EllipticDivisibilitySequence-159],
  [:406][EllipticDivisibilitySequence-406]):
  {forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`DecidableEq Universal.Field` is
  Mathlib's {name}`FractionRing.instDecidableEq`.

[ZSMul]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[ZSMul-533]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L533
[ZSMul-560]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L560
[ZSMul-164]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L164
[ZSMul-168]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L168
[ZSMul-171]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L171
[ZSMul-174]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L174
[ZSMul-176]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L176
[ZSMul-183]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L183
[ZSMul-186]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L186
[ZSMul-201]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L201
[ZSMul-203]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L203
[ZSMul-206]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L206
[ZSMul-217]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L217
[ZSMul-290]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L290
[ZSMul-227]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L227
[ZSMul-241]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L241
[ZSMul-244]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L244
[ZSMul-261]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L261
[ZSMul-277]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L277
[ZSMul-300]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L300
[ZSMul-324]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L324
[ZSMul-353]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L353
[ZSMul-398]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L398
[ZSMul-411]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L411
[ZSMul-416]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L416
[ZSMul-423]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L423
[ZSMul-427]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L427
[ZSMul-429]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L429
[ZSMul-433]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L433
[ZSMul-446]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L446
[ZSMul-454]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L454
[ZSMul-469]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L469
[ZSMul-480]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L480
[ZSMul-484]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L484
[ZSMul-496]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L496
[ZSMul-499]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L499
[ZSMul-502]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L502
[ZSMul-505]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L505
[ZSMul-506]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L506
[ZSMul-508]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L508
[ZSMul-345]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L345
[ZSMul-237]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L237
[ZSMul-233]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L233
[ZSMul-140]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L140
[ZSMul-139]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L139
[EllipticDivisibilitySequence-222]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L222
[EllipticDivisibilitySequence-252]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L252
[EllipticDivisibilitySequence-257]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L257
[EllipticDivisibilitySequence-271]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L271
[EllipticDivisibilitySequence-295]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L295
[EllipticDivisibilitySequence-317]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L317
[EllipticDivisibilitySequence-420]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L420
[EllipticDivisibilitySequence-489]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L489
[EllipticDivisibilitySequence-458]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L458
[EllipticDivisibilitySequence-463]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L463
[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[EllipticDivisibilitySequence-341]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L341
[EllipticDivisibilitySequence-159]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L159
[EllipticDivisibilitySequence-406]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean#L406
-/

public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Universal.Affine

variable {m n : ℤ}

/-- The rational function $`\varphi_n/\psi_n^2` in the universal field. For $`n \ne 0` it is the
affine {name}`X`-coordinate of $`n \cdot (X, Y)` on the universal curve, by
{forward}`zsmul_point_eq_smulX_smulY` below. -/
def smulX (n : ℤ) : Universal.Field :=
  polyToField (curve.φ n) / polyToField (curve.ψ n) ^ 2

/-- The rational function $`\omega_n/\psi_n^3` in the universal field. For $`n \ne 0` it is the
affine $`Y`-coordinate of $`n \cdot (X, Y)` on the universal curve, by
{forward}`zsmul_point_eq_smulX_smulY` below. -/
def smulY (n : ℤ) : Universal.Field :=
  polyToField (curve.ω n) / polyToField (curve.ψ n) ^ 3

/-- The defining formula for {name}`smulX`. The definition body is not exposed, so this equation
lemma is how a consumer in another module computes with it. -/
theorem smulX_def (n : ℤ) : smulX n = polyToField (curve.φ n) / polyToField (curve.ψ n) ^ 2 := (rfl)

/-- The defining formula for {name}`smulY`. The definition body is not exposed, so this equation
lemma is how a consumer in another module computes with it. -/
theorem smulY_def (n : ℤ) : smulY n = polyToField (curve.ω n) / polyToField (curve.ψ n) ^ 3 := (rfl)

/-- {name}`smulX` at $`0` is $`0`. -/
@[simp] lemma smulX_zero : smulX 0 = 0 := by simp [smulX_def]

/-- {name}`smulY` at $`0` is $`0`. -/
@[simp] lemma smulY_zero : smulY 0 = 0 := by simp [smulY_def]

/-- {name}`smulX` at $`1` is the {name}`X`-coordinate itself. -/
@[simp] lemma smulX_one : smulX 1 = polyToField (C X) := by simp [smulX_def]

/-- {name}`smulY` at $`1` is the $`Y`-coordinate itself. -/
@[simp] lemma smulY_one : smulY 1 = polyToField Y := by simp [smulY_def]

/-- For $`n \ne 0`, {lean}`smulX n` differs from the {name}`X`-coordinate by
$`\psi_{n+1}\psi_{n-1}/\psi_n^2`. -/
lemma smulX_eq (hn : n ≠ 0) :
    smulX n = smulX 1 - polyToField (curve.ψ (n + 1)) * polyToField (curve.ψ (n - 1)) /
      polyToField (curve.ψ n) ^ 2 := by
  have hψ : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  have h : curve.φ n + curve.ψ (n + 1) * curve.ψ (n - 1) = C X * curve.ψ n ^ 2 := by
    rw [WeierstrassCurve.φ]
    ring
  -- The identity is proved in `Poly` and mapped with `congrArg polyToField`, because rewriting
  -- forward with `map_sub`, `map_mul` and `map_pow` through `polyToField` does not fire here.
  have hF := congrArg polyToField h
  simp only [map_add polyToField, map_mul polyToField, map_pow polyToField] at hF
  rw [smulX_def, smulX_one]
  field_simp
  linear_combination hF

/-- {name}`smulX` at $`2`, in terms of the {name}`X`-coordinate and $`\psi_3/\psi_2^2`. -/
lemma smulX_two : smulX 2 = smulX 1 - polyToField (curve.ψ 3) / polyToField (curve.ψ 2) ^ 2 := by
  simp [smulX_eq two_ne_zero]

/-- For $`m \ne 0` and $`n \ne 0`, the difference of two values of {name}`smulX` as a single
quotient: the numerator is $`\psi_{n+m}\psi_{n-m}`, by the elliptic-sequence relation of the
universal $`\psi` family. -/
lemma smulX_sub_smulX (hm : m ≠ 0) (hn : n ≠ 0) :
    smulX m - smulX n = polyToField (curve.ψ (n + m)) * polyToField (curve.ψ (n - m)) /
      (polyToField (curve.ψ n) * polyToField (curve.ψ m)) ^ 2 := by
  have key := isEllipticNet_polyToField_ψ n m 1 0
  simp only [IsEllipticNet.rel, add_zero, ψ_one, map_one] at key
  rw [smulX_eq hm, smulX_eq hn, sub_sub_sub_cancel_left,
    div_sub_div _ _ (pow_ne_zero 2 (polyToField_ψ_ne_zero hn))
      (pow_ne_zero 2 (polyToField_ψ_ne_zero hm)), mul_pow]
  congr 1
  linear_combination -key

/-- {name}`smulX` is even in {lean}`n`. -/
@[simp] lemma smulX_neg : smulX (-n) = smulX n := by simp [smulX_def]

/-- Negating a nonzero index negates the point: {lean}`smulY (-n)` is the long-Weierstrass
{name (full := WeierstrassCurve.Affine.negY)}`negY` of the coordinates {lean}`(smulX n, smulY n)`.
-/
@[simp] lemma smulY_neg (h0 : n ≠ 0) :
    smulY (-n) = pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  -- The identity is Mathlib's Jacobian-to-affine `negY` formula at `(φₙ : ωₙ : ψₙ)`.
  have key := WeierstrassCurve.Jacobian.negY_of_Z_ne_zero (W := pointedCurve)
    (P := ![polyToField (curve.φ n), polyToField (curve.ω n), polyToField (curve.ψ n)])
    (by simpa using polyToField_ψ_ne_zero h0)
  simp only [WeierstrassCurve.Jacobian.negY_eq, pointedCurve_a₁, pointedCurve_a₃, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons] at key
  refine .trans ?_ key
  -- `ω_neg` gives `ω₋ₙ = ωₙ + a₁φₙψₙ + a₃ψₙ³` and `ψ_neg` gives `ψ₋ₙ³ = -ψₙ³`, so
  -- `ω₋ₙ/ψ₋ₙ³ = -ωₙ/ψₙ³ - a₁φₙ/ψₙ² - a₃`, the long-Weierstrass `negY`.
  rw [smulY_def, ψ_neg, ω_neg]
  simp only [map_add polyToField, map_mul polyToField, map_pow polyToField, map_neg polyToField]
  ring

/-- {lean}`smulX n` is nonzero for $`n \ne 0`. -/
@[simp] lemma smulX_ne_zero (h0 : n ≠ 0) : smulX n ≠ 0 :=
  div_ne_zero polyToField_φ_ne_zero (pow_ne_zero _ <| polyToField_ψ_ne_zero h0)

/-- {name}`smulX` separates indices that agree in neither order nor sign. -/
lemma smulX_ne_smulX (ne : m ≠ n) (ne_neg : m ≠ -n) : smulX m ≠ smulX n := by
  obtain rfl | hm := eq_or_ne m 0
  · simpa using (smulX_ne_zero ne.symm).symm
  obtain rfl | hn := eq_or_ne n 0
  · simpa using smulX_ne_zero ne
  rw [← sub_ne_zero, smulX_sub_smulX hm hn]
  refine div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ <| mul_ne_zero ?_ ?_) <;>
    apply polyToField_ψ_ne_zero <;> omega

/-- Two values of {name}`smulX` agree exactly when the indices agree up to sign. -/
@[simp] lemma smulX_eq_smulX_iff : smulX m = smulX n ↔ m = n ∨ m = -n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · contrapose! h
    exact smulX_ne_smulX h.1 h.2
  · rintro (rfl | rfl)
    exacts [rfl, smulX_neg]

/-- *For $`n \ne 0`, the gap between {lean}`smulY n` and the
{name (full := WeierstrassCurve.Affine.negY)}`negY` of its own pair is $`\psi_{2n}/\psi_n^4`.* Being
a quotient of nonzero $`\psi`'s it does not vanish ({forward}`smulY_ne_negY`), which is what puts
the pair {lean}`(smulX n, smulY n)` in the tangent branch of {name}`Affine.slope`. -/
-- The proof reads the negated coordinate off `smulY_neg`, so the gap becomes
-- `smulY n - smulY (-n)`; `ω_neg` turns the numerator into `2ωₙ + a₁φₙψₙ + a₃ψₙ³`, which
-- `ω_spec` names `ψc n` and `ψ_mul_ψc` divides into `ψ₂ₙ/ψₙ`.
lemma smulY_sub_negY (h0 : n ≠ 0) :
    smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n) =
      polyToField (curve.ψ (2 * n)) / polyToField (curve.ψ n) ^ 4 := by
  have hψ : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero h0
  have h : curve.ψ n * (2 * curve.ω n + CC curve.a₁ * curve.φ n * curve.ψ n
      + CC curve.a₃ * curve.ψ n ^ 3) = curve.ψ (2 * n) := by rw [ω_spec, ψ_mul_ψc]
  have hF := congrArg polyToField h
  simp only [map_mul polyToField, map_add polyToField, map_pow polyToField, map_ofNat] at hF
  rw [← smulY_neg h0, smulY_def, smulY_def, ψ_neg, ω_neg]
  simp only [map_add polyToField, map_mul polyToField, map_pow polyToField, map_neg polyToField]
  field_simp
  linear_combination hF

/-- *{lean}`smulY n` never equals the {name (full := WeierstrassCurve.Affine.negY)}`negY` of its own
pair.* For $`n \ne 0` the gap computed above is $`\psi_{2n}/\psi_n^4`, a quotient of nonzero
elements; for $`n = 0` the statement reads $`0 \ne -a_3`. -/
lemma smulY_ne_negY :
    smulY n ≠ pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  rcases eq_or_ne n 0 with rfl | h0
  · simp [Affine.negY]
  rw [← sub_ne_zero, smulY_sub_negY h0]
  exact div_ne_zero (polyToField_ψ_ne_zero (by omega))
    (pow_ne_zero _ (polyToField_ψ_ne_zero h0))

/-- The slope of the tangent line to {name}`pointedCurve` at its distinguished point $`(X, Y)`:
Mathlib's {name}`Affine.slope` at the coincident pair $`(X, Y), (X, Y)`. -/
def slopeOne : Universal.Field :=
  pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1)

/-- The defining formula for {name}`slopeOne`. The definition body is not exposed, so this equation
lemma is how a consumer in another module computes with it. -/
theorem slopeOne_def :
    slopeOne = pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1) := (rfl)

/-- *The tangent slope in closed form*: $`-W_x/\psi_2`, the ratio of the two partial derivatives of
the Weierstrass polynomial at $`(X, Y)`. -/
lemma slopeOne_eq_neg_div :
    slopeOne = -polyToField curve.polynomialX / polyToField (curve.ψ 2) := by
  have h : curve.polynomialX
      = CC curve.a₁ * Y - (3 * C X ^ 2 + 2 * CC curve.a₂ * C X + CC curve.a₄) := by
    simp_rw [Affine.polynomialX, CC]
    simp only [map_ofNat, C_add, C_mul, C_pow]
  -- The gap at `n = 1`: `smulY_sub_negY`'s numerator `ψ₂ₙ` is `ψ₂` and its denominator `ψₙ⁴`
  -- is `1`, so the tangent branch's denominator is `ψ₂`.
  have hgap : smulY 1 - pointedCurve.toAffine.negY (smulX 1) (smulY 1) =
      polyToField (curve.ψ 2) := by
    rw [smulY_sub_negY one_ne_zero, mul_one, ψ_one, map_one, one_pow, div_one]
  rw [slopeOne_def, Affine.slope_of_Y_ne rfl smulY_ne_negY, hgap, h,
    smulX_one, smulY_one, pointedCurve_a₁, pointedCurve_a₂, pointedCurve_a₄]
  simp only [map_add polyToField, map_sub polyToField, map_mul polyToField,
    map_pow polyToField, map_ofNat]
  ring

/-- *Mathlib's {name (full := WeierstrassCurve.Affine.addX)}`addX` at {lean}`(smulX 1, smulX 1)`
along the tangent slope is {lean}`smulX 2`.* The affine addition formula run on the distinguished
point against itself lands on the value at $`2`. -/
-- The certificate is `C_Ψ₃`, expressing `Ψ₃` through the partial derivatives: in the universal
-- field `Ψ₂Sq` becomes `ψ₂²` and the Weierstrass polynomial vanishes, leaving the numerator
-- identity that clearing `ψ₂²` out of `addX` demands.
lemma addX_smul_one_smul_one :
    pointedCurve.toAffine.addX (smulX 1) (smulX 1) slopeOne = smulX 2 := by
  have hψ₂ : polyToField (curve.ψ 2) ≠ 0 := polyToField_ψ_ne_zero two_ne_zero
  have hF := congrArg polyToField (C_Ψ₃ curve)
  simp only [map_sub polyToField, map_add polyToField, map_mul polyToField, map_pow polyToField,
    map_ofNat, polyToField_Ψ₂Sq, polyToField_polynomial, ← ψ_three, ← ψ_two] at hF
  rw [Affine.addX, slopeOne_eq_neg_div, smulX_two, smulX_one, pointedCurve_a₁, pointedCurve_a₂]
  field_simp
  linear_combination hF

/-- *The same for {name (full := WeierstrassCurve.Affine.addY)}`addY`: it returns {lean}`smulY 2`.*
Together with the previous lemma this is the $`n = 2` base case of
{forward}`zsmul_point_eq_smulX_smulY` below, which is what makes {lean}`(smulX 2, smulY 2)` the
coordinates of $`2 \cdot (X, Y)`. -/
-- The certificate is `ω_def` at `2`: the reduced-invariant denominator is `1` and the
-- complement's auxiliary term `0`, the multiples of the Weierstrass polynomial vanish,
-- `polynomialY` is `ψ₂` and `C Ψ₃` is `ψ₃`, giving the numerator `addY` produces over `ψ₂³`.
lemma addY_smul_one_smul_one :
    pointedCurve.toAffine.addY (smulX 1) (smulX 1) (smulY 1) slopeOne = smulY 2 := by
  have hψ₂ : polyToField (curve.ψ 2) ≠ 0 := polyToField_ψ_ne_zero two_ne_zero
  have hY : Affine.polynomialY curve = curve.ψ 2 := by rw [ψ_two, ψ₂]
  have hneg : Affine.negPolynomial curve
      = -(Y : Poly) - (CC curve.a₁ * C X + CC curve.a₃) := by
    rw [Affine.negPolynomial]
    simp only [C_add, C_mul]
  have hF := congrArg polyToField (ω_def curve 2)
  simp only [reducedInvarDenom_two, complEDS₂Aux_two, one_mul, sub_zero, hY, hneg, ← ψ_three,
    map_add polyToField, map_sub polyToField, map_mul polyToField, map_pow polyToField,
    map_neg polyToField, polyToField_polynomial, mul_zero] at hF
  rw [Affine.addY, Affine.negAddY, addX_smul_one_smul_one, smulY_one, smulX_two, smulX_one,
    slopeOne_eq_neg_div, Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulY_def 2, hF]
  field_simp
  ring

/-- For $`n + m \ne 0` and $`n - m \ne 0`, the difference {lean}`smulX (n - m) - smulX (n + m)` as a
single quotient, with numerator $`\psi_{2n}\psi_{2m}`: this is {name}`smulX_sub_smulX` at the pair
$`(n - m, n + m)`, whose index sum and difference collapse to $`2n` and $`2m`. -/
lemma smulX_sub_sub_smulX_add (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n - m) - smulX (n + m) =
      polyToField (curve.ψ (2 * n)) * polyToField (curve.ψ (2 * m)) /
        (polyToField (curve.ψ (n + m)) * polyToField (curve.ψ (n - m))) ^ 2 := by
  rw [smulX_sub_smulX sub_ne add_ne]
  simp only [show n + m + (n - m) = 2 * n by ring, show n + m - (n - m) = 2 * m by ring]

/-- *The addition formula for the {name}`X`-coordinate.* {lean}`smulX (n + m)` is
{lean}`smulX (n - m)` less the product of the two vertical gaps, divided by the square of the
horizontal one — the classical chord construction, written in the {name}`smulX`/{name}`smulY`
calculus. It holds whenever {lean}`m`, {lean}`n`, $`n + m` and $`n - m` are all nonzero. -/
-- Both sides become quotients of `ψ`'s once `smulY_sub_negY`, `smulX_sub_smulX` and
-- `smulX_sub_sub_smulX_add` are applied; the identity is then pure field algebra.
lemma smulX_add (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n + m) = smulX (n - m) -
      (smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n)) *
        (smulY m - pointedCurve.toAffine.negY (smulX m) (smulY m)) / (smulX m - smulX n) ^ 2 := by
  have hψm : polyToField (curve.ψ m) ≠ 0 := polyToField_ψ_ne_zero hm
  have hψn : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  have hψa : polyToField (curve.ψ (n + m)) ≠ 0 := polyToField_ψ_ne_zero add_ne
  have hψs : polyToField (curve.ψ (n - m)) ≠ 0 := polyToField_ψ_ne_zero sub_ne
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', smulY_sub_negY hm, smulY_sub_negY hn,
    smulX_sub_smulX hm hn, smulX_sub_sub_smulX_add add_ne sub_ne]
  field_simp

/-- *The addition formula for the vertical gap.* The gap at $`n + m` is a difference of the gaps at
{lean}`m` and at {lean}`n`, each weighted by a horizontal distance, over the horizontal distance
between {lean}`n` and {lean}`m`. It holds whenever {lean}`m`, {lean}`n`, $`n + m` and $`n - m` are
all nonzero. -/
-- The certificate is the elliptic-net relation `ER(n + m, n, n - m, m)` of the universal `ψ`
-- family. The shift `s = m` is nonzero, which is why `isEllipticNet_polyToField_ψ` is needed and
-- the elliptic-*sequence* consequence used by `smulX_sub_smulX` is not enough.
lemma smulY_add_sub_negY (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulY (n + m) - pointedCurve.toAffine.negY (smulX (n + m)) (smulY (n + m)) =
      ((smulY m - pointedCurve.toAffine.negY (smulX m) (smulY m)) * (smulX n - smulX (n + m)) -
        (smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n)) * (smulX m - smulX (n + m))) /
          (smulX m - smulX n) := by
  have hψm : polyToField (curve.ψ m) ≠ 0 := polyToField_ψ_ne_zero hm
  have hψn : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  have hψa : polyToField (curve.ψ (n + m)) ≠ 0 := polyToField_ψ_ne_zero add_ne
  have hψs : polyToField (curve.ψ (n - m)) ≠ 0 := polyToField_ψ_ne_zero sub_ne
  have hnet := isEllipticNet_polyToField_ψ (n + m) n (n - m) m
  simp only [IsEllipticNet.rel] at hnet
  -- The net relation with its indices normalised. `ring_nf` is the norm because `ring1` does not
  -- reduce inside `curve.ψ`'s argument, where all eight index sums live.
  have key : polyToField (curve.ψ (2 * (n + m))) * polyToField (curve.ψ (n - m)) *
        polyToField (curve.ψ n) * polyToField (curve.ψ m) =
      (polyToField (curve.ψ (2 * n + m)) * polyToField (curve.ψ (2 * m)) *
          polyToField (curve.ψ n) -
        polyToField (curve.ψ (n + 2 * m)) * polyToField (curve.ψ (2 * n)) *
          polyToField (curve.ψ m)) * polyToField (curve.ψ (n + m)) := by
    linear_combination (norm := ring_nf) hnet
  simp_rw [smulY_sub_negY add_ne, smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hn add_ne,
    smulX_sub_smulX hm add_ne, smulX_sub_smulX hm hn, add_sub_cancel_left, add_sub_cancel_right]
  field_simp
  linear_combination (norm := ring_nf) key

/-- *The affine coordinates of $`n \cdot (X, Y)` are {lean}`(smulX n, smulY n)`.* This is the
theorem the whole {name}`smulX`/{name}`smulY` calculus above was built for: the rational functions
$`\varphi_n/\psi_n^2` and $`\omega_n/\psi_n^3` really are the coordinates of the {lean}`n`-fold
multiple of the distinguished point on the universal curve, for every nonzero {lean}`n`. -/
-- Strong induction on `n > 0`, then `Int.negInduction` for the sign. Base cases `n = 1`, where
-- both sides are `(X, Y)`, and `n = 2`, the doubling `addX_smul_one_smul_one` /
-- `addY_smul_one_smul_one`. The step writes `(n + 1) • P` as `(n • P) + P` and matches
-- coordinates against Mathlib's chord formula: `smulX_add` against `addX_eq_addX_negY_sub`, and
-- `smulY_add_sub_negY` against `addY_sub_negY_addY` — the latter determines `smulY` only through
-- `z ↦ z - negY x z`, which `Affine.sub_negY_injective` inverts. That lemma is applied with the
-- curve fixed to the opaque `let` `_U`, which keeps the universal curve's coefficients from being
-- `whnf`-reduced; `2` is left-regular because `Universal.Field` is a field of characteristic zero
-- (`CharZero` comes from Mathlib's `charZero` for a fraction ring, giving `2 ≠ 0`).
theorem zsmul_point_eq_smulX_smulY : n ≠ 0 →
    ∃ h : Affine.Nonsingular pointedCurve.toAffine (smulX n) (smulY n),
      n • point = .some _ _ h := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih h0 ↦ ?_
    obtain _ | _ | _ | n := n
    · exact (h0 rfl).elim
    · simp_rw [zero_add, Nat.cast_one, one_zsmul, smulX_one, smulY_one]
      exact ⟨Affine.equation_iff_nonsingular.mp equation_point, Affine.point_def⟩
    -- The `n = 1` instance, with its index cast normalised before the pair is destructured:
    -- afterwards `ns`'s type mentions the cast and no rewrite of `eq` alone is type-correct.
    all_goals obtain ⟨ns, eq⟩ :
        ∃ h : Affine.Nonsingular pointedCurve.toAffine (smulX 1) (smulY 1),
          (1 : ℤ) • point = .some _ _ h := ih 1 (by omega) one_ne_zero
    · rw [show ((0 + 1 + 1 : ℕ) : ℤ) = 2 by norm_num, ← addX_smul_one_smul_one,
        ← addY_smul_one_smul_one, show (2 : ℤ) = 1 + 1 by norm_num, add_zsmul, eq]
      exact ⟨Affine.nonsingular_add ns ns fun h ↦ smulY_ne_negY h.2,
        Affine.Point.add_self_of_Y_ne smulY_ne_negY⟩
    set n2 := n + 1 + 1
    obtain ⟨ns2, eq2⟩ := ih n2 (by omega) (by omega)
    have ne : smulX n2 ≠ smulX 1 := smulX_ne_smulX (by omega) (by omega)
    obtain ⟨ns1, eq1⟩ := ih (n + 1) (by omega) (by omega)
    simp_rw [show ((n + 1 : ℕ) : ℤ) = (n2 : ℤ) + (-1 : ℤ) by omega, add_zsmul, neg_smul] at eq1
    rw [eq2, eq, Affine.Point.neg_some, Affine.Point.add_of_X_ne ne,
      Affine.Point.some.injEq] at eq1
    -- `_U` and `L` abbreviate the curve and the chord's slope; both appear a dozen times below.
    let _U := pointedCurve.toAffine
    let L := _U.slope (smulX n2) (smulX 1) (smulY n2) (smulY 1)
    have X_eq : smulX ((n2 : ℤ) + 1) = _U.addX (smulX n2) (smulX 1) L := by
      rw [smulX_add one_ne_zero (by omega) (by omega) (by omega),
        Affine.addX_eq_addX_negY_sub _ _ ne, sub_eq_add_neg (n2 : ℤ), ← eq1.1]
    have hfact₁ :=
      smulY_add_sub_negY (n := n2) (m := 1) one_ne_zero (by omega) (by omega) (by omega)
    have hfact₂ := _U.addY_sub_negY_addY (x₁ := smulX n2) (x₂ := smulX 1) (smulY n2) (smulY 1) ne
    have Y_eq : smulY ((n2 : ℤ) + 1) = _U.addY (smulX n2) (smulX 1) (smulY n2) L :=
      Affine.sub_negY_injective (W := _U) (IsRegular.of_ne_zero two_ne_zero).left
        (_U.addX (smulX n2) (smulX 1) L) <| by
        -- `hfact₂` is stated through two `let`s, which `simp only` zeta-reduces away.
        simp only at hfact₂ ⊢
        rw [X_eq] at hfact₁
        rw [hfact₁, hfact₂]
    rw [show ((n + 1 + 1 + 1 : ℕ) : ℤ) = (n2 : ℤ) + 1 by omega, X_eq, Y_eq, add_zsmul, eq, eq2]
    exact ⟨Affine.nonsingular_add ns2 ns fun h ↦ ne h.1, Affine.Point.add_of_X_ne ne⟩
  | neg ih n =>
    rw [neg_ne_zero]
    intro h0
    obtain ⟨ns, eq⟩ := ih n h0
    simp_rw [smulX_neg, smulY_neg h0, neg_smul, eq, Affine.Point.neg_some]
    exact ⟨(Affine.nonsingular_neg ..).mpr ns, trivial⟩

/-- *The distinguished point $`(X, Y)` on the universal curve is not torsion.* Every nonzero
multiple of it has affine coordinates, so none of them is the point at infinity. -/
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • point ≠ 0 := by
  obtain ⟨ns, eq⟩ := zsmul_point_eq_smulX_smulY h0
  rw [eq]
  exact Affine.Point.some_ne_zero ns

end WeierstrassCurve.Universal.Affine

namespace WeierstrassCurve.Universal.Jacobian

open WeierstrassCurve.Jacobian

variable {m n : ℤ}

/-- *No nonzero multiple of the distinguished point vanishes in Jacobian coordinates.* This is
{name}`Affine.zsmul_point_ne_zero` moved along {name}`Point.toAffineAddEquiv`, which is exactly how
{name}`Jacobian.point` is defined from {name}`Affine.point`. -/
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Jacobian.point ≠ 0 := by
  rw [Jacobian.point_def, ← Point.toAffineAddEquiv_symm_apply,
    ← map_zsmul (Point.toAffineAddEquiv _).symm, Ne,
    map_eq_zero_iff _ (Point.toAffineAddEquiv _).symm.injective]
  exact Universal.Affine.zsmul_point_ne_zero h0

/-- *The multiples of the distinguished point are pairwise distinct*:
{forward_lean (ns := WeierstrassCurve.Universal.Jacobian)}`fun n : ℤ ↦ n • point` is injective.
Distinct integers therefore give distinct points, so the subgroup generated by the distinguished
point is a free abelian group of rank one — the point has infinite order. -/
-- Mathlib's `injective_zsmul_iff_not_isOfFinAddOrder`, with the non-torsion side supplied by
-- `zsmul_point_ne_zero` through `isOfFinAddOrder_iff_zsmul_eq_zero`.
lemma zsmul_point_injective : Function.Injective fun n : ℤ ↦ n • Jacobian.point :=
  injective_zsmul_iff_not_isOfFinAddOrder.mpr fun h ↦
    let ⟨_k, hk, hz⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp h
    zsmul_point_ne_zero hk hz

/-- The three families of universal division polynomials as a 3-tuple. -/
abbrev smulPoly (n : ℤ) : Fin 3 → Poly := ![curve.φ n, curve.ω n, curve.ψ n]

/-- The three families of division polynomials as elements of the universal ring. -/
abbrev smulRing (n : ℤ) : Fin 3 → Universal.Ring := AdjoinRoot.mk _ ∘ smulPoly n

/-- The three families of division polynomials as elements of the universal field. -/
abbrev smulField (n : ℤ) : Fin 3 → Universal.Field := polyToField ∘ smulPoly n

/-- *The $`Z` coordinate of {lean}`smulField n` is $`\psi_n`.* The third component of the
universal-field triple is the division polynomial itself, carried across by {name}`polyToField`,
with no denominator. -/
-- `smulField` is `polyToField ∘ ![φ, ω, ψ]`, so this is `comp_fin3` followed by the third
-- component of `fin3_def_ext` — a rewrite route for a projection that would otherwise be
-- discharged by definitional reduction.
lemma smulField_Z (n : ℤ) : smulField n (2 : Fin 3) = polyToField (curve.ψ n) := by
  rw [smulField, comp_fin3]
  exact (fin3_def_ext ..).2.2

/-- {name}`smulField` is {name}`smulRing` pushed into the field of fractions, coordinate by
coordinate. -/
@[simp]
lemma algebraMap_comp_smulRing (n : ℤ) : algebraMap _ _ ∘ smulRing n = smulField n := by
  -- Not `rfl`: `polyToField`'s body is unexposed, so its factorisation through `AdjoinRoot.mk`
  -- has to come from the equation lemma.
  ext i
  fin_cases i <;> simp [polyToField_apply]

/-- *The Jacobian coordinates of $`n \cdot (X, Y)` are $`(\varphi_n : \omega_n : \psi_n)`.* The
Jacobian form of {name}`Affine.zsmul_point_eq_smulX_smulY`: where the affine statement divides by
$`\psi_n^2` and $`\psi_n^3`, the Jacobian one carries $`\psi_n` as the third coordinate and holds
for $`n = 0` as well, the triple becoming $`(1 : 1 : 0)`, the point at infinity.

For $`n \ne 0` the two triples differ by the scalar $`\psi_n^{-1}`, which is what
{name}`Quotient.sound` needs: Jacobian coordinates scale as $`(u^2x, u^3y, uz)`, and those are
precisely the powers by which {name (full := WeierstrassCurve.Universal.Affine.smulX)}`smulX` and
{name (full := WeierstrassCurve.Universal.Affine.smulY)}`smulY` divide. -/
-- Not `@[simp]`: `Jacobian.point_def` and `Affine.point_def` are both `@[simp]`, so they rewrite
-- `Jacobian.point` inside this left-hand side, so simpNF rejects the tag.
theorem zsmul_point_eq_smulField : (n • Jacobian.point).point = ⟦smulField n⟧ := by
  rw [← fin3_def (smulField n)]
  simp_rw [smulField, smulPoly, Function.comp_def, fin3_def_ext]
  obtain rfl | hn := eq_or_ne n 0
  · simp_rw [zero_zsmul, φ_zero, ω_zero, ψ_zero, map_zero, map_one]
    rfl
  obtain ⟨ns, eq⟩ := Universal.Affine.zsmul_point_eq_smulX_smulY hn
  rw [Jacobian.point_def, ← Point.toAffineAddEquiv_symm_apply,
    ← map_zsmul (Point.toAffineAddEquiv _).symm, eq]
  have hψ : polyToField (curve.ψ n) ≠ 0 := polyToField_ψ_ne_zero hn
  refine Quotient.sound ⟨.mk0 _ (inv_ne_zero hψ), ?_⟩
  simp_rw [Units.smul_def, smul_fin3]
  ext i
  -- `polyToField_apply` is `@[simp]` here; letting it fire would shatter `polyToField (ψ n)`
  -- into `algebraMap _ _ (AdjoinRoot.mk _ _)` and turn `hψ` into a divisibility side goal.
  fin_cases i <;>
    simp [-polyToField_apply, Universal.Affine.smulX_def, Universal.Affine.smulY_def, hψ,
      inv_mul_eq_div]

/-- {name}`smulPoly` at $`0` is the triple $`(1, 1, 0)`. -/
@[simp] lemma smulPoly_zero : smulPoly 0 = ![1, 1, 0] := by simp [smulPoly]

/-- {name}`smulRing` at $`0` is the triple $`(1, 1, 0)`, the universal-ring representation of the
point at infinity. -/
@[simp] lemma smulRing_zero : smulRing 0 = ![1, 1, 0] := by
  simp [smulRing, comp_fin3]

/-- {name}`smulField` at $`0` is the triple $`(1 : 1 : 0)`, the point at infinity. -/
@[simp] lemma smulField_zero : smulField 0 = ![1, 1, 0] := by
  simp [smulField, comp_fin3]

/-- *The $`Z`-coordinate of Mathlib's Jacobian doubling formula at $`(\varphi_n, \omega_n, \psi_n)`
is $`\psi_{2n}`* — already in the polynomial ring, with no reduction modulo the Weierstrass
polynomial. -/
-- `dblZ` is `Z * (Y - negY)`, which at this triple is `ψₙ * (2ωₙ + a₁φₙψₙ + a₃ψₙ³)`; `ω_spec`
-- names the second factor `ψc n` and `ψ_mul_ψc` multiplies the two into `ψ₂ₙ`. `ω_spec` is stated
-- with `CC curve.aᵢ` and `negY_eq` produces `curvePoly.aᵢ`; the two agree definitionally, so the
-- certificate is taken at the ascribed type rather than rewritten across.
lemma dblZ_smulPoly : dblZ curvePoly (smulPoly n) = curve.ψ (2 * n) := by
  have key : 2 * curve.ω n + curvePoly.a₁ * curve.φ n * curve.ψ n
      + curvePoly.a₃ * curve.ψ n ^ 3 = curve.ψc n := curve.ω_spec n
  rw [← ψ_mul_ψc, ← key]
  simp only [dblZ, smulPoly, negY_eq, fin3_def_ext]
  ring

/-- The triple $`(\varphi_n : \omega_n : \psi_n)` is a nonsingular Jacobian point representative of
the universal curve, for every {lean}`n` — it represents $`n \cdot (X, Y)`, which is a point of the
curve. -/
lemma nonsingular_smulField : Nonsingular pointedCurve (smulField n) := by
  rw [← nonsingularLift_iff]
  simpa only [zsmul_point_eq_smulField] using (n • Jacobian.point).nonsingular

/-- *Mathlib's Jacobian doubling formula sends $`(\varphi_n : \omega_n : \psi_n)` to
$`(\varphi_{2n} : \omega_{2n} : \psi_{2n})`*, as an equality of triples and not merely of the points
they represent. -/
-- At `n = 0` the triple is `(1, 1, 0)` and `dblXYZ_of_Z_eq_zero` applies. Otherwise both sides
-- have `Z`-coordinate `ψ₂ₙ ≠ 0` (`dblZ_smulPoly`), so `equiv_iff_eq_of_Z_eq` upgrades an equality
-- of point classes to one of triples, and the two classes agree because both represent
-- `(2 * n) • (X, Y)`.
lemma dblXYZ_smulField : dblXYZ pointedCurve (smulField n) = smulField (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [mul_zero, dblXYZ_of_Z_eq_zero nonsingular_smulField.1 (by simp), smulField_zero]
    simp
  refine (equiv_iff_eq_of_Z_eq ?_ (polyToField_ψ_ne_zero (mul_ne_zero two_ne_zero hn))).mp
    (Quotient.exact ?_)
  -- `equiv_iff_eq_of_Z_eq` compares two `Z` components; `dblXYZ_Z` rewrites the left one and
  -- `smulField_Z` the right.
  · rw [dblXYZ_Z, smulField_Z, ← dblZ_smulPoly, ← map_dblZ polyToField (smulPoly n)]
    simp only [map_polyToField]
  · have h2 : ((2 : ℤ) • (n • Jacobian.point)).point = ⟦dblXYZ pointedCurve (smulField n)⟧ := by
      rw [two_zsmul, Point.add_point, zsmul_point_eq_smulField, addMap_eq, add_self]
    exact h2.symm.trans <|
      (congrArg Point.point (mul_zsmul Jacobian.point 2 n).symm).trans zsmul_point_eq_smulField

/-- The doubling identity over the universal *ring*, where it is a statement about polynomials
modulo the Weierstrass polynomial rather than about rational functions. -/
-- `Universal.Ring` embeds in `Universal.Field`, so the field statement implies this one; the two
-- sides are compared coordinatewise through `Function.Injective.comp_left`.
lemma dblXYZ_smulRing : dblXYZ curveRing (smulRing n) = smulRing (2 * n) := by
  refine (IsFractionRing.injective Universal.Ring Universal.Field).comp_left ?_
  beta_reduce
  rw [← map_dblXYZ]
  simp only [algebraMap_comp_smulRing]
  exact dblXYZ_smulField

/-- *The $`Z`-coordinate of Mathlib's Jacobian addition formula at $`(\varphi_m, \omega_m, \psi_m)`
and $`(\varphi_n, \omega_n, \psi_n)` is $`\psi_{n+m}\psi_{n-m}`*, again already in the polynomial
ring. -/
-- The certificate is the elliptic-sequence relation of the universal `ψ` family at `(n, m, 1)`.
-- `linear_combination` is unavailable over `Poly`: instance search gives up on the triple-nested
-- `(MvPolynomial Coeff ℤ)[X][Y]` and reports no `IsRightCancelAdd`, so the certificate is
-- discharged through `sub_eq_zero` and `ring` instead.
lemma addZ_smulPoly : addZ (smulPoly m) (smulPoly n) = curve.ψ (n + m) * curve.ψ (n - m) := by
  have key := curve.isEllipticNet_ψ.isEllipticSequence n m 1
  simp only [IsEllipticNet.rel, add_zero, ψ_one] at key
  symm
  rw [← sub_eq_zero, ← key, addZ]
  simp only [smulPoly, fin3_def_ext, WeierstrassCurve.φ]
  ring

/-- *Negating the index negates the point*: the triple at $`-n` is Mathlib's Jacobian negation of
the triple at {lean}`n`, rescaled by $`-1`. -/
-- Coordinatewise, so that each coordinate's rule is visible: `φ_neg`, `ω_neg` and `ψ_neg`. The
-- `(-1)ᵏ` factors are cleared by `ring` rather than `simp`, because instance search finds no
-- `HasDistribNeg Poly` and the sign simp set therefore does not fire here.
@[simp] lemma smulPoly_neg : smulPoly (-n) = (-1 : Poly) • neg curvePoly (smulPoly n) := by
  -- `fin_cases` leaves the index as `⟨i, ⋯⟩` rather than the numeral, which `simp only` with
  -- explicit `Matrix.cons_val_*` lemmas cannot match; the default `simp` set can, via the
  -- `Fin.reduceFinMk` simproc, after which the tuple projections and `ring` finish all three.
  funext i
  fin_cases i <;> simp [smulPoly, smul_fin3, neg, negY] <;> ring

/-- The negation rule over the universal ring. -/
@[simp] lemma smulRing_neg :
    smulRing (-n) = (-1 : Universal.Ring) • neg curveRing (smulRing n) := by
  simp_rw [smulRing, smulPoly_neg, comp_smul, ← WeierstrassCurve.Jacobian.map_neg, map_neg,
    map_one]
  rfl

/-- The negation rule over the universal field. -/
-- Obtained from `smulRing_neg` rather than from `smulPoly_neg` directly: `algebraMap_comp_smulRing`
-- lands the composite on `smulField` on the nose, where routing through `polyToField` would leave
-- a `curvePoly.map polyToField` to discharge.
@[simp] lemma smulField_neg :
    smulField (-n) = (-1 : Universal.Field) • neg pointedCurve (smulField n) := by
  rw [← algebraMap_comp_smulRing, smulRing_neg, comp_smul, ← WeierstrassCurve.Jacobian.map_neg,
    algebraMap_comp_smulRing, map_neg, map_one]
  rfl

/-- *Mathlib's Jacobian addition formula at $`(\varphi_m : \omega_m : \psi_m)` and
$`(\varphi_n : \omega_n : \psi_n)` returns $`(\varphi_{n+m} : \omega_{n+m} : \psi_{n+m})`, scaled by
$`\psi_{n-m}`.* The scaling is genuine: {name}`addXYZ` is homogeneous, and the representative it
produces is the canonical triple only up to that factor. -/
-- Three cases. At `m = n` the formula degenerates to `(0, 0, 0)` and so does the right-hand side,
-- since `ψ₀ = 0`. At `n = -m` the second triple is the Jacobian negation of the first rescaled
-- by `-1` (`smulField_neg`); `addXYZ_smul` turns that factor into `(-1) ^ 2 = 1`, so `addXYZ_neg`
-- applies and both sides are the point at infinity scaled by `ψ₋₂ₘ = -ψ₂ₘ`. Otherwise both sides
-- have `Z`-coordinate `ψₙ₊ₘψₙ₋ₘ ≠ 0` and represent `(n + m) • (X, Y)`, exactly as in
-- `dblXYZ_smulField`.
lemma addXYZ_smulField :
    addXYZ pointedCurve (smulField m) (smulField n) =
      polyToField (curve.ψ (n - m)) • smulField (n + m) := by
  obtain rfl | h := eq_or_ne m n
  · rw [sub_self, ψ_zero, map_zero, addXYZ_self nonsingular_smulField.1, smul_fin3]
    simp
  obtain rfl | ne_neg := eq_or_ne n (-m)
  · rw [← one_smul Universal.Field (smulField m), smulField_neg, neg_add_cancel, addXYZ_smul,
      one_mul, neg_one_sq, addXYZ_neg nonsingular_smulField.1, one_smul,
      show (-m - m : ℤ) = -(2 * m) by ring, ψ_neg, map_neg polyToField, ← dblZ_smulPoly,
      ← map_dblZ polyToField (smulPoly m), smulField_zero]
    simp only [map_polyToField]
  refine (equiv_iff_eq_of_Z_eq ?_ ?_).mp (Quotient.exact ?_)
  -- Same shape as `dblXYZ_smulField`, with a scaled right-hand side. Mathlib's Jacobian action is
  -- *weighted* — `smul_fin3 : u • P = ![u ^ 2 * P x, u ^ 3 * P y, u * P z]` — so the `Z` component
  -- takes a single factor of `u`, which is the third component of `smul_fin3_ext`.
  · rw [addXYZ_Z,
      (smul_fin3_ext (smulField (n + m)) (polyToField (curve.ψ (n - m)))).2.2, smulField_Z]
    have hF := congrArg polyToField (addZ_smulPoly (m := m) (n := n))
    simp only [addZ, smulPoly, smulField, Function.comp_def, map_sub polyToField,
      map_mul polyToField, map_pow polyToField] at hF ⊢
    linear_combination hF
  -- The nonvanishing side-goal is that same scaled projection, rewritten the same way.
  · rw [(smul_fin3_ext (smulField (n + m)) (polyToField (curve.ψ (n - m)))).2.2, smulField_Z]
    exact mul_ne_zero (polyToField_ψ_ne_zero (by omega)) (polyToField_ψ_ne_zero (by omega))
  · have hne : ¬ smulField m ≈ smulField n := fun hequiv ↦ h <| zsmul_point_injective <|
      Point.ext_iff.mpr <| by
        rw [zsmul_point_eq_smulField, zsmul_point_eq_smulField]
        exact Quotient.sound hequiv
    have hadd : (m • Jacobian.point + n • Jacobian.point).point
        = ⟦addXYZ pointedCurve (smulField m) (smulField n)⟧ := by
      rw [Point.add_point, zsmul_point_eq_smulField, zsmul_point_eq_smulField, addMap_eq,
        add_of_not_equiv hne]
    rw [smul_eq _ (polyToField_ψ_ne_zero (sub_ne_zero_of_ne h.symm)).isUnit,
      ← zsmul_point_eq_smulField, add_comm, add_zsmul, hadd]

/-- *The addition identity over the universal ring.* {name}`addXYZ` carries the triples at {lean}`m`
and {lean}`n` to the triple at $`n + m`, scaled by $`\psi_{n-m}`: an equality in
{name}`Universal.Ring`, not merely of the points the triples represent. The scaling factor is
genuine — {name}`addXYZ` is homogeneous, so the representative it returns is the canonical triple
only up to that factor. -/
-- By the same fraction-field injection as `dblXYZ_smulRing`.
lemma addXYZ_smulRing :
    addXYZ curveRing (smulRing m) (smulRing n) =
      AdjoinRoot.mk curve.polynomial (curve.ψ (n - m)) • smulRing (n + m) := by
  refine (IsFractionRing.injective Universal.Ring Universal.Field).comp_left ?_
  beta_reduce
  rw [← map_addXYZ, comp_smul, ← polyToField_apply]
  simp only [algebraMap_comp_smulRing]
  exact addXYZ_smulField

end WeierstrassCurve.Universal.Jacobian
