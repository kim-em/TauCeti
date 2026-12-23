/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.TautologicalPoint
-- Both `ΨSq ≠ 0` lemmas are used only inside proofs below, so both imports are private:
-- Mathlib's `ΨSq_ne_zero` for the characteristic-conditional discharge, and this repository's
-- `ΨSq_ne_zero_of_Δ_ne_zero` for the characteristic-free one.
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Coprimality
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate pullback of multiplication by $`n`, for every nonzero $`n`

{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic` gives the identity coordinate
pullback and {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic`
gives the Frobenius one. This file gives $`[n]`: multiplication by $`n` pulls back to a map
{forward_lean (ns := TauCeti.Isogeny)}`W.CoordinateRing →ₐ[F] W.FunctionField`
wherever $`\psi_n` does not vanish at the generic point.

*That non-vanishing is available for every $`n \ne 0` once the curve is nonsingular*, so this file
constructs $`[n]` in every characteristic, $`[p]` in characteristic $`p` included. Two lemmas
discharge it and neither subsumes the other:
{forward (full := TauCeti.Isogeny.psiFunctionField_ne_zero)}`psiFunctionField_ne_zero` from
$`(n : F) \ne 0`, which needs no nonsingularity, and
{forward (full := TauCeti.Isogeny.psiFunctionField_ne_zero_of_Δ_ne_zero)}`psiFunctionField_ne_zero_of_Δ_ne_zero`
from $`\Delta(W) \ne 0` and $`n \ne 0`, which needs no hypothesis on the characteristic.
{forward (full := TauCeti.Isogeny.mulByIntPullback)}`mulByIntPullback` itself, and everything it is
built from, carry neither: they ask for {forward}`TauCeti.Isogeny.psiFunctionField` of $`W` and $`n`
to be nonzero directly.

The construction is the division-polynomial formula read at the _generic_ point. The coordinate ring
{name}`WeierstrassCurve.Affine.CoordinateRing` of $`W` is $`F[X][Y]` modulo the Weierstrass
relation, so the pair $`(X, Y)` is itself a point of $`W` over the function field
{name}`WeierstrassCurve.Affine.FunctionField` of $`W` — the generic point. $`n` times it has
coordinates $`\varphi_n / \psi_n^2` and $`\omega_n / \psi_n^3` by the division-polynomial formulas,
and sending $`X` and $`Y` there is exactly a coordinate pullback.

## What is not here

The {name (full := TauCeti.CoordinatePullback.MapsInfinity)}`MapsInfinity` condition, and so $`[n]`
as an {name}`TauCeti.Isogeny` from $`W` to $`W`, are not proved here. Neither criterion
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic` offers applies directly:
{name (full := TauCeti.CoordinatePullback.mapsInfinity_of_pow)}`mapsInfinity_of_pow` wants a fixed
power of every coordinate function to be pulled back, which is the Frobenius shape and not this one,
and
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic")}`TauCeti.CoordinatePullback.mapsInfinity_iff_isEquiv_comap_infinityPlace`
wants the induced map of *function fields*, which is available only after the pullback below is
known injective. That chain — injectivity, the function-field map, then the place comparison — is
its own topic and its own file. Note the order of dependence:
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FunctionField` proves
transcendence, injectivity and the field pullback for _any_ isogeny, but each of those consumes
{name (full := TauCeti.Isogeny.mapsInfinity)}`mapsInfinity`, so none of them can be used to
establish it.

Every definition here is paired with an equation lemma
({forward}`TauCeti.Isogeny.psiFunctionField_def`, {forward}`TauCeti.Isogeny.omegaFunctionField_def`,
{forward}`TauCeti.Isogeny.phiFunctionField_def`, {forward}`TauCeti.Isogeny.psicFunctionField_def`,
{forward}`TauCeti.Isogeny.mulByIntX_def` and {forward}`TauCeti.Isogeny.mulByIntY_def`), because the
body of a definition is not exposed across the module boundary even inside a
{syntax command}`public section`: a downstream
{tactic}`simp only [mulByIntX]` is rejected with _Expected a definition with an exposed body_.
Without them the file cannot be computed with from outside at all.

One fact is the whole content here:
{forward (full := TauCeti.Isogeny.equation_mulByInt)}`equation_mulByInt`, that the pair
$`(\varphi_n/\psi_n^2, \omega_n/\psi_n^3)` satisfies the equation of the base-changed curve. It is
_not_ a polynomial identity to be checked; it holds because $`n \cdot P` is a point of the curve
whenever $`P` is, which is {name}`WeierstrassCurve.zsmul_point_eq_smulEval` at the generic point.

That the generic point is itself a point of the curve — the other half of the argument — lives
in {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic` as
{name}`WeierstrassCurve.Affine.equation_genericX_genericY`,
since it is about $`W` and not about $`[n]`.

## Main definitions

* {forward}`TauCeti.Isogeny.mulByIntX`, {forward}`TauCeti.Isogeny.mulByIntY`: the rational
  expressions $`\varphi_n/\psi_n^2` and $`\omega_n/\psi_n^3`, the coordinates of $`[n]` at the
  generic point where $`\psi_n \ne 0`.
* {forward}`TauCeti.Isogeny.mulByIntPullback`: the coordinate pullback of $`[n]`, given
  $`\psi_n \ne 0`.
* {forward}`TauCeti.Isogeny.mulByIntPullbackOfNeZero`: its specialisation to $`n \ne 0` on an
  elliptic curve, where the non-vanishing is discharged.

The generic point itself ({name (full := WeierstrassCurve.Affine.genericX)}`genericX`,
{name (full := WeierstrassCurve.Affine.genericY)}`genericY`) is not defined here; it is
{name}`WeierstrassCurve.Affine`'s, in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic`.

## Main results

* {forward}`TauCeti.Isogeny.equation_mulByInt`: the coordinates of $`[n]` satisfy the equation of
  $`W` over its function field.
* {forward}`TauCeti.Isogeny.psiFunctionField_two_mul`:
  $`\psi_{2n} = \mathrm{pre}\Psi_{2n} \cdot \psi_2` at the generic point.
* {forward}`TauCeti.Isogeny.psiFunctionField_ne_zero`: $`\psi_n` does not vanish at the generic
  point when $`(n : F) \ne 0`, needing no nonsingularity.
* {forward}`TauCeti.Isogeny.psiFunctionField_ne_zero_of_Δ_ne_zero`: the same conclusion from
  $`\Delta(W) \ne 0` and $`n \ne 0`, with no hypothesis on the characteristic. These are the two
  discharges of {forward (full := TauCeti.Isogeny.mulByIntPullback)}`mulByIntPullback`'s hypothesis;
  neither subsumes the other.
* {forward}`TauCeti.Isogeny.phiFunctionField_eq_algebraMap`: $`\Phi_n` at the generic point is the
  image of the univariate $`\Phi_n`, the companion of
  {forward (full := TauCeti.Isogeny.psiFunctionField_sq)}`psiFunctionField_sq` for the numerator.
* {forward}`TauCeti.Isogeny.mulByIntX_mul_aeval_ΨSq`: the coordinate identity
  $`[n]^*x \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)` at the generic point, where $`\psi_n` does not
  vanish.
* {forward}`TauCeti.Isogeny.mulByIntPullback_mk`: the pullback of an arbitrary class, as evaluation
  of a bivariate polynomial at $`(\varphi_n/\psi_n^2, \omega_n/\psi_n^3)`, with
  {forward}`TauCeti.Isogeny.mulByIntPullback_X` and {forward}`TauCeti.Isogeny.mulByIntPullback_Y`
  its values on the two coordinates.
* {forward}`TauCeti.Isogeny.tautologicalPoint_mulByIntPullback`: the tautological point of $`[n]` is
  $`n \cdot` the generic point. It lives here, next to the Jacobian-coordinate lemmas it is proved
  from, which stay private.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.4 and the
  division-polynomial formulas of Exercise 3.7.
* Adapted from the AINTLIB HasseWeil project (Chris Birkbeck),
  [HasseWeil/MulByIntPullback.lean](https://github.com/CBirkbeck/AINTLIB), Apache-2.0, at commit
  [513e83879e2f8cbc626eb9e04d660e92be16ccba][AINTLIB-513e838], declarations
  [x\_gen][AINTLIB-42], [y\_gen][AINTLIB-46], [W\_KE][AINTLIB-51],
  [generic\_equation][AINTLIB-81], [Φ\_ff][AINTLIB-57], [ΨSq\_ff][AINTLIB-60],
  [ψ\_ff][AINTLIB-63], [ω\_ff][AINTLIB-66], [mulByInt\_x][AINTLIB-70],
  [mulByInt\_y][AINTLIB-73], [mulByInt\_xHom][AINTLIB-76],
  [mulByInt\_weierstrass][AINTLIB-276] and [mulByInt\_coordHom][AINTLIB-304]. The source stops
  at a {name}`RingHom` out of the coordinate ring and then builds its own function-field pullback,
  injectivity and transcendence statements by hand; here the ring hom is upgraded to the
  {name}`AlgHom` that {name}`TauCeti.CoordinatePullback` already asks for. The source's
  function-field pullback, injectivity and transcendence are *not* ported and *not* reproved here:
  they are deferred until
  {name (full := TauCeti.CoordinatePullback.MapsInfinity)}`MapsInfinity` is available, because each
  of the corresponding general results in
  {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FunctionField` consumes it. See
  "What is not here".

[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[AINTLIB-42]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L42
[AINTLIB-46]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L46
[AINTLIB-51]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L51
[AINTLIB-57]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L57
[AINTLIB-60]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L60
[AINTLIB-63]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L63
[AINTLIB-66]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L66
[AINTLIB-70]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L70
[AINTLIB-73]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L73
[AINTLIB-76]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L76
[AINTLIB-81]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L81
[AINTLIB-276]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L276
[AINTLIB-304]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/MulByIntPullback.lean#L304
-/

public section

open Polynomial WeierstrassCurve

open scoped Polynomial.Bivariate

namespace TauCeti

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

namespace Isogeny

/-- The image of the division polynomial $`\psi_n` in the function field, i.e. $`\psi_n` evaluated
at the generic point. Its non-vanishing is the hypothesis every construction below carries. -/
noncomputable def psiFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψ n))

/-- The image of the division polynomial $`\omega_n` in the function field. -/
noncomputable def omegaFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ω n))

/-- The image of the division polynomial $`\varphi_n` in the function field. -/
noncomputable def phiFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.φ n))

/-- The image of the complementary division polynomial $`\psi c_n` in the function field. It is the
numerator of the pullback of $`2y + a_1x + a_3` along $`[n]`, by the defining identity
{name}`ω_spec`. -/
noncomputable def psicFunctionField (n : ℤ) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψc n))

/-- The rational division-polynomial expression $`\varphi_n / \psi_n^2`.

This is the $`x`-coordinate of $`[n]` at the generic point exactly when $`\psi_n` does not vanish
there; at a zero of $`\psi_n` the quotient is junk, since $`[n]` sends that point to infinity, which
has no affine coordinate. Every result about it below therefore carries $`\psi_n \ne 0`. -/
noncomputable def mulByIntX (n : ℤ) : W.FunctionField :=
  phiFunctionField W n / psiFunctionField W n ^ 2

/-- The rational division-polynomial expression $`\omega_n / \psi_n^3`, the $`y`-coordinate of
$`[n]` at the generic point under the same proviso as {name}`mulByIntX`: exactly when $`\psi_n` does
not vanish there. -/
noncomputable def mulByIntY (n : ℤ) : W.FunctionField :=
  omegaFunctionField W n / psiFunctionField W n ^ 3

/-- *The defining equation of {name}`psiFunctionField`.* -/
theorem psiFunctionField_def (n : ℤ) : psiFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψ n)) := (rfl)

/-- *The defining equation of {name}`omegaFunctionField`.* -/
theorem omegaFunctionField_def (n : ℤ) : omegaFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ω n)) := (rfl)

/-- *The defining equation of {name}`phiFunctionField`.* -/
theorem phiFunctionField_def (n : ℤ) : phiFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.φ n)) := (rfl)

/-- *The defining equation of {name}`psicFunctionField`.* -/
theorem psicFunctionField_def (n : ℤ) : psicFunctionField W n =
    algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (W.ψc n)) := (rfl)

/-- *$`\Phi_n` at the generic point is the image of the univariate $`\Phi_n`.* -/
theorem phiFunctionField_eq_algebraMap (n : ℤ) :
    phiFunctionField W n = algebraMap F[X] W.FunctionField (W.Φ n) := by
  rw [phiFunctionField_def, Affine.CoordinateRing.mk_φ,
    WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- *The defining equation of {name}`mulByIntX`*: the $`x`-coordinate of $`[n]` is
$`\varphi_n / \psi_n^2`. -/
theorem mulByIntX_def (n : ℤ) :
    mulByIntX W n = phiFunctionField W n / psiFunctionField W n ^ 2 := (rfl)

/-- *The defining equation of {name}`mulByIntY`*: the $`y`-coordinate of $`[n]` is
$`\omega_n / \psi_n^3`. -/
theorem mulByIntY_def (n : ℤ) :
    mulByIntY W n = omegaFunctionField W n / psiFunctionField W n ^ 3 := (rfl)

/-- The $`Z`-coordinate of the Jacobian triple of $`[n]` at the generic point is $`\psi_n`.

Private, like the two below: all three are {tactic}`rw`-lemmas for {forward}`equation_mulByInt` and
{forward}`tautologicalPoint_mulByIntPullback`, which are the public statements of what they add up
to. They are not {attr}`@[simp]` either — {name}`smulEval` is an {kw}`abbrev`, so {tactic}`simp`
unfolds the left-hand side through {name}`Function.comp_apply` and {name}`map_ψ` before these could
fire, and the {name (full := Batteries.Linter.simpNF)}`simpNF` linter rejects them. -/
private theorem smulEval_genericPoint_Z (n : ℤ) :
  smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 2 =
      psiFunctionField W n := by
  dsimp only [smulEval, Function.comp_def]
  -- `W⁄W.FunctionField` abbreviates the mapped curve; expose that spelling for `map_ψ`.
  change ((W.map (algebraMap F W.FunctionField)).ψ n).evalEval W.genericX W.genericY = _
  rw [map_ψ, psiFunctionField]
  exact Affine.evalEval_genericX_genericY W (W.ψ n)

/-- The {name}`X`-coordinate of the Jacobian triple of $`[n]` at the generic point is $`\varphi_n`.
-/
private theorem smulEval_genericPoint_X (n : ℤ) :
    smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 0 =
      phiFunctionField W n := by
  dsimp only [smulEval, Function.comp_def]
  -- `W⁄W.FunctionField` abbreviates the mapped curve; expose that spelling for `map_φ`.
  change ((W.map (algebraMap F W.FunctionField)).φ n).evalEval W.genericX W.genericY = _
  rw [map_φ, phiFunctionField]
  exact Affine.evalEval_genericX_genericY W (W.φ n)

/-- The $`Y`-coordinate of the Jacobian triple of $`[n]` at the generic point is $`\omega_n`. -/
private theorem smulEval_genericPoint_Y (n : ℤ) :
    smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 1 =
      omegaFunctionField W n := by
  dsimp only [smulEval, Function.comp_def]
  -- `W⁄W.FunctionField` abbreviates the mapped curve; expose that spelling for `map_ω`.
  change ((W.map (algebraMap F W.FunctionField)).ω n).evalEval W.genericX W.genericY = _
  rw [map_ω, omegaFunctionField]
  exact Affine.evalEval_genericX_genericY W (W.ω n)

/-- $`\psi_n^2 = \Psi\mathrm{Sq}_n` in the function field: the division polynomial's square is the
univariate {name}`ΨSq`, already known in the coordinate ring as
{name (full := WeierstrassCurve.Affine.CoordinateRing.mk_ψ)}`mk_ψ` followed by
{name (full := WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq)}`mk_Ψ_sq`. -/
@[simp]
theorem psiFunctionField_sq (n : ℤ) : psiFunctionField W n ^ 2 =
      algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W (C (W.ΨSq n))) := by
  rw [psiFunctionField, ← map_pow, Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_Ψ_sq]

/-- *$`\psi_{2n} = \mathrm{pre}\Psi_{2n} \cdot \psi_2` at the generic point.* $`\Psi` at an even
argument is {lean}`C (W.preΨ (2 * n)) * W.ψ₂`, and $`\psi` and $`\Psi` agree in the coordinate ring,
so an even-indexed {name}`psiFunctionField` splits off its {name}`preΨ` factor. -/
theorem psiFunctionField_two_mul (n : ℤ) :
    psiFunctionField W (2 * n) =
      algebraMap F[X] W.FunctionField (W.preΨ (2 * n)) * psiFunctionField W 2 := by
  have h2 : psiFunctionField W 2 =
      algebraMap W.CoordinateRing W.FunctionField (Affine.CoordinateRing.mk W W.ψ₂) := by
    rw [psiFunctionField_def, WeierstrassCurve.ψ_two]
  rw [psiFunctionField_def, Affine.CoordinateRing.mk_ψ, WeierstrassCurve.Ψ, h2]
  simp only [even_two_mul, ite_true, map_mul, Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- *$`\Phi_n` at the generic point is $`\varphi_n`*: the univariate division polynomial evaluated
at the generic coordinate is its image in the function field. -/
@[simp]
theorem aeval_genericX_Φ (n : ℤ) : aeval W.genericX (W.Φ n) = phiFunctionField W n := by
  rw [phiFunctionField_eq_algebraMap, W.algebraMap_eq_aeval_genericX]

/-- *$`\Psi\mathrm{Sq}_n` at the generic point is $`\psi_n^2`.* -/
@[simp]
theorem aeval_genericX_ΨSq (n : ℤ) : aeval W.genericX (W.ΨSq n) = psiFunctionField W n ^ 2 := by
  rw [psiFunctionField_sq, WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    W.algebraMap_eq_aeval_genericX]

/-- *The coordinate identity at the generic point*:
$`[n]^*x \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)`. -/
theorem mulByIntX_mul_aeval_ΨSq (n : ℤ) (hn : psiFunctionField W n ≠ 0) :
    mulByIntX W n * aeval W.genericX (W.ΨSq n) = aeval W.genericX (W.Φ n) := by
  rw [aeval_genericX_Φ, aeval_genericX_ΨSq, mulByIntX_def]
  exact div_mul_cancel₀ _ (pow_ne_zero 2 hn)

/-- *The coordinates of $`[n]` satisfy the equation of {lean}`W` over its function field.*

This is the fact that makes $`[n]` a coordinate pullback at all, and it is _not_ a polynomial
identity: it holds because $`n \cdot P` is again a point of the curve whenever $`P` is. Concretely,
{name}`zsmul_point_eq_smulEval` identifies $`n \cdot (\text{generic point})` with the Jacobian class
of $`(\varphi_n : \omega_n : \psi_n)`, that class is nonsingular because it is a point, and
$`\psi_n \ne 0` lets it be read in affine coordinates — where it becomes exactly this equation. -/
theorem equation_mulByInt [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    (W⁄W.FunctionField).toAffine.Equation (mulByIntX W n) (mulByIntY W n) := by
  have hns := W.nonsingular_genericX_genericY
  have hsmul : Jacobian.Nonsingular (W⁄W.FunctionField).toAffine.toJacobian
      (smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n) :=
    nonsingular_smulEval _ hns n
  have hZ : smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 2 ≠ 0 := by
    rw [smulEval_genericPoint_Z]; exact hn
  have hJ := (Jacobian.equation_of_Z_ne_zero hZ).mp hsmul.1
  rwa [smulEval_genericPoint_X, smulEval_genericPoint_Y, smulEval_genericPoint_Z,
    ← mulByIntX_def, ← mulByIntY_def] at hJ

/-- If $`\psi_n` vanishes at the generic point then $`\Psi\mathrm{Sq}_n` is the zero polynomial.
Both discharge lemmas below reduce to this and then cite a non-vanishing of $`\Psi\mathrm{Sq}_n`;
they differ only in which one, so the transport through the coordinate ring lives here once. -/
private theorem ΨSq_eq_zero_of_psiFunctionField_eq_zero {n : ℤ}
    (h : psiFunctionField W n = 0) : W.ΨSq n = 0 := by
  have hzero : algebraMap W.CoordinateRing W.FunctionField
      (Affine.CoordinateRing.mk W (C (W.ΨSq n))) = 0 := by
    rw [← psiFunctionField_sq, h, zero_pow two_ne_zero]
  rw [AdjoinRoot.mk_C] at hzero
  exact FaithfulSMul.algebraMap_injective F[X] W.CoordinateRing
    ((FaithfulSMul.algebraMap_injective W.CoordinateRing W.FunctionField
      (hzero.trans (map_zero _).symm)).trans (map_zero _).symm)

/-- *$`\psi_n` does not vanish at the generic point* when the image of {lean}`n` in {lean}`F` is
nonzero.

The hypothesis is on {lean}`n` in {lean}`F`, not on {lean}`n` in $`\mathbb{Z}`: in characteristic
$`p` it excludes $`n = p`. It asks nothing about nonsingularity, which is what keeps it useful where
{forward}`psiFunctionField_ne_zero_of_Δ_ne_zero` does not apply; neither of the two subsumes the
other. The restriction is inherited from Mathlib's {name}`WeierstrassCurve.ΨSq_ne_zero`, and every
non-vanishing lemma in Mathlib's division-polynomial development is conditional the same way —
{name}`preΨ_ne_zero`, {name}`ΨSq_ne_zero`, {name}`Ψ₃_ne_zero`, {name}`preΨ₄_ne_zero` — because each
is proved from a leading coefficient ({lean}`(W.ΨSq n).coeff (n.natAbs ^ 2 - 1) = n ^ 2`), exactly
what vanishes when $`p \mid n`. -/
theorem psiFunctionField_ne_zero {n : ℤ} (hn : (n : F) ≠ 0) : psiFunctionField W n ≠ 0 :=
  fun h ↦ WeierstrassCurve.ΨSq_ne_zero W hn (ΨSq_eq_zero_of_psiFunctionField_eq_zero W h)

/-- *$`\psi_n` does not vanish at the generic point of a nonsingular curve, for every $`n \ne 0`* —
in every characteristic, $`p \mid n` included.

This is the characteristic-free discharge of {forward}`mulByIntPullback`'s hypothesis, and it is
what lets this file construct $`[p]` in characteristic $`p`. It trades the condition on the
characteristic for nonsingularity: {name}`ΨSq_ne_zero_of_Δ_ne_zero` gets $`\Psi\mathrm{Sq}_n \ne 0`
from {lean}`W.Δ ≠ 0` by way of {lean}`IsCoprime (W.Φ n) (W.ΨSq n)` (Silverman, Exercise III.3.7),
which reads the non-vanishing off coprimality rather than off a leading coefficient. $`\Delta \ne 0`
is stated as a hypothesis rather than taken as {lean}`[W.IsElliptic]` so that the lemma matches its
supplier; {forward}`mulByIntPullbackOfNeZero` supplies it from the instance. -/
theorem psiFunctionField_ne_zero_of_Δ_ne_zero (hΔ : W.Δ ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    psiFunctionField W n ≠ 0 :=
  fun h ↦ WeierstrassCurve.ΨSq_ne_zero_of_Δ_ne_zero W hΔ hn
    (ΨSq_eq_zero_of_psiFunctionField_eq_zero W h)

/-- *The coordinate pullback of $`[n]`.* The point $`(\varphi_n/\psi_n^2, \omega_n/\psi_n^3)` over
{lean}`W.FunctionField`, which {name}`equation_mulByInt` says lies on {lean}`W`, defines a pullback
through {name}`WeierstrassCurve.Affine.CoordinateRing.evalAlgHom`.

The hypothesis is the weakest one the construction uses: $`\psi_n` must not vanish at the generic
point, which is what makes $`\varphi_n/\psi_n^2` and $`\omega_n/\psi_n^3` defined. Two lemmas
discharge it — {name}`psiFunctionField_ne_zero` and {name}`psiFunctionField_ne_zero_of_Δ_ne_zero` —
and {forward}`mulByIntPullbackOfNeZero` is the packaged form. -/
noncomputable def mulByIntPullback [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    CoordinatePullback W W :=
  Affine.CoordinateRing.evalAlgHom (equation_mulByInt W hn)

/-- *The coordinate pullback of $`[n]` for every $`n \ne 0`*, the non-vanishing hypothesis of
{name}`mulByIntPullback` being discharged by {name}`psiFunctionField_ne_zero_of_Δ_ne_zero`. This is
the specialisation to use unless you can supply $`\psi_n \ne 0` yourself.

The hypothesis is on {lean}`n` in $`\mathbb{Z}`, so this does give $`[p]` in characteristic $`p`.
Nonsingularity comes from the {lean}`[W.IsElliptic]` instance the definition already carried, which
is why taking $`n \ne 0` here is a strict weakening of the earlier $`(n : F) \ne 0` and costs
nothing. -/
noncomputable abbrev mulByIntPullbackOfNeZero [W.IsElliptic] {n : ℤ} (hn : n ≠ 0) :
    CoordinatePullback W W :=
  mulByIntPullback W (psiFunctionField_ne_zero_of_Δ_ne_zero W W.isUnit_Δ.ne_zero hn)

/-- *The pullback of $`[n]` on an arbitrary class*: the class of a bivariate polynomial {lean}`p`
goes to {lean}`p` evaluated at $`(\varphi_n/\psi_n^2, \omega_n/\psi_n^3)` over the function field.
This is the general evaluation rule; {forward}`mulByIntPullback_X` and {forward}`mulByIntPullback_Y`
are its two special cases. -/
@[simp]
theorem mulByIntPullback_mk [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) (p : F[X][Y]) :
    mulByIntPullback W hn (Affine.CoordinateRing.mk W p) =
      (p.map (mapRingHom (algebraMap F W.FunctionField))).evalEval (mulByIntX W n)
        (mulByIntY W n) :=
  Affine.CoordinateRing.evalAlgHom_mk _ p

/-- The pullback of $`[n]` sends the class of {name}`X` to $`\varphi_n/\psi_n^2`.

Stated with {name}`AdjoinRoot.of`, not {lean}`algebraMap F[X] W.CoordinateRing`, because
{name}`AdjoinRoot.algebraMap_eq` is itself a {tactic}`simp` lemma: a goal mentioning the class of
{name}`X` is already normalised this way by the time this fires. -/
@[simp]
theorem mulByIntPullback_X [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    mulByIntPullback W hn (AdjoinRoot.of W.polynomial X) = mulByIntX W n := by
  simp [mulByIntPullback]

/-- The pullback of $`[n]` sends the class of $`Y` to $`\omega_n/\psi_n^3`. -/
@[simp]
theorem mulByIntPullback_Y [W.IsElliptic] {n : ℤ} (hn : psiFunctionField W n ≠ 0) :
    mulByIntPullback W hn (AdjoinRoot.root W.polynomial) = mulByIntY W n := by
  simp [mulByIntPullback]

section TautologicalPoint

open _root_.WeierstrassCurve.Affine

/-- *The tautological point of $`[n]` is {lean}`n` times the generic point.* -/
@[simp]
theorem tautologicalPoint_mulByIntPullback [W.IsElliptic] {n : ℤ}
    (hn : psiFunctionField W n ≠ 0) :
    (mulByIntPullback W hn).tautologicalPoint = n • W.genericPoint := by
  have hns' : (W⁄W.FunctionField).toAffine.Nonsingular (mulByIntX W n) (mulByIntY W n) :=
    equation_iff_nonsingular.mp (equation_mulByInt W hn)
  have hnsEval : Jacobian.Nonsingular (W⁄W.FunctionField).toAffine.toJacobian
      (smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n) :=
    nonsingular_smulEval _ W.nonsingular_genericX_genericY n
  have hpoint : n • Jacobian.Point.fromAffine
        (Affine.Point.some _ _ W.nonsingular_genericX_genericY) =
      (⟨(Jacobian.nonsingularLift_iff _).2 hnsEval⟩ :
        (W⁄W.FunctionField).toAffine.toJacobian.Point) := by
    rw [Jacobian.Point.ext_iff]
    exact zsmul_point_eq_smulEval _ W.nonsingular_genericX_genericY n
  have hZ : smulEval (W⁄W.FunctionField).toAffine W.genericX W.genericY n 2 ≠ 0 := by
    rw [smulEval_genericPoint_Z]
    exact hn
  have hsmul : n • W.genericPoint = Affine.Point.some _ _ hns' := by
    have h := congrArg (Jacobian.Point.toAffineAddEquiv (W⁄W.FunctionField)) hpoint
    simp only [map_zsmul, Jacobian.Point.toAffineAddEquiv_apply] at h
    rw [Jacobian.Point.fromAffine_some, Jacobian.Point.toAffineLift_some] at h
    rw [Jacobian.Point.toAffineLift_of_Z_ne_zero hZ] at h
    simpa only [genericPoint_eq_some, smulEval_genericPoint_X, smulEval_genericPoint_Y,
      smulEval_genericPoint_Z, mulByIntX_def, mulByIntY_def] using h
  rw [hsmul]
  refine Point.eq_of_coords (CoordinatePullback.tautologicalPoint_ne_zero _)
    (Point.some_ne_zero _) ?_ ?_
  · rw [CoordinatePullback.xCoord_tautologicalPoint, Point.xCoord_some, mulByIntPullback_X]
  · rw [CoordinatePullback.yCoord_tautologicalPoint, Point.yCoord_some, mulByIntPullback_Y]

end TautologicalPoint

end Isogeny

end TauCeti
