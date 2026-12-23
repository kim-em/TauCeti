/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant polynomial of a Weierstrass curve

This file defines the polynomial

$`\operatorname{invar} = 6 X^2 + b_2 X + b_4`

and proves the division-polynomial identities that pin it down, together with the one identity
connecting $`\varphi` and $`\psi` to {name}`IsEllipticNet.invarDenom`. They are the first stage of
the $`\omega` family of division polynomials, which gives the $`Y` coordinate of scalar
multiplication in Jacobian coordinates.

Throughout, $`\psi` is Mathlib's division-polynomial sequence {name}`WeierstrassCurve.ψ`, and
nothing here uses or asserts that it is an elliptic net or an elliptic sequence.
{name}`IsEllipticNet.invarNum` and {name}`IsEllipticNet.invarDenom` are defined for an *arbitrary*
sequence — $`\operatorname{invarDenom}(W, s, n)` is $`W(n + s) \cdot W(n) \cdot W(n - s)` — so
applying {name (full := IsEllipticNet.invarDenom)}`invarDenom` to $`\psi` is the use of a formula,
not an ellipticity hypothesis; the namespace is where those formulas live, not a claim about
$`\psi`.

The name {forward (full := WeierstrassCurve.invar)}`invar` records where the polynomial comes from,
and that origin is motivation rather than anything established below: for a sequence that _is_ an
elliptic net, and over a field where the relevant denominators are nonzero,
{name (full := IsEllipticNet.invarNum)}`invarNum` divided by
{name (full := IsEllipticNet.invarDenom)}`invarDenom` is independent of the index — that is the
cancellation of {name}`IsEllipticNet.invarNum_mul_invarDenom` — and its value modulo the
Weierstrass polynomial is $`6 X^2 + b_2 X + b_4`. Neither the hypothesis nor that conclusion is
proved here, and over a {name}`CommRing` the quotient need not exist at all. What this
file proves are the polynomial identities listed below.

## Main definitions

* {forward}`WeierstrassCurve.invar`: the invariant polynomial $`6 X^2 + b_2 X + b_4`.

## Main results

* {forward}`WeierstrassCurve.preΨ₄_add_Ψ₂Sq_sq`:
  $`\operatorname{pre}\Psi_4 + (\Psi_2^{\mathrm{Sq}})^2 = \operatorname{invar} \cdot \Psi_3`, the
  identity that pins {forward (full := WeierstrassCurve.invar)}`invar` down. Its certificate is the
  $`b`-relation $`4 b_8 = b_2 b_6 - b_4^2`.
* {forward}`WeierstrassCurve.preΨ₄_add_ψ₂_pow_four`: the same identity in the bivariate ring, where
  it acquires a multiple of the Weierstrass polynomial.
* {forward}`WeierstrassCurve.C_Ψ₃`: $`\Psi_3` through the partial derivatives of the Weierstrass
  polynomial.
* {forward}`WeierstrassCurve.Affine.CoordinateRing.mk_preΨ₄_add_ψ₂_pow_four`: the bivariate identity
  in the coordinate ring, where the multiple of the Weierstrass polynomial vanishes; with
  {forward}`WeierstrassCurve.map_invar` and
  {forward (full := WeierstrassCurve.baseChange_invar)}`baseChange_invar`, the naturality the
  surrounding division-polynomial API provides for its other objects.
* {forward}`WeierstrassCurve.φ_mul_ψ`:
  $`\varphi(n) \cdot \psi(n) = X \psi(n)^3 - \operatorname{invarDenom}(\psi, 1, n)`, which is what
  connects the division polynomials to the invariant denominator formula evaluated at $`\psi`.

## What is deliberately not here

{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω`
itself and its API —
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω_spec`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω_def`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.two_mul_ω`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ψc`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ψc_def`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ψ_mul_ψc`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω_zero`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω_one`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ψc_neg`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.map_ψc`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.map_ω`,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω_neg`
— are *not* in this file; they live in
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega`. $`\omega` is
defined through
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant")}`IsEllipticNet.reducedInvarDenom`
and
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant")}`IsEllipticNet.complEDS₂Aux`,
so it belongs above the reduced-invariant layer rather than beside these identities. Every input
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω_spec`
consumes exists by name — the source's chain from the reduced invariant of {name}`normEDS` back
through the invariant to its elliptic-net property has landed in full as
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant")}`IsEllipticNet.reducedInvarNum_eq_reducedInvarDenom_mul`
({module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.ReducedInvariant`) ←
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.NormEDS")}`IsEllipticNet.invarNum_normEDS_one_mul_eq_invarDenom_mul`
← {name (full := IsEllipticNet.invarNum_mul_invarDenom)}`invarNum_mul_invarDenom` ←
{name}`IsEllipticNet.normEDS`. Nothing in this file depends on any of it.

## Provenance

Ported from J. Xu and D. K. Angdinata's
[LutzNagell/DivisionPolynomialOmega.lean][DivisionPolynomialOmega] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, main at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), declarations
{forward (full := WeierstrassCurve.invar)}`invar`, the source's $`\Psi_3` identity (here
{forward (full := WeierstrassCurve.C_Ψ₃)}`C_Ψ₃`, matching Mathlib's
{name (full := WeierstrassCurve.C_Ψ₂Sq)}`C_Ψ₂Sq`),
{forward (full := WeierstrassCurve.preΨ₄_add_Ψ₂Sq_sq)}`preΨ₄_add_Ψ₂Sq_sq`,
{forward (full := WeierstrassCurve.preΨ₄_add_ψ₂_pow_four)}`preΨ₄_add_ψ₂_pow_four` and
{forward (full := WeierstrassCurve.φ_mul_ψ)}`φ_mul_ψ`. That file's header lists
its authors as Junyan Xu and David Kurniadi Angdinata; following this repository's convention for
adapted material the upstream authorship is credited here rather than in the copyright header.

Two adaptations, neither of them a choice:

* the source proves {forward (full := WeierstrassCurve.φ_mul_ψ)}`φ_mul_ψ` by
  {tactic}`rw [φ, invarDenom]`, unfolding both definitions. The
  {name (full := IsEllipticNet.invarDenom)}`invarDenom` half does not port:
  {module}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic` exports that body
  unexposed, so from this module {tactic}`rw [invarDenom]` has nothing to rewrite with. It goes
  through the equation lemma {name}`IsEllipticNet.invarDenom_def` instead.
  $`\varphi` unfolds as before, being Mathlib's.
* the source's [local simplification macro][DivisionPolynomialOmega-26] is written out at its three
  use sites rather than carried across, a macro being more surface than the one
  {tactic}`simp only` call it abbreviates.

The statement of {forward (full := WeierstrassCurve.φ_mul_ψ)}`φ_mul_ψ` was checked against Mathlib's
$`\varphi` rather than assumed: Mathlib defines
$`\varphi(n) = C(X) \cdot \psi(n)^2 - \psi(n + 1) \cdot \psi(n - 1)`, so $`\varphi(n) \cdot \psi(n)`
is $`C(X) \cdot \psi(n)^3 - \psi(n + 1) \cdot \psi(n) \cdot \psi(n - 1)`, and that subtrahend is
exactly $`\operatorname{invarDenom}(\psi, 1, n)`.

[DivisionPolynomialOmega]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean
[DivisionPolynomialOmega-26]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean#L26
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
-/

public section

open Polynomial

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The polynomial $`6 X^2 + b_2 X + b_4` of a Weierstrass curve. What ties it to the division
polynomials is {forward}`preΨ₄_add_Ψ₂Sq_sq` below,
$`\operatorname{pre}\Psi_4 + (\Psi_2^{\mathrm{Sq}})^2 = \operatorname{invar} \cdot \Psi_3`. The name
records the classical invariant of an elliptic net, whose index-independence is not what is proved
here; see the module docstring. -/
noncomputable def invar : R[X] := 6 * X ^ 2 + C W.b₂ * X + C W.b₄

/-- The defining formula for {name}`invar`. The definition body is not exposed, so this equation
lemma is how a consumer computes with it. Not {attr}`@[simp]`: the point of naming the polynomial is
that {forward}`preΨ₄_add_Ψ₂Sq_sq` can be stated over it, which unfolding everywhere would defeat. -/
theorem invar_def : W.invar = 6 * X ^ 2 + C W.b₂ * X + C W.b₄ := (rfl)

/-- {name}`Ψ₃` expressed through the partial derivatives of the Weierstrass polynomial. -/
theorem C_Ψ₃ :
    C W.Ψ₃ = (3 * C X + CC W.a₂) * C W.Ψ₂Sq - Affine.polynomialX W ^ 2
      + CC W.a₁ * W.ψ₂ * Affine.polynomialX W - CC W.a₁ ^ 2 * Affine.polynomial W := by
  simp_rw [Ψ₃, Ψ₂Sq, Affine.polynomial, Affine.polynomialX, ψ₂, Affine.polynomialY, b₂, b₄, b₆, b₈,
    CC]
  simp only [map_ofNat, C_add, C_sub, C_mul, C_pow]
  ring

/-- *The identity that pins {name}`invar` down*:
$`\operatorname{pre}\Psi_4 + (\Psi_2^{\mathrm{Sq}})^2 = \operatorname{invar} \cdot \Psi_3`. The
certificate is the $`b`-relation $`4 \cdot b_8 = b_2 \cdot b_6 - b_4^2`. -/
theorem preΨ₄_add_Ψ₂Sq_sq : W.preΨ₄ + W.Ψ₂Sq ^ 2 = W.invar * W.Ψ₃ := by
  rw [preΨ₄, Ψ₂Sq, invar, Ψ₃]
  linear_combination (norm := (simp only [map_ofNat, C_sub, C_mul, C_pow]; ring_nf))
    congr(C $W.b_relation) * (@X R _) ^ 2

/-- The bivariate form of {name}`preΨ₄_add_Ψ₂Sq_sq`. Passing to $`R[X][Y]` costs a multiple of the
Weierstrass polynomial: $`\psi_2^2` and {lean}`C W.Ψ₂Sq` differ by {lean}`4 * Affine.polynomial W`,
and the factor $`8` here comes from expanding the square of that difference. -/
theorem preΨ₄_add_ψ₂_pow_four : C W.preΨ₄ + W.ψ₂ ^ 4 =
    C (W.invar * W.Ψ₃) + 8 * Affine.polynomial W * (2 * Affine.polynomial W + C W.Ψ₂Sq) := by
  -- reassociate the fourth power to expose the `ψ₂ ^ 2` subterm that `ψ₂_sq` rewrites
  simp_rw [show 4 = 2 * 2 by rfl, pow_mul, ψ₂_sq, add_sq, ← add_assoc, ← C_pow, ← C_add,
    preΨ₄_add_Ψ₂Sq_sq]
  simp only [C_mul]
  ring

/-- The bivariate identity in the coordinate ring, where the multiple of the Weierstrass
polynomial vanishes: consumers working modulo the curve equation read the identity in this
form. -/
lemma Affine.CoordinateRing.mk_preΨ₄_add_ψ₂_pow_four :
    Affine.CoordinateRing.mk W (C W.preΨ₄ + W.ψ₂ ^ 4) =
      Affine.CoordinateRing.mk W (C (W.invar * W.Ψ₃)) := by
  rw [preΨ₄_add_ψ₂_pow_four]
  simp

/-- *The division polynomials meet the invariant denominator*: $`\varphi(n) \cdot \psi(n)` is
$`X \psi(n)^3` less $`\operatorname{invarDenom}(\psi, 1, n)`, which is
$`\psi(n+1) \psi(n) \psi(n-1)`. That denominator is a formula in an arbitrary sequence, so this is
an identity between division polynomials and uses no ellipticity of $`\psi`. It is the step through
which the elliptic-net formulas reach the curve. -/
theorem φ_mul_ψ (n : ℤ) :
    W.φ n * W.ψ n = C X * W.ψ n ^ 3 - IsEllipticNet.invarDenom W.ψ 1 n := by
  rw [WeierstrassCurve.φ, IsEllipticNet.invarDenom_def]
  ring

section BaseChange

variable {S : Type*} [CommRing S] (f : R →+* S)

/-- {name}`invar` commutes with mapping the coefficients along a ring homomorphism. -/
@[simp]
lemma map_invar : (W.map f).invar = W.invar.map f := by
  simp [invar]

variable [Algebra R S] {A : Type*} [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  {B : Type*} [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B] (g : A →ₐ[S] B)

/-- {name}`invar` commutes with base change along an algebra homomorphism between extensions. -/
lemma baseChange_invar : (W⁄B).invar = (W⁄A).invar.map g := by
  rw [← map_invar, map_baseChange]

end BaseChange

end WeierstrassCurve
