/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Denominator

import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of points on a Weierstrass curve over a unique factorization domain

Let $`R` be a unique factorization domain with fraction field $`K` and let $`W` (a
{name}`WeierstrassCurve` over $`R`) have coefficients in $`R`. This file gives the three integrality
steps of the Nagell–Lutz argument that do not mention torsion.

The first is the rational-root step. If the $`x`-coordinate of a $`K`-point is a root of some
$`f \in R[X]`, the rational root theorem bounds its denominator:
$`\operatorname{den}(x) \mid \operatorname{leadingCoeff}(f)`. On its own that is far from
integrality — but the denominator of a point is _powerful_
({name (full := WeierstrassCurve.sq_dvd_den_of_prime_of_dvd)}`sq_dvd_den_of_prime_of_dvd`), so any
prime dividing it divides it twice, hence divides the {name}`Polynomial.leadingCoeff` of $`f` twice.
If that leading coefficient is squarefree, no prime can divide the denominator at all, so
$`\operatorname{den}(x)` is a unit and $`x` is integral.

The second is a consequence of the curve equation alone: once $`x` is integral over $`R`, $`y` is a
root of the monic quadratic $`Y^2 + (a_1x + a_3)Y - (x^3 + a_2x^2 + a_4x + a_6)`, whose coefficients
lie in the ambient $`R`-algebra and are integral over $`R`, so $`y` is integral over $`R`. That step
needs no domain, fraction-field or factorisation hypothesis, so it is stated over an arbitrary
commutative $`R`-algebra, with the {name}`IsLocalization.IsInteger` form as a corollary over any
commutative $`R`-algebra in which $`R` is integrally closed.

The third is the scaling that replaces integrality in the *order-two case*, the one case of
Nagell–Lutz where the conclusion is weaker. Where the $`Y`-derivative of the Weierstrass polynomial
vanishes — $`2y + a_1x + a_3 = 0`, which is what the division-polynomial API calls $`\psi_2 = 0` — a
bound $`4x \in R` scales to $`8y \in R`. Like the second step this needs no domain, fraction field
or factorisation, only a commutative $`R`-algebra.

## Main results

* {forward}`WeierstrassCurve.isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff`: the
  $`x`-coordinate of a point is integral if it is a root of a polynomial over $`R` with squarefree
  leading coefficient.
* {forward}`WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x`: over *any* commutative
  $`R`-algebra, a point whose $`x`-coordinate is integral over $`R` has $`y`-coordinate integral
  over $`R`.
* {forward}`WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x`: its
  {name}`IsLocalization.IsInteger` corollary over any commutative $`R`-algebra in which $`R` is
  integrally closed, the shape the Nagell–Lutz argument consumes.
* {forward}`WeierstrassCurve.isInteger_eight_mul_y_of_evalEval_polynomialY_eq_zero`: the third step,
  for the *order-two case*, where the first two do not give integrality of $`y`. It is in the root
  {name}`WeierstrassCurve` namespace, where dot notation on $`W` (as in
  {forward}`WeierstrassCurve.isInteger_eight_mul_y_of_evalEval_polynomialY_eq_zero`) elaborates; the
  declarations above predate that convention and the repository's dot-notation lint script
  (scripts/lint-dot-notation.py) carries them as grandfathered entries.

All three are stated for an arbitrary point: no torsion, ellipticity or minimality hypothesis. In
the Nagell–Lutz argument the polynomial $`f` is a division polynomial, whose leading coefficient is
the order of the torsion point, and $`\psi_2` vanishes exactly at the points of order two.

## Provenance

Ported from the AINTLIB NagellLutz project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), at
[dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb]:
[LutzNagell/LutzNagellTheorem/PIDPrimeOrder.lean][PIDPrimeOrder], declarations the source's
rational-root lemma for a squarefree leading coefficient and
[y_isInteger_of_x_isInteger_on_curve][PIDPrimeOrder-42].
The latter is generalised here from the fraction field in two forms. Its integer-coordinate form
{forward (full := WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x)}`isInteger_y_of_equation_of_isInteger_x`
holds over any commutative $`R`-algebra $`K` with an {name}`IsIntegrallyClosedIn` instance for $`R`
in $`K`, and the integral-element form
{forward (full := WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x)}`isIntegral_y_of_equation_of_isIntegral_x`
behind it holds over every commutative $`R`-algebra.

{forward (full := WeierstrassCurve.isInteger_eight_mul_y_of_evalEval_polynomialY_eq_zero)}`isInteger_eight_mul_y_of_evalEval_polynomialY_eq_zero`
is the $`y` half of the source's order-two denominator bound
([LutzNagell/LutzNagellTheorem/GeneralPrimeOrder.lean:176][GeneralPrimeOrder-176] at [main @
1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), which states both halves together over
$`\mathbb{Q}`/$`\mathbb{Z}` as {forward_lean}`(∃ n : ℤ, (n : ℚ) = 4 * x) ∧ ∃ m : ℤ, (m : ℚ) = 8 * y`
for a point of order two. Two departures: the conclusion is {name}`IsLocalization.IsInteger` over
general $`R`/$`K`, so the source's integer-characterisation-over-$`\mathbb{Z}` bridge is not needed;
and the two-torsion hypothesis is weakened to the vanishing of
{name (full := WeierstrassCurve.Affine.polynomialY)}`polynomialY`, which is what the $`y` half
actually uses and which makes the statement independent of the point-level $`[n]`-multiplication
development. The $`x` half is separately the merged
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Basic")}`WeierstrassCurve.den_dvd_four_of_order_two`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[PIDPrimeOrder]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDPrimeOrder.lean
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[PIDPrimeOrder-42]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDPrimeOrder.lean#L42
[GeneralPrimeOrder-176]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralPrimeOrder.lean#L176
-/

public section

open Polynomial IsFractionRing

namespace TauCeti

section

variable {R : Type*} [CommRing R] (W : _root_.WeierstrassCurve R)

/-- *An integral {lean}`x`-coordinate forces an integral {lean}`y`-coordinate*, over any commutative
{lean}`R`-algebra.

On the curve, {lean}`y` is a root of the monic quadratic
$`Y^2 + (a_1x + a_3)Y - (x^3 + a_2x^2 + a_4x + a_6)`, whose coefficients are polynomial in {lean}`x`
and so are integral whenever {lean}`x` is. No domain, fraction-field or factorisation hypothesis is
needed, and {lean}`x` need not come from {lean}`R` itself. -/
theorem _root_.WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x
    {A : Type*} [CommRing A] [Algebra R A] {x y : A}
    (h : (W.baseChange A).toAffine.Equation x y) (hx : IsIntegral R x) : IsIntegral R y := by
  rw [_root_.WeierstrassCurve.Affine.equation_iff] at h
  simp only [_root_.WeierstrassCurve.baseChange, _root_.WeierstrassCurve.map_a₁,
    _root_.WeierstrassCurve.map_a₂, _root_.WeierstrassCurve.map_a₃,
    _root_.WeierstrassCurve.map_a₄, _root_.WeierstrassCurve.map_a₆] at h
  refine IsIntegral.of_sq_add_mul_add_eq_zero
    (b := algebraMap R A W.a₁ * x + algebraMap R A W.a₃)
    (c := -(x ^ 3 + algebraMap R A W.a₂ * x ^ 2 + algebraMap R A W.a₄ * x + algebraMap R A W.a₆))
    ((isIntegral_algebraMap.mul hx).add isIntegral_algebraMap)
    ((((hx.pow 3).add (isIntegral_algebraMap.mul (hx.pow 2))).add
      (isIntegral_algebraMap.mul hx)).add isIntegral_algebraMap).neg (.all _ _) ?_
  linear_combination h

section FractionField

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {x y : K}

section UniqueFactorization

variable [UniqueFactorizationMonoid R]

/-- *The rational-root integrality step.* If the {lean}`x`-coordinate of a point of {lean}`W` is a
root of $`f \in R[X]` and {lean}`f.leadingCoeff` is squarefree, then {lean}`x` is integral.

The rational root theorem gives $`\operatorname{den}(x) \mid \operatorname{leadingCoeff}(f)`;
powerfulness of the denominator
({name (full := WeierstrassCurve.sq_dvd_den_of_prime_of_dvd)}`sq_dvd_den_of_prime_of_dvd`) upgrades
any prime factor $`q` of $`\operatorname{den}(x)` to
$`q \cdot q \mid \operatorname{leadingCoeff}(f)`, which squarefreeness forbids. -/
theorem _root_.WeierstrassCurve.isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff
    (h : (W.baseChange K).toAffine.Equation x y) {f : R[X]} (hroot : aeval x f = 0)
    (hsf : Squarefree f.leadingCoeff) : IsLocalization.IsInteger R x := by
  have := IsDomain.of_faithfulSMul R K
  exact isInteger_of_isUnit_den <|
    WeierstrassCurve.isUnit_den_of_dvd_squarefree W h hsf (den_dvd_of_is_root hroot)

end UniqueFactorization

end FractionField

section IntegrallyClosedIn

variable {K : Type*} [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K] {x y : K}

/-- *On the curve, an integral {lean}`x`-coordinate forces an integral {lean}`y`-coordinate.* The
{name}`IsLocalization.IsInteger` form of
{name (full := WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x)}`isIntegral_y_of_equation_of_isIntegral_x`,
which is the shape the Nagell–Lutz argument consumes.

{lean}`K` need not be a fraction field of {lean}`R`, nor even a field: integral closedness *relative
to {lean}`K`* is what the argument uses, over any commutative {lean}`R`-algebra. It is strictly
weaker than {lean}`IsIntegrallyClosed R` together with {lean}`IsFractionRing R K` — those two imply
it ({name}`isIntegrallyClosed_iff_isIntegrallyClosedIn`, and Mathlib supplies the instance), but not
conversely. -/
theorem _root_.WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x
    (h : (W.baseChange K).toAffine.Equation x y)
    (hx : IsLocalization.IsInteger R x) : IsLocalization.IsInteger R y := by
  obtain ⟨x₀, hx₀⟩ := hx
  exact RingHom.mem_rangeS.mpr (IsIntegrallyClosedIn.isIntegral_iff.mp
    (WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x W h (hx₀ ▸ isIntegral_algebraMap)))

end IntegrallyClosedIn

end

end TauCeti

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] {K : Type*} [CommRing K] [Algebra R K]
variable (W : WeierstrassCurve R) {x y : K}

/-- *Where the $`Y`-derivative vanishes, a bound on {lean}`x` scales to one on {lean}`y`*: if
{name (full := WeierstrassCurve.Affine.polynomialY)}`polynomialY` vanishes at $`(x, y)` and $`4x` is
integral, then $`8y` is integral.

This is the {lean}`y` half of the order-two exception in Nagell–Lutz — the case where a torsion
point need not have integral coordinates at all, and where $`8y` rather than {lean}`y` is what lies
in {lean}`R`. {name (full := WeierstrassCurve.Affine.polynomialY)}`polynomialY` is
$`\partial/\partial Y` of the Weierstrass polynomial, evaluating to $`2y + a_1x + a_3`, and is what
the division-polynomial API calls $`\psi_2`. Taking its vanishing as the hypothesis is strictly
weaker than two-torsion and needs no field, no fraction ring and no
{name (full := WeierstrassCurve.Affine.Nonsingular)}`Nonsingular`: a point of order two satisfies
it, and so does any pair at which $`\psi_2` happens to vanish. -/
theorem isInteger_eight_mul_y_of_evalEval_polynomialY_eq_zero
    (hy : (W.baseChange K).toAffine.polynomialY.evalEval x y = 0)
    (hx : IsLocalization.IsInteger R (4 * x)) : IsLocalization.IsInteger R (8 * y) := by
  -- Evaluated, the hypothesis is `2y + a₁x + a₃ = 0`; scaling by `4` gives `8y = -(a₁ · 4x + 4a₃)`,
  -- whose right-hand side is integral because `4x` is. `y` itself need not be.
  rw [_root_.WeierstrassCurve.Affine.evalEval_polynomialY] at hy
  simp only [_root_.WeierstrassCurve.baseChange, _root_.WeierstrassCurve.map_a₁,
    _root_.WeierstrassCurve.map_a₃] at hy
  obtain ⟨c, hc⟩ := hx
  refine ⟨-(W.a₁ * c + 4 * W.a₃), ?_⟩
  simp only [map_neg, map_add, map_mul, map_ofNat, hc]
  linear_combination (-4) * hy

end WeierstrassCurve
