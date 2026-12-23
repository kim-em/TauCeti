/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
public import Mathlib.RingTheory.DedekindDomain.Dvr
import scripts.DocRoles

set_option doc.verso true

/-!
# The local ring at an affine point of a normal coordinate ring is a discrete valuation ring

An integrally closed coordinate ring is a Dedekind domain
({name}`WeierstrassCurve.Affine.isDedekindDomain_coordinateRing_of_isIntegrallyClosed`), and the
ideal of a point is maximal and nonzero
({name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation)}`XYIdeal_isMaximal_of_equation`,
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_ne_bot)}`XYIdeal_ne_bot`). Localising
at that ideal therefore gives a discrete valuation ring. Normality is what is assumed; for an
elliptic curve {name}`WeierstrassCurve.Affine.isIntegrallyClosed_coordinateRing` supplies it.

## Main results

* {forward}`WeierstrassCurve.Affine.CoordinateRing.isDiscreteValuationRing_localizationAtPrime`: the
  localisation of the coordinate ring at $`\langle X - x, Y - y(X)\rangle` is a discrete valuation
  ring, for any $`y : F[X]` solving the Weierstrass equation at $`x` — in particular at a point of
  the curve, through
  {name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation)}`XYIdeal_isMaximal_of_equation`.
  It asks integral closedness of the coordinate ring, not ellipticity of the curve.

Mathlib's {name}`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain` is applied
directly; what this file contributes is that both of its hypotheses hold at such an ideal —
primality from
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal)}`XYIdeal_isMaximal` and
non-vanishing from
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_ne_bot)}`XYIdeal_ne_bot` — over a
coordinate ring already known to be Dedekind.

No valuation is defined here: the result gives the {name}`IsDiscreteValuationRing` structure at each
affine place, which is what an order-of-vanishing, uniformiser and residue-field API at the places
of the curve is built on.

## Provenance

The statement is that of the source's lemma that the local ring at a point is a discrete valuation
ring in the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB @
513e83879e2f][AINTLIB-513e838], branch dev/hasse-weil, Apache-2.0),
[HasseWeil/Valuation.lean][Valuation]. Its proof is not ported: with the coordinate ring already
known to be a Dedekind domain, Mathlib's
{name}`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain` gives the conclusion
directly. The source's hypothesis is nonsingularity of the point; here the curve equation suffices,
matching the weakening already made for
{name (full := WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal_of_equation)}`XYIdeal_isMaximal_of_equation`.

[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[Valuation]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/Valuation.lean
-/

public section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.CoordinateRing

section

variable {F : Type*} [Field F] {W : _root_.WeierstrassCurve.Affine F} {x : F}

/-- *The local ring of a normal coordinate ring at $`\langle X - x, Y - y(X)\rangle` is a discrete
valuation ring*, whenever {lean}`y` solves the Weierstrass equation at {lean}`x`. The curve is not
assumed elliptic, only its coordinate ring integrally closed. The primality of the ideal is a
consequence of the equation, through {name}`XYIdeal_isMaximal`, so it is installed in the statement
rather than assumed. -/
theorem isDiscreteValuationRing_localizationAtPrime
    [IsIntegrallyClosed W.CoordinateRing]
    {y : F[X]} (h : (W.polynomial.eval y).eval x = 0) :
    haveI : (CoordinateRing.XYIdeal W x y).IsPrime :=
      (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal h).isPrime
    IsDiscreteValuationRing (Localization.AtPrime (CoordinateRing.XYIdeal W x y)) :=
  haveI : (CoordinateRing.XYIdeal W x y).IsPrime :=
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal h).isPrime
  have := W.isDedekindDomain_coordinateRing_of_isIntegrallyClosed
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain W.CoordinateRing
    (WeierstrassCurve.Affine.CoordinateRing.XYIdeal_ne_bot x y) _

end

end WeierstrassCurve.Affine.CoordinateRing

end
