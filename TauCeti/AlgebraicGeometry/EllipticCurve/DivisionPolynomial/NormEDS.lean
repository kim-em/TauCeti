/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The division polynomial $`\psi` as a normalised EDS

Mathlib defines {name}`WeierstrassCurve.ψ` applied to $`n` as {name}`normEDS` at the curve's
division-polynomial parameters, evaluated at $`n`, so its equation lemma rewrites only applied
occurrences {name}`WeierstrassCurve.ψ` of $`W` applied to $`n`. This file states the identification
at the level of functions, for rewriting the family {name}`WeierstrassCurve.ψ` of $`W` where it
occurs unapplied, and draws the one consequence that needs nothing else: the $`\psi` family is an
elliptic *net*. The elliptic-sequence reading is the last index held at $`0`, available as
{name}`IsEllipticNet.isEllipticSequence`.

These two facts depend only on Mathlib's
{module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic`, so they sit
below the $`\omega` development
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega`, whose
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Omega")}`WeierstrassCurve.ω_spec`
rewrites through the function form) and the universal-curve transports
({module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Universal`, whose
elliptic net statement over
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Universal")}`WeierstrassCurve.Universal.Field`
factors through the same identification).

## Main results

* {forward}`WeierstrassCurve.ψ_eq_normEDS`:
  {lean}`∀ {R : Type} [CommRing R] (W : WeierstrassCurve R), open Polynomial in W.ψ = normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)`,
  as functions.
* {forward}`WeierstrassCurve.isEllipticNet_ψ`: the $`\psi` family is an elliptic net.

## Provenance

{forward (full := WeierstrassCurve.isEllipticNet_ψ)}`isEllipticNet_ψ` adapts J. Xu and D. K.
Angdinata's [LutzNagell/DivisionPolynomialOmega.lean][DivisionPolynomialOmega] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, [main @
1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), declaration the source's
elliptic-sequence lemma for $`\psi`. It is *strengthened rather than transcribed*: the source states
the $`s = 0` shift, and the net holds by the identical one-line route through
{name}`IsEllipticNet.normEDS`; the sequence form is
{forward_lean}`fun {R : Type} [CommRing R] (W : WeierstrassCurve R) => (WeierstrassCurve.isEllipticNet_ψ W).isEllipticSequence`.
That file's header names Junyan Xu and David Kurniadi Angdinata as its authors; following this
repository's convention for adapted material the upstream authorship is credited here rather than
in the copyright header.
{forward (full := WeierstrassCurve.ψ_eq_normEDS)}`ψ_eq_normEDS` has no source counterpart:
the source unfolds $`\psi` where it needs this.

[DivisionPolynomialOmega]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The $`\psi` family is {name}`normEDS` at the curve's division-polynomial parameters, stated at
the level of functions for rewriting under function-valued arguments such as
{name (scope := "TauCeti.NumberTheory.EllipticDivisibilitySequence.Invariant.Basic")}`IsEllipticNet.invarDenom`,
where the per-application equation cannot fire. -/
theorem ψ_eq_normEDS : W.ψ = normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := rfl

/-- *The $`\psi` family of division polynomials is an elliptic net.* The elliptic-_sequence_
consequence is the last relator index held at $`0`, which {name}`IsEllipticNet.isEllipticSequence`
reads off; only a consumer needing an arbitrary fourth index needs the net itself. -/
theorem isEllipticNet_ψ : IsEllipticNet W.ψ := by
  rw [ψ_eq_normEDS]
  exact IsEllipticNet.normEDS _ _ _

end WeierstrassCurve
