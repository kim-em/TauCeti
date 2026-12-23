/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the division polynomials at a point of a Weierstrass curve

Mathlib relates the bivariate division polynomials $`\psi_n`, $`\Psi_n`, $`\varphi_n` to their
univariate companions $`\Psi\mathrm{Sq}_n`, $`\Phi_n` only inside the coordinate ring $`R[W]`, as
the identities
{name (full := WeierstrassCurve.Affine.CoordinateRing.mk_ψ)}`Affine.CoordinateRing.mk_ψ`,
{name (full := WeierstrassCurve.Affine.CoordinateRing.mk_Ψ_sq)}`mk_Ψ_sq` and $`mk_{\varphi}`. This
file transports those identities to honest equalities of ring elements at a point $`(x, y)` *on* the
curve, where evaluation {name}`Polynomial.evalEval` at $`x` and $`y` factors through $`R[W]` by
Mathlib's {name}`AdjoinRoot.evalEval`.

The point of doing so is that $`\Psi\mathrm{Sq}_n` and $`\Phi_n` are univariate: on the curve,
$`\operatorname{evalEval}(x, y, \psi(n))` and $`\operatorname{evalEval}(x, y, \Psi(n))` agree, and
the square of the latter is a polynomial in $`x` alone. That is what later lets a rational-root
argument run — not here, where $`R` is an arbitrary commutative ring and the theorem's coefficient
hypotheses are not available, but downstream over a unique factorization domain, where the degrees
are Mathlib's
{name (scope := "Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree")}`WeierstrassCurve.natDegree_Φ`
($`n^2`, over a nontrivial ring) and
{name (scope := "Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree")}`WeierstrassCurve.natDegree_ΨSq`
($`n^2 - 1`, needing no zero divisors and $`(n : R) \ne 0`; in characteristic dividing $`n` the
degree can drop). The identities below need none of those hypotheses.

## Main results

* {forward}`WeierstrassCurve.evalEval_ψ_eq_evalEval_Ψ`,
  {forward (full := WeierstrassCurve.evalEval_Ψ_sq_eq_eval_ΨSq)}`evalEval_Ψ_sq_eq_eval_ΨSq`,
  {forward (full := WeierstrassCurve.evalEval_φ_eq_eval_Φ)}`evalEval_φ_eq_eval_Φ`: the three
  coordinate-ring identities, evaluated.
* {forward}`WeierstrassCurve.evalEval_Ψ_odd`: for odd $`n`, $`\Psi_n` evaluates to
  {name (full := WeierstrassCurve.preΨ)}`preΨ` $`n` under {name}`Polynomial.eval` at $`x`, with no
  $`y` left. Composed with the first bullet, {tactic}`simp` reduces $`\psi_n` the same way.

Everything is stated over an arbitrary commutative ring; no domain, field or ellipticity hypothesis
is needed, because a coordinate-ring identity evaluates wherever the Weierstrass equation holds.

This is a prerequisite of the division-polynomial proof of the Nagell–Lutz theorem.

## Provenance

Ported from the AINTLIB NagellLutz project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0),
at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb]:
[LutzNagell/LutzNagellTheorem/EvalBridge.lean][EvalBridge]. That project runs against its own
vendored copy of Mathlib's division polynomials; here the statements are rebased onto pinned
Mathlib's {name}`WeierstrassCurve.ψ`, {name}`WeierstrassCurve.Ψ`, {name}`WeierstrassCurve.ΨSq`,
{name}`WeierstrassCurve.φ`, {name}`WeierstrassCurve.Φ` and {name}`WeierstrassCurve.preΨ` and
generalised from a field to a commutative ring.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[EvalBridge]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/EvalBridge.lean
-/

public section

open Polynomial WeierstrassCurve

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

section

variable {R : Type*} [CommRing R] (W : _root_.WeierstrassCurve R) {x y : R}

/-- The division polynomials $`\psi_n` and $`\Psi_n` evaluate equally at a point of {lean}`W`. -/
@[simp]
theorem evalEval_ψ_eq_evalEval_Ψ (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y = (W.Ψ n).evalEval x y :=
  evalEval_eq_of_mk_eq W.toAffine h (Affine.CoordinateRing.mk_ψ W n)

/-- At a point of {lean}`W`, the square of $`\Psi_n` is the univariate $`\Psi\mathrm{Sq}_n`
evaluated at the {lean}`x`-coordinate. -/
@[simp]
theorem evalEval_Ψ_sq_eq_eval_ΨSq (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.Ψ n).evalEval x y ^ 2 = (W.ΨSq n).eval x := by
  simpa [evalEval_pow, evalEval_C] using
    evalEval_eq_of_mk_eq W.toAffine h (Affine.CoordinateRing.mk_Ψ_sq W n)

/-- At a point of {lean}`W`, $`\varphi_n` is the univariate $`\Phi_n` evaluated at the
{lean}`x`-coordinate. -/
@[simp]
theorem evalEval_φ_eq_eval_Φ (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.φ n).evalEval x y = (W.Φ n).eval x := by
  simpa [evalEval_C] using evalEval_eq_of_mk_eq W.toAffine h (Affine.CoordinateRing.mk_φ W n)

/-- For odd {lean}`n` the polynomial $`\Psi_n` carries no {lean}`y`, so it evaluates to
$`\operatorname{pre\Psi}_n(x)` at any point. This one needs no curve hypothesis. -/
@[simp]
theorem evalEval_Ψ_odd (n : ℤ) (hodd : ¬Even n) :
    (W.Ψ n).evalEval x y = (W.preΨ n).eval x := by
  rw [_root_.WeierstrassCurve.Ψ, ite_eq_right hodd, mul_one, evalEval_C]

end

end WeierstrassCurve
