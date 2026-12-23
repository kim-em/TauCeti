/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Eval
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality descends along multiplication by $`n`

If $`n \cdot P` has integral coordinates then so does $`P`. This is the descent step of the
Nagell–Lutz argument: it lets an integrality claim about a torsion point be pulled back from a
multiple where it is easier to establish.

The mechanism is one identity between the two $`x`-coordinates.
{name (full := WeierstrassCurve.zsmul_point_eq_smulEval)}`zsmul_point_eq_smulEval` gives the
Jacobian coordinates of $`n \cdot P` as $`(\varphi_n : \omega_n : \psi_n)` evaluated at $`P`, and
comparing that with the affine representative of $`n \cdot P` yields
$`x' \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)`. Writing $`x'` as $`\operatorname{algebraMap}(R, K, c)`
for the $`c : R` its integrality supplies, that exhibits $`x` as a root of the *monic* polynomial
$`\Phi_n - C(c) \cdot \Psi\mathrm{Sq}_n` over $`R`, so integral closure places $`x` in $`R`, and the
curve equation carries integrality from $`x` to $`y`.

## Main results

* {forward}`WeierstrassCurve.smulEval_equiv_of_zsmul`: the division-polynomial triple at $`P`
  represents $`n \cdot P` in Jacobian coordinates; the two coordinate identities below are read off
  it.
* {forward}`WeierstrassCurve.mul_eval_ΨSq_eq_eval_Φ_of_zsmul`: the coordinate identity
  $`x' \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)` relating $`P` and $`n \cdot P`, over a field.
* {forward}`WeierstrassCurve.mul_evalEval_ψ_cube_eq_evalEval_ω_of_zsmul`: its $`y`-coordinate
  companion $`y' \cdot \psi_n(P)^3 = \omega_n(P)`.
* {forward}`WeierstrassCurve.isInteger_of_zsmul_isInteger`: *the descent step.* Over a base $`R`
  integrally closed in $`K`, if $`n \cdot P = P'` and $`P'` has integral $`x`-coordinate, both
  coordinates of $`P` are integral.

This is the descent half of the division-polynomial proof of the Nagell–Lutz theorem; it is a
prerequisite of that theorem rather than the theorem itself.

## Provenance

Ported from J. Xu and D. K. Angdinata's
[projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean)
in AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, [main @
1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]): the source's $`x`-coordinate lemma for
multiples ([:48][PIDIntegralMultiple-48]) and its descent lemma for multiples
([:93][PIDIntegralMultiple-93]).
The file is byte-identical at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb], verified by blob
hash, so the citations hold at either.

The source's intermediate lemma on integrality of the $`x`-coordinate of a multiple
([:73][PIDIntegralMultiple-73]) is *not ported*: it is the composition of the coordinate identity
above with the integral-root argument, and this repository already carries the latter as
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral`'s
{name (full := WeierstrassCurve.isInteger_of_mul_eval_ΨSq_eq_eval_Φ)}`isInteger_of_mul_eval_ΨSq_eq_eval_Φ`,
a statement in which no point and no multiple occurs, i.e. exactly the point-free half. The
composition is inlined here rather than given a name.

Three adaptations. $`\operatorname{curveK}(R, K, W)` is {name}`WeierstrassCurve.map` of $`W` along
{name}`algebraMap` from $`R` to $`K`, which is {name}`rfl`-equal to Mathlib's
{name}`WeierstrassCurve.baseChange` of $`W` to $`K`; this file uses
{name}`WeierstrassCurve.baseChange`, matching
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral` and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Integrality`. The source's $`hn : n \ne 0`,
$`hn_R : (n : R) \ne 0` and its $`y'` hypothesis hypotheses are dropped — none is used by the proof
once the integral-root step is delegated, and its $`y'` hypothesis is unused upstream too.

*The base ring is generalised, and $`K` need not be its fraction field.* The source assumes a UFD;
no factorisation argument occurs anywhere in these two proofs, so integral closedness alone
suffices, and the hypothesis {name}`IsDomain` on $`R` turns out to be unnecessary as well —
{option}`linter.unusedSectionVars` reported it once the UFD hypothesis was removed. Integral
closedness is then asked for _relative to $`K`_, as {name}`IsIntegrallyClosedIn` of $`R` in $`K`,
rather than as {name}`IsIntegrallyClosed` of $`R` together with {name}`IsFractionRing` of $`R` and
$`K`: this is the hypothesis
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Integral`'s
{name (full := WeierstrassCurve.isInteger_of_mul_eval_ΨSq_eq_eval_Φ)}`isInteger_of_mul_eval_ΨSq_eq_eval_Φ`
already takes, and it is strictly weaker, since the pair implies it
({name}`isIntegrallyClosed_iff_isIntegrallyClosedIn`) but says more besides. The $`y`-coordinate
step is then exactly {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Integrality`'s
{name (full := WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x)}`isInteger_y_of_equation_of_isInteger_x`,
which asks for {name}`IsIntegrallyClosedIn` of $`R` in $`K` and nothing else — the same hypothesis
this file already carries, so it applies with no bridging.

{forward_lean}`[DecidableEq K]` is *not* removable: $`n \cdot P` is integer scalar multiplication
for Mathlib's {name}`AddCommGroup` on {name}`WeierstrassCurve.Affine.Point` of $`W` instance, which
is declared under {forward_lean}`[DecidableEq F]` because affine addition is defined by cases. The
instance is needed to _state_ both theorems, so a {tactic}`classical` inside the proofs cannot
supply it.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[PIDIntegralMultiple-48]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean#L48
[PIDIntegralMultiple-73]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean#L73
[PIDIntegralMultiple-93]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDIntegralMultiple.lean#L93
-/

public section

open Polynomial

namespace WeierstrassCurve

open WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve F)

-- `≈` on `Fin 3 → F` is the Jacobian equivalence, so its `HasEquiv` instance must be in scope.
open Jacobian in
/-- *The division-polynomial triple at $`P` represents $`n \cdot P`*, so it agrees with the affine
representative of that value up to a unit scalar. Both coordinate identities below are one
coordinate of this single equivalence. -/
theorem smulEval_equiv_of_zsmul {x y : F} (hns : E.toAffine.Nonsingular x y)
    {x' y' : F} (hns' : E.toAffine.Nonsingular x' y') {n : ℤ}
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns') :
    smulEval E x y n ≈ ![x', y', 1] := by
  have hJac : n • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) =
      Jacobian.Point.fromAffine (Affine.Point.some _ _ hns') := by
    have h := congrArg (Jacobian.Point.toAffineAddEquiv E).symm hnP
    rw [map_zsmul] at h
    simpa using h
  rw [Jacobian.Point.ext_iff, zsmul_point_eq_smulEval E hns n] at hJac
  exact Quotient.exact hJac

/-- *The {lean}`x`-coordinates of $`P` and $`n \cdot P` satisfy
$`x' \cdot \Psi\mathrm{Sq}_n(x) = \Phi_n(x)`.*

The division-polynomial formula for the {lean}`x`-coordinate of a multiple, cleared of its
denominator, so that it holds with no side condition on $`\Psi\mathrm{Sq}_n(x)` vanishing. -/
-- `zsmul_point_eq_smulEval` presents `n • P` as the Jacobian class of `(φₙ : ωₙ : ψₙ)` evaluated
-- at `P`; comparing that with the affine representative `(x' : y' : 1)` and reading off the
-- `X`-coordinate gives the identity, after rewriting `φₙ` and `ψₙ²` into `Φₙ` and `ΨSqₙ`.
theorem mul_eval_ΨSq_eq_eval_Φ_of_zsmul {x y : F} (hns : E.toAffine.Nonsingular x y)
    {x' y' : F} (hns' : E.toAffine.Nonsingular x' y') {n : ℤ}
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns') :
    x' * (E.ΨSq n).eval x = (E.Φ n).eval x := by
  have hequiv := smulEval_equiv_of_zsmul E hns hns' hnP
  have hX := Jacobian.X_eq_of_equiv hequiv
  simp only [smulEval, Function.comp, Matrix.cons_val_two] at hX
  norm_num at hX
  rw [evalEval_φ_eq_eval_Φ E hns.left n] at hX
  have hΨSq := evalEval_Ψ_sq_eq_eval_ΨSq E hns.left n
  rw [← evalEval_ψ_eq_evalEval_Ψ E hns.left n] at hΨSq
  rw [hΨSq] at hX
  exact hX.symm

/-- *The {lean}`y`-coordinates of $`P` and $`n \cdot P` satisfy
$`y' \cdot \psi_n(P)^3 = \omega_n(P)`.*

The companion of {name}`mul_eval_ΨSq_eq_eval_Φ_of_zsmul` for the second coordinate, cleared of its
denominator in the same way. The two identities together pin $`n \cdot P` down, which the
{lean}`x`-identity alone cannot, because a point and its negative share an {lean}`x`-coordinate. The
hypothesis $`n \cdot P = (x', y')` forces $`\psi_n(P) \ne 0`, since the two Jacobian representatives
differ by a unit scalar acting on the $`Z`-coordinate. -/
-- The same comparison of Jacobian representatives, reading off the `Y`-coordinate with
-- `Jacobian.Y_eq_of_equiv` in place of `X_eq_of_equiv`. Nothing has to be converted to the
-- univariate `Ψ`/`Φ`, so this is shorter than its `x`-counterpart.
theorem mul_evalEval_ψ_cube_eq_evalEval_ω_of_zsmul {x y : F} (hns : E.toAffine.Nonsingular x y)
    {x' y' : F} (hns' : E.toAffine.Nonsingular x' y') {n : ℤ}
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns') :
    y' * ((E.ψ n).evalEval x y) ^ 3 = (E.ω n).evalEval x y := by
  have hequiv := smulEval_equiv_of_zsmul E hns hns' hnP
  have hY := Jacobian.Y_eq_of_equiv hequiv
  simp only [smulEval, Function.comp, Matrix.cons_val_two] at hY
  norm_num at hY
  exact hY.symm

variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [DecidableEq K] [Algebra R K] [IsIntegrallyClosedIn R K]
variable (W : WeierstrassCurve R)

/-- *Integrality descends along multiplication by {lean}`n`.* If $`n \cdot P = P'` and $`P'` has
integral {lean}`x`-coordinate, then both coordinates of $`P` are integral.

The conclusion is for every {lean}`n`, with no primality, no bound on the order of $`P`, and no
hypothesis that $`P` is torsion at all. -/
-- With `c : R` the witness to `hx'`, the coordinate identity exhibits `x` as a root of the monic
-- `Φₙ − C c · ΨSqₙ` over `R`, so integral closure puts `x` in `R`; the curve equation then carries
-- that to `y`.
theorem isInteger_of_zsmul_isInteger {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y) {n : ℤ}
    {x' y' : K} (hns' : (W.baseChange K).toAffine.Nonsingular x' y')
    (hnP : n • (Affine.Point.some _ _ hns) = Affine.Point.some _ _ hns')
    (hx' : IsLocalization.IsInteger R x') :
    IsLocalization.IsInteger R x ∧ IsLocalization.IsInteger R y := by
  have hid := mul_eval_ΨSq_eq_eval_Φ_of_zsmul (W.baseChange K) hns hns' hnP
  have hx := isInteger_of_mul_eval_ΨSq_eq_eval_Φ W n hx' hid
  exact ⟨hx, isInteger_y_of_equation_of_isInteger_x W hns.left hx⟩

end WeierstrassCurve
