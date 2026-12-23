/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.Algebra.CubicDiscriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The sharp discriminant divisibility for a model with $`a_1 = a_3 = 0`

For a Weierstrass model with $`a_1 = a_3 = 0` — so the equation is the cubic
$`y^2 = x^3 + a_2x^2 + a_4x + a_6` — a point whose $`y^2` divides $`\Psi_3(x)` has $`y^2` dividing
the *discriminant of that cubic*, Mathlib's {name}`Cubic.discr` of
$`\langle 1, a_2, a_4, a_6\rangle`.

This is sharper than dividing $`\Delta`. Mathlib's
{name (full := WeierstrassCurve.twoTorsionPolynomial_discr)}`twoTorsionPolynomial_discr` records
$`\operatorname{discr}\langle 4, b_2, 2b_4, b_6\rangle = 16\Delta`, and for these models
$`\Delta = 16 \cdot \operatorname{discr}\langle 1, a_2, a_4, a_6\rangle`,
so the cubic discriminant is the invariant with the factors of $`16` divided out. It is the
$`\Delta` of the classical statement of Nagell–Lutz for a short model, where $`a_2 = 0` too and the
conclusion reads $`y^2 \mid 4a_4^3 + 27a_6^2` up to sign.

The proof is two ring identities, and neither mentions a curve. Writing
$`f(x) = x^3 + a_2x^2 + a_4x + a_6`, the first is

$`f'(x)^2 + Q(x) = (12x + 4a_2) \cdot f(x)`,
$`Q(x) = 3x^4 + 4a_2x^3 + 6a_4x^2 + 12a_6x + (4a_2a_6 - a_4^2)`,

so anything dividing $`f(x)` and $`Q(x)` divides $`f'(x)^2`; the second expresses
$`\operatorname{discr}\langle 1, a_2, a_4, a_6\rangle` as a combination of $`f(x)` and
$`f'(x)^2`. Both are stated for an arbitrary divisor $`d`. Both are pure cubic algebra and live in
{module}`TauCeti.Algebra.CubicDiscriminant` ({name}`TauCeti.Cubic.dvd_derivative_sq_iff` and
{name}`TauCeti.Cubic.dvd_discr`), which this file imports. $`\Psi_3` enters only here: for
$`a_1 = a_3 = 0` it evaluates to exactly that $`Q(x)`, and the curve equation makes $`y^2` a divisor
of $`f(x)`.

## Main results

* {forward}`WeierstrassCurve.eval_Ψ₃_of_a₁_eq_zero_of_a₃_eq_zero`: for $`a_1 = a_3 = 0`, $`\Psi_3`
  is $`Q`.
* {forward}`WeierstrassCurve.sq_dvd_cubic_discr`:
  $`y^2 \mid \operatorname{discr}\langle 1, a_2, a_4, a_6\rangle`, the three composed.

Both are over an arbitrary commutative ring, for an arbitrary point of the curve — no domain,
torsion, integrality or ellipticity hypothesis.

⚠ The input $`y^2 \mid \Psi_3(x)` is a hypothesis, and it is *not* something torsion alone provides.
Over an arbitrary commutative ring finite order says nothing about divisibility; the divisibility is
extracted in the integral Nagell–Lutz setting, from the coordinate formula for $`2 \cdot P` together
with the integrality of the coordinates. Both of those are point-level results that this file does
not contain. Read the hypothesis as the shape a torsion argument supplies, not as a consequence of
torsion.

This is the algebraic step of the discriminant half of the Nagell–Lutz theorem,
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz")}`WeierstrassCurve.y_eq_zero_or_sq_dvd_cubic_discr_of_torsion`,
which supplies $`y^2 \mid \Psi_3(x)` for a torsion point with integral coordinates through
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant")}`WeierstrassCurve.sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃_rat`.
On the short model it gives the classical $`y^2 \mid 4A^3 + 27B^2` of
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz")}`WeierstrassCurve.lutz_nagell_sharp`.

## Provenance

Ported from the AINTLIB NagellLutz project ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0),
at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb]:
[LutzNagell/LutzNagellTheorem/PIDMain.lean][PIDMain], the algebraic core of
[lutz\_nagell\_cubicDisc\_discriminant][PIDMain-438] (:438). The source states the conclusion as
the raw polynomial $`4a_4^3 + 27a_6^2 + 4a_2^3a_6 - a_2^2a_4^2 - 18a_2a_4a_6` and reaches it
inside a torsion argument; here it is the negative of Mathlib's {name}`Cubic.discr`, and the
torsion-dependent part — which needs the point-level $`[n]`-multiplication material — is left
out, with $`y^2 \mid \Psi_3(x)` as a hypothesis instead.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[PIDMain]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean
[PIDMain-438]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L438
-/

public section

open Polynomial

namespace WeierstrassCurve

section

open TauCeti

variable {R : Type*} [CommRing R] (W : _root_.WeierstrassCurve R) {x y : R}

/-- For a model with $`a_1 = a_3 = 0`, the univariate {name}`Ψ₃` is the quartic
$`3x^4 + 4a_2x^3 + 6a_4x^2 + 12a_6x + (4a_2a_6 - a_4^2)`. -/
@[simp]
theorem eval_Ψ₃_of_a₁_eq_zero_of_a₃_eq_zero
    (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0) :
    (W.Ψ₃).eval x = 3 * x ^ 4 + 4 * W.a₂ * x ^ 3 + 6 * W.a₄ * x ^ 2 + 12 * W.a₆ * x +
      (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) := by
  simp only [_root_.WeierstrassCurve.Ψ₃, _root_.WeierstrassCurve.b₂, _root_.WeierstrassCurve.b₄,
    _root_.WeierstrassCurve.b₆, _root_.WeierstrassCurve.b₈, ha₁, ha₃, eval_add, eval_mul,
    eval_pow, eval_C, eval_X, eval_ofNat]
  ring

/-- *The sharp discriminant divisibility.*

For a model with $`a_1 = a_3 = 0`, a point whose $`y^2` divides $`\Psi_3(x)` has $`y^2` dividing the
discriminant of the defining cubic $`x^3 + a_2x^2 + a_4x + a_6`. For a short model ($`a_2 = 0` as
well) this is the classical $`y^2 \mid 4a_4^3 + 27a_6^2` up to sign. -/
theorem sq_dvd_cubic_discr (ha₁ : W.a₁ = 0) (ha₃ : W.a₃ = 0)
    (hcurve : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    (hΨ₃ : y ^ 2 ∣ (W.Ψ₃).eval x) :
    y ^ 2 ∣ (_root_.Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr :=
  have hf : y ^ 2 ∣ x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := hcurve ▸ dvd_rfl
  Cubic.dvd_discr hf
    ((Cubic.dvd_derivative_sq_iff hf).2
      (WeierstrassCurve.eval_Ψ₃_of_a₁_eq_zero_of_a₃_eq_zero W ha₁ ha₃ ▸ hΨ₃))

end

end WeierstrassCurve
