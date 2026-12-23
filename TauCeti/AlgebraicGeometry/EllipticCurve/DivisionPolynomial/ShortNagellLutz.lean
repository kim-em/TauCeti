/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Chris Birkbeck, David Kurniadi Angdinata
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.Discriminant
-- Proof-only, and not reachable transitively: `Torsion/Discriminant.lean` imports this
-- module non-publicly, so `evalEval_ψ₂_of_isCharNeTwoNF` is not re-exported through it.
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
-- Proof-only: `sq_dvd_cubic_discr`.
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.CubicDiscriminant
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
import scripts.DocRoles

set_option doc.verso true

/-!
# The Nagell–Lutz theorem for a short Weierstrass model

For $`A B : \mathbb{Z}`, a nonzero rational point of finite order on $`y^2 = x^3 + Ax + B` has
*integral* coordinates, and its $`y`-coordinate satisfies $`y = 0` or $`y^2 \mid 4A^3 + 27B^2`. That
is the classical statement, and unlike the long-model theorem it has no order-two exception.

The exception disappears for a computable reason rather than by assumption. On a short model
$`a_1 = a_3 = 0`, so $`\psi_2 = 2y`; a point of order two makes $`\psi_2` vanish, hence $`y = 0`,
and then the curve equation exhibits $`x` as a rational root of the *monic* $`X^3 + AX + B`, so $`x`
is an integer too. The long model's honest bound $`4x, 8y \in \mathbb{Z}` therefore sharpens to full
integrality exactly here.

*Two forms of the divisibility.* For a model $`y^2 = x^3 + a_2x^2 + a_4x + a_6`, Mathlib's $`\Delta`
is $`16` times the discriminant of the cubic $`x^3 + a_2x^2 + a_4x + a_6`, and the discriminant half
below gives $`y^2` dividing that discriminant. On the short model the cubic's discriminant is
$`-(4A^3 + 27B^2)`: {forward (full := WeierstrassCurve.lutz_nagell_sharp)}`lutz_nagell_sharp` states
the classical $`y^2 \mid 4A^3 + 27B^2`, and
{forward (full := WeierstrassCurve.lutz_nagell)}`lutz_nagell` states $`y^2 \mid \Delta`, which is
weaker by the factor $`16`. At $`A = 0`, $`B = 1`, for instance, the first allows only
$`y = \pm1, \pm3`, the second also $`y = \pm2, \pm4, \pm6, \pm12`.

*No $`\Delta \ne 0` hypothesis.* The source carries one on all three of its headline theorems and
uses it in none of them; what the argument needs is that the _point_ is nonsingular, not that the
curve is elliptic. See the Provenance note.

## Main results

* {forward}`WeierstrassCurve.lutz_nagell_sharp`: the theorem at the explicit short model
  $`y^2 = x^3 + Ax + B` — integral coordinates together with
  $`y_0 = 0 \lor y_0^2 \mid 4A^3 + 27B^2`.
* {forward}`WeierstrassCurve.lutz_nagell`: the same with the weaker
  $`y_0 = 0 \lor y_0^2 \mid \Delta`.
* {forward}`WeierstrassCurve.isInteger_of_torsion`: the integrality half, with no order-two
  exception, for any integral model in characteristic-≠-2 normal form.
* {forward}`WeierstrassCurve.y_eq_zero_or_sq_dvd_cubic_discr_of_torsion`: the discriminant half,
  likewise, with $`y_0^2` dividing the discriminant of the cubic $`x^3 + a_2x^2 + a_4x + a_6`.

The two halves are stated at {name}`WeierstrassCurve.IsCharNeTwoNF` for $`W`, i.e. $`a_1 = a_3 = 0`,
not at {name}`WeierstrassCurve.shortCurve`: no step uses $`a_2 = 0`, and the cubic
$`X^3 + a_2X^2 + a_4X + a_6` is monic either way.
{forward (full := WeierstrassCurve.lutz_nagell_sharp)}`lutz_nagell_sharp` is their specialisation,
and costs nothing to obtain — Mathlib's
{name (full := WeierstrassCurve.isCharNeTwoNF_of_isShortNF)}`isCharNeTwoNF_of_isShortNF` supplies
the instance.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VIII.7.

## Provenance

Ported from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, [main @
1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), from three files whose authorship
differs and is credited separately.

*[LutzNagellTheorem/Main.lean][Main] — author header naming Chris Birkbeck.* Its three headline
theorems are the source's integrality theorem ([:40][Main-40]), the source's discriminant theorem
([:53][Main-53]) and {forward (full := WeierstrassCurve.lutz_nagell)}`lutz_nagell` ([:71][Main-71]).
The first and last are
{forward (full := WeierstrassCurve.isInteger_of_torsion)}`isInteger_of_torsion` and
{forward (full := WeierstrassCurve.lutz_nagell)}`lutz_nagell` here; the second concludes
$`y^2 \mid \Delta`, which the discriminant half below sharpens. That file carries its own author
header, so it is credited to Chris Birkbeck rather than to the project's usual pair, and the header
of this file names them accordingly.

*[LutzNagellTheorem/GeneralMain.lean][GeneralMain] — no author header.* Its
short-model integrality theorem ([:155][GeneralMain-155]) is where the order-two collapse is carried
out; with no header to go on it is credited to the project, as the sibling ports in this chain are.

*[LutzNagellTheorem/PIDMain.lean][PIDMain] — Chris Birkbeck and David Kurniadi Angdinata.* The file
carries no author header; these are its authors, and the header of this file names them. Its
cubic-discriminant theorem ([:438][PIDMain-438]) is the discriminant half
{forward (full := WeierstrassCurve.y_eq_zero_or_sq_dvd_cubic_discr_of_torsion)}`y_eq_zero_or_sq_dvd_cubic_discr_of_torsion`,
stated there over the fraction field of a principal ideal domain, under a squarefreeness hypothesis
on the order and with the curve equation over the ring as a hypothesis, and with the cubic's
discriminant written out in $`a_2, a_4, a_6`. Here the base is $`\mathbb{Z}`, where the
squarefreeness holds outright, the equation follows from the point's, and the discriminant is
Mathlib's {name}`Cubic.discr`. The source's proof runs through the source's auxiliary lemma that
$`\kappa^2 \mid 4\Psi_3` at torsion points and two inline identities, which here are
{name (full := WeierstrassCurve.sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃)}`sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃`
and {name (full := WeierstrassCurve.sq_dvd_cubic_discr)}`sq_dvd_cubic_discr`. The specialisation to
$`a_2 = 0` that its docstring states is
{forward (full := WeierstrassCurve.lutz_nagell_sharp)}`lutz_nagell_sharp`.

*The $`\Delta \ne 0` hypothesis is dropped.* All three source theorems take
$`h\Delta : \Delta(\operatorname{shortCurveZ}(A, B)) \ne 0`; none uses it. It occurs in the three
signatures and twice in the bodies, both times in
{forward (full := WeierstrassCurve.lutz_nagell)}`lutz_nagell` forwarding it to the two theorems
whose proofs never mention it — a pass-through of a hypothesis nothing consumes, which this
repository's {name}`Batteries.Linter.unusedArguments` linter would reject in any case.

One further adaptation: $`\psi_2 = 2y` is stated over an arbitrary commutative ring, since the point
lives over $`\mathbb{Q}` while the conclusion is over $`\mathbb{Z}` and both need it. The monic-root
step follows the source and goes through {name}`isInteger_of_is_root_of_monic` — Mathlib's, which is
what the source's own lemma of that name restates.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[Main]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/Main.lean
[Main-40]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/Main.lean#L40
[Main-53]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/Main.lean#L53
[Main-71]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/Main.lean#L71
[GeneralMain]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralMain.lean
[GeneralMain-155]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/GeneralMain.lean#L155
[PIDMain]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean
[PIDMain-438]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDMain.lean#L438
-/

public section

open Polynomial

namespace WeierstrassCurve

open WeierstrassCurve

variable {W : WeierstrassCurve ℤ} [W.IsCharNeTwoNF]

/-- *Nagell–Lutz, discriminant half.* For a torsion point with integral coordinates on an integral
model $`y^2 = x^3 + a_2x^2 + a_4x + a_6`, either $`y_0 = 0` or $`y_0^2` divides the discriminant of
the cubic $`x^3 + a_2x^2 + a_4x + a_6`.

Mathlib's {name}`Δ` of such a model is $`16` times that discriminant, so this implies
$`y_0^2 \mid \Delta` and is sharper by the factor $`16`. -/
theorem y_eq_zero_or_sq_dvd_cubic_discr_of_torsion {x y : ℚ}
    (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns))
    {x₀ y₀ : ℤ} (hx : algebraMap ℤ ℚ x₀ = x) (hy : algebraMap ℤ ℚ y₀ = y) :
    y₀ = 0 ∨ y₀ ^ 2 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr := by
  refine or_iff_not_imp_left.mpr fun hy₀ ↦ ?_
  have hEq : W.toAffine.Equation x₀ y₀ :=
    (W.toAffine.map_equation (IsFractionRing.injective ℤ ℚ) x₀ y₀).mp (hx ▸ hy ▸ hns.left)
  -- `ψ₂` commutes with base change, and on this model it is `2y₀`, which is nonzero.
  have hκ : (W.baseChange ℚ).ψ₂.evalEval x y ≠ 0 := by
    rw [← hx, ← hy, WeierstrassCurve.baseChange, map_ψ₂, map_mapRingHom_evalEval,
      evalEval_ψ₂_of_isCharNeTwoNF]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ ℚ)).mpr (mul_ne_zero two_ne_zero hy₀)
  have hΨ₃ := sq_evalEval_ψ₂_dvd_four_mul_eval_Ψ₃_rat hns htor hx hEq hκ
  -- `ψ₂ = 2y₀`, so the torsion input `(2y₀)² ∣ 4·Ψ₃(x₀)` is `y₀² ∣ Ψ₃(x₀)` once the `4` cancels.
  rw [evalEval_ψ₂_of_isCharNeTwoNF, mul_pow, show (2 : ℤ) ^ 2 = 4 by norm_num] at hΨ₃
  refine sq_dvd_cubic_discr W (a₁_of_isCharNeTwoNF W) (a₃_of_isCharNeTwoNF W) ?_
    ((mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hΨ₃)
  rw [Affine.equation_iff] at hEq
  simpa [a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF] using hEq

/-- *Nagell–Lutz, integrality half.* On an integral model in characteristic-≠-2 normal form a
nonzero torsion point has integral coordinates — with _no_ order-two exception.

The long-model theorem leaves order two aside with only $`4x, 8y \in \mathbb{Z}`. Here that case
collapses: $`\psi_2 = 2y`, so order two forces $`y = 0`, and the curve equation then exhibits
{lean}`x` as a rational root of the monic $`X^3 + a_2X^2 + a_4X + a_6`. The {name}`a₂` term costs
nothing — the cubic is monic either way. -/
theorem isInteger_of_torsion {x y : ℚ}
    (hns : (W.baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns)) :
    IsLocalization.IsInteger ℤ x ∧ IsLocalization.IsInteger ℤ y := by
  rcases isInteger_or_order_two_of_torsion_rat hns htor with h | ⟨h2, -, -⟩
  · exact h
  · have hy : y = 0 :=
      (Affine.Point.two_nsmul_some_eq_zero_iff two_ne_zero hns).mp (h2 ▸ addOrderOf_nsmul_eq_zero _)
    refine ⟨?_, hy ▸ ⟨0, by simp⟩⟩
    have hmonic : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : ℤ[X]).Monic := by
      simpa [add_assoc] using monic_X_pow_add (n := 3) (by compute_degree!)
    have heq := hns.left
    rw [Affine.equation_iff] at heq
    simp only [a₃_of_isCharNeTwoNF, WeierstrassCurve.baseChange, map_a₂, map_a₄, map_a₆,
      eq_intCast, zero_mul] at heq
    rw [hy] at heq
    refine isInteger_of_is_root_of_monic hmonic ?_
    -- `aeval_C` must fire before the casts are normalised: `eq_intCast` would otherwise rewrite
    -- `C W.a₂` to an `ℤ[X]` cast, which `aeval_C` no longer matches.
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    simp only [eq_intCast]
    linarith

variable (A B : ℤ)

/-- *The Nagell–Lutz theorem.* Let $`A B : \mathbb{Z}` and let $`(x, y)` be a nonzero rational point
of finite order on $`y^2 = x^3 + Ax + B`. Then {lean}`x` and {lean}`y` are integers, and either
$`y = 0` or $`y^2 \mid 4A^3 + 27B^2`.

This is the classical statement. It is the specialisation of the two theorems above at a short
model, where the cubic $`x^3 + Ax + B` has discriminant $`-(4A^3 + 27B^2)`; Mathlib's
{name}`isCharNeTwoNF_of_isShortNF` supplies the instance. No hypothesis $`4A^3 + 27B^2 \ne 0` is
needed — see the module docstring. -/
theorem lutz_nagell_sharp {x y : ℚ}
    (hns : ((shortCurve A B).baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns)) :
    ∃ x₀ y₀ : ℤ, (x₀ : ℚ) = x ∧ (y₀ : ℚ) = y ∧
      (y₀ = 0 ∨ y₀ ^ 2 ∣ 4 * A ^ 3 + 27 * B ^ 2) := by
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := isInteger_of_torsion hns htor
  refine ⟨x₀, y₀, by simpa using hx₀, by simpa using hy₀, ?_⟩
  have hdiscr : (Cubic.mk 1 0 A B).discr = -(4 * A ^ 3 + 27 * B ^ 2) := by
    simp only [Cubic.discr]
    ring
  have h := y_eq_zero_or_sq_dvd_cubic_discr_of_torsion hns htor hx₀ hy₀
  rwa [shortCurve_a₂, shortCurve_a₄, shortCurve_a₆, hdiscr, dvd_neg] at h

/-- *The Nagell–Lutz theorem, discriminant form.* Let $`A B : \mathbb{Z}` and let $`(x, y)` be a
nonzero rational point of finite order on $`y^2 = x^3 + Ax + B`. Then {lean}`x` and {lean}`y` are
integers, and either $`y = 0` or $`y^2 \mid \Delta`.

Mathlib's {name}`Δ` of this curve is $`-16(4A^3 + 27B^2)`, so the divisibility is weaker than the
classical $`y^2 \mid 4A^3 + 27B^2` of {name}`lutz_nagell_sharp` by the factor $`16`, from which it
follows. -/
theorem lutz_nagell {x y : ℚ}
    (hns : ((shortCurve A B).baseChange ℚ).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some _ _ hns)) :
    ∃ x₀ y₀ : ℤ, (x₀ : ℚ) = x ∧ (y₀ : ℚ) = y ∧
      (y₀ = 0 ∨ y₀ ^ 2 ∣ (shortCurve A B).Δ) := by
  obtain ⟨x₀, y₀, hx₀, hy₀, h⟩ := lutz_nagell_sharp A B hns htor
  refine ⟨x₀, y₀, hx₀, hy₀, h.imp_right fun h ↦ ?_⟩
  rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
  exact h.mul_left _

end WeierstrassCurve
