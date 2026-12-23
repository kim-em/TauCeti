/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import scripts.DocRoles

set_option doc.verso true

/-!
# Division polynomials of the cusp curve

The cusp curve $`Y^2 = X^3` has every coefficient zero, so its low division polynomials collapse to
their leading terms. Two different mechanisms produce that collapse: {name}`WeierstrassCurve.Ψ₂Sq`,
$`\Psi_3` and {name}`WeierstrassCurve.preΨ₄` are polynomials in the $`b_i`, all of which vanish,
leaving the one monomial that carries no $`b_i`; whereas $`\psi_2 = 2Y + a_1X + a_3` contains no
$`b_i` at all and collapses directly because $`a_1 = a_3 = 0`.

## Main results

* {forward}`WeierstrassCurve.cusp_ψ₂`, {forward}`WeierstrassCurve.cusp_Ψ₂Sq`,
  {forward}`WeierstrassCurve.cusp_Ψ₃`, {forward}`WeierstrassCurve.cusp_preΨ₄`: on the cusp curve
  $`\psi_2 = 2Y`, $`\Psi_2\mathrm{Sq} = 4X^3`, $`\Psi_3 = 3X^4` and $`\mathrm{pre}\Psi_4 = 2X^6`.

Three of these parameterise the univariate family: {name}`WeierstrassCurve.preΨ'` is generated from
{name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq` squared, $`\Psi_3` and {name}`WeierstrassCurve.preΨ₄`,
so collapsing those collapses {name}`WeierstrassCurve.preΨ`, {name}`WeierstrassCurve.ΨSq` and
$`\Phi` on the cusp curve too — but only once the consumer unfolds whichever of those definitions it
is working with, since they are definitions rather than simp lemmas and bare {tactic}`simp` does not
reduce them. $`\psi_2` is not one of the three; it serves the bivariate division polynomials.

## Implementation notes

{forward_lean (ns := WeierstrassCurve)}`cusp`'s definition body is unexposed, so these proofs do not
unfold it — they project through the {attr}`@[simp]` lemmas
{name (full := WeierstrassCurve.cusp_a₁)}`cusp_a₁` …
{name (full := WeierstrassCurve.cusp_a₆)}`cusp_a₆` that
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass` provides for exactly this purpose.
Everything else here _is_ unfolded, and each name is exposed by a different Mathlib module, which is
worth recording separately since a future bump could move any one of them:

* $`\psi_2`, {name}`WeierstrassCurve.Ψ₂Sq`, $`\Psi_3`, {name}`WeierstrassCurve.preΨ₄` — Mathlib's
  {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic`, whose
  {lit}`@[expose] public section` is at line 94;
* $`b_2`, $`b_4`, $`b_6`, $`b_8` — Mathlib's
  {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass`, definitions at 101–114 under the
  {lit}`@[expose] public section` at line 66;
* {name (full := WeierstrassCurve.Affine.polynomialY)}`Affine.polynomialY`, which
  {forward (full := WeierstrassCurve.cusp_ψ₂)}`cusp_ψ₂` alone unfolds — line 192 of
  {module -checked}`Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic`, exposed at line 49.

{name (full := Polynomial.C_ofNat)}`C_ofNat` appears in two of the proofs because the
{name}`WeierstrassCurve.Ψ₂Sq` and $`\psi_2` normal forms end with a constant polynomial
{lean}`(Polynomial.C 4 : Polynomial ℤ)` / {lean}`(Polynomial.C 2 : Polynomial ℤ)` that must be
matched against the numeral in the statement.

Three of these four are the cusp specialisation of the source's ZSMul.lean file (see Provenance),
used to evaluate the universal division polynomials at $`(1, 1)`;
{forward (full := WeierstrassCurve.cusp_Ψ₂Sq)}`cusp_Ψ₂Sq` completes the family. They feed the
division-polynomial proof of the Nagell–Lutz theorem.

## Provenance

Adapted from [LutzNagell/ZSMul.lean][ZSMul] in AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB],
Apache-2.0) at [dev/modular-curves @ 9fec8eba7652][AINTLIB-9fec8eb]. Declarations
{forward (full := WeierstrassCurve.cusp_ψ₂)}`cusp_ψ₂`,
{forward (full := WeierstrassCurve.cusp_Ψ₃)}`cusp_Ψ₃`,
{forward (full := WeierstrassCurve.cusp_preΨ₄)}`cusp_preΨ₄`. That file's header lists David
Kurniadi Angdinata and Junyan Xu as authors; following this repository's convention for adapted
material the upstream authorship is credited here rather than in the copyright header.

Three changes from the source. The statements are generalised from
{forward_lean (ns := WeierstrassCurve)}`cusp ℤ` to $`\operatorname{cusp}(R)` over any
{forward_lean}`CommRing R` — nothing in them is specific to $`\mathbb{Z}`. The source unfolds
{forward_lean (ns := WeierstrassCurve)}`cusp` directly ({tactic}`simp` with
{forward}`WeierstrassCurve.cusp`, {name}`WeierstrassCurve.ψ₂`, …), which is not available across a
module boundary, so the projection lemmas are used instead. And
{forward (full := WeierstrassCurve.cusp_Ψ₂Sq)}`cusp_Ψ₂Sq` has no counterpart upstream: it is added
here to complete the family, since without it {tactic}`simp` leaves {name}`WeierstrassCurve.Ψ₂Sq` of
$`\operatorname{cusp}(R)` irreducible and any consumer of {name}`WeierstrassCurve.preΨ`,
{name}`WeierstrassCurve.ΨSq` or $`\Phi` on the cusp curve would have to re-derive it.

[ZSMul]: https://github.com/CBirkbeck/AINTLIB/blob/9fec8eba76523ac2fdd532b11bb34eec367a43e1/projects/NagellLutz/LutzNagell/ZSMul.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
-/

public section

noncomputable section

open Polynomial

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable (R : Type*) [CommRing R]

/-- On the cusp curve $`Y^2 = X^3`, the $`2`-division polynomial is $`2Y`. -/
@[simp]
lemma cusp_ψ₂ : (cusp R).ψ₂ = 2 * Y := by
  simp [ψ₂, Affine.polynomialY, C_ofNat]

/-- On the cusp curve $`Y^2 = X^3`, the univariate polynomial congruent to $`\psi_2^2` is $`4X^3`.
-/
@[simp]
lemma cusp_Ψ₂Sq : (cusp R).Ψ₂Sq = 4 * X ^ 3 := by
  simp [Ψ₂Sq, b₂, b₄, b₆, C_ofNat]

/-- On the cusp curve $`Y^2 = X^3`, the $`3`-division polynomial is $`3X^4`. -/
@[simp]
lemma cusp_Ψ₃ : (cusp R).Ψ₃ = 3 * X ^ 4 := by
  simp [Ψ₃, b₂, b₄, b₆, b₈]

/-- On the cusp curve $`Y^2 = X^3`, the auxiliary polynomial {name}`preΨ₄` is $`2X^6`. -/
@[simp]
lemma cusp_preΨ₄ : (cusp R).preΨ₄ = 2 * X ^ 6 := by
  simp [preΨ₄, b₂, b₄, b₆, b₈]

end WeierstrassCurve
