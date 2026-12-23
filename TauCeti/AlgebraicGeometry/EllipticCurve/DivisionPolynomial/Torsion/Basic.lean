/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul
public import TauCeti.AlgebraicGeometry.EllipticCurve.Integrality
-- Not `public`: `evalEval_ψ₂_sq` is used only inside `den_dvd_four_of_order_two`'s proof,
-- so importers of this file have no reason to see `Discriminant`.
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Discriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrality of torsion away from order two, under a squarefree hypothesis

The Nagell–Lutz statement is that a torsion point of an integral Weierstrass model has integral
coordinates. *This file does not prove that.* It proves the cases a squarefree hypothesis makes
accessible — an $`n`-torsion point for odd $`n` with $`(n : R)` squarefree, or for even $`n` with
$`(n / 2 : R)` squarefree provided the point is not itself two-torsion — over an arbitrary unique
factorisation domain $`R` with fraction field $`K` rather than only over $`\mathbb{Z}/\mathbb{Q}`.
Order two is genuinely excluded: such a point need not be integral, and what is proved instead is
the denominator bound $`\operatorname{den}(x) \mid 4`.

The bridge from the group law to polynomials is
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul`: if $`n \cdot P = 0`
then $`\psi_n` vanishes at $`P`, and so does its univariate factor $`\operatorname{pre\Psi}_n` at
the abscissa of $`P` — for even $`n` provided $`P` is not two-torsion. That turns a torsion
hypothesis into a root of a polynomial over $`R`. The polynomial $`\operatorname{pre\Psi}_n` has
leading coefficient $`n` for odd $`n` and $`n / 2` for even $`n` whenever that coefficient is
nonzero in $`R`, and the root feeds
{name (full := WeierstrassCurve.isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff)}`isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff`
from {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Integrality`, which needs that leading
coefficient squarefree. At order two the polynomial is instead
{name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq`, with leading coefficient $`4`, and the rational-root
bound {name}`den_dvd_of_is_root` gives $`\operatorname{den}(x) \mid 4`. Only the $`x`-coordinate is
stated: $`y` is then integral by {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Integrality`'s
{name (full := WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x)}`isInteger_y_of_equation_of_isInteger_x`,
which needs nothing about torsion.

## Main results

* {forward}`WeierstrassCurve.isInteger_x_of_odd_torsion_of_squarefree`: for an *odd* $`n` with
  $`(n : R)` squarefree, an $`n`-torsion point has integral $`x`. The odd-prime case the Nagell–Lutz
  route quotes is the specialisation $`n = p`; primality is not used.
* {forward}`WeierstrassCurve.isInteger_x_of_even_torsion_of_squarefree`: for an *even* $`n` with
  $`(n / 2 : R)` squarefree, an $`n`-torsion point that is not two-torsion has integral $`x`;
  {forward}`WeierstrassCurve.isInteger_x_of_order_four_of_squarefree` is the case $`n = 4`.
* {forward}`WeierstrassCurve.den_dvd_four_of_order_two`: order two is the genuine exception — the
  coordinates need not be integral, but the denominator of $`x` divides $`4`.

These are the UFD-level statements that specialise to the Nagell–Lutz theorem over $`\mathbb{Q}`,
for both integral models.

## Provenance

Ported from J. Xu and D. K. Angdinata's
[projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDPrimeOrder.lean](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDPrimeOrder.lean)
in AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, [main @
1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]):
x\_isInteger\_of\_odd\_prime\_torsion\_squarefree (line 118), two\_nsmul\_eq\_zero\_of\_ψ₂\_eq\_zero
(line 143), integrality\_of\_order\_four\_squarefree
([:156](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDPrimeOrder.lean#L156))
and den\_dvd\_of\_order\_two
([:183](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDPrimeOrder.lean#L183)).
That file is byte-identical at [9fec8eba7652][AINTLIB-9fec8eb]
([dev/modular-curves](https://github.com/CBirkbeck/AINTLIB/tree/dev/modular-curves)), so the
citations hold at either.

Its remaining two declarations are *already in this repository* and are called rather than restated:
isInteger\_of\_root\_squarefree\_leading\_coeff ([:88][ZSMul-88]) is
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Integrality`'s
{name (full := WeierstrassCurve.isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff)}`isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff`,
and y\_isInteger\_of\_x\_isInteger\_on\_curve ([:42][ZSMul-42]) is its
{name (full := WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x)}`isInteger_y_of_equation_of_isInteger_x`.

Five adaptations. The source's $`\operatorname{curveK}(R, K, W)`
([PIDCurve.lean:32](https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/LutzNagellTheorem/PIDCurve.lean#L32))
is *not ported*: it is a bare abbreviation for {name}`WeierstrassCurve.map` of $`W` along
{name}`algebraMap` from $`R` to $`K`, and Mathlib defines
{name}`WeierstrassCurve.baseChange` of $`W` to $`K` to be exactly that —
{name}`rfl`-equal — so this file uses {name (full := WeierstrassCurve.baseChange)}`baseChange`,
matching {module}`TauCeti.AlgebraicGeometry.EllipticCurve.Integrality` and
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Denominator`. Its companion curveK\_equation\_iff
is then just {name (full := WeierstrassCurve.Affine.equation_iff)}`Affine.equation_iff` and is not
needed at all. Two wrappers are likewise declined because this repository already carries both of
their halves: evalEval\_ψ\_odd (line 62 of the source's EvalBridge.lean) is the composite of the
source's evalEval\_ψ\_eq\_evalEval\_Ψ followed by its evalEval\_Ψ\_odd (via {name}`Eq.trans`), which
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul`'s
{name (full := WeierstrassCurve.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd)}`eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd`
subsumes; and prime\_order\_integrality\_squarefree ([:205][ZSMul-205]) is the conjunction of the
source's odd-prime-torsion integrality lemma with y\_isInteger\_of\_x\_isInteger\_on\_curve, so
callers pair
{forward (full := WeierstrassCurve.isInteger_x_of_odd_torsion_of_squarefree)}`isInteger_x_of_odd_torsion_of_squarefree`
with
{name (full := WeierstrassCurve.isInteger_y_of_equation_of_isInteger_x)}`isInteger_y_of_equation_of_isInteger_x`
directly. The source's
{name (full := WeierstrassCurve.evalEval_ψ_eq_zero_of_zsmul_eq_zero)}`evalEval_ψ_eq_zero_of_zsmul_eq_zero`
([:67][ZSMul-67]) is ported, but *into
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul`* rather than here: it
is a field-level corollary of
{name (full := WeierstrassCurve.zsmul_point_eq_smulEval)}`zsmul_point_eq_smulEval` with no UFD
content, so placing it beside its own input keeps consumers of the scalar-multiplication bridge from
having to import this file. It also drops the source's {forward_lean}`[DecidableEq F]`, which
TauCeti's {name (full := WeierstrassCurve.zsmul_point_eq_smulEval)}`zsmul_point_eq_smulEval` does
not require. Finally the names are restated to describe their conclusions:
x\_isInteger\_of\_odd\_prime\_torsion\_squarefree →
{forward (full := WeierstrassCurve.isInteger_x_of_odd_torsion_of_squarefree)}`isInteger_x_of_odd_torsion_of_squarefree`
(*generalised*: the source assumes an odd prime, but primality is used there only to rule out
$`n = 2`, so this holds for any odd index and covers odd composite torsion),
integrality\_of\_order\_four\_squarefree →
{forward (full := WeierstrassCurve.isInteger_x_of_even_torsion_of_squarefree)}`isInteger_x_of_even_torsion_of_squarefree`
(*generalised* the same way: the source's argument splits
$`\psi_4 = \operatorname{pre\Psi}_4 \cdot \psi_2` and reads off
$`\operatorname{leadingCoeff}(\operatorname{pre\Psi}_4) = 2`, and
$`\Psi(n) = C(\operatorname{pre\Psi}(n)) \cdot \psi_2` with
$`\operatorname{leadingCoeff}(\operatorname{pre\Psi}(n)) = n / 2` runs it verbatim at every even
index; the source's own index is kept as
{forward (full := WeierstrassCurve.isInteger_x_of_order_four_of_squarefree)}`isInteger_x_of_order_four_of_squarefree`),
den\_dvd\_of\_order\_two →
{forward (full := WeierstrassCurve.den_dvd_four_of_order_two)}`den_dvd_four_of_order_two`,
two\_nsmul\_eq\_zero\_of\_ψ₂\_eq\_zero →
{name (full := WeierstrassCurve.zsmul_eq_zero_of_evalEval_ψ_eq_zero)}`zsmul_eq_zero_of_evalEval_ψ_eq_zero`
at $`n = 2`: a vanishing $`\psi_n` annihilates the point at every index, and two-torsion is the case
$`n = 2`. It is stated for the Jacobian point, so the even-index theorem needs no
{forward_lean}`[DecidableEq K]`, and it carries no integrality content, so it lives in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul`.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[AINTLIB-9fec8eb]: https://github.com/CBirkbeck/AINTLIB/tree/9fec8eba76523ac2fdd532b11bb34eec367a43e1
[ZSMul-88]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L88
[ZSMul-42]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L42
[ZSMul-205]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L205
[ZSMul-67]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/ZSMul.lean#L67
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve R)

/-- For an *odd* {lean}`n` with $`(n : R)` squarefree, an {lean}`n`-torsion point has integral
{lean}`x`-coordinate.

$`\psi_n` vanishes at the point; for odd {lean}`n` that value is $`\operatorname{pre\Psi}_n`
evaluated at {lean}`x` alone, whose leading coefficient is {lean}`n` — squarefree by hypothesis,
which is what the rational-root argument in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Integrality` needs.

Oddness is the only arithmetic input: the source states this for an odd prime, but primality is
used there solely to rule out $`n = 2`, so odd composite torsion is covered by the same proof.
The {lean}`y`-coordinate follows by {name}`isInteger_y_of_equation_of_isInteger_x`. -/
theorem isInteger_x_of_odd_torsion_of_squarefree {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {n : ℤ} (hodd : ¬Even n)
    (htors : n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0)
    (hsf : Squarefree (n : R)) : IsLocalization.IsInteger R x := by
  have := IsDomain.of_faithfulSMul R K
  have hpreΨ := (eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd (W.baseChange K) hodd hns).mpr htors
  have hmap : (W.baseChange K).preΨ n = (W.preΨ n).map (algebraMap R K) :=
    WeierstrassCurve.map_preΨ ..
  rw [hmap, eval_map, ← aeval_def] at hpreΨ
  have hsf_lc : Squarefree (W.preΨ n).leadingCoeff := by
    rw [W.leadingCoeff_preΨ hsf.ne_zero, ite_eq_right hodd]
    exact hsf
  exact isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff W hns.left hpreΨ hsf_lc

/-- For an *even* {lean}`n` with $`(n / 2 : R)` squarefree, a point killed by {lean}`n` but *not* by
$`2` has integral {lean}`x`-coordinate.

The abscissa is a root of $`\operatorname{pre\Psi}_n`, whose leading coefficient is $`n / 2`.
Excluding order two is not a technicality — a two-torsion point need not be integral at all, and
{forward}`den_dvd_four_of_order_two` is everything that survives there.

No hypothesis $`(2 : R) \ne 0` is needed: $`(n / 2 : R) \ne 0` alone already makes $`n / 2` the
leading coefficient of $`\operatorname{pre\Psi}_n`, so the statement also holds when $`2 = 0` in
{lean}`R`. The {lean}`y`-coordinate follows by {name}`isInteger_y_of_equation_of_isInteger_x`. -/
theorem isInteger_x_of_even_torsion_of_squarefree {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    {n : ℤ} (heven : Even n)
    (htors : n • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0)
    (h2ne : (2 : ℤ) • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) ≠ 0)
    (hsf : Squarefree ((n / 2 : ℤ) : R)) :
    IsLocalization.IsInteger R x := by
  have := IsDomain.of_faithfulSMul R K
  have hpreΨ := eval_preΨ_eq_zero_of_zsmul_eq_zero (W.baseChange K) hns htors h2ne
  have hmap : (W.baseChange K).preΨ n = (W.preΨ n).map (algebraMap R K) :=
    WeierstrassCurve.map_preΨ ..
  rw [hmap, eval_map, ← aeval_def] at hpreΨ
  -- Read the leading coefficient off `natDegree_preΨ_le` and `coeff_preΨ`: Mathlib's
  -- `leadingCoeff_preΨ` would ask for `(n : R) ≠ 0`, which fails when `2 = 0` in `R`.
  have hcoeff : (W.preΨ n).coeff ((n.natAbs ^ 2 - if Even n then 4 else 1) / 2) =
      ((n / 2 : ℤ) : R) := by
    rw [W.coeff_preΨ, ite_eq_left heven]
  have hlc : (W.preΨ n).leadingCoeff = ((n / 2 : ℤ) : R) := by
    rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero (W.natDegree_preΨ_le n)
      (hcoeff ▸ hsf.ne_zero), hcoeff]
  exact isInteger_x_of_equation_of_is_root_of_squarefree_leadingCoeff W hns.left hpreΨ
    (hlc ▸ hsf)

/-- *An order-four point is integral when $`(2 : R)` is squarefree.* The index-four case of
{name}`isInteger_x_of_even_torsion_of_squarefree`, and the statement the Nagell–Lutz route quotes,
since $`4 / 2 = 2`. -/
theorem isInteger_x_of_order_four_of_squarefree {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (h4 : (4 : ℤ) • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0)
    (h2ne : (2 : ℤ) • Jacobian.Point.fromAffine (Affine.Point.some _ _ hns) ≠ 0)
    (hsf : Squarefree (2 : R)) : IsLocalization.IsInteger R x :=
  isInteger_x_of_even_torsion_of_squarefree W hns (by decide) h4 h2ne (by simpa using hsf)

variable [IsDomain R]

/-- *Order two is the exception, and its denominator divides $`4`.* A two-torsion point need not
have integral coordinates; {name}`ψ₂` vanishing forces {name}`Ψ₂Sq` to vanish at {lean}`x`, and that
polynomial's leading coefficient is $`4`. -/
theorem den_dvd_four_of_order_two {x y : K}
    (hns : (W.baseChange K).toAffine.Nonsingular x y)
    (h2 : (2 : ℤ) • (Jacobian.Point.fromAffine (Affine.Point.some _ _ hns)) = 0) :
    (IsFractionRing.den R x : R) ∣ (4 : R) := by
  -- In characteristic dividing `4` the statement is `_ ∣ 0`; the rational-root argument is only
  -- needed when `Ψ₂Sq` actually has leading coefficient `4`.
  rcases eq_or_ne (4 : R) 0 with h4 | h4_ne
  · rw [h4]
    exact dvd_zero _
  have hψ := evalEval_ψ_eq_zero_of_zsmul_eq_zero (W.baseChange K) hns 2 h2
  rw [WeierstrassCurve.ψ_two] at hψ
  have hΨ_zero : (W.baseChange K).Ψ₂Sq.eval x = 0 := by
    rw [← evalEval_ψ₂_sq (W.baseChange K) hns.left, hψ, zero_pow two_ne_zero]
  have hmap : (W.baseChange K).Ψ₂Sq = W.Ψ₂Sq.map (algebraMap R K) :=
    WeierstrassCurve.map_Ψ₂Sq ..
  rw [hmap, eval_map, ← aeval_def] at hΨ_zero
  have hdvd := den_dvd_of_is_root hΨ_zero
  rwa [W.leadingCoeff_Ψ₂Sq h4_ne] at hdvd

end WeierstrassCurve
