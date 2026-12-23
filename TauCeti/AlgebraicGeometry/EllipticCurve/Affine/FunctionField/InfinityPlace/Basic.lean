/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.Valuation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Norm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The valuation at infinity on the function field of a Weierstrass curve

The function field $`F(W)` of an affine Weierstrass curve is a quadratic extension of the rational
function field $`F(x)` ({name}`WeierstrassCurve.Affine.finrank_functionField`), so every function
has an algebra norm there. Composing that norm with Mathlib's place at infinity of $`F(x)` gives the
place at infinity of the curve: $`\operatorname{ord}_{\infty} f = -\deg N f`, the place where $`x`
and $`y` have their poles.

## Main definitions

* {forward}`WeierstrassCurve.Affine.infinityPlace`: the valuation at infinity, a {name}`Valuation`
  on {name}`WeierstrassCurve.Affine.FunctionField` of $`W`, valued in {name}`WithZero`
  ({name}`Multiplicative` $`\mathbb{Z}`), as {name}`RatFunc.inftyValuation` composed with
  {name}`Algebra.norm`.

## Main results

The valuation's {name (full := Valuation.map_add_le_max')}`map_add_le_max'` rests on an ultrametric
inequality in degree form, proved here; the other three axioms are the norm's multiplicativity and
Mathlib's place at infinity.
* {forward}`WeierstrassCurve.Affine.infinityPlace.X`,
  {forward}`WeierstrassCurve.Affine.infinityPlace.mk_Y`: $`v_{\infty} x = \exp 2` and
  $`v_{\infty} y = \exp 3` — the double and triple poles at infinity,
  $`\operatorname{ord}_{\infty} x = -2` and $`\operatorname{ord}_{\infty} y = -3`. They read this
  file's two norm-degree helpers through {name}`Algebra.norm_localization` and Mathlib's
  polynomial valuation.
* {forward}`WeierstrassCurve.Affine.infinityPlace_genericX` and
  {forward}`WeierstrassCurve.Affine.infinityPlace_genericY`: the same pole values for the
  generic-point coordinates, in {attr}`@[simp]` form.
* {forward}`WeierstrassCurve.Affine.infinityPlace_neg_genericX_div_genericY`: the local parameter
  $`-x/y` has value $`\exp (-1)`, a simple zero at infinity.
* {forward}`WeierstrassCurve.Affine.infinityPlace.algebraMap_eq_sq`: restricting along the inclusion
  of {name}`RatFunc` $`F` into {name}`WeierstrassCurve.Affine.FunctionField` of $`W` squares
  {name}`RatFunc.inftyValuation`, so the place at infinity is ramified of index two over the
  infinite place of $`F(x)`.
* {forward}`WeierstrassCurve.Affine.infinityPlace.C`: the valuation is trivial on the base field — a
  nonzero constant has value $`1`, the constant case of the previous result. The
  {name}`Valuation.IsTrivialOn` $`F` and {name}`Valuation.IsNontrivial` instances follow, so the
  place is usable through Mathlib's standard valuation API.
* {forward}`WeierstrassCurve.Affine.infinityPlace.X_div_mk_Y` and
  {forward}`WeierstrassCurve.Affine.infinityPlace.isUniformizer_X_div_mk_Y`: *$`x / y` is a
  uniformiser at infinity.* Its value is $`\exp (-1)`, and it is a uniformiser in Mathlib's
  {name}`Valuation.IsUniformizer` sense. That the place is discrete of rank one needs no proof here
  — its value group is a nontrivial subgroup of the cyclic $`\mathbb{Z}^{m0x}`, so Mathlib's
  {name (full := Valuation.IsRankOneDiscrete)}`IsRankOneDiscrete` instance fires by itself — but the
  _generator_ does: discreteness alone permits $`\exp (-n)` with $`n \ge 1`, and the proper subgroup
  $`2\mathbb{Z}` genuinely occurs, being the value group of the restriction of $`v_{\infty}` to
  $`F(x)`. One element of value $`\exp (-1)` settles it, which is what the value above is.
* {forward}`WeierstrassCurve.Affine.infinityPlace_ne_heightOneSpectrum_valuation`: the place at
  infinity is distinct from the valuation of every height-one prime of the coordinate ring — the
  affine places. With
  {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place")}`WeierstrassCurve.Affine.CoordinateRing.pointPlace_eq_iff`
  that makes the whole point-to-place assignment injective, the point at infinity included.

The two coordinate-function values each come in a second {attr}`@[simp]` form, stated in the shape
simp actually normalises them to (the note above
{forward (full := WeierstrassCurve.Affine.infinityPlace.X)}`infinityPlace.X` explains why the
coordinate forms cannot carry the tag themselves). The generic-point forms
{forward (full := WeierstrassCurve.Affine.infinityPlace_genericX)}`infinityPlace_genericX` and
{forward (full := WeierstrassCurve.Affine.infinityPlace_genericY)}`infinityPlace_genericY` are also
{attr}`@[simp]` lemmas. The parameter value is restated as
{forward (full := WeierstrassCurve.Affine.infinityPlace_neg_genericX_div_genericY)}`infinityPlace_neg_genericX_div_genericY`,
tagged {attr}`@[simp↓]` so that $`-x/y` evaluates to $`\exp (-1)` before {name}`map_div₀` decomposes
the quotient into its coordinate values. The machinery that builds the ultrametric inequality is
private, and the norm-degree theory it rests on lives in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Norm`.

Among the places of the function field, {forward}`WeierstrassCurve.Affine.infinityPlace` of $`W` is
the one further place beyond the affine ones, sitting where $`x` and $`y` have their poles. This
file supplies the valuation, those two pole orders, and the *uniformiser* $`x / y`, part of the
per-place API ($`\operatorname{ord}_v`, uniformisers, residue fields, the degree $`\deg v`) that
divisors on the curve are built from.

## Provenance

The route is that of the AINTLIB HasseWeil project ([github.com/CBirkbeck/AINTLIB][AINTLIB],
Apache-2.0, [dev/hasse-weil](https://github.com/CBirkbeck/AINTLIB/tree/dev/hasse-weil) at
[a582951fe96b](https://github.com/CBirkbeck/AINTLIB/commit/a582951fe96b)),
HasseWeil/Curves/Infinity.lean: normAsRatFunc, ordAtInfty, its multiplicativity lemma, its
ultrametric lower bound (tagged T-ORD-ARITH-12) and its value at $`x`/its value at $`y`.

The ramification statement corresponds to that project's Curves/OrdAtInftyRamification.lean and
Curves/RamificationAtInfinity.lean; there it is an order identity for a {lean}`WithTop ℤ`-valued
ordAtInfty over the SmoothPlaneCurve wrapper, where here it is an equality of Mathlib
{name}`Valuation`s and follows from {name}`Algebra.norm_algebraMap` with
{name (full := WeierstrassCurve.Affine.finrank_functionField)}`finrank_functionField`.

Changes from the source. There ordAtInfty is a definition of its own, valued in {lean}`WithTop ℤ`,
built over a SmoothPlaneCurve structure wrapping {name}`WeierstrassCurve.Affine`, with
multiplicativity, vanishing and the ultrametric bound all proved by hand. Here the norm is Mathlib's
{name}`Algebra.norm` and the target is Mathlib's $`\mathbb{Z}^{m0}`, so the result is a genuine
{name}`Valuation` uniform with {name}`RatFunc.inftyValuation` and
{name}`IsDedekindDomain.HeightOneSpectrum.valuation`; multiplicativity and vanishing are
{name}`map_mul` and {name}`Algebra.norm_zero`, and only the ultrametric inequality is reproved.

The uniformiser corresponds to that project's
[projects/HasseWeil/HasseWeil/Foundation/LocalExpansion.lean][LocalExpansion] at main
[1c1c7466][AINTLIB-1c1c746], localParam — the local parameter $`t = -x/y` at $`O` (Silverman IV.1) —
whose uniformising property is recorded there through a Laurent-series embedding (the source's
Laurent expansion of the local parameter), over a SmoothPlaneCurve and that development's own
{lean}`WithTop ℤ`-valued ordAtInfty. None of that apparatus is needed here: the value of $`x / y` is
two rewrites from the two pole orders, and Mathlib's
{name}`Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range` turns that single value
into the generator, so the conclusion is Mathlib's {name}`Valuation.IsUniformizer` directly. The
sign is dropped, $`x / y` and $`-x / y` having the same valuation.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[LocalExpansion]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/HasseWeil/HasseWeil/Foundation/LocalExpansion.lean
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
-/

public section

open Polynomial WeierstrassCurve

open scoped Polynomial.Bivariate RatFunc

namespace WeierstrassCurve.Affine


section Nontrivial

variable {R : Type*} [CommRing R] [Nontrivial R] (W : WeierstrassCurve.Affine R)

/-- The norm of the coordinate function $`x` has degree $`2`: it is $`x^2`. Private: it exists to
compute {forward}`infinityPlace.X`, and Mathlib's {name}`Algebra.norm_algebraMap` is the general
fact. -/
private theorem natDegree_norm_X :
    (Algebra.norm R[X] (algebraMap R[X] W.CoordinateRing Polynomial.X)).natDegree = 2 := by
  rw [Algebra.norm_algebraMap, finrank_coordinateRing, natDegree_X_pow]

/-- The norm of the coordinate function $`y` has degree $`3`: it is $`-(X^3 + a_2X^2 + a_4X + a_6)`.
Private: it exists to compute {forward}`infinityPlace.mk_Y`. Unlike $`x`, the function $`y` does not
come from $`R[X]`, so the general fact is the basis decomposition
{name}`CoordinateRing.norm_smul_basis`. -/
private theorem natDegree_norm_mk_Y :
    (Algebra.norm R[X] (CoordinateRing.mk W Y)).natDegree = 3 := by
  have hY : CoordinateRing.mk W Y = (0 : R[X]) • 1 + (1 : R[X]) • CoordinateRing.mk W Y := by simp
  rw [hY, CoordinateRing.norm_smul_basis]
  compute_degree!

end Nontrivial


section DomainCore

variable {R : Type*} [CommRing R] [IsDomain R] (W : WeierstrassCurve.Affine R)

/-- *The ultrametric inequality at the polynomial level*: the norm degree of a sum of two
basis-decomposed elements is at most the larger of the two. No denominators, no case analysis —
{name}`degree` in {name}`WithBot` handles the zero cases. -/
private theorem degree_norm_add_le (a₁ b₁ a₂ b₂ : R[X]) :
    (Algebra.norm R[X] ((a₁ + a₂) • (1 : W.CoordinateRing)
        + (b₁ + b₂) • CoordinateRing.mk W Y)).degree
      ≤ max (Algebra.norm R[X] (a₁ • 1 + b₁ • CoordinateRing.mk W Y)).degree
            (Algebra.norm R[X] (a₂ • 1 + b₂ • CoordinateRing.mk W Y)).degree := by
  rw [CoordinateRing.degree_norm_smul_basis, CoordinateRing.degree_norm_smul_basis,
    CoordinateRing.degree_norm_smul_basis, max_max_max_comm, max_add_add_right,
    ← smul_max_of_nonneg (Nat.zero_le 2), ← smul_max_of_nonneg (Nat.zero_le 2)]
  gcongr <;> exact degree_add_le _ _

/-- The {name}`natDegree` form, and it needs no nonzero hypotheses at all:
{name}`natDegree_le_natDegree` carries the {name}`WithBot` bound across, and
$`\operatorname{natDegree}(0) = 0` makes the zero cases hold anyway. -/
private theorem natDegree_norm_add_le (a₁ b₁ a₂ b₂ : R[X]) :
    (Algebra.norm R[X] ((a₁ + a₂) • (1 : W.CoordinateRing)
        + (b₁ + b₂) • CoordinateRing.mk W Y)).natDegree
      ≤ max (Algebra.norm R[X] (a₁ • 1 + b₁ • CoordinateRing.mk W Y)).natDegree
            (Algebra.norm R[X] (a₂ • 1 + b₂ • CoordinateRing.mk W Y)).natDegree :=
  le_max_iff.2 <| (le_max_iff.1 <| degree_norm_add_le W a₁ b₁ a₂ b₂).imp natDegree_le_natDegree
    natDegree_le_natDegree

end DomainCore


variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

/-- *Two functions over a common denominator*: $`f = (a_1 + b_1 y) / p` and $`g = (a_2 + b_2 y) / p`
with $`p \ne 0` — the form the degree formula consumes: numerators in the $`1, Y` basis, one shared
polynomial denominator. -/
private theorem exists_common_smul_basis_div (f g : W.FunctionField) :
    ∃ a₁ b₁ a₂ b₂ p : F[X], p ≠ 0 ∧
      f * algebraMap F[X] W.FunctionField p =
        algebraMap W.CoordinateRing W.FunctionField (a₁ • 1 + b₁ • CoordinateRing.mk W Y) ∧
      g * algebraMap F[X] W.FunctionField p =
        algebraMap W.CoordinateRing W.FunctionField (a₂ • 1 + b₂ • CoordinateRing.mk W Y) := by
  obtain ⟨u₁, u₂, ⟨-, p, hp, rfl⟩, h₁, h₂⟩ := IsLocalization.surj₂
    (Algebra.algebraMapSubmonoid W.CoordinateRing (nonZeroDivisors F[X])) W.FunctionField f g
  obtain ⟨a₁, b₁, rfl⟩ := CoordinateRing.exists_smul_basis_eq u₁
  obtain ⟨a₂, b₂, rfl⟩ := CoordinateRing.exists_smul_basis_eq u₂
  rw [← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField] at h₁ h₂
  exact ⟨a₁, b₁, a₂, b₂, p, nonZeroDivisors.ne_zero hp, h₁, h₂⟩

/-- *The ultrametric inequality on the function field.* -/
private theorem intDegree_norm_add_le {f g : W.FunctionField} (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f + g ≠ 0) : (Algebra.norm (RatFunc F) (f + g)).intDegree
      ≤ max (Algebra.norm (RatFunc F) f).intDegree (Algebra.norm (RatFunc F) g).intDegree := by
  obtain ⟨a₁, b₁, a₂, b₂, p, hp, h₁, h₂⟩ := exists_common_smul_basis_div W f g
  have h₃ : (f + g) * algebraMap F[X] W.FunctionField p =
      algebraMap W.CoordinateRing W.FunctionField
        ((a₁ + a₂) • 1 + (b₁ + b₂) • CoordinateRing.mk W Y) := by grind [add_smul]
  rw [intDegree_norm_of_mul_eq W hf hp h₁, intDegree_norm_of_mul_eq W hg hp h₂,
    intDegree_norm_of_mul_eq W hfg hp h₃]
  grind [natDegree_norm_add_le]

open scoped Classical in
/-- The ultrametric inequality for the composite
{lean}`⇑(RatFunc.inftyValuation F) ∘ (Algebra.norm (RatFunc F) : W.FunctionField →* RatFunc F)`,
which is {forward}`infinityPlace`'s {name (full := Valuation.map_add_le_max')}`map_add_le_max'`.
Split out to keep the definition short. -/
private theorem infinityPlace_add_le_max (x y : W.FunctionField) :
    RatFunc.inftyValuation F (Algebra.norm (RatFunc F) (x + y))
      ≤ max (RatFunc.inftyValuation F (Algebra.norm (RatFunc F) x))
            (RatFunc.inftyValuation F (Algebra.norm (RatFunc F) y)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · simp [hxy]
  have hN {f : W.FunctionField} (hf : f ≠ 0) : Algebra.norm (RatFunc F) f ≠ 0 :=
    (Algebra.norm_ne_zero_iff (R := RatFunc F)).mpr hf
  simp only [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero F (hN hx),
    RatFunc.inftyValuation_of_ne_zero F (hN hy), RatFunc.inftyValuation_of_ne_zero F (hN hxy)]
  exact le_max_iff.2 <| (le_max_iff.1 <| intDegree_norm_add_le W hx hy hxy).imp
    WithZero.exp_le_exp.2 WithZero.exp_le_exp.2

open scoped Classical in
/-- *The valuation at infinity on the function field of a Weierstrass curve*: Mathlib's place at
infinity of $`F(x)`, composed with the algebra norm. -/
noncomputable def infinityPlace : Valuation W.FunctionField (WithZero (Multiplicative ℤ)) where
  toFun f := RatFunc.inftyValuation F (Algebra.norm (RatFunc F) f)
  map_zero' := by rw [Algebra.norm_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  map_add_le_max' := infinityPlace_add_le_max W


open scoped Classical in
/-- The evaluation rule for {name}`infinityPlace`: it is {name}`RatFunc.inftyValuation` applied to
the algebra norm of the function. The definition's body is not exposed across the module boundary,
so this is how downstream modules compute with it. Deliberately not {attr}`@[simp]`: unfolding the
valuation would defeat the special-value lemmas below, which are the normal forms automation should
reach. -/
theorem infinityPlace_apply (f : W.FunctionField) :
    infinityPlace W f = RatFunc.inftyValuation F (Algebra.norm (RatFunc F) f) := (rfl)

open scoped Classical in
/-- The value of {name}`infinityPlace` on a coordinate-ring element whose polynomial norm has
positive degree {lean}`n` is $`\exp n`: the norm commutes with the localization, and Mathlib values
a nonzero polynomial at its degree. The two pole orders below are its instances. -/
private theorem infinityPlace_algebraMap_of_natDegree_norm {u : W.CoordinateRing} {n : ℕ}
    (hn : n ≠ 0) (h : (Algebra.norm F[X] u).natDegree = n) :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField u) = WithZero.exp (n : ℤ) := by
  rw [infinityPlace_apply, RatFunc.inftyValuation_apply,
    Algebra.norm_localization (M := nonZeroDivisors F[X]),
    RatFunc.inftyValuation.polynomial F (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero (h ▸ hn))),
    h]

-- NB `infinityPlace.X` and `infinityPlace.mk_Y` (and this file's two `natDegree_norm_*`
-- helpers) are deliberately NOT `@[simp]`: their left-hand sides are not in
-- simp-normal form — simp rewrites `algebraMap F[X] W.CoordinateRing X` to `AdjoinRoot.of` and
-- `CoordinateRing.mk W Y` to `AdjoinRoot.root` — so tagging them fails the repository's simpNF
-- lint gate. Stating them in that normal form instead would remove every mention of the curve's
-- coordinate functions, which is the whole content of the lemmas.
/-- *$`x` has a double pole at infinity*: $`v_{\infty} x = \exp 2`, which is
$`\operatorname{ord}_{\infty} x = -2`. -/
theorem infinityPlace.X :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
      (algebraMap F[X] W.CoordinateRing Polynomial.X)) = WithZero.exp 2 := by
  simpa using infinityPlace_algebraMap_of_natDegree_norm W two_ne_zero (natDegree_norm_X W)

/-- *$`y` has a triple pole at infinity*: $`v_{\infty} y = \exp 3`, which is
$`\operatorname{ord}_{\infty} y = -3`. -/
theorem infinityPlace.mk_Y :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y))
      = WithZero.exp 3 := by
  simpa using infinityPlace_algebraMap_of_natDegree_norm W three_ne_zero (natDegree_norm_mk_Y W)

/-- The generic abscissa has a double pole at infinity. -/
@[simp]
theorem infinityPlace_genericX :
    W.infinityPlace W.genericX = WithZero.exp 2 := by
  rw [genericX_def, CoordinateRing.mk_C_eq_algebraMap]
  exact infinityPlace.X W

/-- The generic ordinate has a triple pole at infinity. -/
@[simp]
theorem infinityPlace_genericY :
    W.infinityPlace W.genericY = WithZero.exp 3 := by
  rw [genericY_def]
  exact infinityPlace.mk_Y W

open scoped Classical in
/-- *The place at infinity lies over the infinite place of $`F(x)`, with ramification index two.* On
a rational function of $`x` the value is the square of Mathlib's infinite valuation, the extension
$`F(W) / F(x)` being quadratic. -/
@[simp]
theorem infinityPlace.algebraMap_eq_sq (r : RatFunc F) :
    infinityPlace W (algebraMap (RatFunc F) W.FunctionField r)
      = RatFunc.inftyValuation F r ^ 2 := by
  rw [infinityPlace_apply, Algebra.norm_algebraMap, finrank_functionField, map_pow]

open scoped Classical in
/-- *The valuation at infinity of a nonzero rational function of $`x`* is $`\exp` of twice its
degree: $`v_{\infty} r = \exp (2 \cdot \operatorname{intDegree}(r))`, which is
$`\operatorname{ord}_{\infty} r = -2 \cdot \operatorname{intDegree}(r)`.

The factor two is the ramification index of the place at infinity over the infinite place of
$`F(x)`, so a nonzero rational function of $`x` lies in the maximal ideal at infinity exactly when
its degree is negative. -/
theorem infinityPlace_algebraMap_ratFunc {r : RatFunc F} (hr : r ≠ 0) :
    infinityPlace W (algebraMap (RatFunc F) W.FunctionField r) =
      WithZero.exp (2 * r.intDegree) := by
  rw [infinityPlace.algebraMap_eq_sq, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero F hr, ← WithZero.exp_nsmul]
  ring_nf

open scoped Classical in
/-- *The valuation at infinity of a polynomial in $`x`* is $`\exp` of twice its degree: a nonzero
polynomial of degree $`n` has a pole of order $`2 \cdot n` at infinity. {name}`infinityPlace.X` is
the case $`p = X`. -/
theorem infinityPlace_algebraMap_polynomial {p : F[X]} (hp : p ≠ 0) :
    infinityPlace W (algebraMap F[X] W.FunctionField p) =
      WithZero.exp (2 * (p.natDegree : ℤ)) := by
  rw [IsScalarTower.algebraMap_apply F[X] (RatFunc F) W.FunctionField,
    infinityPlace_algebraMap_ratFunc W (by simpa using hp), RatFunc.intDegree_polynomial]

open scoped Classical in
/-- *The valuation is trivial on the base field*: a nonzero constant has value $`1`, so
$`v_{\infty}` restricted to {lean}`F` is trivial. The analogue of {name}`RatFunc.inftyValuation.C`.
-/
theorem infinityPlace.C {c : F} (hc : c ≠ 0) :
    infinityPlace W (algebraMap (RatFunc F) W.FunctionField (RatFunc.C c)) = 1 := by
  rw [infinityPlace.algebraMap_eq_sq, RatFunc.inftyValuation.C F hc, one_pow]


/-- *The valuation at infinity is trivial on the base field.* -/
instance : (infinityPlace W).IsTrivialOn F where
  eq_one c hc :=
    IsScalarTower.algebraMap_apply F (RatFunc F) W.FunctionField c ▸ infinityPlace.C W hc

/-- *The valuation at infinity is nontrivial*: $`x` has value $`\exp 2`. -/
instance : (infinityPlace W).IsNontrivial :=
  ⟨algebraMap W.CoordinateRing W.FunctionField (algebraMap F[X] W.CoordinateRing Polynomial.X),
    infinityPlace.X W ▸ ⟨WithZero.exp_ne_zero, by simp⟩⟩


/-- The simp-normal form of {name}`infinityPlace.X`, stated for {name}`AdjoinRoot.of`, which is what
simp rewrites the coordinate function to. -/
@[simp]
theorem infinityPlace.adjoinRoot_of_X :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
      (AdjoinRoot.of W.polynomial Polynomial.X)) = WithZero.exp 2 :=
  infinityPlace.X W

/-- The simp-normal form of {name}`infinityPlace.mk_Y`, stated for {name}`AdjoinRoot.root`. -/
@[simp]
theorem infinityPlace.adjoinRoot_root :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
      (AdjoinRoot.root W.polynomial)) = WithZero.exp 3 :=
  infinityPlace.mk_Y W


/-- *$`x / y` is a uniformiser at infinity*: $`v_{\infty} (x / y) = \exp (-1)`, that is
$`\operatorname{ord}_{\infty} (x / y) = 1`, a simple zero at the point at infinity. The double pole
of $`x` and the triple pole of $`y` differ by one, which is what makes the quotient a uniformiser.
-/
theorem infinityPlace.X_div_mk_Y :
    infinityPlace W (algebraMap W.CoordinateRing W.FunctionField
        (algebraMap F[X] W.CoordinateRing Polynomial.X) /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) = WithZero.exp (-1) := by
  rw [map_div₀, infinityPlace.X, infinityPlace.mk_Y, ← WithZero.exp_sub]
  norm_num

/-- The local parameter $`-x/y` has a simple zero at infinity. -/
-- Evaluate the parameter before simp distributes the valuation over division.
@[simp↓]
theorem infinityPlace_neg_genericX_div_genericY :
    W.infinityPlace (-W.genericX / W.genericY) = WithZero.exp (-1) := by
  rw [neg_div, Valuation.map_neg, genericX_def, genericY_def,
    CoordinateRing.mk_C_eq_algebraMap, infinityPlace.X_div_mk_Y]

-- The place is discrete of rank one for free — its value group is a subgroup of the cyclic group
-- `ℤᵐ⁰ˣ`, nontrivial by the instance above — but discreteness alone leaves the generator as
-- `exp (-n)` for an unspecified `n ≥ 1`, and the proper subgroup genuinely occurs: the restriction
-- of `v_∞` to `F(x)` has value group `2ℤ` by `infinityPlace.algebraMap_eq_sq`. What pins the
-- generator to `exp (-1)` is a single element of that value, so `X_div_mk_Y` is exactly the witness
-- Mathlib's `generator_eq_exp_neg_one_of_mem_range` asks for.
/-- *$`x / y` is a uniformiser at the place at infinity*, in Mathlib's sense: its value generates
the value group and is $`< 1`. -/
theorem infinityPlace.isUniformizer_X_div_mk_Y :
    (infinityPlace W).IsUniformizer (algebraMap W.CoordinateRing W.FunctionField
        (algebraMap F[X] W.CoordinateRing Polynomial.X) /
      algebraMap W.CoordinateRing W.FunctionField (CoordinateRing.mk W Y)) := by
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
      ⟨_, infinityPlace.X_div_mk_Y W⟩]
  exact infinityPlace.X_div_mk_Y W


/-- *The place at infinity is distinct from every affine place.* Together with
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place")}`WeierstrassCurve.Affine.CoordinateRing.pointPlace_eq_iff`
this gives the injectivity of the whole point-to-place assignment, the point at infinity included.
-/
@[simp]
theorem infinityPlace_ne_heightOneSpectrum_valuation [IsDedekindDomain W.CoordinateRing]
    (P : IsDedekindDomain.HeightOneSpectrum W.CoordinateRing) :
    infinityPlace W ≠ P.valuation W.FunctionField := by
  intro heq
  -- `x` lies in the coordinate ring, so an affine place values it at most `1`, while it has a
  -- double pole at infinity
  have hx := P.valuation_le_one (K := W.FunctionField)
    (algebraMap F[X] W.CoordinateRing Polynomial.X)
  rw [← heq, infinityPlace.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at hx
  lia

end WeierstrassCurve.Affine

end
