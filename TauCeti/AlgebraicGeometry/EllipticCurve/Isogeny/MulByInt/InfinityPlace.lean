/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic
-- `natDegree_Φ` and `natDegree_ΨSq` are used only inside the proofs below, so private.
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# The place at infinity on the coordinates of $`[n]`

{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic` computes
the valuation at infinity of the coordinate functions: $`v_{\infty} x = \exp 2` and
$`v_{\infty} y = \exp 3`, i.e. $`x` has a double pole at $`O` and $`y` a triple one. This file does
the same for $`x \circ [n]`, the $`x`-coordinate of $`[n]` at the generic point built in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic`.

The answer, *for $`n` nonzero in $`F`*, is that nothing changes:
$`v_{\infty} (x \circ [n]) = \exp 2 = v_{\infty} x`. The pole order at $`O` is unaffected by $`[n]`,
even though the _total_ degree of the pole divisor grows like $`n^2` — the extra poles sit at the
other points of $`[n]^{-1}(O)`, not at $`O`.

Every result below carries $`(n : F) \ne 0`, inherited from Mathlib's
{name (full := WeierstrassCurve.natDegree_ΨSq)}`natDegree_ΨSq`, which reads the degree of
$`\psi_n^2` off the leading coefficient $`n^2`. So $`n = 0` and the multiples of the characteristic
are *not* covered: this file does not say what $`v_{\infty} (x \circ [p])` is in characteristic
$`p`. Closing that needs the same $`\operatorname{IsCoprime}(\Phi_n, \psi_n^2)` that
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic` records as the gap in
{name (full := TauCeti.Isogeny.psiFunctionField_ne_zero)}`psiFunctionField_ne_zero`.

## The computation

$`x \circ [n]` is $`\Phi_n / \psi_n^2`, and both $`\Phi_n` and $`\psi_n^2` are images of
_univariate_ polynomials: $`\Phi_n` by
{name (full := WeierstrassCurve.Affine.CoordinateRing.mk_φ)}`Affine.CoordinateRing.mk_φ`, and
$`\psi_n^2` by {name (full := TauCeti.Isogeny.psiFunctionField_sq)}`psiFunctionField_sq`. The
valuation of such an image is read off its degree by
{name (full := WeierstrassCurve.Affine.infinityPlace_algebraMap_polynomial)}`Affine.infinityPlace_algebraMap_polynomial`,
which lives in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic` because
it is about the function field and not about $`[n]`: $`v_{\infty}` is the square of Mathlib's
{name}`RatFunc.inftyValuation`, which on a polynomial is $`\exp(\operatorname{natDegree})`. So the
two degrees $`n^2` and $`n^2 - 1` ({name (full := WeierstrassCurve.natDegree_Φ)}`natDegree_Φ`,
{name (full := WeierstrassCurve.natDegree_ΨSq)}`natDegree_ΨSq`) give $`\exp (2 \cdot n^2)` and
$`\exp (2 \cdot (n^2 - 1))`, and the quotient is $`\exp 2`.

The $`- 1` in the second degree is the whole content: it is why the answer is $`\exp 2` rather
than something growing with $`n`.

## Main results

* {forward}`TauCeti.Isogeny.infinityPlace_phiFunctionField`,
  {forward}`TauCeti.Isogeny.infinityPlace_psiFunctionField_sq`: the two pole orders, $`2n^2` and
  $`2(n^2 - 1)`.
* {forward}`TauCeti.Isogeny.infinityPlace_mulByIntX`: $`v_{\infty} (x \circ [n]) = \exp 2`, for
  $`(n : F) \ne 0`.
* {forward}`TauCeti.Isogeny.infinityPlace_mulByIntX_eq_infinityPlace_genericX`: equivalently, for
  $`(n : F) \ne 0`, $`[n]` does not change the pole order of $`x` at infinity.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.5 and III.4.
* Adapted from the AINTLIB HasseWeil project (Chris Birkbeck),
  file [HasseWeil/OrdAtInftyBridge.lean][AINTLIB-OrdAtInftyBridge], Apache-2.0, at commit
  [513e83879e2f8cbc626eb9e04d660e92be16ccba][AINTLIB-513e838], declarations its lemma on the order
  at infinity of $`\Phi_n`, its lemma on the order at infinity of $`\psi_n^2`, its lemma that
  $`x \circ [n]` is nonzero and its lemma on the order at infinity of $`x \circ [n]`.

  The source states these through its own order-at-infinity function
  $`\operatorname{ordAtInfty} : K(E) \to \operatorname{WithTop}(\mathbb{Z})` on a smooth plane curve
  wrapper; both are re-based here onto the valuation
  {name (full := WeierstrassCurve.Affine.infinityPlace)}`infinityPlace` that the main branch already
  has, so $`\operatorname{ord} = -2` appears as $`v = \exp 2`. Its lemma on the order at infinity of
  $`x`, the one for $`y` and the one for nonzero constants of $`F` are *not* ported: they exist as
  {name (full := WeierstrassCurve.Affine.infinityPlace.X)}`infinityPlace.X`,
  {name (full := WeierstrassCurve.Affine.infinityPlace.mk_Y)}`infinityPlace.mk_Y` and
  {name (full := WeierstrassCurve.Affine.infinityPlace.C)}`infinityPlace.C`.

[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/tree/513e83879e2f8cbc626eb9e04d660e92be16ccba
[AINTLIB-OrdAtInftyBridge]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/OrdAtInftyBridge.lean
-/

public section

open Polynomial WeierstrassCurve

open scoped Polynomial.Bivariate RatFunc

namespace TauCeti

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)

namespace Isogeny

open WeierstrassCurve.Affine.CoordinateRing (mk_C_eq_algebraMap)

/-- *$`\Phi_n` has a pole of order $`2n^2` at infinity.* Its degree is $`n^2` and it is nonzero for
every {lean}`n`, both without any hypothesis on the characteristic. -/
@[simp]
theorem infinityPlace_phiFunctionField (n : ℤ) :
    W.infinityPlace (phiFunctionField W n) = WithZero.exp (2 * (n.natAbs : ℤ) ^ 2) := by
  rw [phiFunctionField_eq_algebraMap,
    Affine.infinityPlace_algebraMap_polynomial W (W.Φ_ne_zero n), W.natDegree_Φ n]
  push_cast
  ring_nf

/-- *$`\psi_n^2` has a pole of order $`2(n^2 - 1)` at infinity.*

Not {attr}`@[simp]`, unlike the two valuation lemmas around it: {name}`psiFunctionField_sq`
({module}`TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic`) is itself {attr}`@[simp]`
and rewrites this left-hand side's argument {lean}`psiFunctionField W n ^ 2`, so the statement is
not in simp-normal form and the simp-normal-form linter rejects the tag. Stating it in that normal
form instead would remove every mention of $`\psi_n`, which is the content of the lemma — the same
trade-off recorded for {name (full := WeierstrassCurve.Affine.infinityPlace.X)}`infinityPlace.X` in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.InfinityPlace.Basic`.

The hypothesis is Mathlib's: {name}`natDegree_ΨSq` reads the degree off the leading coefficient
$`n^2`, which vanishes when the characteristic divides {lean}`n`. -/
theorem infinityPlace_psiFunctionField_sq {n : ℤ} (hnF : (n : F) ≠ 0) :
    W.infinityPlace (psiFunctionField W n ^ 2) =
      WithZero.exp (2 * ((n.natAbs : ℤ) ^ 2 - 1)) := by
  rw [psiFunctionField_sq, mk_C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply,
    Affine.infinityPlace_algebraMap_polynomial W (W.ΨSq_ne_zero hnF), W.natDegree_ΨSq hnF]
  -- `natDegree_ΨSq` gives `n.natAbs ^ 2 - 1` as a *natural* subtraction, so the cast only
  -- distributes once `1 ≤ n.natAbs ^ 2` is available.
  have hn0 : n ≠ 0 := fun h ↦ hnF (by simp [h])
  have h1 : 1 ≤ n.natAbs ^ 2 := Nat.one_le_pow _ _ (Int.natAbs_pos.mpr hn0)
  congr 1
  rw [Nat.cast_sub h1]
  push_cast
  ring

/-- *$`[n]` does not move the pole of $`x` at infinity, when $`(n : F) \ne 0`*:
$`v_{\infty} (x \circ [n]) = \exp 2`, the same value
{name (full := WeierstrassCurve.Affine.infinityPlace.X)}`infinityPlace.X` gives for $`x` itself. The
hypothesis is on the image of {lean}`n` in {lean}`F`, so $`n = 0` and the multiples of the
characteristic are excluded.

The two pole orders $`2n^2` and $`2(n^2 - 1)` differ by exactly $`2`, and that difference is the
answer. The total pole divisor of $`x \circ [n]` does grow with {lean}`n`, but its other poles sit
at the remaining points of $`[n]^{-1}(O)`, which this valuation does not see. -/
@[simp]
theorem infinityPlace_mulByIntX {n : ℤ} (hnF : (n : F) ≠ 0) :
    W.infinityPlace (mulByIntX W n) = WithZero.exp 2 := by
  rw [mulByIntX_def, map_div₀, infinityPlace_phiFunctionField,
    infinityPlace_psiFunctionField_sq W hnF, ← WithZero.exp_sub]
  ring_nf

/-- The same statement read against $`x` itself: for $`(n : F) \ne 0`, $`[n]` preserves the
valuation at infinity of the $`x`-coordinate. -/
theorem infinityPlace_mulByIntX_eq_infinityPlace_genericX {n : ℤ} (hnF : (n : F) ≠ 0) :
    W.infinityPlace (mulByIntX W n) = W.infinityPlace (W.genericX) := by
  -- `genericX` is represented by `mk (C X)`, while `infinityPlace.X` is stated on the two-step
  -- `F[X] → CoordinateRing → FunctionField` image.  Pass through the induced polynomial-algebra
  -- map, then expand the scalar tower to recover the latter form.
  rw [infinityPlace_mulByIntX W hnF, Affine.genericX_eq_algebraMap,
    IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    Affine.infinityPlace.X]

end Isogeny

end TauCeti
