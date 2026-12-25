/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The invariant of an elliptic net

For an arbitrary sequence $`W : \mathbb{Z} \to R`, this file defines the candidate numerator and
denominator of its invariant:

* $`\operatorname{invarNum}(W, s, n) = (W(n + 2s) W(n - s)^2 + W(n + s)^2 W(n - 2s)) W(s)^2 + W(n)^3 W(2s)^2`;
* {forward_lean (ns := IsEllipticNet)}`invarDenom (W : ℤ → ℤ) s n = W (n + s) * W n * W (n - s)`.

The numerator needs only an addition and a multiplicative monoid; the denominator needs only a
multiplication. Both commute with maps preserving the operations in their formulas, without any
requirement that the maps preserve $`1`.

If $`R` is a commutative ring and $`W` is an elliptic net,
{forward}`IsEllipticNet.invarNum_mul_invarDenom` proves the cross-multiplication identity

{forward_lean (ns := IsEllipticNet)}`invarNum (W : ℤ → ℤ) s m * invarDenom W s n = invarNum W s n * invarDenom W s m`.

Over a field, this implies that the ratio is constant wherever the denominator is nonzero.
The cross-multiplied form also applies when denominators vanish or are zero divisors. It supplies
the invariant identity used in the division-polynomial theory of Weierstrass curves.

## Provenance

Adapted from D. K. Angdinata's
[LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, main at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), declarations
{forward (full := IsEllipticNet.invarNum)}`invarNum`,
{forward (full := IsEllipticNet.invarDenom)}`invarDenom` and the source's invariance lemma. That
file credits David Kurniadi Angdinata as its author. J. Xu is acknowledged for the surrounding
LutzNagell development, including
{module -checked}`TauCeti.NumberTheory.EllipticDivisibilitySequence.Universal` and
[DivisionPolynomialOmega.lean][DivisionPolynomialOmega] at that revision.

The same declarations appear in Mathlib PR #13057. The name
{forward (full := IsEllipticNet.invarNum_mul_invarDenom)}`invarNum_mul_invarDenom` follows its
sibling PR #13155. The proof is adapted to the current elliptic-net API: the source's net,
addMulSub and rel₄ are now {name}`IsEllipticNet.rel`, {name}`IsEllipticNet.atom` and
{name}`IsEllipticNet.atomRel`. The formulas themselves are unchanged.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
[DivisionPolynomialOmega]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/DivisionPolynomialOmega.lean
-/

public section

namespace IsEllipticNet

variable {R S : Type*}

section Numerator

variable [Add R] [Monoid R] (W : ℤ → R)

/-- The candidate numerator of the invariant of an arbitrary sequence. For an elliptic net over a
commutative ring, it satisfies {forward}`invarNum_mul_invarDenom`. -/
def invarNum (s n : ℤ) : R :=
  (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
    + W n ^ 3 * W (2 * s) ^ 2

/-- The defining formula for {name}`invarNum`. -/
@[simp]
theorem invarNum_def (s n : ℤ) : invarNum W s n =
    (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
      + W n ^ 3 * W (2 * s) ^ 2 := (rfl)

/-- The numerator commutes with maps preserving addition and multiplication.

Since only positive powers occur, preservation of $`1` is unnecessary. The named lemma permits
rewriting without expanding the formula. -/
theorem map_invarNum [Add S] [Monoid S] {F : Type*} [FunLike F R S]
    [AddHomClass F R S] [MulHomClass F R S] (f : F) (s n : ℤ) :
    f (invarNum W s n) = invarNum (f ∘ W) s n := by
  simp only [invarNum, sq, pow_three, map_add, map_mul, Function.comp_apply]

end Numerator

section Denominator

variable [Mul R] (W : ℤ → R)

/-- The denominator of the invariant of an elliptic net, {lean}`W (n + s) * W n * W (n - s)`. -/
def invarDenom (s n : ℤ) : R := W (n + s) * W n * W (n - s)

/-- The defining formula for {name}`invarDenom`. -/
@[simp]
theorem invarDenom_def (s n : ℤ) : invarDenom W s n = W (n + s) * W n * W (n - s) := (rfl)

/-- The denominator commutes with maps preserving multiplication.

This lemma is useful for rewriting without expanding the formula; {tactic}`simp` can instead use
{name}`invarDenom_def` and {name}`map_mul`. -/
theorem map_invarDenom [Mul S] {F : Type*} [FunLike F R S] [MulHomClass F R S]
    (f : F) (s n : ℤ) :
    f (invarDenom W s n) = invarDenom (f ∘ W) s n := by
  simp only [invarDenom, map_mul, Function.comp_apply]

end Denominator

section CommRing

variable [CommRing R] {W : ℤ → R}

/-- *The invariance identity for an elliptic net*: {name}`invarNum` and {name}`invarDenom`
cross-multiply symmetrically in the two indices.

Over a field, when both {lean}`invarDenom W s m` and {lean}`invarDenom W s n` are nonzero, this
implies equality of the two ratios. Over a general commutative ring a denominator may vanish or be a
zero divisor. -/
theorem invarNum_mul_invarDenom (h : IsEllipticNet W) (s m n : ℤ) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m := by
  -- `ring_nf`, unlike `ring1`, also normalises the indices inside `W`.
  linear_combination (norm := (simp only [invarNum, invarDenom, rel]; ring_nf))
    h m n s 0 * W m * W n * W (2 * s) ^ 2
      - (h m n s s * W (m - s) * W (n - s)
        + h (m - s) (n - s) s s * W (m + s) * W (n + s)
        - h (n + s) n (n - s) (m - n) * W (m - n) * W (2 * s)) * W s ^ 2

end CommRing

end IsEllipticNet
