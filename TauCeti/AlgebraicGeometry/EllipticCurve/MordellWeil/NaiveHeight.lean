/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.EllipticCurve
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary properties of the naïve height on an elliptic curve

Mathlib defines the naïve height {name}`WeierstrassCurve.Affine.Point.naiveHeight` of an affine
point of a Weierstrass curve, the logarithmic height of its
{name}`WeierstrassCurve.Affine.Point.xRep` (this is
{name}`WeierstrassCurve.Affine.Point.naiveHeight_eq_logHeight`), proves the approximate
parallelogram law for it and deduces Northcott finiteness. This file adds the three pointwise facts
that the canonical height needs and that Mathlib does not state: non-negativity, the value at the
point at infinity, and invariance under negation.

## Main results

* {forward}`WeierstrassCurve.Affine.Point.naiveHeight_nonneg` : the naïve height is non-negative.
* {forward}`WeierstrassCurve.Affine.Point.naiveHeight_zero` : the point at infinity has height zero.
* {forward}`WeierstrassCurve.Affine.Point.naiveHeight_neg` : negation preserves the naïve height.

## References

* [M. Stoll, _EllipticCurves_](https://github.com/MichaelStollBayreuth/EllipticCurves), commit
  [66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e][EllipticCurves-66889ea],
  [EllipticCurves/MordellWeil.lean][MordellWeil], Apache-2.0.

[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[MordellWeil]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/MordellWeil.lean
-/

public section

open Height

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [AdmissibleAbsValues F] {W : Affine F}

/-- *The naïve height is non-negative*, being a logarithmic height. -/
lemma Point.naiveHeight_nonneg (P : W.Point) : 0 ≤ P.naiveHeight := by
  rw [naiveHeight_eq_logHeight]
  positivity

/-- The point at infinity has height zero: its representative is {lean}`![1, 0]`. -/
@[simp]
lemma Point.naiveHeight_zero : (0 : W.Point).naiveHeight = 0 := by
  simp [naiveHeight_eq_logHeight]

/-- Negation preserves the naïve height, since {lean}`P` and $`-P` share an $`x`-coordinate. -/
@[simp]
lemma Point.naiveHeight_neg (P : W.Point) : (-P).naiveHeight = P.naiveHeight := by
  simp [naiveHeight_eq_logHeight]

end WeierstrassCurve.Affine

end
