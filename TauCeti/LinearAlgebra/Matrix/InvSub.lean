/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of the pencil $`S^{-1} - X`

For an invertible square matrix $`S` over a commutative ring and any $`X`, the determinant of the
pencil $`S^{-1} - X` is expressible in $`S` and $`X` themselves: multiplying through by $`\det S`
clears the inverse, and Sylvester's determinant identity turns what is left into
$`\det (1 - X \cdot S)`. The determinant of the inverse pencil follows, with {name}`Ring.inverse` on
both sides, so no invertibility of the pencil is needed.

Nothing here needs an order or a norm on the ring. Taking $`X` to be a scaled matrix
$`c \cdot \Theta` gives the scale form of the matrix pencil carried by an exponential weight
$`\exp(-\operatorname{trace}((S^{-1} - c \cdot \Theta) \cdot A) / 2)`, where $`S` is a scale matrix
and $`c \cdot \Theta` the tilt of a trace statistic; the positivity of that form, which does need an
order, is in {module -checked}`TauCeti.Analysis.Matrix.Sqrt`.

## Main results

* {forward}`Matrix.det_mul_det_inv_sub` — the determinant of the pencil, in the parameters $`S` and
  $`X`;
* {forward}`Matrix.det_nonsing_inv_inv_sub` — the determinant of the inverse pencil.
-/

public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] {S : Matrix ι ι R}

/-- The determinant of the pencil $`S^{-1} - X`, in the parameters {lean}`S` and {lean}`X`
themselves. Only the invertibility of {lean}`S` is used. -/
theorem det_mul_det_inv_sub (hS : IsUnit S.det) (X : Matrix ι ι R) :
    S.det * (S⁻¹ - X).det = (1 - X * S).det := by
  rw [← det_mul, mul_sub, mul_nonsing_inv _ hS, det_one_sub_mul_comm]

/-- The determinant of the inverse pencil $`(S^{-1} - X)^{-1}`. When the pencil is singular both
sides vanish, so only the invertibility of {lean}`S` is assumed. -/
theorem det_nonsing_inv_inv_sub (hS : IsUnit S.det) (X : Matrix ι ι R) :
    ((S⁻¹ - X)⁻¹).det = S.det * Ring.inverse (1 - X * S).det := by
  rw [det_nonsing_inv, ← det_mul_det_inv_sub hS X, Ring.mul_inverse_rev, mul_left_comm,
    Ring.mul_inverse_cancel _ hS, mul_one]

end Matrix
