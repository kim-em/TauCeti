/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
import scripts.DocRoles

set_option doc.verso true

/-!
# The closed-form distance on the unit ball

For $`w` and $`w'` in {forward_lean}`EuclideanSpace 𝕜 q`, with $`\mathbb{k}` equal to $`\mathbb{R}`
or $`\mathbb{C}`, this file defines the closed-form expression
$`\operatorname{ballDist}(w, w') = \sqrt{2} \operatorname{arcosh}\left(\frac{\|1 - \langle w, w' \rangle\|}{\sqrt{(1 - \|w\|^2)(1 - \|w'\|^2)}}\right)`.
Over $`\mathbb{C}` it is the closed form of the distance of the invariant Kähler metric with
potential $`-\log(1 - \|w\|^2)` on the unit ball, the bounded model of complex hyperbolic space.
This file uses only the expression: it does not prove the identification with a Riemannian distance.

The formula is a total function on {forward_lean}`EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 q`. Off the
open unit ball the square root and the division give junk values: for instance
$`\operatorname{ballDist}(w, w') = 0` when $`(1 - \|w\|^2)(1 - \|w'\|^2) \le 0`.

## Main definitions

* {forward}`TauCeti.ballDist`: the closed-form distance on the unit ball.

## Main statements

* {forward}`TauCeti.ballDist_comm` and {forward}`TauCeti.ballDist_self`: symmetry and
  $`\operatorname{ballDist}(w, w) = 0`, for all $`w` and $`w'`.
* {forward}`TauCeti.one_le_norm_one_sub_inner_div_sqrt`: on the open ball the argument of
  {name (full := Real.arcosh)}`arcosh` is at least $`1`.
* {forward}`TauCeti.ballDist_nonneg`: $`0 \le \operatorname{ballDist}(w, w')` for $`\|w\| \le 1`.
* {forward}`TauCeti.ballDist_eq_zero_of_mul_nonpos`: the junk value $`0` when
  $`(1 - \|w\|^2)(1 - \|w'\|^2) \le 0`.
* {forward}`TauCeti.ballDist_zero_left`: the distance from the origin,
  $`\operatorname{ballDist}(0, w) = \sqrt{2} \operatorname{artanh}(\|w\|)`. This holds for every
  $`w`: for $`\|w\| \ge 1` both sides are $`0`.

## References

* W. M. Goldman, _Complex Hyperbolic Geometry_, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Real

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]

/-- The *distance on the unit ball* in closed form:
$`\operatorname{ballDist}(w, w') = \sqrt{2} \operatorname{arcosh}\left(\frac{\|1 - \langle w, w' \rangle\|}{\sqrt{(1 - \|w\|^2)(1 - \|w'\|^2)}}\right)`.
The expression is defined on all of {lean}`EuclideanSpace 𝕜 q × EuclideanSpace 𝕜 q`; its values off
the open unit ball are junk values. -/
noncomputable def ballDist (w w' : EuclideanSpace 𝕜 q) : ℝ :=
  √2 * arcosh (‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)))

/-- The unfolding lemma of {name}`ballDist`. -/
theorem ballDist_def (w w' : EuclideanSpace 𝕜 q) :
    ballDist w w' = √2 * arcosh (‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2))) :=
  (rfl)

/-- *The junk value off the ball*: {lean}`ballDist w w' = 0` when
$`(1 - \|w\|^2)(1 - \|w'\|^2) \le 0`, for instance when {lean}`w` or {lean}`w'` lies on the unit
sphere. -/
theorem ballDist_eq_zero_of_mul_nonpos {w w' : EuclideanSpace 𝕜 q}
    (h : (1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2) ≤ 0) : ballDist w w' = 0 := by
  rw [ballDist_def, sqrt_eq_zero_of_nonpos h, div_zero]
  -- The argument of `arcosh` is `0`, and `arcosh 0 = log (0 + √(0 ^ 2 - 1)) = log 0 = 0`.
  norm_num [arcosh, sqrt_eq_zero_of_nonpos]

/-- *Symmetry*: {lean}`ballDist w w' = ballDist w' w`, since $`1 - \langle w', w \rangle` is the
conjugate of $`1 - \langle w, w' \rangle`. This holds for all {lean}`w` and {lean}`w'`, also off the
ball. -/
theorem ballDist_comm (w w' : EuclideanSpace 𝕜 q) : ballDist w w' = ballDist w' w := by
  have h : ‖1 - inner 𝕜 w w'‖ = ‖1 - inner 𝕜 w' w‖ := by
    have hc : ‖starRingEnd 𝕜 (1 - inner 𝕜 w' w)‖ = ‖1 - inner 𝕜 w' w‖ := RCLike.norm_conj _
    simpa only [map_sub, map_one, inner_conj_symm] using hc
  rw [ballDist_def, ballDist_def, h, mul_comm (1 - ‖w‖ ^ 2)]

/-- *The distance from a point to itself*: {lean}`ballDist w w = 0`. On the open ball the argument
of {name}`arcosh` is $`1`; this also holds for every {lean}`w` off the ball. -/
@[simp]
theorem ballDist_self (w : EuclideanSpace 𝕜 q) : ballDist w w = 0 := by
  rcases eq_or_ne (1 - ‖w‖ ^ 2) 0 with h | h
  · exact ballDist_eq_zero_of_mul_nonpos (by rw [h, zero_mul])
  · rw [ballDist_def, inner_self_eq_norm_sq_to_K]
    norm_cast
    simp [sqrt_mul_self_eq_abs, h]

/-- *The argument of {name}`arcosh` in {name}`TauCeti.ballDist` is at least $`1`* for {lean}`w` and
{lean}`w'` in the open unit ball, since
$`\sqrt{(1 - \|w\|^2)(1 - \|w'\|^2)} \le 1 - \|w\| \|w'\| \le \|1 - \langle w, w' \rangle\|`. This
is the hypothesis of {name}`Real.cosh_arcosh` and {name}`Real.arcosh_nonneg` for this argument.
-/
theorem one_le_norm_one_sub_inner_div_sqrt {w w' : EuclideanSpace 𝕜 q} (hw : ‖w‖ < 1)
    (hw' : ‖w'‖ < 1) : 1 ≤ ‖1 - inner 𝕜 w w'‖ / √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) := by
  have h0 := norm_nonneg w
  have h0' := norm_nonneg w'
  refine (one_le_div (sqrt_pos.mpr (mul_pos (by nlinarith) (by nlinarith)))).mpr ?_
  calc √((1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)) ≤ 1 - ‖w‖ * ‖w'‖ :=
        sqrt_le_iff.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (‖w‖ - ‖w'‖)]⟩
    _ ≤ 1 - ‖inner 𝕜 w w'‖ := sub_le_sub_left (norm_inner_le_norm w w') 1
    _ ≤ ‖1 - inner 𝕜 w w'‖ := by simpa using norm_sub_norm_le (1 : 𝕜) (inner 𝕜 w w')

/-- *Nonnegativity*: {lean}`0 ≤ ballDist w w'` for $`\|w\| \le 1` and every {lean}`w'`. On the open
ball the argument of {name}`arcosh` is at least $`1`, since
$`\sqrt{(1 - \|w\|^2)(1 - \|w'\|^2)} \le 1 - \|w\| \|w'\| \le \|1 - \langle w, w' \rangle\|`;
otherwise the value is the junk value $`0`. Both points off the closed ball can give a negative
value. -/
theorem ballDist_nonneg {w : EuclideanSpace 𝕜 q} (hw : ‖w‖ ≤ 1) (w' : EuclideanSpace 𝕜 q) :
    0 ≤ ballDist w w' := by
  have h0 := norm_nonneg w
  have h0' := norm_nonneg w'
  by_cases hpos : 0 < (1 - ‖w‖ ^ 2) * (1 - ‖w'‖ ^ 2)
  swap
  · exact (ballDist_eq_zero_of_mul_nonpos (not_lt.mp hpos)).ge
  have hw' : ‖w'‖ < 1 := by
    have := pos_of_mul_pos_right hpos (by nlinarith)
    nlinarith
  have hw1 : ‖w‖ < 1 := by
    have := pos_of_mul_pos_left hpos (by nlinarith)
    nlinarith
  rw [ballDist_def]
  exact mul_nonneg (sqrt_nonneg 2) (arcosh_nonneg (one_le_norm_one_sub_inner_div_sqrt hw1 hw'))

/-- *The distance from the origin*: {lean}`ballDist 0 w = √2 * artanh ‖w‖`. For $`\|w\| \ge 1` both
sides are $`0` ({name}`TauCeti.ballDist_eq_zero_of_mul_nonpos` and {name}`Real.artanh_eq_zero_iff`).
-/
theorem ballDist_zero_left (w : EuclideanSpace 𝕜 q) : ballDist 0 w = √2 * artanh ‖w‖ := by
  rcases lt_or_ge ‖w‖ 1 with hw | hw
  · have h0 : ballDist 0 w = √2 * arcosh (1 / √(1 - ‖w‖ ^ 2)) := by
      simp [ballDist_def, inner_zero_left]
    rw [h0, ← cosh_artanh ⟨by linarith [norm_nonneg w], hw⟩,
      arcosh_cosh (artanh_nonneg (norm_nonneg w))]
  · rw [ballDist_eq_zero_of_mul_nonpos (by rw [norm_zero]; nlinarith),
      artanh_eq_zero_iff.mpr (Or.inr (Or.inr hw)), mul_zero]

end TauCeti
