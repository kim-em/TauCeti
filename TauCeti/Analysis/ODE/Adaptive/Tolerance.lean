/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.Field.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed absolute and relative tolerances

An adaptive integrator for a system with state space $`\iota \to \mathbb{R}` compares an error
indicator $`\Delta : \iota \to \mathbb{R}` with a tolerance in each component. With absolute
tolerances $`\operatorname{atol}(i) > 0`, relative tolerances $`\operatorname{rtol}(i) \ge 0` and
the two states $`u` and $`v` of a trial step (for an embedded pair, the current state and the
proposed new state), the scale of component $`i` is
$`s(i) = \operatorname{atol}(i) + \operatorname{rtol}(i) \cdot \max(|u(i)|, |v(i)|)`, and the
normalised indicator is the maximum norm $`w = \|i \mapsto \Delta(i) / s(i)\|`. A trial is accepted
when $`w \le 1`.

## Main definitions

* {forward}`TauCeti.toleranceScale` applied to $`\operatorname{atol}`, $`\operatorname{rtol}`, $`u`,
  $`v` and $`i`: the scale
  $`\operatorname{atol}(i) + \operatorname{rtol}(i) \cdot \max(|u(i)|, |v(i)|)`.
* $`\operatorname{scaledError}(\operatorname{atol}, \operatorname{rtol}, u, v, \Delta)`: the
  normalised indicator $`\|i \mapsto \Delta(i) / s(i)\|`.

## Main results

* {forward}`TauCeti.toleranceScale_pos`: each scale is positive.
* {forward}`TauCeti.scaledError_le_iff`, {forward}`TauCeti.scaledError_le_one_iff`: $`w \le c` if
  and only if $`|\Delta(i)| \le c \cdot s(i)` for every component; in particular $`w \le 1` if and
  only if $`|\Delta i| \le s i`.
* {forward}`TauCeti.scaledError_zero`, {forward}`TauCeti.scaledError_of_isEmpty`: the zero
  indicator, and the case without components, give $`w = 0`.
* {forward}`TauCeti.scaledError_mul_left`: $`w` does not change when $`u(i)`, $`v(i)`, $`\Delta i`
  and $`\operatorname{atol}(i)` are multiplied by the same $`\lambda(i) > 0` (a change of the unit
  of component $`i`), with $`\operatorname{rtol}` unchanged.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, _Solving Ordinary Differential Equations I_,
  2nd edition, Springer, 1993, Section II.4.
-/

public section

namespace TauCeti

variable {ι : Type*}

/-- The tolerance scale {lean}`atol i + rtol i * max |u i| |v i|` of component {lean}`i`, for
absolute tolerances {lean}`atol`, relative tolerances {lean}`rtol` and the two states {lean}`u` and
{lean}`v` of a trial step. -/
def toleranceScale (atol rtol u v : ι → ℝ) (i : ι) : ℝ :=
  atol i + rtol i * max |u i| |v i|

/-- The definition of {name}`toleranceScale`, as an equation. -/
theorem toleranceScale_def (atol rtol u v : ι → ℝ) (i : ι) :
    toleranceScale atol rtol u v i = atol i + rtol i * max |u i| |v i| := (rfl)

/-- A positive absolute tolerance and a nonnegative relative tolerance give a positive scale. -/
theorem toleranceScale_pos {atol rtol : ι → ℝ} (u v : ι → ℝ) {i : ι} (ha : 0 < atol i)
    (hr : 0 ≤ rtol i) : 0 < toleranceScale atol rtol u v i := by
  rw [toleranceScale_def]
  have : 0 ≤ max |u i| |v i| := le_max_of_le_left (abs_nonneg _)
  positivity

/-- Multiplying {lean}`atol i`, {lean}`u i` and {lean}`v i` by $`\lambda(i) \ge 0` multiplies the
scale of component {lean}`i` by $`\lambda(i)`. -/
theorem toleranceScale_mul_left (atol rtol u v scale : ι → ℝ) {i : ι} (hs : 0 ≤ scale i) :
    toleranceScale (scale * atol) rtol (scale * u) (scale * v) i =
      scale i * toleranceScale atol rtol u v i := by
  simp only [toleranceScale_def, Pi.mul_apply, abs_mul, abs_of_nonneg hs,
    ← mul_max_of_nonneg _ _ hs]
  ring

variable [Fintype ι]

/-- The normalised indicator $`\|i \mapsto \Delta(i) / s(i)\|` of an indicator {lean}`Δ`, in the
maximum norm of $`\iota \to \mathbb{R}`, where $`s` = {lean}`toleranceScale atol rtol u v`. -/
noncomputable def scaledError (atol rtol u v Δ : ι → ℝ) : ℝ :=
  ‖fun i ↦ Δ i / toleranceScale atol rtol u v i‖

/-- The definition of {name}`scaledError`, as an equation. -/
theorem scaledError_def (atol rtol u v Δ : ι → ℝ) :
    scaledError atol rtol u v Δ = ‖fun i ↦ Δ i / toleranceScale atol rtol u v i‖ := (rfl)

/-- The normalised indicator is nonnegative. -/
theorem scaledError_nonneg (atol rtol u v Δ : ι → ℝ) : 0 ≤ scaledError atol rtol u v Δ :=
  norm_nonneg _

/-- The zero indicator has normalised indicator zero, for all tolerances and states. -/
@[simp]
theorem scaledError_zero (atol rtol u v : ι → ℝ) : scaledError atol rtol u v 0 = 0 := by
  simp [scaledError_def, ← Pi.zero_def]

/-- Without components, the normalised indicator is zero. -/
@[simp]
theorem scaledError_of_isEmpty [IsEmpty ι] (atol rtol u v Δ : ι → ℝ) :
    scaledError atol rtol u v Δ = 0 := by
  rw [scaledError_def, Subsingleton.elim (fun i ↦ Δ i / toleranceScale atol rtol u v i) 0,
    norm_zero]

/-- For $`c \ge 0` and positive scales, the normalised indicator is at most {lean}`c` if and only if
$`|\Delta(i)| \le c \cdot s(i)` in every component. -/
theorem scaledError_le_iff (atol rtol u v Δ : ι → ℝ)
    (hs : ∀ i, 0 < toleranceScale atol rtol u v i) {c : ℝ} (hc : 0 ≤ c) :
    scaledError atol rtol u v Δ ≤ c ↔ ∀ i, |Δ i| ≤ c * toleranceScale atol rtol u v i := by
  rw [scaledError_def, pi_norm_le_iff_of_nonneg hc]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hs i), div_le_iff₀ (hs i)]

/-- The acceptance test $`w \le 1` holds if and only if $`|\Delta i| \le s i` in every component. -/
theorem scaledError_le_one_iff (atol rtol u v Δ : ι → ℝ) (ha : ∀ i, 0 < atol i)
    (hr : ∀ i, 0 ≤ rtol i) :
    scaledError atol rtol u v Δ ≤ 1 ↔ ∀ i, |Δ i| ≤ toleranceScale atol rtol u v i := by
  simpa only [one_mul] using
    scaledError_le_iff atol rtol u v Δ (fun i ↦ toleranceScale_pos u v (ha i) (hr i)) zero_le_one

/-- The normalised indicator does not depend on the units of the components: multiplying
$`\operatorname{atol}(i)`, $`u(i)`, $`v(i)` and $`\Delta i` by the same $`\lambda(i) > 0`, with
{lean}`rtol` unchanged, leaves it fixed. -/
theorem scaledError_mul_left (atol rtol u v Δ scale : ι → ℝ) (hs : ∀ i, 0 < scale i) :
    scaledError (scale * atol) rtol (scale * u) (scale * v) (scale * Δ) =
      scaledError atol rtol u v Δ := by
  simp only [scaledError_def, toleranceScale_mul_left _ _ _ _ _ (hs _).le, Pi.mul_apply,
    mul_div_mul_left _ _ (hs _).ne']

end TauCeti
