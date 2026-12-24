/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Transport
import scripts.DocRoles

set_option doc.verso true

/-!
# Sharpness of the speed in finite propagation

Finite propagation speed says: if $`c` is a speed of a symmetric hyperbolic system, the initial
value vanishes on the ball $`B(x_0, R)` and the source vanishes on the open cone
$`\{(t, x) : \|x - x_0\| < R - c t\}`, then the solution vanishes on that cone. This file checks on
transport $`\partial_t u + \partial_x u = 0`, whose least speed is $`1`, that the speed in the cone
cannot be lowered.

In {module}`TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Transport`, for transport
{forward_lean (ns := TauCeti.SymmetricHyperbolic.Examples.Sharpness)}`Examples.transportSystem a`
with speed $`a` ($`A^0 = 1`, $`A^1 = a`, $`B = 0`), the speeds are exactly the $`c \ge |a|`
({name (full := TauCeti.SymmetricHyperbolic.Examples.isPropagationSpeed_transportSystem_iff)}`Examples.isPropagationSpeed_transportSystem_iff`),
and for $`u_0` of class $`C^1` the classical solution with zero source is $`u(t, x) = u_0(x - a t)`
({name (full := TauCeti.SymmetricHyperbolic.Examples.transportSolution)}`Examples.transportSolution`,
{name (full := TauCeti.SymmetricHyperbolic.Examples.isClassicalSolution_transportSolution)}`Examples.isClassicalSolution_transportSolution`).

Take $`a = 1`, $`x_0 = 0`, $`R = 1` and initial data $`u_0 \ge 0` positive exactly on $`(-2, -1)`.
Then $`u(t, \cdot)` is positive exactly on $`(-2 + t, -1 + t)`, and $`u_0` vanishes on $`B(0, 1)`.

* For $`0 \le c < 1` and every $`0 < t < 1`, the translated support meets the cone $`|x| < 1 - c t`:
  at $`x = -1 + t (1 + c) / 2` the solution is positive
  ({forward (full := TauCeti.SymmetricHyperbolic.Examples.Sharpness.exists_norm_lt_and_transportSolution_pos)}`Examples.Sharpness.exists_norm_lt_and_transportSolution_pos`).
  So the conclusion fails for every speed below $`1`.
* For $`c = 1` the conclusion holds: $`u(t, x) = 0` whenever $`|x| < 1 - t`
  ({forward (full := TauCeti.SymmetricHyperbolic.Examples.Sharpness.transportSolution_eq_zero_of_norm_lt)}`Examples.Sharpness.transportSolution_eq_zero_of_norm_lt`).
-/

public section

open Matrix Set

namespace TauCeti.SymmetricHyperbolic.Examples

variable {u₀ : ℝ → Fin 1 → ℝ}

namespace Sharpness

/-- *The speed $`1` is sharp.* If {lean}`u₀` is positive on $`(-2, -1)`, then for every speed
$`0 \le c < 1` and every time $`0 < t < 1` there is a point $`x` of the open cone $`|x| < 1 - c t`
at which $`u(t, x) = u_0(x - t)` is positive, namely $`x = -1 + t (1 + c) / 2`. -/
theorem exists_norm_lt_and_transportSolution_pos
    (hpos : ∀ y ∈ Ioo (-2 : ℝ) (-1), 0 < u₀ y 0) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ x : EuclideanSpace ℝ (Fin 1), ‖x‖ < 1 - c * t ∧ 0 < transportSolution 1 u₀ t x 0 := by
  refine ⟨EuclideanSpace.single 0 (-1 + t * (1 + c) / 2), ?_, ?_⟩
  · have hle : t * (1 + c) / 2 ≤ 1 := by nlinarith
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    nlinarith
  · simp only [transportSolution_apply, PiLp.single_apply, ↓reduceIte, one_mul]
    exact hpos _ ⟨by nlinarith, by nlinarith⟩

/-- *The conclusion holds for the speed $`1`.* If {lean}`u₀` vanishes outside $`(-2, -1)`, then
$`u(t, x) = u_0(x - t)` vanishes on the cone $`|x| < 1 - t`. -/
theorem transportSolution_eq_zero_of_norm_lt (hzero : ∀ y ∉ Ioo (-2 : ℝ) (-1), u₀ y = 0)
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1 - t) :
    transportSolution 1 u₀ t x = 0 := by
  rw [transportSolution_apply, one_mul]
  refine hzero _ fun hy ↦ ?_
  have h0 : |x 0| < 1 - t := (by simpa using PiLp.norm_apply_le x 0 : |x 0| ≤ ‖x‖).trans_lt hx
  linarith [neg_abs_le (x 0), hy.2]

/-- The initial value $`u_0(x)` vanishes on the ball $`|x| < 1` when {lean}`u₀` vanishes outside
$`(-2, -1)`. -/
theorem transportSolution_zero_eq_zero_of_norm_lt (hzero : ∀ y ∉ Ioo (-2 : ℝ) (-1), u₀ y = 0)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 1) : transportSolution 1 u₀ 0 x = 0 :=
  transportSolution_eq_zero_of_norm_lt hzero (by simpa using hx)

end Sharpness

end TauCeti.SymmetricHyperbolic.Examples
