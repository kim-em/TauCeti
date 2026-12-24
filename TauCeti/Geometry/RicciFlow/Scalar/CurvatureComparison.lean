/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.QuadraticReaction
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar curvature lower bound for three-dimensional Ricci flow

Under a Ricci flow $`\partial_t g = -2 \operatorname{Ric}` on a closed three-manifold, the scalar
curvature evolves by $`\partial_t R = \Delta R + 2|\operatorname{Ric}|^2`, and
$`|\operatorname{Ric}|^2 \ge R^2 / 3`. So at every spatial minimum $`\partial_t R \ge (2/3) R^2`.
For normalized initial metrics $`R \ge -6` at time zero, and the quadratic-reaction comparison
{name}`TauCeti.div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin` with $`c = 2/3` and $`\rho = -6`
propagates this to $`R \ge -6 / (1 + 4t)`. The comparison restarts at any nonnegative time $`a`:
with $`\rho = -6 / (1 + 4a)`, the bound $`R \ge -6 / (1 + 4a)` at time $`a` propagates to the same
bound $`-6 / (1 + 4t)` at later times, which is the form needed on each smooth epoch of a Ricci flow
with surgery.

This is a scalar statement about a function satisfying the differential inequality at spatial
local minima: no existence of a geometric flow or evolution equation is asserted here.

## Main results

* {forward}`TauCeti.neg_six_div_one_add_four_mul_le_of_mul_sq_le_deriv_of_isLocalMin`: the
  three-dimensional scalar curvature bound $`-6 / (1 + 4t)` on a time interval $`[a, b]`.
* {forward}`TauCeti.neg_six_div_one_add_four_mul_le_of_mul_sq_le_deriv_of_isLocalMin_of_neg_six_le`:
  the same bound from normalized initial data $`-6 \le u` at time zero.

## References

* J. W. Morgan and G. Tian, _Ricci Flow and the Poincaré Conjecture_, Clay Mathematics
  Monographs 3 (2007), Chapter 4 (the maximum principle and the scalar curvature lower bound
  for normalized initial metrics).
-/

public section

namespace TauCeti

open Set

variable {X : Type*} [TopologicalSpace X] {u : ℝ → X → ℝ}

/-- *The scalar curvature lower bound in dimension three, restarted at time {lean}`a`.*

On a compact space {lean}`X`, let $`0 \le a` and let {lean}`u` be continuous on $`[a, b] \times X`
and differentiable in time, with $`\partial_t u \ge (2/3) u^2` at every spatial local minimum lying
below the bound. If $`u \ge -6 / (1 + 4a)` at time {lean}`a`, then $`u \ge -6 / (1 + 4t)` for every
$`t \in [a, b]`. This is the form used on each smooth epoch of a Ricci flow with surgery. -/
theorem neg_six_div_one_add_four_mul_le_of_mul_sq_le_deriv_of_isLocalMin [CompactSpace X]
    {a b : ℝ} (ha : 0 ≤ a) (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hloc : ∀ ⦃t⦄, t ∈ Ioo a b → ∀ x, IsLocalMin (u t) x →
      u t x < -6 / (1 + 4 * t) → 2 / 3 * u t x ^ 2 ≤ deriv (fun s ↦ u s x) t)
    (hinit : ∀ x, -6 / (1 + 4 * a) ≤ u a x) :
    ∀ ⦃t⦄, t ∈ Icc a b → ∀ x, -6 / (1 + 4 * t) ≤ u t x := by
  intro t ht x
  -- Apply the comparison with `c = 2/3` and `ρ = -6 / (1 + 4a)`, whose barrier is `-6 / (1 + 4t)`.
  have ha' : 0 < 1 + 4 * a := by linarith
  have hden (s : ℝ) : 1 - 2 / 3 * (-6 / (1 + 4 * a)) * (s - a) = (1 + 4 * s) / (1 + 4 * a) := by
    field_simp
    ring
  have hbar (s : ℝ) :
      -6 / (1 + 4 * a) / (1 - 2 / 3 * (-6 / (1 + 4 * a)) * (s - a)) = -6 / (1 + 4 * s) := by
    rw [hden, div_div_div_cancel_right₀ ha'.ne']
  have h := div_one_sub_mul_le_of_mul_sq_le_deriv_of_isLocalMin (c := 2 / 3)
    (by rw [hden]; exact div_pos (by linarith [ht.1, ht.2]) ha') hcont hdiff
    (fun s hs y hmin hlt ↦ hloc hs y hmin (by rwa [hbar] at hlt)) hinit ht x
  rwa [hbar] at h

/-- *The scalar curvature lower bound in dimension three.*

On a compact space {lean}`X`, let {lean}`u` be continuous on $`[0, T] \times X` and differentiable
in time, with $`\partial_t u \ge (2/3) u^2` at every spatial local minimum lying below the bound. If
$`u \ge -6` at time zero, then $`u \ge -6 / (1 + 4t)` for every $`t \in [0, T]`. For the scalar
curvature of a Ricci flow on a closed three-manifold, $`-6` is the lower bound for normalized
initial metrics. -/
theorem neg_six_div_one_add_four_mul_le_of_mul_sq_le_deriv_of_isLocalMin_of_neg_six_le
    [CompactSpace X] {T : ℝ} (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hloc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, IsLocalMin (u t) x →
      u t x < -6 / (1 + 4 * t) → 2 / 3 * u t x ^ 2 ≤ deriv (fun s ↦ u s x) t)
    (hinit : ∀ x, -6 ≤ u 0 x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, -6 / (1 + 4 * t) ≤ u t x :=
  neg_six_div_one_add_four_mul_le_of_mul_sq_le_deriv_of_isLocalMin le_rfl hcont hdiff hloc
    (fun x ↦ by simpa using hinit x)

end TauCeti
