/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Analysis.OptimalControl.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.OptimalControl.Trajectory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# The verification theorem

Let $`w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}` be of class $`C^1` with $`w(T, \cdot) = g`,
and suppose that $`w` satisfies the Hamilton–Jacobi–Bellman inequality
$`0 \le \partial_t w(s, x) + D_x w(s, x)(f(x, u)) + L(x, u)` for every time $`s` between $`t` and
$`T`, every state $`x` and every control value $`u \in U`. Then every admissible pair from $`(t, x)`
costs at least $`w(t, x)`. If an admissible pair $`(\alpha, y)` attains equality along its
trajectory at almost every time, its cost is $`w(t, x)`, so it is optimal and $`w(t, x)` is the
least cost from $`(t, x)`.

The proof is the chain rule along a trajectory. A trajectory $`y` is absolutely continuous on
$`[t, T]` with derivative $`f(y s, \alpha s)` at almost every time
({name}`TauCeti.ControlProblem.IsAdmissiblePair.absolutelyContinuousOnInterval` and
{name}`TauCeti.ControlProblem.IsAdmissiblePair.ae_hasDerivAt`). Hence $`s \mapsto w(s, y s)` is
absolutely continuous, and the fundamental theorem of calculus for absolutely continuous functions
gives
$`w(T, y(T)) - w(t, x) = \int_t^T \left(\partial_t w(s, y(s)) + D_x w(s, y(s))(f(y(s), \alpha(s)))\right) ds`.

No standing assumption of the control problem is used: $`U` may be unbounded and the costs need not
be bounded below, as in the linear-quadratic problem.

## Main results

* {forward}`TauCeti.ControlProblem.IsAdmissiblePair.integral_timeFDeriv_add_spatialFDeriv`: the
  chain rule $`\int_t^T (\partial_t w + D_x w(f))(s, y(s))\, ds = w(T, y(T)) - w(t, x)` for $`C^1`
  functions $`w`.
* {forward}`TauCeti.ControlProblem.IsAdmissiblePair.cost_eq_add_integral`: if $`w(T, \cdot) = g`,
  the cost of an admissible pair is
  $`w(t, x) + \int_t^T (\partial_t w + D_x w(f) + L)(s, y(s), \alpha(s))\, ds`.
* {forward}`TauCeti.ControlProblem.IsAdmissiblePair.le_cost_of_hjb` and
  {forward}`TauCeti.ControlProblem.IsAdmissiblePair.cost_eq_of_hjb`: the two halves of the
  verification theorem.
* {forward}`TauCeti.ControlProblem.isLeast_costs_of_hjb`: the verification theorem.

## References

* D. Liberzon, _Calculus of Variations and Optimal Control Theory: A Concise Introduction_,
  Princeton University Press, 2012, §5.1.4, for piecewise continuous controls and equality
  everywhere.
* L. C. Evans, _An Introduction to Mathematical Optimal Control Theory_, lecture notes, Theorem 5.2,
  for the maximization of a payoff.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
  {α : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
  {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

namespace IsAdmissiblePair

/-! ### The chain rule along a trajectory -/

/-- Along an admissible pair from $`(t, x)` with $`t \le T`, the derivative of
$`s \mapsto w(s, y s)` is $`\partial_t w(s, y(s)) + D_x w(s, y(s))(f(y(s), \alpha(s)))` at almost
every time of $`(t, T]`. -/
private theorem ae_deriv_eq (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T)
    (hw : ContDiff ℝ 1 w) :
    ∀ᵐ s, s ∈ uIoc t P.T → deriv (fun s ↦ w (s, y s)) s =
      timeFDeriv w s (y s) + spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) := by
  filter_upwards [h.ae_hasDerivAt, Measure.ae_ne volume P.T] with s hs hsT hsI
  rw [uIoc_of_le ht] at hsI
  exact (hasDerivAt_comp_prodMk (hw.differentiable one_ne_zero _)
    (hs ⟨hsI.1, hsI.2.lt_of_ne hsT⟩)).deriv

/-- Along an admissible pair from $`(t, x)` with $`t \le T`, the function $`s \mapsto w(s, y s)` is
absolutely continuous on $`[t, T]` for every $`C^1` function {lean}`w`. -/
private theorem absolutelyContinuousOnInterval_comp (h : P.IsAdmissiblePair t x α y)
    (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w) :
    AbsolutelyContinuousOnInterval (fun s ↦ w (s, y s)) t P.T :=
  (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.prodMk
    (h.absolutelyContinuousOnInterval ht)).comp_of_contDiffAt fun _ _ ↦ hw.contDiffAt

/-- Along an admissible pair from $`(t, x)` with $`t \le T`, the time derivative
$`\partial_t w(s, y(s)) + D_x w(s, y(s))(f(y(s), \alpha(s)))` of {lean}`w` along the trajectory is
interval integrable on $`[t, T]` for every $`C^1` function {lean}`w`. -/
theorem intervalIntegrable_timeFDeriv_add_spatialFDeriv (h : P.IsAdmissiblePair t x α y)
    (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w) :
    IntervalIntegrable
      (fun s ↦ timeFDeriv w s (y s) + spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)))
      volume t P.T :=
  (absolutelyContinuousOnInterval_comp h ht hw).intervalIntegrable_deriv.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).2 (h.ae_deriv_eq ht hw))

/-- *The chain rule along a trajectory.* For an admissible pair $`(\alpha, y)` from $`(t, x)` with
$`t \le T` and a $`C^1` function {lean}`w`,
$`\int_t^T \left(\partial_t w(s, y(s)) + D_x w(s, y(s))(f(y(s), \alpha(s)))\right) ds = w(T, y(T)) - w(t, x)`.
-/
theorem integral_timeFDeriv_add_spatialFDeriv (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T)
    (hw : ContDiff ℝ 1 w) :
    ∫ s in t..P.T, (timeFDeriv w s (y s) + spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s))) =
      w (P.T, y P.T) - w (t, x) := by
  rw [← h.apply_initial ht]
  exact (intervalIntegral.integral_congr_ae (h.ae_deriv_eq ht hw)).symm.trans
    (absolutelyContinuousOnInterval_comp h ht hw).integral_deriv_eq_sub

/-- If {lean}`w` is $`C^1` with $`w(T, \cdot) = g`, the cost of an admissible pair $`(\alpha, y)`
from $`(t, x)` with $`t \le T` is $`w(t, x)` plus the integral of $`\partial_t w + D_x w(f) + L`
along the pair.
-/
theorem cost_eq_add_integral (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T)
    (hw : ContDiff ℝ 1 w) (hwT : ∀ x, w (P.T, x) = P.g x) :
    P.cost t α y = w (t, x) + ∫ s in t..P.T, (timeFDeriv w s (y s) +
      spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) + P.L (y s) (α s)) := by
  rw [intervalIntegral.integral_add (h.intervalIntegrable_timeFDeriv_add_spatialFDeriv ht hw)
    (h.intervalIntegrable_L ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩),
    h.integral_timeFDeriv_add_spatialFDeriv ht hw, cost_def, ← hwT]
  ring

/-! ### Verification -/

/-- *Verification, lower bound.* If {lean}`w` is $`C^1` with $`w(T, \cdot) = g` and satisfies the
Hamilton–Jacobi–Bellman inequality $`0 \le \partial_t w(s, x') + D_x w(s, x')(f(x', u)) + L(x', u)`
for every $`s \in (t, T)`, every state $`x'` and every $`u \in U`, then every admissible pair from
$`(t, x)`, with $`t \le T`, costs at least $`w(t, x)`. -/
theorem le_cost_of_hjb (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w)
    (hwT : ∀ x, w (P.T, x) = P.g x)
    (hHJB : ∀ s ∈ Ioo t P.T, ∀ x', ∀ u ∈ P.U,
      0 ≤ timeFDeriv w s x' + spatialFDeriv (𝕜 := ℝ) w x' s (P.f x' u) + P.L x' u) :
    w (t, x) ≤ P.cost t α y := by
  rw [h.cost_eq_add_integral ht hw hwT, le_add_iff_nonneg_right]
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [Measure.ae_ne volume t, Measure.ae_ne volume P.T] with s hst hsT hs
  exact hHJB s ⟨hs.1.lt_of_ne' hst, hs.2.lt_of_ne hsT⟩ (y s) (α s) (h.mem s)

/-- *Verification, equality.* If {lean}`w` is $`C^1` with $`w(T, \cdot) = g` and an admissible pair
$`(\alpha, y)` from $`(t, x)`, with $`t \le T`, attains $`\partial_t w + D_x w(f) + L = 0` along its
trajectory at almost every time of $`(t, T)`, then its cost is $`w(t, x)`. -/
theorem cost_eq_of_hjb (h : P.IsAdmissiblePair t x α y) (ht : t ≤ P.T) (hw : ContDiff ℝ 1 w)
    (hwT : ∀ x, w (P.T, x) = P.g x)
    (hmin : ∀ᵐ s, s ∈ Ioo t P.T → timeFDeriv w s (y s) +
      spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) + P.L (y s) (α s) = 0) :
    P.cost t α y = w (t, x) := by
  rw [h.cost_eq_add_integral ht hw hwT, add_eq_left]
  refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
  filter_upwards [hmin, Measure.ae_ne volume P.T] with s hs hsT hsI
  rw [uIoc_of_le ht] at hsI
  exact hs ⟨hsI.1, hsI.2.lt_of_ne hsT⟩

end IsAdmissiblePair

/-- *The verification theorem.* Let $`t \le T` and let
$`w : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}` be $`C^1` with $`w(T, \cdot) = g`, satisfying
$`0 \le \partial_t w(s, x') + D_x w(s, x')(f(x', u)) + L(x', u)` for every $`s \in (t, T)`, every
state $`x'` and every $`u \in U`. If an admissible pair $`(\alpha, y)` from $`(t, x)` attains
equality along its trajectory at almost every time of $`(t, T)`, then its cost is $`w(t, x)` and
$`w(t, x)` is the least cost of the admissible pairs from $`(t, x)`; so $`(\alpha, y)` is optimal.
-/
theorem isLeast_costs_of_hjb (hw : ContDiff ℝ 1 w) (hwT : ∀ x, w (P.T, x) = P.g x)
    (ht : t ≤ P.T)
    (hHJB : ∀ s ∈ Ioo t P.T, ∀ x', ∀ u ∈ P.U,
      0 ≤ timeFDeriv w s x' + spatialFDeriv (𝕜 := ℝ) w x' s (P.f x' u) + P.L x' u)
    (h : P.IsAdmissiblePair t x α y)
    (hmin : ∀ᵐ s, s ∈ Ioo t P.T → timeFDeriv w s (y s) +
      spatialFDeriv (𝕜 := ℝ) w (y s) s (P.f (y s) (α s)) + P.L (y s) (α s) = 0) :
    P.cost t α y = w (t, x) ∧ IsLeast (P.costs t x) (w (t, x)) := by
  have hc := h.cost_eq_of_hjb ht hw hwT hmin
  refine ⟨hc, hc ▸ h.cost_mem_costs, ?_⟩
  intro c hcmem
  obtain ⟨_, _, hβz, rfl⟩ := mem_costs.1 hcmem
  exact hβz.le_cost_of_hjb ht hw hwT hHJB

/-! ### Example

For $`y' = u` in $`\mathbb{R}^1` with $`|u| \le 1`, no running cost and $`g(x) = x`, the function
$`w(s, x) = x - (T - s)` satisfies $`\partial_t w + \partial_x w \, u + L = 1 + u \ge 0`, with
equality for $`u = -1`. So the constant control $`-1` is optimal and the value from $`(t, x)` is
$`x - (T - t)`, the left end of the reachable set $`[x - (T - t), x + (T - t)]`. -/

example (T t : ℝ) (ht : t ≤ T) (x : EuclideanSpace ℝ (Fin 1)) :
    IsLeast (ControlProblem.costs
      { U := Metric.closedBall 0 1
        f := fun _ u ↦ u
        L := fun _ _ ↦ 0
        g := fun x ↦ x 0
        T := T } t x) (x 0 - (T - t)) := by
  set Λ : ℝ × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ ↦ ℝ) 0).comp (ContinuousLinearMap.snd ℝ ℝ _) +
      ContinuousLinearMap.fst ℝ ℝ _ with hΛ
  have hd : ∀ z, fderiv ℝ (fun z ↦ Λ z - T) z = Λ := fun z ↦ (Λ.hasFDerivAt.sub_const T).fderiv
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  -- The constant control `-1` and its trajectory `s ↦ x - (s - t)`.
  have hpair : ControlProblem.IsAdmissiblePair
      { U := Metric.closedBall 0 1
        f := fun _ u ↦ u
        L := fun _ _ ↦ 0
        g := fun x ↦ x 0
        T := T } t x (fun _ ↦ -e) (fun s ↦ x - (s - t) • e) := by
    refine ⟨measurable_const, fun _ ↦ by simp [e], by fun_prop,
      integrableOn_const measure_Icc_lt_top.ne, integrableOn_const measure_Icc_lt_top.ne,
      fun s _ ↦ ?_⟩
    simp [sub_eq_add_neg]
  have := (isLeast_costs_of_hjb (w := fun z ↦ Λ z - T) (Λ.contDiff.sub contDiff_const)
    (fun x ↦ by simp [hΛ]) ht ?_ hpair ?_).2
  · convert this using 1
    simp [hΛ]
    ring
  · intro s _ x' u hu
    simp only [timeFDeriv_apply, spatialFDeriv_apply, hd]
    simp [hΛ]
    have hu1 : ‖u 0‖ ≤ 1 := (PiLp.norm_apply_le u 0).trans (mem_closedBall_zero_iff.1 hu)
    linarith [neg_abs_le (u 0), Real.norm_eq_abs (u 0)]
  · refine ae_of_all _ fun s _ ↦ ?_
    simp only [timeFDeriv_apply, spatialFDeriv_apply, hd]
    simp [hΛ, e]

end TauCeti.ControlProblem
