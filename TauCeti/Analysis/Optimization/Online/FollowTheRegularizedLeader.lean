/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Optimization.Online.Regret

import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Function.Minimizer
import TauCeti.Analysis.Convex.Function.Uniform
import TauCeti.Analysis.Convex.Strong
import scripts.DocRoles

set_option doc.verso true

/-!
# Follow the regularized leader

Let $`K` be a subset of a real normed space $`F`, $`\psi : F \to \mathbb{R}` a regularizer, $`\eta`
a step size and $`g(t)` continuous linear functionals, the linear losses. Follow the regularized
leader plays at round $`t` a minimizer over $`K` of the regularized cumulative loss
$`y \mapsto \psi(y) + \eta \sum_{s < t} g(s)(y)`. This file proves its regret bound: if $`\psi` is
$`\mu`-strongly convex on $`K` with $`\mu > 0` and $`\eta > 0`, then against every $`u \in K`

$`\sum_{t < T} g(t)(x(t) - u) \le \frac{\psi(u) - \psi(x(0))}{\eta} + \frac{\eta}{2 \mu} \sum_{t < T} \|g(t)\|^2`,

where $`\|g t\|` is the operator norm, that is the dual norm. By the linearization of the regret,
the same bound holds for the regret on convex losses $`f(t)` of which $`g(t)` is a subgradient at
the iterate $`x(t)`.

The proof compares consecutive regularized cumulative losses: the objective of round $`t + 1` is
that of round $`t` plus $`\eta \cdot g(t)`, and its decrease from $`x(t)` to $`x(t + 1)` is at most
$`\frac{\eta^2}{2 \mu} \|g(t)\|^2`, because the objective of round $`t` grows quadratically away
from its minimizer $`x(t)`. Summing, the decreases telescope against the total linear loss of the
iterates, and the minimality of $`x(T)` compares it with the comparator.

The iterates exist and are unique when $`K` is nonempty and complete and $`\psi` is lower
semicontinuous on $`K`.

## Main definitions

* {forward}`TauCeti.OnlineConvexOptimization.IsFTRL` applied to K, ψ, η, g and x: each $`x(t)` lies
  in $`K` and minimizes the regularized cumulative loss of the rounds before $`t` over $`K`.

## Main results

* {forward}`TauCeti.OnlineConvexOptimization.existsUnique_isFTRL`: for a lower semicontinuous
  regularizer that is strongly convex with positive modulus on a nonempty complete set, the iterates
  of follow the regularized leader exist and are unique.
* {forward}`TauCeti.OnlineConvexOptimization.sum_apply_sub_le_of_isFTRL`: the regret bound on the
  linear losses.
* {forward}`TauCeti.OnlineConvexOptimization.regret_le_of_isFTRL`: the regret bound on convex losses
  with subgradients $`g(t)`.

## References

* F. Orabona, _A modern introduction to online learning_, arXiv:1912.13213, Lemma 7.1, Lemma 7.5
  and Corollary 7.6, with constant step $`\eta` and regularizer $`\psi / \eta`.
* E. Hazan, _Introduction to online convex optimization_, 2nd ed., MIT Press, 2022, Theorem 5.2.
-/

public section

open Finset

namespace TauCeti.OnlineConvexOptimization

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set F} {ψ : F → ℝ} {μ η : ℝ} {g : ℕ → StrongDual ℝ F} {x : ℕ → F}

/-- The sequence {lean}`x` consists of iterates of follow the regularized leader on {lean}`K` with
the regularizer {lean}`ψ`, the step {lean}`η` and the linear losses {lean}`g`: for every $`t`,
$`x(t)` lies in {lean}`K` and minimizes $`y \mapsto \psi(y) + \eta \sum_{s < t} g(s)(y)` over
{lean}`K`. -/
def IsFTRL (K : Set F) (ψ : F → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ F) (x : ℕ → F) : Prop :=
  ∀ t, x t ∈ K ∧ IsMinOn (fun y ↦ ψ y + η * ∑ s ∈ range t, g s y) K (x t)

theorem isFTRL_iff :
    IsFTRL K ψ η g x ↔
      ∀ t, x t ∈ K ∧ IsMinOn (fun y ↦ ψ y + η * ∑ s ∈ range t, g s y) K (x t) :=
  Iff.rfl

namespace IsFTRL

/-- Each iterate of follow the regularized leader lies in {lean}`K`. -/
theorem mem (hx : IsFTRL K ψ η g x) (t : ℕ) : x t ∈ K :=
  (hx t).1

/-- The iterate {lean}`x t` minimizes the regularized cumulative loss of the rounds before {lean}`t`
over {lean}`K`. -/
theorem isMinOn (hx : IsFTRL K ψ η g x) (t : ℕ) :
    IsMinOn (fun y ↦ ψ y + η * ∑ s ∈ range t, g s y) K (x t) :=
  (hx t).2

/-- The first iterate of follow the regularized leader minimizes the regularizer over {lean}`K`. -/
theorem isMinOn_zero (hx : IsFTRL K ψ η g x) : IsMinOn ψ K (x 0) := by
  simpa using hx.isMinOn 0

end IsFTRL

/-- The regularized cumulative loss of the rounds before {lean}`t` is {lean}`μ`-strongly convex on
{lean}`K` when the regularizer is: the cumulative loss is linear. -/
private theorem strongConvexOn_add_mul_sum (hψ : StrongConvexOn K μ ψ) (η : ℝ)
    (g : ℕ → StrongDual ℝ F) (t : ℕ) :
    StrongConvexOn K μ (fun y ↦ ψ y + η * ∑ s ∈ range t, g s y) := by
  have hlin : ConvexOn ℝ K fun y ↦ η * ∑ s ∈ range t, g s y := by
    convert (((η • ∑ s ∈ range t, g s : StrongDual ℝ F) : F →ₗ[ℝ] ℝ).convexOn hψ.1) using 1
    funext y
    simp
  exact hψ.add_convexOn hlin

/-- *Existence and uniqueness of the iterates of follow the regularized leader.* If {lean}`K` is
nonempty and complete and the regularizer {lean}`ψ` is lower semicontinuous and {lean}`μ`-strongly
convex on {lean}`K` with $`\mu > 0`, then for every step {lean}`η` and linear losses {lean}`g` there
is exactly one sequence of iterates of follow the regularized leader. -/
theorem existsUnique_isFTRL (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hlsc : LowerSemicontinuousOn ψ K) (hK : IsComplete K) (hne : K.Nonempty) (η : ℝ)
    (g : ℕ → StrongDual ℝ F) : ∃! x, IsFTRL K ψ η g x := by
  have h t : ∃! y, y ∈ K ∧ IsMinOn (fun y ↦ ψ y + η * ∑ s ∈ range t, g s y) K y := by
    refine (strongConvexOn_add_mul_sum hψ η g t).existsUnique_isMinOn hμ hK hne ?_
    exact hlsc.add ((by fun_prop : Continuous _).lowerSemicontinuous.lowerSemicontinuousOn K)
  choose x hx hxu using h
  exact ⟨x, hx, fun y hy ↦ funext fun t ↦ hxu t (y t) (hy t)⟩

/-- One round of follow the regularized leader: the objective of round $`t + 1` decreases from
{lean}`x t` to {lean}`x (t + 1)` by at most {lean}`η ^ 2 / (2 * μ) * ‖g t‖ ^ 2`. -/
private theorem add_mul_sum_succ_sub_le (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hη : 0 < η)
    (hx : IsFTRL K ψ η g x) (t : ℕ) :
    (ψ (x t) + η * ∑ s ∈ range (t + 1), g s (x t)) -
        (ψ (x (t + 1)) + η * ∑ s ∈ range (t + 1), g s (x (t + 1))) ≤
      η ^ 2 / (2 * μ) * ‖g t‖ ^ 2 := by
  -- The objective of round `t` grows quadratically away from its minimizer `x t`.
  have hgrow := (strongConvexOn_add_mul_sum hψ η g t).mul_norm_sub_sq_le_sub_of_isMinOn
    (hx.mem t) (hx.isMinOn t) (hx.mem (t + 1))
  -- The new linear loss is bounded by its dual norm.
  have hg : g t (x t) - g t (x (t + 1)) ≤ ‖g t‖ * ‖x t - x (t + 1)‖ := by
    rw [← map_sub]
    exact (Real.le_norm_self _).trans ((g t).le_opNorm _)
  have hηg := mul_le_mul_of_nonneg_left hg hη.le
  simp only [sum_range_succ] at hgrow ⊢
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (η * ‖g t‖ - μ * ‖x t - x (t + 1)‖)]

/-- *The regret bound of follow the regularized leader* on linear losses. If the regularizer
{lean}`ψ` is {lean}`μ`-strongly convex on {lean}`K` with $`\mu > 0`, $`\eta > 0` and {lean}`x` are
the iterates of follow the regularized leader, then for every $`u \in K` the regret on the linear
losses $`g(t)` satisfies
$`\sum_{t < T} g(t)(x(t) - u) \le \frac{\psi(u) - \psi(x(0))}{\eta} + \frac{\eta}{2 \mu} \sum_{t < T} \|g(t)\|^2`.
-/
theorem sum_apply_sub_le_of_isFTRL (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hη : 0 < η)
    (hx : IsFTRL K ψ η g x) (T : ℕ) {u : F} (hu : u ∈ K) :
    ∑ t ∈ range T, g t (x t - u) ≤
      (ψ u - ψ (x 0)) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  -- The decreases of the objectives telescope against the linear loss of the iterates.
  have htel : ∀ n, η * ∑ t ∈ range n, g t (x t) + ψ (x 0) -
      (ψ (x n) + η * ∑ s ∈ range n, g s (x n)) ≤
        η ^ 2 / (2 * μ) * ∑ t ∈ range n, ‖g t‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := add_mul_sum_succ_sub_le hψ hμ hη hx n
      simp only [sum_range_succ] at hstep ⊢
      linarith
  -- The last iterate minimizes the objective of round `T`, in particular below `u`.
  have hmin := isMinOn_iff.1 (hx.isMinOn T) u hu
  have hsum : ∑ t ∈ range T, g t (x t - u) =
      ∑ t ∈ range T, g t (x t) - ∑ t ∈ range T, g t u := by
    simp only [map_sub, sum_sub_distrib]
  have hrhs : (ψ u - ψ (x 0)) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 =
      (ψ u - ψ (x 0) + η ^ 2 / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2) / η := by
    field_simp
  rw [hrhs, le_div_iff₀ hη, hsum]
  linarith [htel T]

/-- *The regret bound of follow the regularized leader.* If the regularizer {lean}`ψ` is
{lean}`μ`-strongly convex on {lean}`K` with $`\mu > 0`, $`\eta > 0`, {lean}`x` are the iterates of
follow the regularized leader for the linear losses {lean}`g`, and $`u \in K` is a comparator at
which each $`g(t)` with $`t < T` satisfies the subgradient inequality
{lean}`∀ t < T, f t (x t) + g t (u - x t) ≤ f t u` of the loss $`f(t)` at $`x(t)`, then
$`\operatorname{regret}(f, x, T, u) \le \frac{\psi(u) - \psi(x(0))}{\eta} + \frac{\eta}{2 \mu} \sum_{t < T} \|g(t)\|^2`.
This holds in particular when each $`g(t)` is a subgradient of $`f(t)` at $`x(t)` relative to
{lean}`K`. -/
theorem regret_le_of_isFTRL (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hη : 0 < η)
    (hx : IsFTRL K ψ η g x) (f : ℕ → F → ℝ) {T : ℕ} {u : F} (hu : u ∈ K)
    (hf : ∀ t < T, f t (x t) + g t (u - x t) ≤ f t u) :
    regret f x T u ≤ (ψ u - ψ (x 0)) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 :=
  (regret_le_sum_apply_sub f x g hf).trans (sum_apply_sub_le_of_isFTRL hψ hμ hη hx T hu)

end TauCeti.OnlineConvexOptimization
