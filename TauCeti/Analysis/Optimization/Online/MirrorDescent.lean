/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Convex.Bregman
public import TauCeti.Analysis.Optimization.Online.Regret

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.Function.Minimizer
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Variational.FirstVariation
import scripts.DocRoles

set_option doc.verso true

/-!
# Mirror descent

Let $`K` be a subset of a real normed space $`F`, $`\psi : F \to \mathbb{R}` a mirror map, $`\eta` a
step size and $`g(t)` continuous linear functionals, the linear losses. Mirror descent starts at a
point $`x 0 \in K` and moves at round $`t` to a minimizer over $`K` of
$`y \mapsto \eta \cdot g(t, y) + \operatorname{bregmanDiv}(\psi, y, x(t))`: it trades the new linear
loss against the Bregman divergence from the current iterate. For $`\psi = \|\cdot\|^2 / 2` on a
real inner product space and $`g(t) = \langle v(t), \cdot \rangle` (always possible on a Hilbert
space), the minimizer is the metric projection of $`x t - \eta \cdot v t` onto $`K`, so mirror
descent generalizes online gradient descent with constant step; for the negative entropy on the
probability simplex, started at a point with positive coordinates, it is the exponentiated gradient
method.

This file proves its regret bound: if $`\psi` is $`\mu`-strongly convex on $`K` with $`\mu > 0`,
$`\eta > 0` and $`\psi` is differentiable at the iterates, then against every $`u \in K`

$`\sum_{t < T} g(t, x(t) - u) \le \operatorname{bregmanDiv}(\psi, u, x(0)) / \eta + \eta / (2 \mu) \cdot \sum_{t < T} \|g(t)\|^2`,

where $`\|g t\|` is the operator norm, that is the dual norm. By the linearization of the regret,
the same bound holds for the regret on convex losses $`f(t)` of which $`g(t)` is a subgradient at
the iterate $`x(t)`.

The proof combines, at each round, the first-order condition at the constrained minimizer
$`x(t + 1)` with the three-point identity of Bregman divergences. The divergence from the
comparator then decreases by at least $`\eta \cdot g(t, x(t) - u)` minus a term bounded by
$`\eta^2 / (2 \mu) \cdot \|g(t)\|^2` through strong convexity, and the divergences telescope. Only
differentiability of $`\psi` at the iterates is used, not on an open set containing them.

The iterates exist and are unique for each start in $`K` when $`K` is complete and $`\psi` is lower
semicontinuous and $`\mu`-strongly convex on $`K` with $`\mu > 0`.

## Main definitions

* {forward}`TauCeti.OnlineConvexOptimization.IsMirrorDescent` applied to K, ψ, η, g and x: each
  $`x(t)` lies in $`K` and $`x(t + 1)` minimizes
  $`y \mapsto \eta \cdot g(t, y) + \operatorname{bregmanDiv}(\psi, y, x(t))` over $`K`.

## Main results

* {forward}`TauCeti.OnlineConvexOptimization.existsUnique_isMirrorDescent`: for a lower
  semicontinuous mirror map that is strongly convex with positive modulus on a complete set, the
  iterates of mirror descent from a given start in the set exist and are unique.
* {forward}`TauCeti.OnlineConvexOptimization.sum_apply_sub_le_of_isMirrorDescent`: the regret bound
  on the linear losses.
* {forward}`TauCeti.OnlineConvexOptimization.regret_le_of_isMirrorDescent`: the regret bound on
  convex losses with subgradients $`g(t)`.

## References

* F. Orabona, _A modern introduction to online learning_, arXiv:1912.13213, Lemma 6.10 and
  Theorem 6.11, with constant step $`\eta`.
* S. Bubeck, _Convex optimization: algorithms and complexity_, Foundations and Trends in Machine
  Learning 8 (2015), Theorem 4.2.
* E. Hazan, _Introduction to online convex optimization_, 2nd ed., MIT Press, 2022, Theorem 5.6.
-/

public section

open Finset

namespace TauCeti.OnlineConvexOptimization

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Set F} {ψ : F → ℝ} {μ η : ℝ} {g : ℕ → StrongDual ℝ F} {x : ℕ → F}

/-- The sequence {lean}`x` consists of iterates of mirror descent on {lean}`K` with the mirror map
{lean}`ψ`, the step {lean}`η` and the linear losses {lean}`g`: for every $`t`, $`x(t)` lies in
{lean}`K` and $`x(t + 1)` minimizes
$`y \mapsto \eta \cdot g(t, y) + \operatorname{bregmanDiv}(\psi, y, x(t))` over {lean}`K`. -/
def IsMirrorDescent (K : Set F) (ψ : F → ℝ) (η : ℝ) (g : ℕ → StrongDual ℝ F) (x : ℕ → F) :
    Prop :=
  ∀ t, x t ∈ K ∧ IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y (x t)) K (x (t + 1))

theorem isMirrorDescent_iff :
    IsMirrorDescent K ψ η g x ↔
      ∀ t, x t ∈ K ∧ IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y (x t)) K (x (t + 1)) :=
  Iff.rfl

namespace IsMirrorDescent

/-- Each iterate of mirror descent lies in {lean}`K`. -/
theorem mem (hx : IsMirrorDescent K ψ η g x) (t : ℕ) : x t ∈ K :=
  (hx t).1

/-- The iterate {lean}`x (t + 1)` minimizes
$`y \mapsto \eta \cdot g(t, y) + \operatorname{bregmanDiv}(\psi, y, x(t))` over {lean}`K`.
-/
theorem isMinOn (hx : IsMirrorDescent K ψ η g x) (t : ℕ) :
    IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y (x t)) K (x (t + 1)) :=
  (hx t).2

end IsMirrorDescent

/-- The objective of a mirror descent step is the mirror map plus a continuous affine function. -/
private theorem mul_add_bregmanDiv_eq (ψ : F → ℝ) (η : ℝ) (φ : StrongDual ℝ F) (z : F) :
    (fun y ↦ η * φ y + bregmanDiv ψ y z) =
      fun y ↦ ψ y + ((η • φ - fderiv ℝ ψ z) y + (fderiv ℝ ψ z z - ψ z)) := by
  funext y
  simp only [bregmanDiv_def, sub_apply, smul_apply, smul_eq_mul, map_sub]
  ring

/-- *Existence and uniqueness of the iterates of mirror descent.* If {lean}`K` is complete and the
mirror map {lean}`ψ` is lower semicontinuous and {lean}`μ`-strongly convex on {lean}`K` with
$`\mu > 0`, then for every step {lean}`η`, linear losses {lean}`g` and start $`x_0 \in K` there is
exactly one sequence of iterates of mirror descent starting at {lean}`x₀`. -/
theorem existsUnique_isMirrorDescent (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hlsc : LowerSemicontinuousOn ψ K) (hK : IsComplete K) (η : ℝ) (g : ℕ → StrongDual ℝ F)
    {x₀ : F} (hx₀ : x₀ ∈ K) : ∃! x, x 0 = x₀ ∧ IsMirrorDescent K ψ η g x := by
  -- Each step minimizes the mirror map plus an affine function, which has a unique minimizer.
  have h t z : ∃! y, y ∈ K ∧ IsMinOn (fun y ↦ η * g t y + bregmanDiv ψ y z) K y := by
    rw [mul_add_bregmanDiv_eq]
    have hlin : ConvexOn ℝ K fun y ↦ (η • g t - fderiv ℝ ψ z) y + (fderiv ℝ ψ z z - ψ z) :=
      (((η • g t - fderiv ℝ ψ z : StrongDual ℝ F) : F →ₗ[ℝ] ℝ).convexOn hψ.1).add_const _
    have hcont : Continuous fun y ↦ (η • g t - fderiv ℝ ψ z) y + (fderiv ℝ ψ z z - ψ z) := by
      fun_prop
    simpa only [Pi.add_def] using (hψ.add_convexOn hlin).existsUnique_isMinOn hμ hK ⟨x₀, hx₀⟩
      (hlsc.add (hcont.lowerSemicontinuous.lowerSemicontinuousOn K))
  choose next hnext huniq using h
  -- The iterates are obtained by applying the unique minimizer of each step in turn.
  let x : ℕ → F := fun n ↦ Nat.rec x₀ (fun t y ↦ next t y) n
  have hxK : ∀ t, x t ∈ K
    | 0 => hx₀
    | t + 1 => (hnext t (x t)).1
  refine ⟨x, ⟨rfl, fun t ↦ ⟨hxK t, (hnext t (x t)).2⟩⟩, fun y ⟨hy₀, hy⟩ ↦ funext fun n ↦ ?_⟩
  induction n with
  | zero => exact hy₀
  | succ n ih =>
    have := huniq n (y n) (y (n + 1)) ⟨hy.mem (n + 1), hy.isMinOn n⟩
    rw [this, ih]

/-- One round of mirror descent: the Bregman divergence from the comparator $`u \in K` decreases
from {lean}`x t` to {lean}`x (t + 1)` by at least
{lean}`η * g t (x t - u) - η ^ 2 / (2 * μ) * ‖g t‖ ^ 2`. -/
private theorem mul_apply_sub_le (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hx : IsMirrorDescent K ψ η g x) {t : ℕ} (hdt : DifferentiableAt ℝ ψ (x t))
    (hdt' : DifferentiableAt ℝ ψ (x (t + 1))) {u : F} (hu : u ∈ K) :
    η * g t (x t - u) ≤
      bregmanDiv ψ u (x t) - bregmanDiv ψ u (x (t + 1)) + η ^ 2 / (2 * μ) * ‖g t‖ ^ 2 := by
  have hb : x (t + 1) ∈ K := hx.mem (t + 1)
  -- The first-order condition at the constrained minimizer `x (t + 1)`, in the direction of `u`.
  have hmin := hx.isMinOn t
  rw [mul_add_bregmanDiv_eq] at hmin
  have hd : HasFDerivAt
      (fun y ↦ ψ y + ((η • g t - fderiv ℝ ψ (x t)) y + (fderiv ℝ ψ (x t) (x t) - ψ (x t))))
      (fderiv ℝ ψ (x (t + 1)) + (η • g t - fderiv ℝ ψ (x t))) (x (t + 1)) :=
    hdt'.hasFDerivAt.add ((η • g t - fderiv ℝ ψ (x t)).hasFDerivAt.add_const _)
  have h0 := hmin.isLocalMinOn.hasFDerivWithinAt_apply_sub_nonneg (hψ.1.starConvex hb)
    hd.hasFDerivWithinAt hu
  -- The three-point identity at `u`, `x (t + 1)`, `x t`.
  have h3 := bregmanDiv_add_bregmanDiv ψ u (x (t + 1)) (x t)
  -- Strong convexity bounds the divergence between consecutive iterates from below, and this
  -- offsets the new linear loss up to the square of its dual norm.
  have hlow := hψ.mul_norm_sub_sq_le_bregmanDiv hb (hx.mem t) hdt
  rw [norm_sub_rev] at hlow
  have hq := StrongDual.two_mul_re_apply_le (η • g t) (x t - x (t + 1)) hμ
  have he : ‖η • g t‖ ^ 2 / μ = 2 * (η ^ 2 / (2 * μ) * ‖g t‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, map_sub, RCLike.re_to_real]
    at h0 h3 hq ⊢
  linarith

/-- *The regret bound of mirror descent* on linear losses. If the mirror map {lean}`ψ` is
{lean}`μ`-strongly convex on {lean}`K` with $`\mu > 0`, $`\eta > 0`, {lean}`x` are the iterates of
mirror descent and {lean}`ψ` is differentiable at $`x(t)` for every $`t \le T`, then for every
$`u \in K` the regret on the linear losses $`g(t)` satisfies
$`\sum_{t < T} g(t, x(t) - u) \le \operatorname{bregmanDiv}(\psi, u, x(0)) / \eta + \eta / (2 \mu) \cdot \sum_{t < T} \|g(t)\|^2`.
-/
theorem sum_apply_sub_le_of_isMirrorDescent (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ)
    (hη : 0 < η) (hx : IsMirrorDescent K ψ η g x) {T : ℕ}
    (hd : ∀ t ≤ T, DifferentiableAt ℝ ψ (x t)) {u : F} (hu : u ∈ K) :
    ∑ t ∈ range T, g t (x t - u) ≤
      bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  -- The divergences from the comparator telescope.
  have htel := sum_le_sum fun t (ht : t ∈ range T) ↦ mul_apply_sub_le hψ hμ hx
    (hd t (mem_range.1 ht).le) (hd (t + 1) (mem_range.1 ht)) hu
  rw [sum_add_distrib, sum_range_sub' (fun t ↦ bregmanDiv ψ u (x t)), ← mul_sum, ← mul_sum]
    at htel
  -- The last divergence is nonnegative.
  have hlast := (hψ.strictConvexOn hμ).convexOn.bregmanDiv_nonneg hu (hx.mem T) (hd T le_rfl)
  have hrhs : bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 =
      (bregmanDiv ψ u (x 0) + η ^ 2 / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2) / η := by
    field_simp
  rw [hrhs, le_div_iff₀ hη]
  linarith

/-- *The regret bound of mirror descent.* If the mirror map {lean}`ψ` is {lean}`μ`-strongly convex
on {lean}`K` with $`\mu > 0`, $`\eta > 0`, {lean}`x` are the iterates of mirror descent for the
linear losses {lean}`g`, {lean}`ψ` is differentiable at $`x(t)` for every $`t \le T`, and $`u \in K`
is a comparator at which each $`g(t)` with $`t < T` satisfies the subgradient inequality
$`f(t, x(t)) + g(t, u - x(t)) \le f(t, u)` of the loss $`f(t)` at $`x(t)`, then
$`\operatorname{regret}(f, x, T, u) \le \operatorname{bregmanDiv}(\psi, u, x(0)) / \eta + \eta / (2 \mu) \cdot \sum_{t < T} \|g(t)\|^2`.
This holds in particular when each $`g(t)` is a subgradient of $`f(t)` at $`x(t)` relative to
{lean}`K`. -/
theorem regret_le_of_isMirrorDescent (hψ : StrongConvexOn K μ ψ) (hμ : 0 < μ) (hη : 0 < η)
    (hx : IsMirrorDescent K ψ η g x) (f : ℕ → F → ℝ) {T : ℕ}
    (hd : ∀ t ≤ T, DifferentiableAt ℝ ψ (x t)) {u : F} (hu : u ∈ K)
    (hf : ∀ t < T, f t (x t) + g t (u - x t) ≤ f t u) :
    regret f x T u ≤ bregmanDiv ψ u (x 0) / η + η / (2 * μ) * ∑ t ∈ range T, ‖g t‖ ^ 2 :=
  (regret_le_sum_apply_sub f x g hf).trans
    (sum_apply_sub_le_of_isMirrorDescent hψ hμ hη hx hd hu)

end TauCeti.OnlineConvexOptimization
