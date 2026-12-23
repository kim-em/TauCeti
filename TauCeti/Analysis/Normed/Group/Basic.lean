/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about seminormed groups

In a seminormed additive group, the squared distance between two points is at most twice the sum of
their squared distances to any third point: the triangle inequality through $`c`, squared with
$`(x + y)^2 \le 2 (x^2 + y^2)`; likewise the squared norm of a sum of three vectors is at most three
times the sum of their squared norms. The extended norm satisfies the triangle inequality
$`\|u - w\|_e \le \|u - v\|_e + \|v - w\|_e`, membership in an open ball of extended radius is an
extended-norm bound, and $`\|x\|_e < \operatorname{ENNReal.ofReal}(r)` exactly when
$`\|x\| < r`. For $`g > 0`, a radius $`r \ge 0` is at most
$`\operatorname{ENNReal.ofReal}(g) / \|\psi\|_e` exactly when $`r \cdot \|\psi\| \le g`, and a
product of extended norms is at most a finite bound exactly when the product of the norms is. A
product $`a \cdot \|x\|_+^2` formed in $`\mathbb{R}\ge0\infty` is the image of the real one
({forward}`TauCeti.coe_mul_nnnorm_sq`). Through the point $`b`, a bound $`c \|a - b\|^2 \le r` with
$`c > 0` bounds $`\|a\|^2` by $`2 / c \cdot r + 2 \|b\|^2`. The reciprocal transform
$`(1 + \|x - a\|^2)^{-1}` of a squared distance is at most $`1`. Bounds $`\|b\|^2 \le r^2 T` and
$`\|a - b\|^2 \le s^2 T` give $`\|a\|^2 \le (r + s)^2 T`
({forward}`TauCeti.norm_sq_le_of_norm_sq_le_of_norm_sub_sq_le`).

A bound $`\alpha \|u_h - v\| \le c + K \|u - v\|` with $`\alpha > 0` gives a bound on $`\|u - u_h\|`
by the triangle inequality ({forward}`TauCeti.norm_sub_le_of_mul_norm_sub_le`).
An inf-sup bound $`c \|x\| \le \|y\|` with $`c > 0` forces $`x = 0` when $`y = 0`
({forward}`TauCeti.eq_zero_of_mul_norm_le_norm`).

An unbounded set stays unbounded after removing a closed ball, since a closed ball is bounded.

A bound on the norms of a set with two distinct points is positive, since one of the points is
nonzero.

A continuous function on $`\mathbb{R}` with limits at $`\pm\infty` is bounded, and a function
continuous on $`[a, \infty)` with a limit at $`+\infty` is bounded on $`[a, \infty)`.

A map bounded by $`M` on a set sends it into the closed ball of radius $`2 \cdot M` around any of
its values there.

Near $`0`, the product $`\|x\| \cdot R` is eventually less than any positive bound. Eventual bounds
$`\|g i\| < r` for every $`r > s` pass to $`f` along a filter on which $`\|f i - g i\| \to 0`.

A sum $`z + a` with $`\|a\| < \|z\|` is nonzero. A point $`x = n \cdot y` has
$`\|x\| / n \le \|y\|`.

The sum of the squared norms of a nonzero finite family is positive.

The terms of a sequence whose norms decrease strictly are nonzero.

A constant bound on $`\|f x\|` over a ball of positive radius is nonnegative, since the ball
contains $`0`.

The translation by $`c - c_0`, which takes $`c_0` to $`c`, preserves distances to these centres.

The points at which a map comes within $`\varepsilon` of a set form the preimage of the union of the
closed $`\varepsilon`-balls about its points.

A point off a finite set stays farther than $`\varepsilon` from all of its points for every small
enough $`\varepsilon > 0`.

Over a pairwise disjoint family of sets $`A_i`, a finite sum $`\sum_i \mathbb{1}_{A_i} c_i` is
bounded in norm by any bound on its coefficients ({forward}`Pairwise.norm_sum_indicator_le`).

A fixed point $`v` of a map $`T` with $`\|T v\| \le R + \gamma \|v\|` and $`\gamma < 1` has norm at
most $`R / (1 - \gamma)`.

A *peak* ({forward}`TauCeti.IsPeak`) of a bounded function $`F : X \to E` is a point $`x : X` where
$`\|F x\|` strictly exceeds half of $`\sup_y \|F(y)\|`, so $`\|F(y)\| \le 2 \cdot \|F(x)\|` for all
$`y`. In particular, any point whose norm is less than half the norm at some test point cannot be a
peak, so regional upper bounds can rule out peaks there and localize where large values occur. Every
bounded function taking a strictly positive norm has a peak
({forward}`TauCeti.exists_isPeak_of_norm_pos`), and in particular every nonzero bounded function
into a normed additive group attains a peak ({forward}`TauCeti.exists_isPeak`).

## Main declarations

* {forward}`TauCeti.norm_sub_sq_le_two_mul` -- the squared triangle inequality through an
  intermediate point.
* {forward}`TauCeti.norm_add_add_sq_le_three_mul` -- the squared triangle inequality for three
  summands.
* {forward}`TauCeti.eNorm_sub_le_eNorm_sub_add_eNorm_sub` -- the triangle inequality for the
  extended norm.
* {forward}`TauCeti.mem_eball_iff_eNorm` --
  $`b \in \operatorname{eball}(a, r) \iff \|b - a\|_e < r`.
* {forward}`TauCeti.eNorm_lt_ofReal_iff` --
  $`\|x\|_e < \operatorname{ENNReal.ofReal}(r) \iff \|x\| < r`.
* {forward}`TauCeti.coe_le_ofReal_div_enorm_iff` --
  $`r \le \operatorname{ENNReal.ofReal}(g) / \|\psi\|_e \iff r \cdot \|\psi\| \le g` for $`g > 0`.
* {forward}`TauCeti.enorm_mul_enorm_le_coe_iff` --
  $`\|a\|_e \cdot \|b\|_e \le C \iff \|a\| \cdot \|b\| \le C` for $`C : \mathbb{R}\ge0`.
* {forward}`TauCeti.norm_sq_le_of_mul_norm_sub_sq_le` -- $`c \|a - b\|^2 \le r` with $`c > 0` bounds
  $`\|a\|^2` by $`2 / c \cdot r + 2 \|b\|^2`.
* {forward}`TauCeti.inv_one_add_norm_sub_sq_le_one` -- the reciprocal transform of a squared
  distance is at most $`1`.
* {forward}`TauCeti.not_isBounded_inter_lt_norm_sub` -- the part of an unbounded set outside a
  closed ball is unbounded.
* {forward}`Set.Nontrivial.pos_of_forall_norm_le` -- a bound on the norms of a nontrivial set is
  positive.
* {forward}`TauCeti.exists_forall_norm_le_of_tendsto` -- a continuous function $`\mathbb{R} \to F`
  with limits at $`\pm\infty` is bounded.
* {forward}`TauCeti.exists_forall_norm_le_of_eventually_eq` -- a continuous function
  $`\mathbb{R} \to F` that is eventually constant at $`\pm\infty` is bounded.
* {forward}`TauCeti.exists_forall_ge_norm_le_of_tendsto` -- a function $`\mathbb{R} \to F`
  continuous on $`[a, \infty)` with a limit at $`+\infty` is bounded on $`[a, \infty)`.
* {forward}`TauCeti.exists_enorm_sub_le_mul_of_reflTransGen` -- constants joined by a chain of
  related indices are uniformly close if constants at related indices are.
* {forward}`TauCeti.mapsTo_closedBall_of_forall_norm_le` -- a map bounded by $`M` on $`s` sends $`s`
  into the closed ball of radius $`2 \cdot M` around any of its values on $`s`.
* {forward}`TauCeti.eventually_norm_mul_lt` -- eventually near $`0`, $`\|x\| \cdot R < \rho` for any
  $`\rho > 0`.
* {forward}`Filter.Tendsto.eventually_norm_lt_of_eventually_norm_lt` -- eventual bounds
  $`\|g i\| < r` for all $`r > s` pass to $`f` when $`\|f i - g i\| \to 0`.
* {forward}`TauCeti.add_ne_zero_of_norm_lt` -- $`z + a \ne 0` when $`\|a\| < \|z\|`.
* {forward}`TauCeti.norm_div_le_of_nsmul_eq` -- $`\|x\| / n \le \|y\|` when $`n \cdot y = x`.
* {forward}`TauCeti.sum_norm_sq_pos` -- $`0 < \sum_i \|v(i)\|^2` for a nonzero finite family $`v`.
* {forward}`TauCeti.ne_zero_of_strictAnti_norm` -- the terms of a family with strictly decreasing
  norms, indexed without a maximum, are nonzero.
* {forward}`TauCeti.nonneg_of_forall_norm_lt` -- a constant bound on $`\|f x\|` over a ball of
  positive radius is nonnegative.
* {forward}`TauCeti.dist_add_sub_eq` --
  $`\operatorname{dist} (x + (c - c_0)) c = \operatorname{dist} x c_0`.
* {forward}`TauCeti.setOf_exists_norm_sub_le_eq_preimage` --
  $`\{t \mid \exists s \in S, \|f(t) - s\| \le \varepsilon\}` is the preimage under $`f` of the
  union of the closed $`\varepsilon`-balls about the points of $`S`.
* {forward}`TauCeti.eventually_not_exists_norm_sub_le` -- a point off a finite set $`S` is, for
  every small enough $`\varepsilon > 0`, farther than $`\varepsilon` from each point of $`S`.
* {forward}`TauCeti.norm_le_div_of_isFixedPt` -- a fixed point $`v` of $`T` with
  $`\|T v\| \le R + \gamma \|v\|` and $`\gamma < 1` satisfies $`\|v\| \le R / (1 - \gamma)`.
* {forward}`TauCeti.IsPeak`, {forward}`TauCeti.isPeak_iff`, {forward}`TauCeti.IsPeak.norm_le`,
  {forward}`TauCeti.IsPeak.ne_zero`, {forward}`TauCeti.IsPeak.of_norm_le`,
  {forward}`TauCeti.exists_isPeak_of_norm_pos`, {forward}`TauCeti.exists_isPeak` -- peaks of bounded
  norm-valued functions, their basic bounds, and their existence.

## Attribution

{forward}`TauCeti.IsPeak`, {forward}`TauCeti.IsPeak.norm_le`, {forward}`TauCeti.IsPeak.ne_zero`,
{forward}`TauCeti.IsPeak.of_norm_le`, {forward}`TauCeti.exists_isPeak_of_norm_pos`, and
{forward}`TauCeti.exists_isPeak` are adapted from New.Rows.IsPeak, New.Rows.IsPeak.norm_le,
New.Rows.IsPeak.ne_zero, New.Rows.IsPeak.of_norm_le, and the source's
peak-existence lemma in [grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/DiscreteSeries/Holomorphic/PeaksAwayFromCusp.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to {forward_lean}`[Norm E]` and (for
{forward (full := TauCeti.IsPeak.ne_zero)}`IsPeak.ne_zero` /
{forward (full := TauCeti.exists_isPeak)}`exists_isPeak`) to arbitrary
{forward_lean}`[SeminormedAddGroup E]` / {forward_lean}`[NormedAddGroup E]`.
-/

public section

open Bornology Metric Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A real norm bound {lean}`∀ x, ‖f x‖ ≤ L * ‖x‖` yields a nonnegative real bound
{forward_lean}`C = max L 0`.
-/
theorem exists_nnreal_norm_le_of_norm_le {α β : Type*} [SeminormedAddGroup α] [Norm β]
    {f : α → β} {L : ℝ} (hf : ∀ x, ‖f x‖ ≤ L * ‖x‖) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ C * ‖x‖ :=
  ⟨⟨max L 0, le_max_right L 0⟩, fun x ↦
    (hf x).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg x))⟩

/-- A bound $`\alpha \|u_h - v\| \le c + K \|u - v\|` with $`\alpha > 0` gives
$`\|u - u_h\| \le (1 + K / \alpha) \|u - v\| + c / \alpha` by the triangle inequality. -/
theorem norm_sub_le_of_mul_norm_sub_le {V : Type*} [SeminormedAddCommGroup V]
    {α c K : ℝ} (hα : 0 < α) {u uh v : V}
    (h : α * ‖uh - v‖ ≤ c + K * ‖u - v‖) :
    ‖u - uh‖ ≤ (1 + K / α) * ‖u - v‖ + c / α := by
  have h' : ‖uh - v‖ ≤ K / α * ‖u - v‖ + c / α := by
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀' hα]
    linarith
  calc ‖u - uh‖ ≤ ‖u - v‖ + ‖uh - v‖ := by
        rw [norm_sub_rev uh]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖u - v‖ + (K / α * ‖u - v‖ + c / α) := by gcongr
    _ = (1 + K / α) * ‖u - v‖ + c / α := by ring

/-- An inf-sup bound $`c \|x\| \le \|y\|` with $`c > 0` forces $`x = 0` when $`y = 0`. -/
theorem eq_zero_of_mul_norm_le_norm {E F : Type*} [NormedAddGroup E] [SeminormedAddGroup F]
    {c : ℝ} (hc : 0 < c) {x : E} {y : F} (h : c * ‖x‖ ≤ ‖y‖) (hy : y = 0) : x = 0 :=
  norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right (by simpa [hy] using h) hc)

/-- *Squared triangle inequality.* The squared distance from {lean}`a` to {lean}`b` is at most twice
the sum of the squared distances from {lean}`a` and from {lean}`b` to an intermediate point
{lean}`c`. -/
theorem norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - b‖ ^ 2 ≤ 2 * (‖a - c‖ ^ 2 + ‖b - c‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le_norm_sub_add_norm_sub a c b).trans_eq (by rw [norm_sub_rev c b])) 2).trans
    add_sq_le

/-- *Squared triangle inequality for three summands.* The squared norm of $`a + b + c` is at most
three times the sum of the squared norms of {lean}`a`, {lean}`b` and {lean}`c`. -/
theorem norm_add_add_sq_le_three_mul {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) norm_add₃_le 2).trans <| by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]

/-- *Triangle inequality for the extended norm.* {lean}`‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ`, the
extended-norm form of {name}`norm_sub_le_norm_sub_add_norm_sub`. -/
theorem eNorm_sub_le_eNorm_sub_add_eNorm_sub {G : Type*} [SeminormedAddCommGroup G] (u v w : G) :
    ‖u - w‖ₑ ≤ ‖u - v‖ₑ + ‖v - w‖ₑ := by
  simpa only [eDist_eq_eNorm_sub] using edist_triangle u v w

/-- A point lies in the open ball {lean}`Metric.eball a r` of extended radius exactly when its
extended norm distance to {lean}`a` is less than {lean}`r`, the extended-radius form of
{name}`mem_ball_iff_norm`. -/
theorem mem_eball_iff_eNorm {E : Type*} [SeminormedAddCommGroup E] {a b : E} {r : ℝ≥0∞} :
    b ∈ eball a r ↔ ‖b - a‖ₑ < r := by
  rw [mem_eball, eDist_eq_eNorm_sub]

/-- The extended norm of {lean}`x` is below {lean}`ENNReal.ofReal r` exactly when its norm is below
{lean}`r`. -/
@[simp]
theorem eNorm_lt_ofReal_iff {E : Type*} [SeminormedAddGroup E] {x : E} {r : ℝ} :
    ‖x‖ₑ < ENNReal.ofReal r ↔ ‖x‖ < r := by
  simpa using edist_lt_ofReal (x := x) (y := 0)

/-- For $`g > 0`, a radius {lean}`r` is at most {lean}`ENNReal.ofReal g / ‖ψ‖ₑ` exactly when
$`r \cdot \|\psi\| \le g`; a vector {lean}`ψ` of norm zero gives the bound {lean}`(⊤ : ℝ≥0∞)`. -/
theorem coe_le_ofReal_div_enorm_iff {E : Type*} [SeminormedAddGroup E] {g : ℝ} (hg : 0 < g)
    (r : ℝ≥0) (ψ : E) :
    (r : ℝ≥0∞) ≤ ENNReal.ofReal g / ‖ψ‖ₑ ↔ r * ‖ψ‖ ≤ g := by
  rw [ENNReal.le_div_iff_mul_le (by simp [hg]) (by simp),
    ENNReal.le_ofReal_iff_toReal_le (by finiteness) hg.le]
  simp

/-- A product of extended norms is at most a finite bound {lean}`C` exactly when the product of the
real norms is. -/
theorem enorm_mul_enorm_le_coe_iff {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    {a : E} {b : F} {C : ℝ≥0} : ‖a‖ₑ * ‖b‖ₑ ≤ C ↔ ‖a‖ * ‖b‖ ≤ C := by
  simp only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  norm_cast

/-- A nonnegative real multiple of a squared norm, formed in $`\mathbb{R}\ge0\infty`, is the image
under {name}`ENNReal.ofReal` of the same product of real numbers. -/
theorem coe_mul_nnnorm_sq {E : Type*} [SeminormedAddGroup E] (a : ℝ≥0) (x : E) :
    (a : ℝ≥0∞) * (‖x‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal ((a : ℝ) * ‖x‖ ^ 2) := by
  rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_nnreal_eq, NNReal.coe_mul, NNReal.coe_pow,
    coe_nnNorm]

/-- If $`c \|a - b\|^2 \le r` with $`c > 0`, then $`\|a\|^2 \le 2 / c \cdot r + 2 \|b\|^2`: the
squared triangle inequality through {lean}`b`. -/
theorem norm_sq_le_of_mul_norm_sub_sq_le {E : Type*} [SeminormedAddGroup E] {a b : E}
    {c r : ℝ} (hc : 0 < c) (h : c * ‖a - b‖ ^ 2 ≤ r) :
    ‖a‖ ^ 2 ≤ 2 / c * r + 2 * ‖b‖ ^ 2 := by
  have hab : ‖a - b‖ ^ 2 ≤ r / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact h
  have htri := (pow_le_pow_left₀ (norm_nonneg a) (norm_le_norm_sub_add a b) 2).trans add_sq_le
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith

/-- If $`\|b\|^2 \le r^2 T` and $`\|a - b\|^2 \le s^2 T` with $`r, s \ge 0`, then
$`\|a\|^2 \le (r + s)^2 T`: the triangle inequality through {lean}`b`, in squared form with a common
scale {lean}`T`. Adapted from https://github.com/TauCetiProject/TauCeti/pull/50830 (sqrt-of-2). -/
theorem norm_sq_le_of_norm_sq_le_of_norm_sub_sq_le {E : Type*} [SeminormedAddGroup E] {a b : E}
    {r s T : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : ‖b‖ ^ 2 ≤ r ^ 2 * T)
    (hab : ‖a - b‖ ^ 2 ≤ s ^ 2 * T) :
    ‖a‖ ^ 2 ≤ (r + s) ^ 2 * T := by
  rcases lt_or_ge T 0 with hT | hT
  · -- For `T < 0` both hypotheses force norm `0`, and then `r ^ 2 * T = s ^ 2 * T = 0`.
    have hrT : r ^ 2 * T = 0 :=
      le_antisymm (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hT.le)
        ((sq_nonneg _).trans hb)
    have hsT : s ^ 2 * T = 0 :=
      le_antisymm (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hT.le)
        ((sq_nonneg _).trans hab)
    have hr₀ : r = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp hrT).resolve_right hT.ne)
    have hs₀ : s = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp hsT).resolve_right hT.ne)
    have hb₀ : ‖b‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (hb.trans_eq hrT) (sq_nonneg _))
    have hab₀ : ‖a - b‖ = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (hab.trans_eq hsT) (sq_nonneg _))
    have ha₀ : ‖a‖ = 0 :=
      le_antisymm ((norm_le_norm_sub_add a b).trans_eq (by rw [hab₀, hb₀, add_zero]))
        (norm_nonneg _)
    simp [ha₀, hr₀, hs₀]
  have hM : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT
  have hM₀ : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have h₁ : ‖b‖ ≤ r * Real.sqrt T :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr hM₀)).mp (by rwa [mul_pow, hM])
  have h₂ : ‖a - b‖ ≤ s * Real.sqrt T :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs hM₀)).mp (by rwa [mul_pow, hM])
  have h₃ : ‖a‖ ≤ (r + s) * Real.sqrt T := (norm_le_norm_sub_add a b).trans (by linarith)
  calc
    ‖a‖ ^ 2 ≤ ((r + s) * Real.sqrt T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₃ 2
    _ = (r + s) ^ 2 * T := by rw [mul_pow, hM]

/-- The reciprocal transform $`(1 + \|x - a\|^2)^{-1}` of the squared distance is at most $`1`. -/
theorem inv_one_add_norm_sub_sq_le_one {E : Type*} [SeminormedAddCommGroup E] (x a : E) :
    (1 + ‖x - a‖ ^ 2)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

/-- An unbounded set stays unbounded after removing a closed ball: its far part
{lean}`s ∩ {w | ρ < ‖w - c‖}` is unbounded. -/
theorem not_isBounded_inter_lt_norm_sub {E : Type*} [SeminormedAddCommGroup E] {s : Set E}
    (hs : ¬IsBounded s) (c : E) (ρ : ℝ) : ¬IsBounded (s ∩ {w : E | ρ < ‖w - c‖}) :=
  fun h => hs <| (h.union (isBounded_closedBall (x := c) (r := ρ))).subset fun w hw => by
    by_cases hw' : ρ < ‖w - c‖
    · exact Or.inl ⟨hw, hw'⟩
    · exact Or.inr (mem_closedBall_iff_norm.mpr (not_lt.mp hw'))

/-- In a normed group, a bound on the norms of a set with two distinct points is positive. -/
theorem _root_.Set.Nontrivial.pos_of_forall_norm_le {E : Type*} [NormedAddGroup E] {s : Set E}
    (hs : s.Nontrivial) {r : ℝ} (hr : ∀ x ∈ s, ‖x‖ ≤ r) : 0 < r := by
  obtain ⟨x, hxs, hx0⟩ := hs.exists_ne 0
  exact (norm_pos_iff.mpr hx0).trans_le (hr x hxs)

/-- A map bounded by {lean}`M` on a set {lean}`s` sends {lean}`s` into the closed ball of radius
$`2 \cdot M` around its value at any point $`c \in s`. -/
theorem mapsTo_closedBall_of_forall_norm_le {α F : Type*} [SeminormedAddCommGroup F] {f : α → F}
    {s : Set α} {c : α} {M : ℝ} (hM : ∀ y ∈ s, ‖f y‖ ≤ M) (hc : c ∈ s) :
    Set.MapsTo f s (closedBall (f c) (2 * M)) := fun y hy => by
  rw [mem_closedBall]
  linarith [dist_le_norm_add_norm (f y) (f c), hM y hy, hM c hc]

/-- Eventually near $`0`, the norm of $`x` times a fixed real {lean}`R` is less than any
$`\rho > 0`. -/
theorem eventually_norm_mul_lt {E : Type*} [SeminormedAddGroup E] (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ x in 𝓝 (0 : E), ‖x‖ * R < ρ :=
  (tendsto_norm_zero.mul_const R).eventually (gt_mem_nhds (by rwa [zero_mul]))

/-- *Eventual norm bounds survive a vanishing perturbation.* If $`\|f i - g i\| \to 0` along
{lean}`l` and every $`r > s` eventually bounds $`\|g i\|`, then every $`r > s` eventually bounds
$`\|f i\|`. The seminormed group may vary with the index, as for matrices of growing size. -/
theorem _root_.Filter.Tendsto.eventually_norm_lt_of_eventually_norm_lt {ι : Type*}
    {E : ι → Type*} [∀ i, SeminormedAddGroup (E i)] {l : Filter ι} {f g : ∀ i, E i} {s : ℝ}
    (hfg : Tendsto (fun i ↦ ‖f i - g i‖) l (𝓝 0)) (hg : ∀ r > s, ∀ᶠ i in l, ‖g i‖ < r) :
    ∀ r > s, ∀ᶠ i in l, ‖f i‖ < r := by
  intro r hr
  filter_upwards [hg ((r + s) / 2) (by linarith),
    hfg.eventually_lt_const (by linarith : (0 : ℝ) < (r - s) / 2)] with i hgi hfgi
  exact (norm_le_norm_sub_add (f i) (g i)).trans_lt ((add_lt_add hfgi hgi).trans_eq (by ring))

/-- A sum $`z + a` with $`\|a\| < \|z\|` is nonzero. -/
theorem add_ne_zero_of_norm_lt {E : Type*} [SeminormedAddGroup E] {a z : E} (h : ‖a‖ < ‖z‖) :
    z + a ≠ 0 :=
  fun h' ↦ h.ne' (by rw [eq_neg_of_add_eq_zero_left h', norm_neg])

/-- If $`n \cdot y = x`, then $`\|x\| / n \le \|y\|`: a point {lean}`y` is at least $`1 / n` times
as long as its multiple $`n \cdot y`. For $`n = 0` both sides degenerate to $`0 \le \|y\|`. -/
theorem norm_div_le_of_nsmul_eq {E : Type*} [SeminormedAddGroup E] {n : ℕ} {x y : E}
    (h : n • y = x) : ‖x‖ / n ≤ ‖y‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)), mul_comm, ← h]
  exact norm_nsmul_le

/-- The sum {lean}`∑ i, ‖v i‖ ^ 2` of the squared norms of a nonzero finite family {lean}`v` is
positive. -/
theorem sum_norm_sq_pos {ι E : Type*} [Fintype ι] [NormedAddGroup E] {v : ι → E} (hv : v ≠ 0) :
    0 < ∑ i, ‖v i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ ↦ by positivity)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

/-- If the norms of a family {lean}`d` indexed by an order without maximum decrease strictly, every
term of {lean}`d` is nonzero: its norm exceeds the nonnegative norm of a later term. -/
theorem ne_zero_of_strictAnti_norm {ι E : Type*} [Preorder ι] [NoMaxOrder ι]
    [SeminormedAddGroup E] {d : ι → E} (hdec : StrictAnti fun i ↦ ‖d i‖) (i : ι) : d i ≠ 0 :=
  have ⟨_, hj⟩ := exists_gt i
  ne_zero_of_norm_ne_zero ((norm_nonneg _).trans_lt (hdec hj)).ne'

/-- A continuous function $`\mathbb{R} \to F` into a seminormed group with limits at $`\pm\infty` is
bounded. -/
theorem exists_forall_norm_le_of_tendsto {F : Type*} [SeminormedAddCommGroup F] {A : ℝ → F}
    {Aminus Aplus : F} (hA : Continuous A) (hbot : Tendsto A atBot (𝓝 Aminus))
    (htop : Tendsto A atTop (𝓝 Aplus)) : ∃ M, ∀ s, ‖A s‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (hA.isBounded_range_iff_isBigO_atTop_atBot.mpr
      ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩)
  exact ⟨M, fun s ↦ hM _ (Set.mem_range_self s)⟩

/-- A continuous function $`\mathbb{R} \to F` into a seminormed group that is eventually constant at
$`-\infty` and at $`+\infty` is bounded. -/
theorem exists_forall_norm_le_of_eventually_eq {F : Type*} [SeminormedAddCommGroup F] {A : ℝ → F}
    {Aminus Aplus : F} (hA : Continuous A) (hbot : ∀ᶠ s in atBot, A s = Aminus)
    (htop : ∀ᶠ s in atTop, A s = Aplus) : ∃ M, ∀ s, ‖A s‖ ≤ M :=
  exists_forall_norm_le_of_tendsto hA (tendsto_const_nhds.congr' (hbot.mono fun _ h ↦ h.symm))
    (tendsto_const_nhds.congr' (htop.mono fun _ h ↦ h.symm))

/-- A function $`\mathbb{R} \to F` into a seminormed group, continuous on $`[a, \infty)` and with a
limit at $`+\infty`, is bounded on $`[a, \infty)`. -/
theorem exists_forall_ge_norm_le_of_tendsto {F : Type*} [SeminormedAddCommGroup F] {A : ℝ → F}
    {a : ℝ} {L : F} (hA : ContinuousOn A (Set.Ici a)) (htop : Tendsto A atTop (𝓝 L)) :
    ∃ M, ∀ s, a ≤ s → ‖A s‖ ≤ M := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (htop.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono Set.Icc_subset_Ici_self)
  refine ⟨max C (‖L‖ + 1), fun s hs ↦ ?_⟩
  rcases le_total s T with hsT | hsT
  · exact (hC s ⟨hs, hsT⟩).trans (le_max_left _ _)
  · exact (hT s hsT).le.trans (le_max_right _ _)

/-- Families of vectors joined by a chain of related indices are uniformly close, if the vectors at
related indices are: if $`\|a(k, j) - a(k, i)\| \le D \cdot G(k)` for related $`i, j` and all $`k`,
then the same holds, with a constant $`D'` independent of $`k`, for any {lean}`j` reachable from
{lean}`i₀`. -/
theorem exists_enorm_sub_le_mul_of_reflTransGen {κ F ι : Type*} [SeminormedAddGroup F]
    {R : ι → ι → Prop} {i₀ : ι} {a : κ → ι → F} {G : κ → ℝ≥0∞}
    (hadj : ∀ i j, R i j → ∃ D : ℝ≥0, ∀ k, ‖a k j - a k i‖ₑ ≤ D * G k) {j : ι}
    (hj : Relation.ReflTransGen R i₀ j) :
    ∃ D : ℝ≥0, ∀ k, ‖a k j - a k i₀‖ₑ ≤ D * G k := by
  induction hj with
  | refl => exact ⟨0, fun _ ↦ by simp⟩
  | @tail j l _ hjl ih =>
    obtain ⟨D₁, hD₁⟩ := ih
    obtain ⟨D₂, hD₂⟩ := hadj j l hjl
    refine ⟨D₂ + D₁, fun k ↦ ?_⟩
    calc ‖a k l - a k i₀‖ₑ = ‖(a k l - a k j) + (a k j - a k i₀)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ ‖a k l - a k j‖ₑ + ‖a k j - a k i₀‖ₑ := eNorm_add_le _ _
      _ ≤ D₂ * G k + D₁ * G k := add_le_add (hD₂ k) (hD₁ k)
      _ = ↑(D₂ + D₁) * G k := by push_cast; ring

/-- A constant bound on $`\|f x\|` over a ball of positive radius is nonnegative, since the ball
contains $`0`. -/
theorem nonneg_of_forall_norm_lt {E F 𝓕 : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    [FunLike 𝓕 E F] (f : 𝓕) {δ B : ℝ} (hδ : 0 < δ) (hf : ∀ x : E, ‖x‖ < δ → ‖f x‖ ≤ B) :
    0 ≤ B :=
  (norm_nonneg _).trans <| hf 0 (by simpa using hδ)

/-- The translation by $`c - c_0`, which takes {lean}`c₀` to {lean}`c`, preserves distances: the
distance from $`x + (c - c_0)` to {lean}`c` is the distance from {lean}`x` to {lean}`c₀`. -/
theorem dist_add_sub_eq {E : Type*} [SeminormedAddCommGroup E] (x c c₀ : E) :
    dist (x + (c - c₀)) c = dist x c₀ := by
  rw [← dist_add_right x c₀ (c - c₀), add_sub_cancel]

/-- The set of points at which {lean}`f` comes within {lean}`ε` of some point of {lean}`S` is the
preimage under {lean}`f` of the union of the closed {lean}`ε`-balls about the points of {lean}`S`.
-/
theorem setOf_exists_norm_sub_le_eq_preimage {α E : Type*} [SeminormedAddCommGroup E] (f : α → E)
    (S : Set E) (ε : ℝ) :
    {t | ∃ s ∈ S, ‖f t - s‖ ≤ ε} = f ⁻¹' ⋃ s ∈ S, closedBall s ε := by
  ext; simp [dist_eq_norm]

/-- *A point off a finite set keeps a positive distance from it.* If {lean}`z` is not in the finite
set {lean}`S`, then for every small enough $`\varepsilon > 0` it is farther than $`\varepsilon` from
each point of {lean}`S`. -/
theorem eventually_not_exists_norm_sub_le {E : Type*} [NormedAddGroup E] {z : E} {S : Finset E}
    (hz : z ∉ S) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ¬ ∃ s ∈ S, ‖z - s‖ ≤ ε := by
  -- Each of the finitely many distances `‖z - s‖` is positive.
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ S, ε < ‖z - s‖ :=
    (eventually_all_finset S).mpr fun s hs => (eventually_lt_nhds <| norm_sub_pos_iff.mpr
      fun h : z = s => hz (h ▸ hs)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt] with ε hε ⟨s, hs, hle⟩
  exact (hε s hs).not_ge hle

/-- A fixed point {lean}`v` of a map {lean}`T` with $`\|T v\| \le R + \gamma \|v\|` for some
$`\gamma < 1` has norm at most $`R / (1 - \gamma)`. -/
theorem norm_le_div_of_isFixedPt {E : Type*} [Norm E] {T : E → E} {v : E} {R γ : ℝ}
    (hγ : γ < 1) (hT : ‖T v‖ ≤ R + γ * ‖v‖) (hv : Function.IsFixedPt T v) :
    ‖v‖ ≤ R / (1 - γ) := by
  rw [hv.eq] at hT
  rw [le_div_iff₀ (sub_pos.2 hγ)]
  linarith

/-- A *peak* of a bounded function $`F : X \to E` is a point $`x : X` where {lean}`‖F x‖` exceeds
half of {lean}`⨆ y, ‖F y‖`. -/
structure IsPeak {X E : Type*} [Norm E] (F : X → E) (x : X) : Prop where
  /-- The norms $`\|F y\|` are bounded above. -/
  bddAbove : BddAbove (Set.range fun y : X ↦ ‖F y‖)
  /-- The norm at {lean}`x` strictly exceeds half of the supremum. -/
  half_lt : (⨆ y : X, ‖F y‖) / 2 < ‖F x‖

/-- A point {lean}`x` is a peak of {lean}`F` if and only if $`y \mapsto \|F y\|` is bounded above
and {lean}`(⨆ y, ‖F y‖) / 2 < ‖F x‖`. -/
theorem isPeak_iff {X E : Type*} [Norm E] {F : X → E} {x : X} :
    IsPeak F x ↔ BddAbove (Set.range fun y : X ↦ ‖F y‖) ∧ (⨆ y : X, ‖F y‖) / 2 < ‖F x‖ :=
  ⟨fun h ↦ ⟨h.bddAbove, h.half_lt⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsPeak

/-- At a peak {lean}`x` of {lean}`F`, every value has norm at most {lean}`2 * ‖F x‖`. -/
theorem norm_le {X E : Type*} [Norm E] {F : X → E} {x : X} (hx : IsPeak F x) (y : X) :
    ‖F y‖ ≤ 2 * ‖F x‖ := by
  linarith [le_ciSup hx.bddAbove y, hx.half_lt]

/-- A function is nonzero at any peak. -/
@[grind →]
theorem ne_zero {X E : Type*} [SeminormedAddGroup E] {F : X → E} {x : X} (hx : IsPeak F x) :
    F x ≠ 0 :=
  ne_zero_of_norm_ne_zero (by linarith [le_ciSup hx.bddAbove x, hx.half_lt])

/-- Any point where $`\|F\|` is at least as large as at a peak is also a peak. -/
theorem of_norm_le {X E : Type*} [Norm E] {F : X → E} {x y : X} (hx : IsPeak F x)
    (hxy : ‖F x‖ ≤ ‖F y‖) : IsPeak F y :=
  ⟨hx.bddAbove, hx.half_lt.trans_le hxy⟩

end IsPeak

/-- Every bounded function $`F : X \to E` taking a value of strictly positive norm has a peak. -/
theorem exists_isPeak_of_norm_pos {X E : Type*} [Norm E] {F : X → E}
    (hbdd : BddAbove (Set.range fun y : X ↦ ‖F y‖)) (hpos : ∃ y : X, 0 < ‖F y‖) :
    ∃ x : X, IsPeak F x := by
  obtain ⟨y, hy⟩ := hpos
  have hsup : 0 < ⨆ y : X, ‖F y‖ := hy.trans_le (le_ciSup hbdd y)
  have _ : Nonempty X := ⟨y⟩
  obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (half_lt_self hsup)
  exact ⟨x, hbdd, hx⟩

/-- Every nonzero bounded function $`F : X \to E` into a normed additive group has a peak. -/
theorem exists_isPeak {X E : Type*} [NormedAddGroup E] {F : X → E}
    (hbdd : BddAbove (Set.range fun y : X ↦ ‖F y‖)) (hF₀ : F ≠ 0) : ∃ x : X, IsPeak F x :=
  exists_isPeak_of_norm_pos hbdd <| by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hF₀
    exact ⟨y, norm_pos_iff.mpr hy⟩

end TauCeti

/-- Over a pairwise disjoint family of sets $`A_i`, a finite sum $`\sum_i \mathbb{1}_{A_i} c_i` of
indicators of constants is bounded in norm by any nonnegative bound on the coefficients. -/
theorem Pairwise.norm_sum_indicator_le {ι α E : Type*} [SeminormedAddCommGroup E]
    {A : ι → Set α} (hd : Pairwise (Function.onFun Disjoint A)) {s : Finset ι} {c : ι → E}
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i ∈ s, ‖c i‖ ≤ C) (x : α) :
    ‖∑ i ∈ s, (A i).indicator (fun _ => c i) x‖ ≤ C := by
  calc ‖∑ i ∈ s, (A i).indicator (fun _ => c i) x‖
      ≤ ∑ i ∈ s, (A i).indicator (fun _ => C) x := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_indicator_eq_indicator_norm]
        exact Set.indicator_le_indicator (hc i hi)
    _ = (⋃ i ∈ s, A i).indicator (fun _ => C) x :=
        (Finset.indicator_biUnion_apply s A (fun i _ j _ hij => hd hij) x).symm
    _ ≤ C := Set.indicator_apply_le' (fun _ => le_rfl) fun _ => hC
