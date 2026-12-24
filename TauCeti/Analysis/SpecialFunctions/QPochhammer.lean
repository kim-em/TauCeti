/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Ring.Parity
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Analysis.Normed.Ring.InfiniteProd.Basic
public import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinite q-Pochhammer products $`\prod_{n \ge 1} (1 - q^n w)`

For $`\|q\| < 1` in a complete normed field, the product $`\prod_{n \ge 1} (1 - q^n w)` (the
q-Pochhammer symbol $`(q w; q)_\infty`) converges absolutely. This file records its convergence, the
shift identity obtained by splitting off the first factor, and its nonvanishing. It also introduces
the theta product
$`\theta_q(w) = (w; q)_\infty (q w^{-1}; q)_\infty = (1 - w) \prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})`
and proves its convergence, its nonvanishing, its quasi-periodicity
$`\theta_q(q w) = -w^{-1} \theta_q(w)` and its distribution relation
$`\prod_{j < n} \theta_q(\zeta^j w) = \theta_{q^n}(w^n)` over the $`n`-th roots of unity, and
evaluates it at $`w = -1` and at $`q = w^2`. These evaluations, together with Euler's identity
$`\prod_{n \ge 1} (1 + q^n) \prod_{n \ge 0} (1 - q^{2n+1}) = 1`, compute the Siegel functions of
level two. Its evaluations at $`q = w^3` and at a primitive cube root of unity $`w`, multiplied by
an Euler function, compute those of level three. Euler's two series expansions of
$`(z; q)_\infty = \prod_{n \ge 0} (1 - z q^n)` and of its reciprocal are the input to Jacobi's
triple product identity. When $`a` and $`q` depend continuously on $`\tau` in an open set
$`U \subseteq \mathbb{C}` with $`\|q\| < 1` on $`U`, the infinite q-Pochhammer product
$`(a(\tau); q(\tau))_\infty` is the locally uniform limit on $`U` of its finite products, and is
holomorphic there when $`a` and $`q` are. The product $`\prod_{n \ge 1} (1 - q(\tau)^n w(\tau))` is
the special case $`a = q w`, for example with $`q = e^{2\pi i \tau}` on the upper half-plane. The
locally uniform convergence and holomorphy argument is adapted from
{module -checked}`Mathlib.NumberTheory.ModularForms.DedekindEta` (C. Birkbeck, D. Loeffler).

## Main results

* {forward}`TauCeti.multipliable_one_sub_pow_mul`: for $`\|q\| < 1` the product
  $`\prod_{n \ge 1} (1 - q^n w)` converges.
* {forward}`TauCeti.tprod_one_sub_pow_mul_eq`:
  $`\prod_{n \ge 1} (1 - q^n w) = (1 - q w) \prod_{n \ge 1} (1 - q^n (q w))`.
* {forward}`TauCeti.tprod_one_sub_pow_mul_ne_zero`: the product is nonzero when all of its factors
  are.
* {forward}`TauCeti.tendsto_tprod_one_sub_pow_mul`: $`\prod_{n \ge 1} (1 - q^n w) \to 1` when
  $`q \to 0` and $`q w \to 0`; $`w` may be unbounded, and no completeness assumption is needed.
* {forward}`TauCeti.tprod_one_sub_pow_ne_zero`: the Euler function $`\prod_{n \ge 1} (1 - q^n)` is
  nonzero.
* {forward}`TauCeti.norm_tprod_one_sub_pow_mul_le`, {forward}`TauCeti.norm_qTheta_le`: the bounds
  $`\|\prod_{n \ge 1} (1 - q^n w)\| \le \exp (\|q\| \|w\| / (1 - \|q\|))` and
  $`\|\theta_q(w)\| \le \|1 - w\| \exp (\|q\| (\|w\| + \|w\|^{-1}) / (1 - \|q\|))` for $`\|q\| < 1`.
* {forward}`TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le`,
  {forward}`TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le_div`,
  {forward}`TauCeti.norm_tprod_one_add_pow_sub_one_le`: the product is close to $`1` for small $`q`,
  $`\|\prod_{n \ge 1} (1 - q^n w) - 1\| \le \exp (\|q\| \|w\| / (1 - \|q\|)) - 1`, and
  $`\|\prod_{n \ge 1} (1 - q^n w) - 1\| \le \|q\| / (1 - 2\|q\|)` for $`\|q\| < 1/2` and
  $`\|w\| \le 1`, in particular $`\|\prod_{n \ge 1} (1 + q^n) - 1\| \le \|q\| / (1 - 2\|q\|)`.
* {forward}`TauCeti.multipliable_one_add_pow`, {forward}`TauCeti.multipliable_one_sub_pow_odd`,
  {forward}`TauCeti.multipliable_one_add_pow_odd`: for $`\|q\| < 1` the products
  $`\prod_{n \ge 1} (1 + q^n)` and $`\prod_{n \ge 0} (1 \mp q^{2n+1})` converge.
* {forward}`TauCeti.qTheta`: the theta product
  $`\theta_q(w) = (1 - w) \prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})`.
* {forward}`TauCeti.multipliable_qTheta`, {forward}`TauCeti.qTheta_ne_zero`: for $`\|q\| < 1` the
  product in $`\theta_q(w)` converges, and $`\theta_q(w) \ne 0` when $`w` is not an integral power
  of $`q`.
* {forward}`TauCeti.qTheta_mul_left`: its quasi-periodicity $`\theta_q(q w) = -w^{-1} \theta_q(w)`
  for $`0 < \|q\| < 1` and $`w \ne 0`.
* {forward}`TauCeti.qTheta_pow_mul_left`: the iterate
  $`\theta_q(q^k w) = ((-w)^k q^{k(k-1)/2})^{-1} \theta_q(w)`.
* {forward}`TauCeti.qTheta_eq_zero_iff`: for $`0 < \|q\| < 1`, $`\theta_q(w) = 0` exactly when $`w`
  is an integral power of $`q`.
* {forward}`TauCeti.prod_qTheta_pow_mul`: the distribution relation
  $`\prod_{j < n} \theta_q(\zeta^j w) = \theta_{q^n}(w^n)` for a primitive $`n`-th root of unity
  $`\zeta`.
* {forward}`TauCeti.qTheta_one`, {forward}`TauCeti.differentiableOn_qTheta`,
  {forward}`TauCeti.hasDerivAt_qTheta_one`: $`\theta_q(1) = 0`, and for $`\|q\| < 1` the theta
  product is holomorphic on $`\mathbb{C} \setminus \{0\}` with derivative
  $`-(\prod_{n \ge 1} (1 - q^n))^2` at $`w = 1`.
* {forward}`TauCeti.qTheta_eq_mul_tprod_mul_tprod`: $`\theta_q(w)` is $`1 - w` times its two half
  products.
* {forward}`TauCeti.hasProd_qTheta_mul_tprod_one_sub_pow`: $`\theta_q(w) \prod_{n \ge 1} (1 - q^n)`
  is the unconditionally convergent product
  $`\prod_{n \ge 0} (1 - q^{n+1}) (1 - w q^n) (1 - q^{n+1} w^{-1})`.
* {forward}`TauCeti.differentiable_qTheta_exp`, {forward}`TauCeti.hasDerivAt_qTheta_exp_zero`: for
  $`\|q\| < 1`, $`z \mapsto \theta_q(e^{2\pi i z})` is entire, with derivative
  $`-2\pi i (\prod_{n \ge 1} (1 - q^n))^2` at $`z = 0`.
* {forward}`TauCeti.qTheta_neg_one`, {forward}`TauCeti.qTheta_sq_self`:
  $`\theta_q(-1) = 2 (\prod_{n \ge 1} (1 + q^n))^2` and
  $`\theta_{s^2}(s) = (\prod_{n \ge 0} (1 - s^{2n+1}))^2`.
* {forward}`TauCeti.qTheta_pow_three_self_mul`,
  {forward}`TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero`:
  $`\theta_{s^3}(s) \prod_{n \ge 1} (1 - s^{3n}) = \prod_{n \ge 1} (1 - s^n)`, and
  $`\theta_q(\omega) \prod_{n \ge 1} (1 - q^n) = (1 - \omega) \prod_{n \ge 1} (1 - q^{3n})` for a
  primitive cube root of unity $`\omega`.
* {forward}`TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul`,
  {forward}`TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow`: the Euler function
  $`\prod_{n \ge 1} (1 - q^n)` is $`\prod_{n \ge 0} (1 - q^{2n+1}) \prod_{n \ge 1} (1 - q^{2n})`,
  and multiplying it by $`\prod_{n \ge 1} (1 + q^n)` gives $`\prod_{n \ge 1} (1 - q^{2n})`.
* {forward}`TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd`: *Euler's identity*
  $`\prod_{n \ge 1} (1 + q^n) \prod_{n \ge 0} (1 - q^{2n+1}) = 1` for $`\|q\| < 1`, the analytic
  form of the equinumerosity of partitions into distinct parts and into odd parts.
* {forward}`TauCeti.tprod_one_sub_pow_odd_ne_zero`, {forward}`TauCeti.tprod_one_add_pow_ne_zero`,
  {forward}`TauCeti.tprod_one_add_pow_odd_ne_zero`: $`\prod_{n \ge 0} (1 \mp q^{2n+1}) \ne 0` and
  $`\prod_{n \ge 1} (1 + q^n) \ne 0` for $`\|q\| < 1`.
* {forward}`TauCeti.tprod_one_sub_div_one_add_pow_eq_tprod_one_sub_pow_odd_sq_mul`,
  {forward}`TauCeti.tprod_one_sub_div_one_add_pow_eq_div`: the ratio product
  $`\prod_{n \ge 1} ((1 - q^n) / (1 + q^n))` splits as
  $`(\prod_{n \ge 1} (1 - q^n)) / (\prod_{n \ge 1} (1 + q^n))` and equals
  $`(\prod_{n \ge 0} (1 - q^{2n+1}))^2 \prod_{n \ge 1} (1 - q^{2n})`.
* {forward}`TauCeti.hasDerivAt_tprod_one_sub_pow_odd`: the odd product
  $`\prod_{n \ge 0} (1 - s^{2n+1})` has derivative $`-1` at $`s = 0`.
* {forward}`TauCeti.tendsto_tprod_one_sub_pow_odd_pow_sub_neg_div`: for
  $`P(s) = \prod_{n \ge 0} (1 - s^{2n+1})`, $`(P(s)^k - P(-s)^k) / s \to -2k` as $`s \to 0`.
* {forward}`TauCeti.tendsto_tprod_one_sub_qParam_pow_odd_pow`: $`P(q)^k \to 1` at $`i\infty`, for
  $`q = e^{2\pi i \tau}` on the upper half-plane.
* {forward}`TauCeti.multipliable_one_sub_mul_pow`, {forward}`TauCeti.tendsto_qPochhammer_atTop`: for
  $`\|q\| < 1` the infinite q-Pochhammer product $`(z; q)_\infty = \prod_{n \ge 0} (1 - z q^n)`
  converges, and is the limit of the finite products $`(z; q)_N` ({name}`TauCeti.qPochhammer`);
  these do not vanish when $`\|z\| < 1` ({forward}`TauCeti.qPochhammer_ne_zero_of_norm_lt_one`).
* {forward}`TauCeti.tprod_one_sub_mul_pow_eq_qPochhammer_mul`: for $`\|q\| < 1` the infinite product
  splits as $`(z; q)_\infty = (z; q)_N (z q^N; q)_\infty`.
* {forward}`TauCeti.multipliable_one_add_mul_pow`, {forward}`TauCeti.tprod_one_add_inv_pow_mul_pow`:
  for $`\|q\| < 1` the product $`\prod_{n \ge 0} (1 + z q^n)` converges, and for $`q \ne 0`
  splitting off its first $`m` factors at $`z = q^{-m}` gives
  $`\prod_{n \ge 0} (1 + q^{n - m}) = \prod_{i = 1}^m (q^{-i} + 1) \prod_{n \ge 0} (1 + q^n)`.
* {forward}`TauCeti.tprod_one_add_pow_zero_eq_two_mul`,
  {forward}`TauCeti.tprod_one_add_pow_zero_pos`: for $`\|q\| < 1` the product
  $`\prod_{n \ge 0} (1 + q^n)`, starting at $`n = 0`, equals $`2 \prod_{n \ge 1} (1 + q^n)`, which
  is positive for real $`q`.
* {forward}`TauCeti.hasSum_tprod_one_sub_mul_pow`,
  {forward}`TauCeti.hasSum_inv_tprod_one_sub_mul_pow`: *Euler's expansions*
  $`(z; q)_\infty = \sum_{k \ge 0} (-1)^k q^{k(k-1)/2} z^k / (q; q)_k` for every $`z`, and
  $`1 / (z; q)_\infty = \sum_{k \ge 0} z^k / (q; q)_k` for $`\|z\| < 1`, the latter absolutely
  convergent ({forward}`TauCeti.summable_norm_pow_div_qPochhammer`). Both follow from the
  q-difference equation $`F(z) = (1 - z) F(z q)` of $`F = (z; q)_\infty`, iterated towards $`z = 0`.
* {forward}`TauCeti.summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer`: the Euler
  expansion of the infinite product is absolutely summable for every $`z` when $`\|q\| < 1`.
* {forward}`TauCeti.hasProdLocallyUniformlyOn_one_sub_mul_pow`,
  {forward}`TauCeti.tendstoLocallyUniformlyOn_qPochhammer`: for $`a` and $`q` continuous on an open
  set $`U` with $`\|q\| < 1` there, the product
  $`(a(\tau); q(\tau))_\infty = \prod_{n \ge 0} (1 - a(\tau) q(\tau)^n)` converges locally uniformly
  on $`U`, and the finite products $`(a(\tau); q(\tau))_N` tend to it locally uniformly on $`U`.
* {forward}`TauCeti.differentiableOn_tprod_one_sub_mul_pow`: for $`a` and $`q` holomorphic on such a
  $`U`, so is $`(a(\tau); q(\tau))_\infty`.
* {forward}`TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul`,
  {forward}`TauCeti.differentiableOn_tprod_one_sub_pow_mul`: the special case
  $`\prod_{n \ge 1} (1 - q(\tau)^n w(\tau))`, which converges locally uniformly on $`U` for
  continuous $`q` and $`w`, and is holomorphic there for holomorphic $`q` and $`w`.
-/

public section

/-- Finite q-Pochhammer products of differentiable parameters are differentiable. -/
@[fun_prop]
theorem Differentiable.qPochhammer {𝕜 E A : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {f g : E → A} (hf : Differentiable 𝕜 f) (hg : Differentiable 𝕜 g) (n : ℕ) :
    Differentiable 𝕜 (fun z ↦ TauCeti.qPochhammer (f z) (g z) n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [TauCeti.qPochhammer_succ]
    exact ih.mul ((differentiable_const (1 : A)).sub (hf.mul (hg.pow n)))

namespace TauCeti

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- For $`\|q\| < 1` the norms $`\|q^{n+1} w\|` are summable. -/
theorem summable_norm_pow_succ_mul {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Summable fun n : ℕ ↦ ‖q ^ (n + 1) * w‖ := by
  simpa [norm_pow, pow_succ, mul_assoc] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (‖q‖ * ‖w‖)

/-- For $`\|q\| < 1`, $`\sum_{n \ge 1} \|q^n w\| = \|q\| \|w\| / (1 - \|q\|)`. -/
theorem tsum_norm_pow_succ_mul {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    ∑' n : ℕ, ‖q ^ (n + 1) * w‖ = ‖q‖ * ‖w‖ / (1 - ‖q‖) := by
  simp only [norm_mul, norm_pow, pow_succ]
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg q) hq]
  ring

/-- For $`\|q\| < 1`, $`\|\prod_{n \ge 1} (1 - q^n w)\| \le \exp (\|q\| \|w\| / (1 - \|q\|))`. -/
theorem norm_tprod_one_sub_pow_mul_le {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    ‖∏' n : ℕ, (1 - q ^ (n + 1) * w)‖ ≤ Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) := by
  have h := norm_tprod_one_add_le_exp_tsum (f := fun n : ℕ ↦ -(q ^ (n + 1) * w))
    (by simpa only [norm_neg] using summable_norm_pow_succ_mul hq w)
  simpa only [← sub_eq_add_neg, norm_neg, tsum_norm_pow_succ_mul hq] using h

/-- For $`\|q\| < 1`,
$`\|\prod_{n \ge 1} (1 - q^n w) - 1\| \le \exp (\|q\| \|w\| / (1 - \|q\|)) - 1`. -/
theorem norm_tprod_one_sub_pow_mul_sub_one_le {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    ‖∏' n : ℕ, (1 - q ^ (n + 1) * w) - 1‖ ≤ Real.exp (‖q‖ * ‖w‖ / (1 - ‖q‖)) - 1 := by
  have h := norm_tprod_one_add_sub_one_le (f := fun n : ℕ ↦ -(q ^ (n + 1) * w))
    (by simpa only [norm_neg] using summable_norm_pow_succ_mul hq w)
  simpa only [← sub_eq_add_neg, norm_neg, tsum_norm_pow_succ_mul hq] using h

/-- For $`\|q\| < 1/2` and $`\|w\| \le 1`,
$`\|\prod_{n \ge 1} (1 - q^n w) - 1\| \le \|q\| / (1 - 2\|q\|)`. -/
theorem norm_tprod_one_sub_pow_mul_sub_one_le_div {q : 𝕜} (hq : 2 * ‖q‖ < 1) {w : 𝕜}
    (hw : ‖w‖ ≤ 1) : ‖∏' n : ℕ, (1 - q ^ (n + 1) * w) - 1‖ ≤ ‖q‖ / (1 - 2 * ‖q‖) := by
  set A := ‖q‖
  have hA : 0 ≤ A := norm_nonneg q
  have h₁ : 0 < 1 - 2 * A := by linarith
  have h := (norm_tprod_one_sub_pow_mul_sub_one_le (by linarith : A < 1) w).trans <|
    sub_le_sub_right (Real.exp_le_exp.2 <|
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hA hw) (by linarith)) 1
  -- `e^y ≤ 1 / (1 - y)` with `y = A / (1 - A)`, and `1 / (1 - y) - 1 = A / (1 - 2A)`.
  have hy : A / (1 - A) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hexp := Real.exp_bound_div_one_sub_of_interval (div_nonneg hA (by linarith)) hy
  have heq : 1 / (1 - A / (1 - A)) - 1 = A / (1 - 2 * A) := by
    have h₂ : 1 - A / (1 - A) = (1 - 2 * A) / (1 - A) := by
      field_simp [show 1 - A ≠ 0 by linarith]
      ring
    rw [h₂, one_div_div, div_sub_one h₁.ne']
    ring
  linarith

/-- For $`\|q\| < 1/2`, $`\|\prod_{n \ge 1} (1 + q^n) - 1\| \le \|q\| / (1 - 2\|q\|)`. -/
theorem norm_tprod_one_add_pow_sub_one_le {q : 𝕜} (hq : 2 * ‖q‖ < 1) :
    ‖∏' n : ℕ, (1 + q ^ (n + 1)) - 1‖ ≤ ‖q‖ / (1 - 2 * ‖q‖) := by
  simpa only [mul_neg, mul_one, sub_neg_eq_add] using
    norm_tprod_one_sub_pow_mul_sub_one_le_div hq (w := -1) (by simp)

/-- The *theta product* $`\theta_q(w) = (w; q)_\infty (q w^{-1}; q)_\infty`, written as
$`(1 - w) \prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})`. The product converges for $`\|q\| < 1`;
otherwise the value is a junk value. With $`q = e^{2\pi i \tau}` and
$`w = e^{2\pi i (r_1 \tau + r_2)}` it is the product in the Siegel function $`g_r(\tau)`. -/
noncomputable def qTheta (q w : 𝕜) : 𝕜 :=
  (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹)

/-- The defining product of the theta product $`\theta_q(w)`. -/
theorem qTheta_def (q w : 𝕜) :
    qTheta q w = (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
  (rfl)

/-- The theta product vanishes at $`w = 1`. -/
@[simp]
theorem qTheta_one (q : 𝕜) : qTheta q 1 = 0 := by
  simp [qTheta_def]

variable [CompleteSpace 𝕜]

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 1} (1 - q^n w)` converges. -/
theorem multipliable_one_sub_pow_mul {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * w :=
  multipliable_one_sub_of_summable (summable_norm_pow_succ_mul hq w)

omit [CompleteSpace 𝕜] in
/-- The product $`\prod_{n \ge 1} (1 - q^n w)` tends to $`1` whenever $`q \to 0` and $`q w \to 0`.
The argument {lean}`w` itself need not converge or remain bounded. -/
theorem tendsto_tprod_one_sub_pow_mul {α : Type*} {l : Filter α} {q w : α → 𝕜}
    (hq : Filter.Tendsto q l (nhds 0))
    (hqw : Filter.Tendsto (fun x ↦ q x * w x) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∏' n : ℕ, (1 - q x ^ (n + 1) * w x)) l (nhds 1) := by
  have hsmall : ∀ᶠ x in l, ‖q x‖ < 1 := hq.norm.eventually (gt_mem_nhds (by norm_num))
  have hqnorm : Filter.Tendsto (fun x ↦ ‖q x‖) l (nhds 0) := by simpa using hq.norm
  have hqwnorm : Filter.Tendsto (fun x ↦ ‖q x * w x‖) l (nhds 0) := by
    simpa using hqw.norm
  have hbound : Filter.Tendsto
      (fun x ↦ Real.exp (‖q x * w x‖ / (1 - ‖q x‖)) - 1) l (nhds 0) := by
    have hdiv := hqwnorm.div (tendsto_const_nhds.sub hqnorm)
      (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using ((Real.continuous_exp.tendsto _).comp hdiv).sub_const 1
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [hsmall] with x hx
  have h := norm_tprod_one_add_sub_one_le (f := fun n : ℕ ↦ -(q x ^ (n + 1) * w x))
    (by simpa only [norm_neg] using summable_norm_pow_succ_mul hx (w x))
  simp only [← sub_eq_add_neg, norm_neg, norm_mul, norm_pow, pow_succ] at h
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one (norm_nonneg _) hx] at h
  convert h using 1
  · simp only [pow_succ]
  · rw [norm_mul]
    congr 2
    ring

/-- Shifting the product:
$`\prod_{n \ge 1} (1 - q^n w) = (1 - q w) \prod_{n \ge 1} (1 - q^n (q w))`. -/
theorem tprod_one_sub_pow_mul_eq {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    ∏' n : ℕ, (1 - q ^ (n + 1) * w) = (1 - q * w) * ∏' n : ℕ, (1 - q ^ (n + 1) * (q * w)) := by
  rw [tprod_eq_zero_mul' (by simpa [pow_succ, mul_assoc] using
    multipliable_one_sub_pow_mul hq (q * w))]
  simp [pow_succ, mul_assoc]

/-- Shifting the product with an inverted argument:
$`\prod_{n \ge 1} (1 - q^n (q w)^{-1}) = (1 - w^{-1}) \prod_{n \ge 1} (1 - q^n w^{-1})` for
$`q \ne 0`. -/
theorem tprod_one_sub_pow_mul_inv_eq {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (w : 𝕜) :
    ∏' n : ℕ, (1 - q ^ (n + 1) * (q * w)⁻¹) = (1 - w⁻¹) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹) := by
  have h : ∀ n : ℕ, q ^ (n + 1) * (q * w)⁻¹ = q ^ n * w⁻¹ := fun n ↦ by
    rw [mul_inv, pow_succ]
    field_simp
  simp_rw [h]
  rw [tprod_eq_zero_mul' (f := fun n ↦ 1 - q ^ n * w⁻¹) (multipliable_one_sub_pow_mul hq w⁻¹)]
  simp

omit [CompleteSpace 𝕜] in
/-- If the factors $`1 - q^{n+1} w` are nonzero, so is $`\prod_{n \ge 1} (1 - q^n w)`. If the
product is not multipliable, it is $`1` by convention. -/
theorem tprod_one_sub_pow_mul_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {w : 𝕜}
    (h : ∀ n : ℕ, 1 - q ^ (n + 1) * w ≠ 0) : ∏' n : ℕ, (1 - q ^ (n + 1) * w) ≠ 0 := by
  by_cases hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * w
  swap
  · rw [tprod_eq_one_of_not_multipliable hm]
    exact one_ne_zero
  intro h0
  -- transport the product along the isometric embedding of `𝕜` into its completion
  let ι : 𝕜 →+* UniformSpace.Completion 𝕜 := UniformSpace.Completion.coeRingHom
  have hι : Continuous ι := UniformSpace.Completion.continuous_coe 𝕜
  have hmap := (hm.hasProd.map ι hι).tprod_eq
  rw [Function.comp_def, h0, map_zero] at hmap
  refine tprod_one_add_ne_zero_of_summable
    (f := fun n : ℕ ↦ -(ι q ^ (n + 1) * ι w)) (fun n ↦ ?_) ?_ ?_
  · rw [← sub_eq_add_neg, ← map_pow, ← map_mul, ← map_one ι, ← map_sub]
    exact (map_ne_zero ι).2 (h n)
  · have hnorm : ∀ x : 𝕜, ‖ι x‖ = ‖x‖ := UniformSpace.Completion.norm_coe
    simpa only [norm_neg, ← map_pow, ← map_mul, hnorm] using summable_norm_pow_succ_mul hq w
  · convert hmap using 3 with n
    simp [ι, sub_eq_add_neg]

omit [CompleteSpace 𝕜] in
/-- For $`\|q\| < 1` the Euler function $`\prod_{n \ge 1} (1 - q^n)` is nonzero. -/
theorem tprod_one_sub_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
  refine (tprod_congr fun n ↦ by rw [mul_one]).symm.trans_ne
    (tprod_one_sub_pow_mul_ne_zero hq (w := 1) fun n h ↦ ?_)
  have h1 := norm_pow_lt_one hq n.succ_ne_zero
  rw [mul_one, sub_eq_zero] at h
  simp [← h] at h1

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 1} (1 + q^n)` converges. -/
theorem multipliable_one_add_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) := by
  simpa using multipliable_one_sub_pow_mul hq (-1)

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})` in the theta
product converges. -/
theorem multipliable_qTheta {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹) :=
  (multipliable_one_sub_pow_mul hq w).mul (multipliable_one_sub_pow_mul hq w⁻¹)

/-- For $`\|q\| < 1` the theta product $`\theta_q(w)` is $`1 - w` times its two half products
$`\prod_{n \ge 1} (1 - q^n w)` and $`\prod_{n \ge 1} (1 - q^n w^{-1})`. -/
theorem qTheta_eq_mul_tprod_mul_tprod {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    qTheta q w = (1 - w) *
      ((∏' n : ℕ, (1 - q ^ (n + 1) * w)) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)) := by
  rw [qTheta_def, (multipliable_one_sub_pow_mul hq _).tprod_mul (multipliable_one_sub_pow_mul hq _)]

omit [CompleteSpace 𝕜] in
/-- For $`\|q\| < 1` the theta product is bounded by
$`\|\theta_q(w)\| \le \|1 - w\| \exp (\|q\| (\|w\| + \|w\|^{-1}) / (1 - \|q\|))`. -/
theorem norm_qTheta_le {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    ‖qTheta q w‖ ≤ ‖1 - w‖ * Real.exp (‖q‖ * (‖w‖ + ‖w‖⁻¹) / (1 - ‖q‖)) := by
  rw [qTheta_def, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hm : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹)
  swap
  · rw [tprod_eq_one_of_not_multipliable hm, norm_one]
    exact Real.one_le_exp (div_nonneg (by positivity) (sub_nonneg.2 hq.le))
  -- transport the product along the isometric embedding of `𝕜` into its completion
  let ι : 𝕜 →+* UniformSpace.Completion 𝕜 := UniformSpace.Completion.coeRingHom
  have hι : Continuous ι := UniformSpace.Completion.continuous_coe 𝕜
  have hnorm : ∀ x : 𝕜, ‖ι x‖ = ‖x‖ := UniformSpace.Completion.norm_coe
  have hq' : ‖ι q‖ < 1 := by rwa [hnorm]
  have hmap := (hm.hasProd.map ι hι).tprod_eq
  simp only [Function.comp_def, map_mul, map_sub, map_one, map_pow, map_inv₀] at hmap
  rw [← hnorm, ← hmap,
    (multipliable_one_sub_pow_mul hq' _).tprod_mul (multipliable_one_sub_pow_mul hq' _),
    norm_mul, mul_add, add_div, Real.exp_add]
  have hw := norm_tprod_one_sub_pow_mul_le hq' (ι w)
  have hw' := norm_tprod_one_sub_pow_mul_le hq' (ι w)⁻¹
  simp only [norm_inv, hnorm] at hw hw' ⊢
  exact mul_le_mul hw hw' (norm_nonneg _) (Real.exp_pos _).le

omit [CompleteSpace 𝕜] in
/-- For $`\|q\| < 1` the theta product $`\theta_q(w)` is nonzero when {lean}`w` is not an integral
power of {lean}`q`. If the defining product is not multipliable, it is $`1` by convention. -/
theorem qTheta_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {w : 𝕜} (hw : ∀ k : ℤ, w ≠ q ^ k) :
    qTheta q w ≠ 0 := by
  rw [qTheta_def]
  refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ hw 0 (by simp [← h])) ?_
  by_cases hm : Multipliable fun n : ℕ ↦ (1 - q ^ (n + 1) * w) * (1 - q ^ (n + 1) * w⁻¹)
  swap
  · rw [tprod_eq_one_of_not_multipliable hm]
    exact one_ne_zero
  have h₁ : ∀ n : ℕ, 1 - q ^ (n + 1) * w ≠ 0 := fun n h ↦ hw (-(n + 1 : ℕ)) (by
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
  have h₂ : ∀ n : ℕ, 1 - q ^ (n + 1) * w⁻¹ ≠ 0 := fun n h ↦ hw (n + 1 : ℕ) (by
    rw [zpow_natCast, ← inv_inj]
    exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h).symm)
  intro h0
  -- transport the product along the isometric embedding of `𝕜` into its completion
  let ι : 𝕜 →+* UniformSpace.Completion 𝕜 := UniformSpace.Completion.coeRingHom
  have hι : Continuous ι := UniformSpace.Completion.continuous_coe 𝕜
  have hq' : ‖ι q‖ < 1 := by
    have hnorm : ∀ x : 𝕜, ‖ι x‖ = ‖x‖ := UniformSpace.Completion.norm_coe
    rwa [hnorm]
  have hmap := (hm.hasProd.map ι hι).tprod_eq
  rw [Function.comp_def, h0, map_zero] at hmap
  simp only [map_mul, map_sub, map_one, map_pow, map_inv₀] at hmap
  rw [(multipliable_one_sub_pow_mul hq' _).tprod_mul (multipliable_one_sub_pow_mul hq' _)] at hmap
  rcases mul_eq_zero.1 hmap with h | h
  · refine tprod_one_sub_pow_mul_ne_zero hq' (fun n ↦ ?_) h
    simpa only [map_mul, map_sub, map_one, map_pow] using (map_ne_zero ι).2 (h₁ n)
  · refine tprod_one_sub_pow_mul_ne_zero hq' (fun n ↦ ?_) h
    simpa only [map_mul, map_sub, map_one, map_pow, map_inv₀] using (map_ne_zero ι).2 (h₂ n)

/-- *Quasi-periodicity of the theta product*: $`\theta_q(q w) = -w^{-1} \theta_q(w)` for
$`0 < \|q\| < 1` and $`w \ne 0`. -/
theorem qTheta_mul_left {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {w : 𝕜} (hw : w ≠ 0) :
    qTheta q (q * w) = -w⁻¹ * qTheta q w := by
  rw [qTheta_def, qTheta_def,
    (multipliable_one_sub_pow_mul hq _).tprod_mul (multipliable_one_sub_pow_mul hq _),
    (multipliable_one_sub_pow_mul hq _).tprod_mul (multipliable_one_sub_pow_mul hq _),
    tprod_one_sub_pow_mul_inv_eq hq hq₀, tprod_one_sub_pow_mul_eq hq w]
  field_simp
  ring

/-- *Zeros of the theta product*: for $`0 < \|q\| < 1`, $`\theta_q(w) = 0` exactly when {lean}`w` is
an integral power of {lean}`q`. -/
theorem qTheta_eq_zero_iff {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {w : 𝕜} :
    qTheta q w = 0 ↔ ∃ k : ℤ, w = q ^ k := by
  refine ⟨fun h ↦ by_contra fun hk ↦ qTheta_ne_zero hq (not_exists.1 hk) h, ?_⟩
  rintro ⟨k, rfl⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one₀ hq₀, mul_comm, qTheta_mul_left hq hq₀ (zpow_ne_zero k hq₀), ih,
      mul_zero]
  | pred k ih =>
    have h := qTheta_mul_left hq hq₀ (zpow_ne_zero (-(k : ℤ) - 1) hq₀)
    rw [← zpow_one_add₀ hq₀, show 1 + (-(k : ℤ) - 1) = -k by ring, ih] at h
    simpa [zpow_ne_zero _ hq₀] using h.symm

/-- *Iterated quasi-periodicity of the theta product*: for $`0 < \|q\| < 1`, $`w \ne 0` and
$`k : \mathbb{N}`, $`\theta_q(q^k w) = ((-w)^k q^{k(k-1)/2})^{-1} \theta_q(w)`. -/
theorem qTheta_pow_mul_left {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) {w : 𝕜} (hw : w ≠ 0) (k : ℕ) :
    qTheta q (q ^ k * w) = ((-w) ^ k * q ^ k.choose 2)⁻¹ * qTheta q w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, qTheta_mul_left hq hq₀ (mul_ne_zero (pow_ne_zero k hq₀) hw), ih,
      Nat.choose_succ_succ', Nat.choose_one_right,
      show (-w) ^ (k + 1) * q ^ (k + k.choose 2) = -(q ^ k * w) * ((-w) ^ k * q ^ k.choose 2) by
        ring]
    simp only [mul_inv, inv_neg]
    ring

/-- *Distribution relation of the theta product* along the roots of unity: if {lean}`ζ` is a
primitive {lean}`n`-th root of unity with $`0 < n` and $`\|q\| < 1`, then
$`\prod_{j < n} \theta_q(\zeta^j w) = \theta_{q^n}(w^n)`. This is the norm of the theta product
along the isogeny $`\mathbb{G}_m / q^{\mathbb{Z}} \to \mathbb{G}_m / q^{n\mathbb{Z}}`,
$`w \mapsto w^n`, of Tate curves, whose kernel is $`\mu_n`. -/
theorem prod_qTheta_pow_mul {q ζ : 𝕜} {n : ℕ} (hq : ‖q‖ < 1) (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (w : 𝕜) :
    ∏ j ∈ Finset.range n, qTheta q (ζ ^ j * w) = qTheta (q ^ n) (w ^ n) := by
  simp_rw [qTheta_def]
  rw [Finset.prod_mul_distrib, hζ.prod_one_sub_pow_mul hn,
    ← Multipliable.tprod_finsetProd fun j _ ↦ multipliable_qTheta hq _]
  congr 1
  refine tprod_congr fun k ↦ ?_
  rw [Finset.prod_mul_distrib]
  have h₁ : ∏ j ∈ Finset.range n, (1 - q ^ (k + 1) * (ζ ^ j * w)) =
      ∏ j ∈ Finset.range n, (1 - ζ ^ j * (q ^ (k + 1) * w)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring
  have h₂ : ∏ j ∈ Finset.range n, (1 - q ^ (k + 1) * (ζ ^ j * w)⁻¹) =
      ∏ j ∈ Finset.range n, (1 - ζ⁻¹ ^ j * (q ^ (k + 1) * w⁻¹)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [mul_inv, inv_pow]; ring
  rw [h₁, h₂, hζ.prod_one_sub_pow_mul hn, hζ.inv.prod_one_sub_pow_mul hn]
  simp only [mul_pow, ← pow_mul, inv_pow, mul_comm (k + 1) n]

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 0} (1 - q^{2n+1})` over the odd powers of {lean}`q`
converges. -/
theorem multipliable_one_sub_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (2 * n + 1) := by
  refine multipliable_one_sub_of_summable ?_
  exact ((summable_geometric_of_lt_one (norm_nonneg _) (norm_pow_lt_one hq two_ne_zero)).mul_left
    ‖q‖).congr fun n ↦ by
      simp only [norm_pow]
      ring

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 0} (1 + q^{2n+1})` over the odd powers of {lean}`q`
converges. -/
theorem multipliable_one_add_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 + q ^ (2 * n + 1) :=
  (multipliable_one_sub_pow_odd (q := -q) (by rwa [norm_neg])).congr (sub_neg_pow_odd 1 q)

/-- For $`\|q\| < 1`,
$`\prod_{n \ge 0} (1 - q^{2n+1}) \prod_{n \ge 0} (1 + q^{2n+1}) = \prod_{n \ge 0} (1 - (q^2)^{2n+1})`. -/
theorem tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 + q ^ (2 * n + 1)) =
      ∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1)) := by
  rw [← (multipliable_one_sub_pow_odd hq).tprod_mul (multipliable_one_add_pow_odd hq)]
  exact tprod_congr fun n ↦ by ring

/-- The Euler product $`\prod_{n \ge 1} (1 - q^n)` split into its odd and even factors:
$`\prod_{n \ge 1} (1 - q^n) = \prod_{n \ge 0} (1 - q^{2n+1}) \prod_{n \ge 1} (1 - q^{2n})` for
$`\|q\| < 1`. -/
theorem tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) =
      (∏' n : ℕ, (1 - q ^ (2 * n + 1))) * ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
  have hP₂ : Multipliable fun n : ℕ ↦ 1 - (q ^ 2) ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul (norm_pow_lt_one hq two_ne_zero) 1
  rw [← tprod_even_mul_odd (f := fun n ↦ 1 - q ^ (n + 1))
    (multipliable_one_sub_pow_odd hq) (by simpa [← pow_mul, mul_add] using hP₂)]
  simp [← pow_mul, mul_add]

/-- The product $`\prod_{n \ge 1} (1 + q^n)` split into its odd and even factors:
$`\prod_{n \ge 1} (1 + q^n) = \prod_{n \ge 0} (1 + q^{2n+1}) \prod_{n \ge 1} (1 + q^{2n})` for
$`\|q\| < 1`. -/
theorem tprod_one_add_pow_eq_tprod_one_add_pow_odd_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 + q ^ (n + 1)) =
      (∏' n : ℕ, (1 + q ^ (2 * n + 1))) * ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) := by
  have hm₂ : Multipliable fun n : ℕ ↦ 1 + (q ^ 2) ^ (n + 1) :=
    multipliable_one_add_pow (norm_pow_lt_one hq two_ne_zero)
  rw [← tprod_even_mul_odd (f := fun n ↦ 1 + q ^ (n + 1))
    (multipliable_one_add_pow_odd hq) (by simpa [← pow_mul, mul_add] using hm₂)]
  simp [← pow_mul, mul_add]

/-- $`\prod_{n \ge 1} (1 + q^n) \prod_{n \ge 1} (1 - q^n) = \prod_{n \ge 1} (1 - q^{2n})` for
$`\|q\| < 1`. -/
theorem tprod_one_add_pow_mul_tprod_one_sub_pow {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) * ∏' n : ℕ, (1 - q ^ (n + 1)) =
      ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
  rw [← (multipliable_one_add_pow hq).tprod_mul (by simpa using multipliable_one_sub_pow_mul hq 1)]
  exact tprod_congr fun n ↦ by ring

/-- *Euler's identity* $`\prod_{n \ge 1} (1 + q^n) \prod_{n \ge 0} (1 - q^{2n+1}) = 1` for
$`\|q\| < 1`. Comparing coefficients, partitions into distinct parts and partitions into odd parts
are equinumerous. -/
theorem tprod_one_add_pow_mul_tprod_one_sub_pow_odd {q : 𝕜} (hq : ‖q‖ < 1) :
    (∏' n : ℕ, (1 + q ^ (n + 1))) * ∏' n : ℕ, (1 - q ^ (2 * n + 1)) = 1 := by
  have hmul := tprod_one_add_pow_mul_tprod_one_sub_pow hq
  rw [tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq, ← mul_assoc] at hmul
  exact mul_right_cancel₀ (tprod_one_sub_pow_ne_zero (norm_pow_lt_one hq two_ne_zero))
    (hmul.trans (one_mul _).symm)

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 0} (1 - q^{2n+1})` over the odd powers of {lean}`q`
does not vanish: by Euler's identity it is the inverse of $`\prod_{n \ge 1} (1 + q^n)`. -/
theorem tprod_one_sub_pow_odd_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (2 * n + 1)) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq)

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 1} (1 + q^n)` does not vanish: by Euler's identity
it is the inverse of $`\prod_{n \ge 0} (1 - q^{2n+1})`. -/
theorem tprod_one_add_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 + q ^ (n + 1)) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq)

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 0} (1 + q^{2n+1})` over the odd powers of {lean}`q`
does not vanish. -/
theorem tprod_one_add_pow_odd_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 + q ^ (2 * n + 1)) ≠ 0 := by
  simpa only [sub_neg_pow_odd] using
    tprod_one_sub_pow_odd_ne_zero (q := -q) (by rwa [norm_neg])

/-- For $`\|q\| < 1` in a complete normed field,
$`\prod_{n \ge 1} ((1 - q^n) / (1 + q^n)) = (\prod_{n \ge 1} (1 - q^n)) / (\prod_{n \ge 1} (1 + q^n))`.
-/
theorem tprod_one_sub_div_one_add_pow_eq_div {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) / (1 + q ^ (n + 1)) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) / ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  have hm₁ : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul hq 1
  exact hm₁.tprod_div₀ (multipliable_one_add_pow hq) (tprod_one_add_pow_ne_zero hq)

/-- For $`\|q\| < 1` in a complete normed field, the ratio product
$`\prod_{n \ge 1} ((1 - q^n) / (1 + q^n))` equals
$`(\prod_{n \ge 0} (1 - q^{2n+1}))^2 \prod_{n \ge 1} (1 - q^{2n})`. -/
theorem tprod_one_sub_div_one_add_pow_eq_tprod_one_sub_pow_odd_sq_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 - q ^ (n + 1)) / (1 + q ^ (n + 1)) =
      (∏' n : ℕ, (1 - q ^ (2 * n + 1))) ^ 2 * ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
  have heuler := tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
  rw [tprod_one_sub_div_one_add_pow_eq_div hq, div_eq_mul_inv,
    inv_eq_of_mul_eq_one_right heuler, tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hq]
  ring

/-- The theta product at $`w = -1`: $`\theta_q(-1) = 2 (\prod_{n \ge 1} (1 + q^n))^2` for
$`\|q\| < 1`. -/
theorem qTheta_neg_one {q : 𝕜} (hq : ‖q‖ < 1) :
    qTheta q (-1) = 2 * (∏' n : ℕ, (1 + q ^ (n + 1))) ^ 2 := by
  rw [qTheta_def, sq, ← (multipliable_one_add_pow hq).tprod_mul (multipliable_one_add_pow hq)]
  norm_num

/-- The theta product with nome the square of its argument:
$`\theta_{s^2}(s) = (\prod_{n \ge 0} (1 - s^{2n+1}))^2` for $`\|s\| < 1`. -/
theorem qTheta_sq_self {s : 𝕜} (hs : ‖s‖ < 1) :
    qTheta (s ^ 2) s = (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs₀
  · simp [qTheta_def]
  have hs2 := norm_pow_lt_one hs two_ne_zero
  rw [qTheta_def, (multipliable_one_sub_pow_mul hs2 _).tprod_mul
    (multipliable_one_sub_pow_mul hs2 _), ← mul_assoc]
  have hf : Multipliable fun n : ℕ ↦ 1 - s ^ (2 * (n + 1) + 1) :=
    (multipliable_one_sub_pow_mul hs2 s).congr fun n ↦ by ring
  -- The factors `1 - s^{2n+1}` with `n ≥ 1`, together with `1 - s`.
  have h₁ : (1 - s) * ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * s) =
      ∏' n : ℕ, (1 - s ^ (2 * n + 1)) := by
    rw [tprod_eq_zero_mul' (f := fun n ↦ 1 - s ^ (2 * n + 1)) hf]
    exact congrArg₂ (· * ·) (by norm_num) (tprod_congr fun n ↦ by ring)
  -- The factors `1 - s^{2n+1}` with `n ≥ 0`, from `s^{2n+2} s⁻¹ = s^{2n+1}`.
  have h₂ : ∏' n : ℕ, (1 - (s ^ 2) ^ (n + 1) * s⁻¹) = ∏' n : ℕ, (1 - s ^ (2 * n + 1)) :=
    tprod_congr fun n ↦ by
      field_simp
      ring
  rw [h₁, h₂, sq]

/-- The theta product with nome the cube of its argument, times the Euler function of the nome, is
the Euler function of the argument:
$`\theta_{s^3}(s) \prod_{n \ge 1} (1 - s^{3n}) = \prod_{n \ge 1} (1 - s^n)` for $`\|s\| < 1`. -/
theorem qTheta_pow_three_self_mul {s : 𝕜} (hs : ‖s‖ < 1) :
    qTheta (s ^ 3) s * ∏' n : ℕ, (1 - (s ^ 3) ^ (n + 1)) = ∏' n : ℕ, (1 - s ^ (n + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs₀
  · simp [qTheta_def]
  have hs3 := norm_pow_lt_one hs three_ne_zero
  -- The factors `1 - sᵐ` sorted by the residue of `m` modulo `3`.
  have h₁ : Multipliable fun n : ℕ ↦ 1 - s ^ (3 * n + 1) :=
    (multipliable_one_sub_pow_mul hs3 (s ^ 2)⁻¹).congr fun n ↦ by
      rw [← pow_mul, show 3 * (n + 1) = 3 * n + 1 + 2 by ring, pow_add,
        mul_inv_cancel_right₀ (pow_ne_zero 2 hs₀)]
  have h₂ : ∀ n : ℕ, 1 - (s ^ 3) ^ (n + 1) * s⁻¹ = 1 - s ^ (3 * n + 2) := fun n ↦ by
    rw [← pow_mul, show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ, mul_inv_cancel_right₀ hs₀]
  have h₃ : ∀ n : ℕ, 1 - (s ^ 3) ^ (n + 1) = 1 - s ^ (3 * n + 3) := fun n ↦ by ring
  have hsplit : ∏' n : ℕ, (1 - s ^ (n + 1)) =
      ∏' n : ℕ, (1 - s ^ (3 * n + 1)) * (1 - s ^ (3 * n + 2)) * (1 - s ^ (3 * n + 3)) := by
    have hf : Multipliable fun n : ℕ ↦ 1 - s ^ (n + 1) := by
      simpa using multipliable_one_sub_pow_mul hs 1
    rw [← (hf.hasProd.prod_fin_mul_add_nat 3).tprod_eq]
    exact tprod_congr fun n ↦ by
      simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      ring_nf
  -- `(1 - s) ∏_{n ≥ 1} (1 - s^{3n+1}) = ∏_{n ≥ 0} (1 - s^{3n+1})`.
  have h₄ : (1 - s) * ∏' n : ℕ, (1 - (s ^ 3) ^ (n + 1) * s) = ∏' n : ℕ, (1 - s ^ (3 * n + 1)) := by
    rw [tprod_eq_zero_mul' (f := fun n ↦ 1 - s ^ (3 * n + 1))
      (by simpa only [← pow_mul, ← pow_succ] using multipliable_one_sub_pow_mul hs3 s)]
    exact congrArg₂ (· * ·) (by norm_num) (tprod_congr fun n ↦ by ring)
  -- The three residue-class products multiply to the product of the blockwise factors.
  have hgroup : (∏' n : ℕ, (1 - s ^ (3 * n + 1))) * (∏' n : ℕ, (1 - s ^ (3 * n + 2))) *
      ∏' n : ℕ, (1 - s ^ (3 * n + 3)) =
      ∏' n : ℕ, (1 - s ^ (3 * n + 1)) * (1 - s ^ (3 * n + 2)) * (1 - s ^ (3 * n + 3)) := by
    have hm₂ := (multipliable_one_sub_pow_mul hs3 s⁻¹).congr h₂
    have hm₃ := (multipliable_one_sub_pow_mul hs3 1).congr fun n ↦ by rw [mul_one, h₃]
    rw [← h₁.tprod_mul hm₂, ← (h₁.mul hm₂).tprod_mul hm₃]
  rw [hsplit, ← hgroup, qTheta_def, (multipliable_one_sub_pow_mul hs3 _).tprod_mul
    (multipliable_one_sub_pow_mul hs3 _), ← mul_assoc, h₄, tprod_congr h₂, tprod_congr h₃]

/-- The theta product at a primitive cube root of unity, times the Euler function of the nome: if
$`\omega^2 + \omega + 1 = 0` then
$`\theta_q(\omega) \prod_{n \ge 1} (1 - q^n) = (1 - \omega) \prod_{n \ge 1} (1 - q^{3n})` for
$`\|q\| < 1`. -/
theorem qTheta_mul_tprod_of_sq_add_add_one_eq_zero {q ω : 𝕜} (hq : ‖q‖ < 1)
    (hω : ω ^ 2 + ω + 1 = 0) :
    qTheta q ω * ∏' n : ℕ, (1 - q ^ (n + 1)) = (1 - ω) * ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1)) := by
  have hinv : ω⁻¹ = -1 - ω := inv_eq_of_mul_eq_one_right (by linear_combination -hω)
  rw [qTheta_def, mul_assoc, ← (multipliable_qTheta hq ω).tprod_mul
    (by simpa using multipliable_one_sub_pow_mul hq 1)]
  -- Each factor is `(1 - x ω)(1 - x ω²)(1 - x) = 1 - x³` with `x = qⁿ`.
  exact congrArg₂ (· * ·) rfl (tprod_congr fun n ↦ by
    rw [hinv]
    linear_combination (-(1 - q ^ (n + 1)) * (q ^ (n + 1)) ^ 2) * hω)

section EulerExpansions

/-! ### Euler's expansions of $`(z; q)_\infty` and $`1 / (z; q)_\infty` -/

open Filter Topology

omit [CompleteSpace 𝕜] in
/-- For $`\|x\| < 1` and $`\|q\| \le 1` no factor of the finite q-Pochhammer product $`(x; q)_n`
vanishes, so neither does the product. -/
theorem qPochhammer_ne_zero_of_norm_lt_one {x q : 𝕜} (hx : ‖x‖ < 1) (hq : ‖q‖ ≤ 1)
    (n : ℕ) : qPochhammer x q n ≠ 0 := by
  rw [Ne, qPochhammer_eq_zero_iff]
  rintro ⟨i, -, h⟩
  have h₁ : ‖x * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg q) hq)).trans_lt hx
  exact one_sub_ne_zero_of_norm_lt_one h₁ (sub_eq_zero.2 h.symm)

/-- For $`\|q\| < 1` the infinite q-Pochhammer product
$`(z; q)_\infty = \prod_{n \ge 0} (1 - z q^n)` converges. -/
theorem multipliable_one_sub_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Multipliable fun n : ℕ ↦ 1 - z * q ^ n :=
  multipliable_one_sub_of_summable <| by
    simpa [norm_pow] using (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖z‖

/-- For $`\|q\| < 1` the finite q-Pochhammer products $`(z; q)_N` tend to $`(z; q)_\infty` as
$`N \to \infty`. -/
theorem tendsto_qPochhammer_atTop {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Tendsto (qPochhammer z q) atTop (𝓝 (∏' n : ℕ, (1 - z * q ^ n))) :=
  (multipliable_one_sub_mul_pow hq z).tendsto_prod_tprod_nat.congr fun N ↦
    (qPochhammer_def z q N).symm

/-- For $`\|q\| < 1` the infinite q-Pochhammer product splits as
$`(z; q)_\infty = (z; q)_N (z q^N; q)_\infty`. -/
theorem tprod_one_sub_mul_pow_eq_qPochhammer_mul {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (N : ℕ) :
    ∏' n : ℕ, (1 - z * q ^ n) = qPochhammer z q N * ∏' n : ℕ, (1 - z * q ^ N * q ^ n) := by
  have hm : Multipliable fun n : ℕ ↦ 1 - z * q ^ (n + N) :=
    (multipliable_one_sub_mul_pow hq (z * q ^ N)).congr fun n ↦ by ring
  rw [← Multipliable.prod_mul_tprod_nat_mul' (f := fun n : ℕ ↦ 1 - z * q ^ n) hm,
    qPochhammer_def]
  exact congrArg _ (tprod_congr fun n ↦ by ring)

/-- For $`\|q\| < 1` the product $`\prod_{n \ge 0} (1 + z q^n) = (-z; q)_\infty` converges. -/
theorem multipliable_one_add_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    Multipliable fun n : ℕ ↦ 1 + z * q ^ n :=
  (multipliable_one_sub_mul_pow hq (-z)).congr fun n ↦ by ring

/-- Splitting off the first {lean}`m` factors of $`\prod_{n \ge 0} (1 + q^{n - m})`: for
$`\|q\| < 1` and $`q \ne 0`,
$`\prod_{n \ge 0} (1 + q^{-m} q^n) = \prod_{i = 1}^m (q^{-i} + 1) \prod_{n \ge 0} (1 + q^n)`. -/
theorem tprod_one_add_inv_pow_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0) (m : ℕ) :
    ∏' n : ℕ, (1 + q⁻¹ ^ m * q ^ n) =
      (∏ i ∈ Finset.range m, (q⁻¹ ^ (i + 1) + 1)) * ∏' n : ℕ, (1 + q ^ n) := by
  have h := tprod_one_sub_mul_pow_eq_qPochhammer_mul hq (-q⁻¹ ^ m) m
  simp only [neg_mul, sub_neg_eq_add] at h
  rw [h, qPochhammer_def]
  simp only [neg_mul, sub_neg_eq_add]
  congr 1
  · rw [← Finset.prod_range_reflect (fun i ↦ 1 + q⁻¹ ^ m * q ^ i)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k, m = k + (i + 1) := ⟨m - (i + 1), by grind⟩
    rw [show k + (i + 1) - 1 - i = k by omega]
    simp only [inv_pow]
    field_simp
    ring
  · exact tprod_congr fun n ↦ by simp [hq₀]

/-- Splitting off the factor $`2` at $`n = 0`:
$`\prod_{n \ge 0} (1 + q^n) = 2 \prod_{n \ge 1} (1 + q^n)` for $`\|q\| < 1`. -/
theorem tprod_one_add_pow_zero_eq_two_mul {q : 𝕜} (hq : ‖q‖ < 1) :
    ∏' n : ℕ, (1 + q ^ n) = 2 * ∏' n : ℕ, (1 + q ^ (n + 1)) := by
  rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + q ^ n) (multipliable_one_add_pow hq)]
  norm_num

/-- For real {lean}`q` with $`|q| < 1` the product $`\prod_{n \ge 0} (1 + q^n)`, starting at
$`n = 0`, is positive. -/
theorem tprod_one_add_pow_zero_pos {q : ℝ} (hq : ‖q‖ < 1) : 0 < ∏' n : ℕ, (1 + q ^ n) := by
  rw [tprod_one_add_pow_zero_eq_two_mul hq]
  refine mul_pos two_pos <| (tprod_nonneg fun n ↦ ?_).lt_of_ne' (tprod_one_add_pow_ne_zero hq)
  have h : ‖q ^ (n + 1)‖ < 1 := norm_pow_lt_one hq n.succ_ne_zero
  rw [Real.norm_eq_abs, abs_lt] at h
  linarith [h.1]

omit [CompleteSpace 𝕜] in
/-- The ratio of consecutive terms of Euler's expansion of $`(z; q)_\infty`. -/
private theorem euler_term_succ {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) (k : ℕ) :
    (-1) ^ (k + 1) * q ^ (k + 1).choose 2 * z ^ (k + 1) / qPochhammer q q (k + 1) *
        (1 - q ^ (k + 1)) =
      -(z * q ^ k) * ((-1) ^ k * q ^ k.choose 2 * z ^ k / qPochhammer q q k) := by
  have hD := qPochhammer_ne_zero_of_norm_lt_one hq hq.le k
  have h₁ : 1 - q ^ (k + 1) ≠ 0 := one_sub_pow_ne_zero hq k.succ_ne_zero
  rw [qPochhammer_succ, Nat.choose_succ_succ, Nat.choose_one_right, ← pow_succ']
  field_simp
  ring

omit [CompleteSpace 𝕜] in
/-- The terms of Euler's expansion of $`(z; q)_\infty` are absolutely summable for $`\|q\| < 1`. -/
theorem summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer {q : 𝕜}
    (hq : ‖q‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖(-1) ^ k * q ^ k.choose 2 * z ^ k / qPochhammer q q k‖ := by
  have hq₁ : 0 < 1 - ‖q‖ := by linarith
  have ht : Tendsto (fun k : ℕ ↦ ‖z‖ / (1 - ‖q‖) * ‖q‖ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul
      (‖z‖ / (1 - ‖q‖))
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have h := congrArg norm (euler_term_succ hq z k)
  rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_pow] at h
  rw [norm_norm, norm_norm]
  have hpos := one_sub_norm_le_norm_one_sub_pow hq.le k.succ_ne_zero
  calc _ ≤ ‖z‖ * ‖q‖ ^ k / (1 - ‖q‖) * _ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hq₁, ← h]
        exact mul_le_mul_of_nonneg_left hpos (norm_nonneg _)
    _ ≤ 1 / 2 * _ :=
        mul_le_mul_of_nonneg_right (by rw [mul_div_right_comm]; exact hk.le) (norm_nonneg _)

/-- The series $`F(z) = \sum_{k \ge 0} (-1)^k q^{k(k-1)/2} z^k / (q; q)_k` satisfies the
q-difference equation $`F(z) = (1 - z) F(z q)` of $`(z; q)_\infty`. -/
private theorem tsum_euler_term_eq {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    ∑' k : ℕ, (-1) ^ k * q ^ k.choose 2 * z ^ k / qPochhammer q q k =
      (1 - z) * ∑' k : ℕ, (-1) ^ k * q ^ k.choose 2 * (z * q) ^ k / qPochhammer q q k := by
  have hs :=
    (summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer hq (z * q)).of_norm
  refine ((hasSum_nat_add_iff' 1).mp ?_).tsum_eq
  convert ((hasSum_nat_add_iff' 1).mpr hs.hasSum).sub (hs.hasSum.mul_left z) using 1
  · funext k
    have e := euler_term_succ hq z k
    simp only [mul_pow]
    linear_combination e
  · simp
    ring

/-- *Euler's expansion* of the infinite q-Pochhammer product: for $`\|q\| < 1` and every {lean}`z`,
$`(z; q)_\infty = \prod_{n \ge 0} (1 - z q^n) = \sum_{k \ge 0} (-1)^k q^{k(k-1)/2} z^k / (q; q)_k`
(Gasper–Rahman, _Basic Hypergeometric Series_, (1.3.16)). -/
theorem hasSum_tprod_one_sub_mul_pow {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * q ^ k.choose 2 * z ^ k / qPochhammer q q k)
      (∏' n : ℕ, (1 - z * q ^ n)) := by
  set a : ℕ → 𝕜 → 𝕜 := fun k z ↦ (-1) ^ k * q ^ k.choose 2 * z ^ k / qPochhammer q q k
  set f : 𝕜 → 𝕜 := fun z ↦ ∑' k, a k z
  -- `f` is continuous at `0`, where it takes the value `1`.
  have hcont : ContinuousAt f 0 := by
    refine (continuousOn_tsum (u := fun k ↦ ‖a k 1‖) (s := Metric.closedBall 0 1)
      (fun k ↦ by simp only [a]; fun_prop)
      (summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer hq 1)
      fun k x hx ↦ ?_).continuousAt (Metric.closedBall_mem_nhds 0 one_pos)
    rw [mem_closedBall_zero_iff] at hx
    simp only [a, one_pow, mul_one, norm_div, norm_mul, norm_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg x) hx)) (norm_nonneg _)
  have hf0 : f 0 = 1 := by
    simp only [f]
    rw [tsum_eq_single 0 fun k hk ↦ by simp [a, hk]]
    simp [a]
  have hfq (z : 𝕜) : f z = (1 - z) * f (z * q) := by
    simp only [f, a]
    exact tsum_euler_term_eq hq z
  -- Iterating the q-difference equation, `f z = (z; q)_N f (z q^N) → (z; q)_∞`.
  have hiter : ∀ N z, f z = qPochhammer z q N * f (z * q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro z
      rw [hfq z, ih (z * q), qPochhammer_succ', pow_succ']
      ring_nf
  have hlim : Tendsto (fun N ↦ qPochhammer z q N * f (z * q ^ N)) atTop
      (𝓝 ((∏' n : ℕ, (1 - z * q ^ n)) * f 0)) := by
    refine (tendsto_qPochhammer_atTop hq z).mul (hcont.tendsto.comp ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul z
  rw [hf0, mul_one] at hlim
  rw [← tendsto_nhds_unique (tendsto_const_nhds.congr (hiter · z)) hlim]
  exact (summable_norm_neg_one_pow_mul_pow_choose_two_mul_pow_div_qPochhammer hq z).of_norm.hasSum

omit [CompleteSpace 𝕜] in
/-- For $`\|q\| < 1` and $`0 \le \rho < 1` the series $`\sum_{k \ge 0} \rho^k / \|(q; q)_k\|`
converges. -/
private theorem summable_pow_div_norm_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ρ < 1) : Summable fun k : ℕ ↦ ρ ^ k / ‖qPochhammer q q k‖ := by
  have ht : Tendsto (fun k : ℕ ↦ ρ / (1 - ‖q‖ ^ (k + 1))) atTop (𝓝 (ρ / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp
        (tendsto_add_atTop_nat 1))) (by norm_num)
  refine summable_of_ratio_norm_eventually_le (r := (1 + ρ) / 2) (by linarith) ?_
  filter_upwards [ht.eventually (gt_mem_nhds (show ρ / (1 - 0) < (1 + ρ) / 2 by
    rw [sub_zero, div_one]; linarith))] with k hk
  have hD := norm_pos_iff.2 (qPochhammer_ne_zero_of_norm_lt_one hq hq.le k)
  have hq₁ : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq k.succ_ne_zero
  have h₁ : 1 - ‖q‖ ^ (k + 1) ≤ ‖1 - q ^ (k + 1)‖ := by
    simpa [norm_pow] using norm_sub_norm_le (1 : 𝕜) (q ^ (k + 1))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), qPochhammer_succ,
    ← pow_succ', norm_mul, pow_succ, mul_div_mul_comm]
  calc ρ ^ k / ‖qPochhammer q q k‖ * (ρ / ‖1 - q ^ (k + 1)‖)
      ≤ ρ ^ k / ‖qPochhammer q q k‖ * (ρ / (1 - ‖q‖ ^ (k + 1))) := by
        gcongr
    _ ≤ ρ ^ k / ‖qPochhammer q q k‖ * ((1 + ρ) / 2) := by
        gcongr
    _ = (1 + ρ) / 2 * (ρ ^ k / ‖qPochhammer q q k‖) := mul_comm _ _

omit [CompleteSpace 𝕜] in
/-- For $`\|q\| < 1` and $`\|z\| < 1` the series $`\sum_{k \ge 0} z^k / (q; q)_k` converges
absolutely. -/
theorem summable_norm_pow_div_qPochhammer {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun k : ℕ ↦ ‖z ^ k / qPochhammer q q k‖ := by
  simpa [norm_pow] using summable_pow_div_norm_qPochhammer hq (norm_nonneg z) hz

/-- The series $`G(z) = \sum_{k \ge 0} z^k / (q; q)_k` satisfies the q-difference equation
$`(1 - z) G(z) = G(z q)` of $`1 / (z; q)_\infty`. -/
private theorem one_sub_mul_tsum_pow_div_qPochhammer {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * ∑' k : ℕ, z ^ k / qPochhammer q q k = ∑' k : ℕ, (z * q) ^ k / qPochhammer q q k := by
  have hs := (summable_norm_pow_div_qPochhammer hq hz).of_norm
  refine ((hasSum_nat_add_iff' 1).mp ?_).tsum_eq.symm
  convert ((hasSum_nat_add_iff' 1).mpr hs.hasSum).sub (hs.hasSum.mul_left z) using 1
  · funext k
    have hD := qPochhammer_ne_zero_of_norm_lt_one hq hq.le k
    have h₁ : 1 - q ^ (k + 1) ≠ 0 := one_sub_pow_ne_zero hq k.succ_ne_zero
    rw [qPochhammer_succ, ← pow_succ']
    field_simp
    ring
  · simp
    ring

/-- *Euler's expansion* of the reciprocal of the infinite q-Pochhammer product: for $`\|q\| < 1` and
$`\|z\| < 1`, $`1 / (z; q)_\infty = 1 / \prod_{n \ge 0} (1 - z q^n) = \sum_{k \ge 0} z^k / (q; q)_k`
(Gasper–Rahman, _Basic Hypergeometric Series_, (1.3.15)). -/
theorem hasSum_inv_tprod_one_sub_mul_pow {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ z ^ k / qPochhammer q q k) (∏' n : ℕ, (1 - z * q ^ n))⁻¹ := by
  set g : 𝕜 → 𝕜 := fun z ↦ ∑' k : ℕ, z ^ k / qPochhammer q q k
  -- `g` is continuous at `0`, where it takes the value `1`.
  have hcont : ContinuousAt g 0 := by
    refine (continuousOn_tsum (u := fun k ↦ (1 / 2 : ℝ) ^ k / ‖qPochhammer q q k‖)
      (s := Metric.closedBall 0 (1 / 2)) (fun k ↦ by fun_prop)
      (summable_pow_div_norm_qPochhammer hq (by norm_num) (by norm_num))
      fun k x hx ↦ ?_).continuousAt (Metric.closedBall_mem_nhds 0 (by norm_num))
    rw [mem_closedBall_zero_iff] at hx
    rw [norm_div, norm_pow]
    gcongr
  have hg0 : g 0 = 1 := by
    simp only [g]
    rw [tsum_eq_single 0 fun k hk ↦ by simp [hk]]
    simp
  have hgq {z : 𝕜} (hz : ‖z‖ < 1) : (1 - z) * g z = g (z * q) := by
    simp only [g]
    exact one_sub_mul_tsum_pow_div_qPochhammer hq hz
  -- Iterating, `g z (z; q)_N = g (z q^N) → 1`.
  have hiter : ∀ N z, ‖z‖ < 1 → g z * qPochhammer z q N = g (z * q ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro z hz
      have hzq : ‖z * q‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg z) hq.le).trans_lt hz
      rw [qPochhammer_succ', ← mul_assoc, mul_comm (g z), hgq hz, ih (z * q) hzq, pow_succ',
        mul_assoc]
  have hlim : Tendsto (fun N ↦ g z * qPochhammer z q N) atTop (𝓝 (g 0)) := by
    refine (tendsto_congr fun N ↦ (hiter N z hz).symm).mp (hcont.tendsto.comp ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul z
  have h := tendsto_nhds_unique (tendsto_qPochhammer_atTop hq z |>.const_mul (g z)) hlim
  rw [hg0] at h
  rw [← eq_inv_of_mul_eq_one_left h]
  exact (summable_norm_pow_div_qPochhammer hq hz).of_norm.hasSum

end EulerExpansions

/-- The theta product times the Euler function, $`\theta_q(w) \prod_{n \ge 1} (1 - q^n)`, as the
unconditionally convergent product
$`\prod_{n \ge 0} (1 - q^{n+1}) (1 - w q^n) (1 - q^{n+1} w^{-1})`, for $`\|q\| < 1`. -/
theorem hasProd_qTheta_mul_tprod_one_sub_pow {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    HasProd (fun n : ℕ ↦ (1 - q ^ (n + 1)) * ((1 - w * q ^ n) * (1 - q ^ (n + 1) * w⁻¹)))
      (qTheta q w * ∏' n : ℕ, (1 - q ^ (n + 1))) := by
  have h₁ : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
    simpa using multipliable_one_sub_pow_mul hq 1
  have h₂ := multipliable_one_sub_mul_pow hq w
  have h₃ := multipliable_one_sub_pow_mul hq w⁻¹
  -- split off the factor `1 - w` of `∏_{n ≥ 0} (1 - w qⁿ)`
  have h₂' : ∏' n : ℕ, (1 - w * q ^ n) = (1 - w) * ∏' n : ℕ, (1 - q ^ (n + 1) * w) := by
    rw [tprod_eq_zero_mul' ((multipliable_one_sub_pow_mul hq w).congr fun n ↦ by ring), pow_zero,
      mul_one]
    exact congrArg _ (tprod_congr fun n ↦ by ring)
  have hval : qTheta q w * ∏' n : ℕ, (1 - q ^ (n + 1)) = (∏' n : ℕ, (1 - q ^ (n + 1))) *
      ((∏' n : ℕ, (1 - w * q ^ n)) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)) := by
    rw [qTheta_eq_mul_tprod_mul_tprod hq, h₂']
    ring
  rw [hval]
  exact h₁.hasProd.mul (h₂.hasProd.mul h₃.hasProd)

end NormedField

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

open Asymptotics Filter in
/-- Near $`s = 0` the odd product is $`\prod_{n \ge 0} (1 - s^{2n+1}) = 1 - s + O(s^2)`: it has
derivative $`-1` at $`0`. -/
theorem hasDerivAt_tprod_one_sub_pow_odd :
    HasDerivAt (fun s : 𝕜 ↦ ∏' n : ℕ, (1 - s ^ (2 * n + 1))) (-1) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun s : 𝕜 ↦ s ^ 2) ?_ (isLittleO_pow_id one_lt_two)
  refine IsBigO.of_bound 4 ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) one_half_pos] with s hs
  rw [Metric.mem_closedBall, dist_zero_right] at hs
  have hs1 : ‖s‖ < 1 := hs.trans_lt one_half_lt_one
  have hs2 : ‖s‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg s) hs1 two_ne_zero
  -- Split off the factor `1 - s`; the remaining product is `1 + O(s³)`.
  have hsum : Summable fun n : ℕ ↦ ‖-s ^ (2 * n + 3)‖ := by
    refine ((summable_geometric_of_lt_one (by positivity) hs2).mul_left (‖s‖ ^ 3)).congr
      fun n ↦ ?_
    rw [norm_neg, norm_pow, pow_add, pow_mul]
    ring
  have htsum : ∑' n : ℕ, ‖-s ^ (2 * n + 3)‖ ≤ 2 * ‖s‖ ^ 3 := by
    have h : ∑' n : ℕ, ‖-s ^ (2 * n + 3)‖ = ‖s‖ ^ 3 * (1 - ‖s‖ ^ 2)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (by positivity) hs2, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [norm_neg, norm_pow, pow_add, pow_mul]; ring
    rw [h, mul_comm 2]
    gcongr
    rw [inv_le_comm₀ (by linarith) two_pos]
    nlinarith [norm_nonneg s]
  have hR : ‖∏' n : ℕ, (1 + -s ^ (2 * n + 3)) - 1‖ ≤ 4 * ‖s‖ ^ 3 := by
    have hx : |∑' n : ℕ, ‖-s ^ (2 * n + 3)‖| ≤ 1 := by
      rw [abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
      nlinarith [pow_le_pow_left₀ (norm_nonneg s) hs 3]
    refine (norm_tprod_one_add_sub_one_le hsum).trans ?_
    have := Real.abs_exp_sub_one_le hx
    rw [abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at this
    linarith [le_abs_self (Real.exp (∑' n : ℕ, ‖-s ^ (2 * n + 3)‖) - 1)]
  have hsplit : ∏' n : ℕ, (1 - s ^ (2 * n + 1)) =
      (1 - s) * ∏' n : ℕ, (1 + -s ^ (2 * n + 3)) := by
    rw [tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 - s ^ (2 * n + 1))
      (by simpa [sub_eq_add_neg, mul_add, add_assoc] using
        multipliable_one_add_of_summable hsum)]
    simp [sub_eq_add_neg, mul_add, add_assoc]
  have h0 : ∏' n : ℕ, (1 - (0 : 𝕜) ^ (2 * n + 1)) = 1 := by simp
  simp only [zero_add, h0, hsplit, smul_eq_mul, mul_neg, mul_one, sub_neg_eq_add]
  calc ‖(1 - s) * ∏' n : ℕ, (1 + -s ^ (2 * n + 3)) - 1 + s‖
      = ‖1 - s‖ * ‖∏' n : ℕ, (1 + -s ^ (2 * n + 3)) - 1‖ := by
        rw [← norm_mul]; congr 1; ring
    _ ≤ 2 * (4 * ‖s‖ ^ 3) := by
        gcongr
        exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    _ ≤ 4 * ‖s ^ 2‖ := by
        rw [norm_pow]
        nlinarith [mul_le_mul_of_nonneg_left hs (pow_nonneg (norm_nonneg s) 2)]

open Filter Topology in
/-- The odd difference quotient of a power $`P(s)^k` of the odd product
$`P(s) = \prod_{n \ge 0} (1 - s^{2n+1})` tends to $`-2k` at $`s = 0`:
$`(P(s)^k - P(-s)^k) / s \to -2k`, since $`P(s)^k = 1 - k s + O(s^2)`. -/
theorem tendsto_tprod_one_sub_pow_odd_pow_sub_neg_div (k : ℕ) :
    Tendsto (fun s : 𝕜 ↦ ((∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ k -
      (∏' n : ℕ, (1 - (-s) ^ (2 * n + 1))) ^ k) / s) (𝓝[≠] 0) (𝓝 (-(2 * k))) := by
  have hP : HasDerivAt (fun s : 𝕜 ↦ (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ k) (-k) 0 := by
    simpa using (hasDerivAt_tprod_one_sub_pow_odd (𝕜 := 𝕜)).fun_pow k
  have hPneg := (neg_zero (G := 𝕜) ▸ hP).comp (0 : 𝕜) (hasDerivAt_neg (0 : 𝕜))
  convert hP.tendsto_slope_zero.sub hPneg.tendsto_slope_zero using 2 with s
  · simp only [zero_add, Function.comp_apply, neg_zero, smul_eq_mul]
    ring
  · ring

end NontriviallyNormedField

open Filter Topology UpperHalfPlane in
/-- $`(\prod_{n \ge 0} (1 - q^{2n+1}))^k \to 1` at $`i\infty`, for $`q = e^{2\pi i \tau}`. -/
theorem tendsto_tprod_one_sub_qParam_pow_odd_pow (k : ℕ) :
    Tendsto (fun τ : ℍ ↦ (∏' n : ℕ, (1 - Function.Periodic.qParam 1 τ ^ (2 * n + 1))) ^ k)
      atImInfty (𝓝 1) := by
  simpa using ((hasDerivAt_tprod_one_sub_pow_odd (𝕜 := ℂ)).continuousAt.tendsto.comp
    (((Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds).comp
      tendsto_coe_atImInfty)).pow k

section LocallyUniform

variable {q w : ℂ → ℂ} {U : Set ℂ}

/-- For {lean}`a` and {lean}`q` continuous on an open set {lean}`U` with $`\|q\| < 1` on {lean}`U`,
the product $`(a(\tau); q(\tau))_\infty = \prod_{n \ge 0} (1 - a(\tau) q(\tau)^n)` converges locally
uniformly on {lean}`U`.
-/
theorem hasProdLocallyUniformlyOn_one_sub_mul_pow {a : ℂ → ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hq : ContinuousOn q U) (hq₁ : ∀ τ ∈ U, ‖q τ‖ < 1) :
    HasProdLocallyUniformlyOn (fun (n : ℕ) τ ↦ 1 - a τ * q τ ^ n)
      (fun τ ↦ ∏' n : ℕ, (1 - a τ * q τ ^ n)) U := by
  simp_rw [sub_eq_add_neg]
  refine hasProdLocallyUniformlyOn_of_forall_compact hU fun S hSU hS ↦ ?_
  obtain ⟨ρ, ⟨hρ₀, hρ₁⟩, hSρ⟩ := exists_pos_lt_subset_ball one_pos
    (hS.image_of_continuousOn (hq.mono hSU)).isClosed
    (Set.image_subset_iff.mpr fun τ hτ ↦ mem_ball_zero_iff.mpr (hq₁ τ (hSU hτ)))
  have hρ (τ : ℂ) (hτ : τ ∈ S) : ‖q τ‖ ≤ ρ :=
    (mem_ball_zero_iff.mp (hSρ (Set.mem_image_of_mem q hτ))).le
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (ha.mono hSU)
  refine ((summable_geometric_of_lt_one hρ₀.le hρ₁).mul_left M).hasProdUniformlyOn_nat_one_add
    hS (.of_forall fun n τ hτ ↦ ?_) fun n ↦ by
      have := hq.mono hSU
      have := ha.mono hSU
      fun_prop
  calc ‖-(a τ * q τ ^ n)‖
      = ‖a τ‖ * ‖q τ‖ ^ n := by simp [norm_pow]
    _ ≤ M * ρ ^ n :=
      mul_le_mul (hM τ hτ) (pow_le_pow_left₀ (norm_nonneg _) (hρ τ hτ) _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hM τ hτ))

/-- For {lean}`a` and {lean}`q` continuous on an open set {lean}`U` with $`\|q\| < 1` on {lean}`U`,
the finite q-Pochhammer products $`(a(\tau); q(\tau))_N` tend to $`(a(\tau); q(\tau))_\infty`
locally uniformly on {lean}`U`. -/
theorem tendstoLocallyUniformlyOn_qPochhammer {a : ℂ → ℂ} (hU : IsOpen U)
    (ha : ContinuousOn a U) (hq : ContinuousOn q U) (hq₁ : ∀ τ ∈ U, ‖q τ‖ < 1) :
    TendstoLocallyUniformlyOn (fun N τ ↦ qPochhammer (a τ) (q τ) N)
      (fun τ ↦ ∏' n : ℕ, (1 - a τ * q τ ^ n)) Filter.atTop U := by
  simpa only [qPochhammer_def] using
    (hasProdLocallyUniformlyOn_one_sub_mul_pow hU ha hq hq₁).tendstoLocallyUniformlyOn_finsetRange

/-- For {lean}`q` and {lean}`w` continuous on an open set {lean}`U` with $`\|q\| < 1` on {lean}`U`,
the product $`\prod_{n \ge 1} (1 - q(\tau)^n w(\tau))` converges locally uniformly on {lean}`U`. -/
theorem hasProdLocallyUniformlyOn_one_sub_pow_mul (hU : IsOpen U) (hq : ContinuousOn q U)
    (hq₁ : ∀ τ ∈ U, ‖q τ‖ < 1) (hw : ContinuousOn w U) :
    HasProdLocallyUniformlyOn (fun (n : ℕ) τ ↦ 1 - q τ ^ (n + 1) * w τ)
      (fun τ ↦ ∏' n : ℕ, (1 - q τ ^ (n + 1) * w τ)) U := by
  have h (n : ℕ) (τ : ℂ) : q τ ^ (n + 1) * w τ = q τ * w τ * q τ ^ n := by ring
  simp_rw [h]
  exact hasProdLocallyUniformlyOn_one_sub_mul_pow (a := fun τ ↦ q τ * w τ) hU (hq.mul hw) hq hq₁

/-- For {lean}`a` and {lean}`q` holomorphic on an open set {lean}`U` with $`\|q\| < 1` on {lean}`U`,
the infinite q-Pochhammer product
$`(a(\tau); q(\tau))_\infty = \prod_{n \ge 0} (1 - a(\tau) q(\tau)^n)` is holomorphic on {lean}`U`.
-/
theorem differentiableOn_tprod_one_sub_mul_pow {a : ℂ → ℂ} (hU : IsOpen U)
    (ha : DifferentiableOn ℂ a U) (hq : DifferentiableOn ℂ q U) (hq₁ : ∀ τ ∈ U, ‖q τ‖ < 1) :
    DifferentiableOn ℂ (fun τ ↦ ∏' n : ℕ, (1 - a τ * q τ ^ n)) U :=
  (tendstoLocallyUniformlyOn_qPochhammer hU ha.continuousOn hq.continuousOn
    hq₁).differentiableOn (.of_forall fun N ↦ by
      simpa only [qPochhammer_def, Finset.prod_fn] using
        DifferentiableOn.finsetProd fun _ _ ↦ by fun_prop) hU

/-- For {lean}`q` and {lean}`w` holomorphic on an open set {lean}`U` with $`\|q\| < 1` on {lean}`U`,
the product $`\prod_{n \ge 1} (1 - q(\tau)^n w(\tau))` is holomorphic on {lean}`U`. -/
theorem differentiableOn_tprod_one_sub_pow_mul (hU : IsOpen U) (hq : DifferentiableOn ℂ q U)
    (hq₁ : ∀ τ ∈ U, ‖q τ‖ < 1) (hw : DifferentiableOn ℂ w U) :
    DifferentiableOn ℂ (fun τ ↦ ∏' n : ℕ, (1 - q τ ^ (n + 1) * w τ)) U := by
  have h (n : ℕ) (τ : ℂ) : q τ ^ (n + 1) * w τ = q τ * w τ * q τ ^ n := by ring
  simp_rw [h]
  exact differentiableOn_tprod_one_sub_mul_pow (a := fun τ ↦ q τ * w τ) hU (hq.mul hw) hq hq₁

end LocallyUniform

section Holomorphic

variable {q : ℂ}

/-- The product of the two half products of $`\theta_q(w)` is holomorphic on
$`\mathbb{C} \setminus \{0\}`. -/
private theorem differentiableOn_tprod_mul_tprod (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (fun w : ℂ ↦
      (∏' n : ℕ, (1 - q ^ (n + 1) * w)) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)) {0}ᶜ :=
  (differentiableOn_tprod_one_sub_pow_mul (q := fun _ ↦ q) isOpen_compl_singleton
    (differentiableOn_const q) (fun _ _ ↦ hq) differentiableOn_id).mul
    (differentiableOn_tprod_one_sub_pow_mul (q := fun _ ↦ q) isOpen_compl_singleton
      (differentiableOn_const q) (fun _ _ ↦ hq) (differentiableOn_inv.mono fun _ h ↦ h))

/-- For $`\|q\| < 1` the theta product $`w \mapsto \theta_q(w)` is holomorphic on
$`\mathbb{C} \setminus \{0\}`. -/
theorem differentiableOn_qTheta (hq : ‖q‖ < 1) : DifferentiableOn ℂ (qTheta q) {0}ᶜ := by
  rw [show qTheta q = _ from funext (qTheta_eq_mul_tprod_mul_tprod hq)]
  exact (differentiableOn_const 1 |>.sub differentiableOn_id).mul
    (differentiableOn_tprod_mul_tprod hq)

/-- For $`\|q\| < 1` the theta product has a simple zero at $`w = 1`: its derivative there is
$`-(\prod_{n \ge 1} (1 - q^n))^2`. -/
theorem hasDerivAt_qTheta_one (hq : ‖q‖ < 1) :
    HasDerivAt (qTheta q) (-(∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) 1 := by
  have h := ((hasDerivAt_id (1 : ℂ)).const_sub 1).mul
    (((differentiableOn_tprod_mul_tprod hq).differentiableAt
      (isOpen_compl_singleton.mem_nhds one_ne_zero)).hasDerivAt)
  rw [show qTheta q = _ from funext (qTheta_eq_mul_tprod_mul_tprod hq)]
  convert h using 1
  · funext w
    simp
  · simp [sq]

open Complex in
open scoped Real in
/-- For $`\|q\| < 1`, $`z \mapsto \theta_q(e^{2\pi i z})` is an entire function. -/
theorem differentiable_qTheta_exp (hq : ‖q‖ < 1) :
    Differentiable ℂ fun z : ℂ ↦ qTheta q (cexp (2 * π * I * z)) := fun z ↦
  ((differentiableOn_qTheta hq).differentiableAt
    (isOpen_compl_singleton.mem_nhds (exp_ne_zero _))).comp (f := fun z ↦ cexp (2 * π * I * z)) z
    (by fun_prop)

open Complex in
open scoped Real in
/-- For $`\|q\| < 1` the derivative of $`z \mapsto \theta_q(e^{2\pi i z})` at $`z = 0` is
$`-2\pi i (\prod_{n \ge 1} (1 - q^n))^2`. -/
theorem hasDerivAt_qTheta_exp_zero (hq : ‖q‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ qTheta q (cexp (2 * π * I * z)))
      (-(2 * π * I) * (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 2) 0 := by
  have h := (hasDerivAt_qTheta_one hq).comp_of_eq (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).const_mul (2 * π * I)).cexp (by simp)
  convert h using 1
  · funext z
    simp
  · simp only [id, mul_zero, Complex.exp_zero, mul_one]
    ring

end Holomorphic

end TauCeti
