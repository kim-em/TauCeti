/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The lower incomplete gamma function

For a positive shape parameter $`s` this file introduces

* {forward_lean (ns := TauCeti)}`TauCeti.lowerIncompleteGamma s x = ∫ t in 0..x, t ^ (s - 1) * Real.exp (-t)`,
  the truncation of Euler's integral at $`x`, extended by $`0` for $`x \le 0` and for $`s \le 0`;
  and
* {forward_lean (ns := TauCeti.Real)}`TauCeti.regularizedGamma s x = lowerIncompleteGamma s x / Real.Gamma s`,
  its normalization, again extended by $`0` for $`s \le 0`.

Classically these are $`\gamma(s, x)` and $`P(s, x)`. The regularized function is the cumulative
distribution function of a Gamma law, which is where this file is headed; the two totalizations
above make that cdf agree with the clamping conventions a cdf needs, below the support and outside
the parameter range.

## Main definitions

* {forward}`TauCeti.lowerIncompleteGamma` — the lower incomplete gamma function $`\gamma(s, x)`;
* {forward}`TauCeti.regularizedGamma` — the regularized lower incomplete gamma function $`P(s, x)`.

## Main results

* {forward}`TauCeti.lowerIncompleteGamma_eq_integral` and {forward}`TauCeti.regularizedGamma_eq_div`
  — the characteristic descriptions replacing the clamped definitions;
* {forward}`TauCeti.intervalIntegrable_rpow_mul_exp_neg` — convergence of Euler's integrand on an
  interval, including at the singularity $`0` for $`s < 1`;
* {forward}`TauCeti.continuous_lowerIncompleteGamma`, {forward}`TauCeti.continuous_regularizedGamma`
  — continuity on all of $`\mathbb{R}`, in particular at $`x = 0`, where for $`s < 1` the integrand
  blows up;
* {forward}`TauCeti.lowerIncompleteGamma_monotone`, {forward}`TauCeti.regularizedGamma_monotone` —
  monotonicity, and {forward}`TauCeti.lowerIncompleteGamma_nonneg`,
  {forward}`TauCeti.regularizedGamma_nonneg`, {forward}`TauCeti.regularizedGamma_le_one` — the
  range;
* {forward}`TauCeti.hasDerivAt_lowerIncompleteGamma`, {forward}`TauCeti.hasDerivAt_regularizedGamma`
  and the companion {name}`deriv` lemmas — differentiability, for $`0 < x` only;
* {forward}`TauCeti.lowerIncompleteGamma_add_one` and {forward}`TauCeti.regularizedGamma_add_one` —
  the recurrence $`\gamma(s + 1, x) = s \cdot \gamma(s, x) - x^s \cdot \exp (-x)` and its
  regularized form $`P(s + 1, x) = P(s, x) - x^s \cdot \exp (-x) / \Gamma(s + 1)`, both for $`0 < s`
  and $`0 \le x`;
* {forward}`TauCeti.tendsto_lowerIncompleteGamma_atTop`,
  {forward}`TauCeti.tendsto_regularizedGamma_atTop` — the limits {forward_lean}`Real.Gamma s` and
  $`1` as $`x \to \infty`, with the resulting bounds
  {forward}`TauCeti.lowerIncompleteGamma_le_Gamma` and {forward}`TauCeti.regularizedGamma_le_one`;
* {forward}`TauCeti.regularizedGamma_one` — $`P(1, x) = 1 - e^{-x}` for $`0 \le x`, the exponential
  cdf;
* {forward}`TauCeti.regularizedGamma_natCast` — the Erlang form
  $`P(n, x) = 1 - \exp(-x) \sum_{j < n} x^j / j!` at a positive integer shape $`n`, for $`0 \le x`;
* {forward}`TauCeti.integral_pow_mul_exp_neg` — its unregularized form
  $`\int_0^x t^n e^{-t}\,dt = n! \left(1 - \exp(-x) \sum_{k \le n} x^k / k!\right)`, with the bound
  {forward}`TauCeti.exp_neg_mul_sum_pow_div_factorial_le_one` on the exponential partial sums;
* {forward}`TauCeti.Real.erf_eq_regularizedGamma_half_sq` — the error function is the regularized
  incomplete gamma function of shape $`1 / 2` after squaring, on the nonnegative half-line;
* {forward}`TauCeti.strictMonoOn_regularizedGamma`, {forward}`TauCeti.regularizedGamma_pos_iff`,
  {forward}`TauCeti.regularizedGamma_lt_one` — strict monotonicity on $`[0, \infty)` and the exact
  range;
* {forward}`TauCeti.measurable_lowerIncompleteGamma`, {forward}`TauCeti.measurable_regularizedGamma`
  — joint measurability in the shape parameter and the argument.

## Implementation

The guard $`0 < s` in the definition of
{forward (full := TauCeti.regularizedGamma)}`regularizedGamma` mirrors the one built into
{forward}`TauCeti.lowerIncompleteGamma`. It changes no value: $`\gamma(s, x)` already vanishes for
$`s \le 0`, so dividing unconditionally would give the same function, and
{forward}`TauCeti.regularizedGamma_eq_div` accordingly needs no hypothesis on $`s`.

The limit at infinity is Mathlib's {name}`Real.GammaIntegral_convergent` together with
{name}`Real.Gamma_eq_integral`, which state Euler's integrand as $`\exp (-t) \cdot t^{s - 1}`; this
file uses the opposite factor order throughout, so both are applied up to {name}`mul_comm` at their
point of use.

The recurrence is obtained from Mathlib's {name}`Complex.partialGamma_add_one`, whose proof performs
the integration by parts on {forward_lean}`Set.Ioo 0 x` — the endpoint $`0` has to be avoided
because $`t^s` is not differentiable there for $`s < 1`. The bridge is
{forward}`TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma`, which identifies $`\gamma(s, x)`
with {forward_lean}`Complex.partialGamma s x` for real $`s`.

## References

* _NIST Digital Library of Mathematical Functions_, [ch. 8](https://dlmf.nist.gov/8),
  especially [§8.2](https://dlmf.nist.gov/8.2) for incomplete gamma functions and
  [Eq. 8.4.1](https://dlmf.nist.gov/8.4.E1) for their relation with the error function.
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Interval Topology

namespace TauCeti

variable {s x : ℝ}

/-! ### Convergence of the truncated Euler integral -/

/-- Euler's integrand $`t^p \cdot \exp (-t)` is interval integrable, for $`-1 < p`.

This composes Mathlib's {name}`intervalIntegral.intervalIntegrable_rpow'`, which carries the
singularity at $`0` for $`p < 0`, with the continuous factor. The shape parameter $`s` of
{forward}`TauCeti.lowerIncompleteGamma` enters as $`p = s - 1`. -/
theorem intervalIntegrable_rpow_mul_exp_neg {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ p * Real.exp (-t)) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' hp).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

/-! ### The definitions -/

/-- The lower incomplete gamma function $`\gamma(s, x) = \int_0^x t^{s - 1} \exp(-t)\,dt`.

It is $`0` for $`x \le 0`, where the truncated integral is empty, and $`0` for $`s \le 0`, where
Euler's integral diverges at the origin. -/
def lowerIncompleteGamma (s x : ℝ) : ℝ :=
  if 0 < s then ∫ t in (0 : ℝ)..max x 0, t ^ (s - 1) * Real.exp (-t) else 0

/-- The regularized lower incomplete gamma function $`P(s, x) = \gamma(s, x) / \Gamma(s)`, extended
by $`0` outside the valid range $`0 < s` of the shape parameter. -/
def regularizedGamma (s x : ℝ) : ℝ :=
  if 0 < s then lowerIncompleteGamma s x / Real.Gamma s else 0

/-- Outside the valid range of the shape parameter, $`\gamma(s, x)` is $`0`. -/
@[simp]
theorem lowerIncompleteGamma_eq_zero_of_nonpos_left (hs : s ≤ 0) (x : ℝ) :
    lowerIncompleteGamma s x = 0 :=
  ite_eq_right (not_lt.2 hs)

/-- Euler's integrand $`t^p \cdot \exp (-t)` is not interval integrable at the origin, for
$`p \le -1` and $`0 < x`; this is the converse of
{name}`TauCeti.intervalIntegrable_rpow_mul_exp_neg`. -/
theorem not_intervalIntegrable_rpow_mul_exp_neg {p : ℝ} (hp : p ≤ -1) (hx : 0 < x) :
    ¬ IntervalIntegrable (fun t : ℝ => t ^ p * Real.exp (-t)) volume 0 x := by
  intro h
  have h' := h.mul_continuousOn (g := Real.exp) Real.continuous_exp.continuousOn
  have hint : IntegrableOn (fun t : ℝ => t ^ p) (Ioo 0 x) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1
      (h'.congr ?_)).mono_set Ioo_subset_Ioc_self
    intro t _
    simp [mul_assoc, ← Real.exp_add]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hx] at hint
  linarith

/-- For $`0 \le x`, $`\gamma(s, x)` is the truncated Euler integral. For $`s \le 0` both sides are
$`0`: for $`0 < x` the integral is the junk value of a non-integrable function, and for $`x = 0` it
is an integral over a null interval. -/
theorem lowerIncompleteGamma_eq_integral (hx : 0 ≤ x) :
    lowerIncompleteGamma s x = ∫ t in (0 : ℝ)..x, t ^ (s - 1) * Real.exp (-t) := by
  by_cases hs : 0 < s
  · rw [lowerIncompleteGamma, ite_eq_left hs, max_eq_left hx]
  · rw [lowerIncompleteGamma_eq_zero_of_nonpos_left (not_lt.1 hs)]
    rcases hx.eq_or_lt with rfl | hx
    · simp
    · exact (intervalIntegral.integral_undef
        (not_intervalIntegrable_rpow_mul_exp_neg (by linarith [not_lt.1 hs]) hx)).symm

/-- Below the support, $`\gamma(s, x)` is $`0`. -/
@[simp]
theorem lowerIncompleteGamma_eq_zero_of_nonpos_right (s : ℝ) (hx : x ≤ 0) :
    lowerIncompleteGamma s x = 0 := by
  rw [lowerIncompleteGamma, max_eq_right hx]
  simp

/-- Outside the valid range of the shape parameter, $`P(s, x)` is $`0`. -/
@[simp]
theorem regularizedGamma_eq_zero_of_nonpos_left (hs : s ≤ 0) (x : ℝ) : regularizedGamma s x = 0 :=
  ite_eq_right (not_lt.2 hs)

/-- $`P(s, x)` is $`\gamma(s, x)` normalized by $`\Gamma(s)`.

No hypothesis on the shape parameter is needed: for $`s \le 0` both sides are $`0`, since
$`\gamma(s, \cdot)` is. -/
theorem regularizedGamma_eq_div (s x : ℝ) :
    regularizedGamma s x = lowerIncompleteGamma s x / Real.Gamma s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [regularizedGamma_eq_zero_of_nonpos_left hs, lowerIncompleteGamma_eq_zero_of_nonpos_left hs,
      zero_div]
  · rw [regularizedGamma, ite_eq_left hs]

/-- Below the support, $`P(s, x)` is $`0`. -/
@[simp]
theorem regularizedGamma_eq_zero_of_nonpos_right (s : ℝ) (hx : x ≤ 0) :
    regularizedGamma s x = 0 := by
  rw [regularizedGamma_eq_div, lowerIncompleteGamma_eq_zero_of_nonpos_right s hx, zero_div]

/-- $`\gamma(s, \cdot)` is the truncated Euler integral read at {forward_lean}`max x 0`.

This is the form in which the global regularity statements below are proved: the clamping is a
continuous reparametrization, and the primitive itself is only well behaved on $`[0, \infty)`. -/
private theorem lowerIncompleteGamma_eq_comp (hs : 0 < s) :
    lowerIncompleteGamma s =
      (fun y : ℝ => ∫ t in (0 : ℝ)..y, t ^ (s - 1) * Real.exp (-t)) ∘ fun x : ℝ => max x 0 := by
  funext y
  rw [Function.comp_apply, lowerIncompleteGamma, ite_eq_left hs]

/-! ### Positivity, monotonicity and regularity -/

/-- $`\gamma(s, x)` is nonnegative, for every parameter value. -/
theorem lowerIncompleteGamma_nonneg (s x : ℝ) : 0 ≤ lowerIncompleteGamma s x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [lowerIncompleteGamma_eq_zero_of_nonpos_right _ hx]
  · rw [lowerIncompleteGamma_eq_integral hx.le]
    exact intervalIntegral.integral_nonneg hx.le fun t ht =>
      mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le

/-- $`P(s, x)` is nonnegative, for every parameter value. -/
theorem regularizedGamma_nonneg (s x : ℝ) : 0 ≤ regularizedGamma s x := by
  rcases le_or_gt s 0 with hs | hs
  · rw [regularizedGamma_eq_zero_of_nonpos_left hs]
  · rw [regularizedGamma_eq_div]
    exact div_nonneg (lowerIncompleteGamma_nonneg s x) (Real.Gamma_nonneg_of_nonneg hs.le)

/-- $`\gamma(s, \cdot)` is monotone: it accumulates a nonnegative integrand. -/
theorem lowerIncompleteGamma_monotone (s : ℝ) : Monotone (lowerIncompleteGamma s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [funext (lowerIncompleteGamma_eq_zero_of_nonpos_left hs)]
    exact monotone_const
  intro u v huv
  rcases le_or_gt v 0 with hv | hv
  · rw [lowerIncompleteGamma_eq_zero_of_nonpos_right _ (huv.trans hv),
      lowerIncompleteGamma_eq_zero_of_nonpos_right _ hv]
  rcases le_or_gt u 0 with hu | hu
  · rw [lowerIncompleteGamma_eq_zero_of_nonpos_right _ hu]
    exact lowerIncompleteGamma_nonneg _ _
  · rw [lowerIncompleteGamma_eq_integral hu.le, lowerIncompleteGamma_eq_integral hv.le]
    refine intervalIntegral.integral_mono_interval le_rfl hu.le huv ?_
      (intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < s - 1) 0 v)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le

/-- $`P(s, \cdot)` is monotone. For $`0 < s`, this together with
{name}`TauCeti.regularizedGamma_nonneg`, {forward}`TauCeti.regularizedGamma_le_one`,
{name}`TauCeti.regularizedGamma_eq_zero_of_nonpos_right`,
{forward}`TauCeti.continuous_regularizedGamma` and {forward}`TauCeti.tendsto_regularizedGamma_atTop`
is everything a cumulative distribution function must satisfy. -/
theorem regularizedGamma_monotone (s : ℝ) : Monotone (regularizedGamma s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [funext (regularizedGamma_eq_zero_of_nonpos_left hs)]
    exact monotone_const
  intro u v huv
  rw [regularizedGamma_eq_div, regularizedGamma_eq_div]
  gcongr
  exact lowerIncompleteGamma_monotone s huv

/-- $`\gamma(s, \cdot)` is continuous on all of $`\mathbb{R}`.

For $`s < 1` this includes the point $`x = 0`, where the integrand is unbounded; the integral is
nevertheless convergent there, by {name}`TauCeti.intervalIntegrable_rpow_mul_exp_neg`. -/
@[fun_prop]
theorem continuous_lowerIncompleteGamma (s : ℝ) : Continuous (lowerIncompleteGamma s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [funext (lowerIncompleteGamma_eq_zero_of_nonpos_left hs)]
    exact continuous_const
  rw [lowerIncompleteGamma_eq_comp hs]
  exact (intervalIntegral.continuous_primitive
    (intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < s - 1)) 0).comp
      (continuous_id.max continuous_const)

/-- $`P(s, \cdot)` is continuous on all of $`\mathbb{R}`. -/
@[fun_prop]
theorem continuous_regularizedGamma (s : ℝ) : Continuous (regularizedGamma s) := by
  rw [funext fun x => regularizedGamma_eq_div s x]
  exact (continuous_lowerIncompleteGamma s).div_const _

/-- $`\gamma(s, \cdot)` is differentiable at every positive {lean}`x`, with the expected derivative.

The hypothesis $`0 < x` cannot be weakened to $`0 \le x`: among the positive shapes this theorem is
stated for, differentiability at $`0` holds exactly for $`1 < s`. For $`s < 1` the integrand is
unbounded at $`0`, and at $`s = 1` the clamped function is
{lean}`fun x : ℝ ↦ 1 - Real.exp (-max x 0)`, whose one-sided derivatives at $`0` are $`0` and $`1`.
(For $`s \le 0` the function is identically $`0`, hence trivially differentiable everywhere.) -/
theorem hasDerivAt_lowerIncompleteGamma (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (lowerIncompleteGamma s) (x ^ (s - 1) * Real.exp (-x)) x := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) (Ioi 0) := fun t ht =>
    ((Real.continuousAt_rpow_const t (s - 1) (Or.inl (ne_of_gt ht))).mul
      (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
  have hderiv : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, t ^ (s - 1) * Real.exp (-t))
      (x ^ (s - 1) * Real.exp (-x)) x :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < s - 1) 0 x)
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      ((Real.continuousAt_rpow_const x (s - 1) (Or.inl (ne_of_gt hx))).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [lowerIncompleteGamma_eq_integral hy.le]

/-- The derivative of $`\gamma(s, \cdot)` at a positive point is the integrand. -/
theorem deriv_lowerIncompleteGamma (hs : 0 < s) (hx : 0 < x) :
    deriv (lowerIncompleteGamma s) x = x ^ (s - 1) * Real.exp (-x) :=
  (hasDerivAt_lowerIncompleteGamma hs hx).deriv

/-- $`P(s, \cdot)` is differentiable at every positive {lean}`x`, with the expected derivative. As
for {name}`TauCeti.hasDerivAt_lowerIncompleteGamma`, the hypothesis $`0 < x` is needed at every
shape $`0 < s \le 1`. -/
theorem hasDerivAt_regularizedGamma (hs : 0 < s) (hx : 0 < x) :
    HasDerivAt (regularizedGamma s) (x ^ (s - 1) * Real.exp (-x) / Real.Gamma s) x := by
  rw [funext fun y => regularizedGamma_eq_div s y]
  exact (hasDerivAt_lowerIncompleteGamma hs hx).div_const _

/-- The derivative of $`P(s, \cdot)` at a positive point is the normalized integrand. -/
theorem deriv_regularizedGamma (hs : 0 < s) (hx : 0 < x) :
    deriv (regularizedGamma s) x = x ^ (s - 1) * Real.exp (-x) / Real.Gamma s :=
  (hasDerivAt_regularizedGamma hs hx).deriv

/-! ### The recurrence in the shape parameter -/

/-- For real {lean}`s` and $`0 \le x`, $`\gamma(s, x)` is Mathlib's {name}`Complex.partialGamma` at
$`(s : \mathbb{C})`. For $`s \le 0` both sides are $`0`, as in
{name}`TauCeti.lowerIncompleteGamma_eq_integral`: the integral is the junk value of a non-integrable
function for $`0 < x`, and an integral over a null interval for $`x = 0`.

The complex partial gamma function carries the integration by parts behind
{forward}`TauCeti.lowerIncompleteGamma_add_one`, so this identification is what lets that recurrence
be imported rather than reproved. -/
theorem ofReal_lowerIncompleteGamma_eq_partialGamma (hx : 0 ≤ x) :
    ((lowerIncompleteGamma s x : ℝ) : ℂ) = Complex.partialGamma (s : ℂ) x := by
  rw [lowerIncompleteGamma_eq_integral hx, Complex.partialGamma,
    ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := (Set.uIcc_of_le hx ▸ ht : t ∈ Icc (0 : ℝ) x).1
  have hcast : ((t ^ (s - 1) : ℝ) : ℂ) = (t : ℂ) ^ ((s : ℂ) - 1) := by
    rw [Complex.ofReal_cpow ht0]
    push_cast
    ring_nf
  rw [Complex.ofReal_mul, hcast]
  ring

/-- The recurrence $`\gamma(s + 1, x) = s \cdot \gamma(s, x) - x^s \cdot \exp (-x)`, for $`0 < s`
and $`0 \le x`. -/
theorem lowerIncompleteGamma_add_one (hs : 0 < s) (hx : 0 ≤ x) :
    lowerIncompleteGamma (s + 1) x = s * lowerIncompleteGamma s x - x ^ s * Real.exp (-x) := by
  have key := Complex.partialGamma_add_one (s := (s : ℂ)) (by simpa using hs) hx
  -- `Complex.partialGamma_add_one` shifts the shape inside `ℂ`, as `(s : ℂ) + 1`, whereas
  -- `TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma` only matches a shape of the form
  -- `((· : ℝ) : ℂ)`; so the cast is pulled outwards first, and likewise for the products, the
  -- difference and the power `(x : ℂ) ^ (s : ℂ)` on the right-hand side.
  have hshift : (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) := by rw [Complex.ofReal_add, Complex.ofReal_one]
  rw [hshift,
    ← ofReal_lowerIncompleteGamma_eq_partialGamma hx,
    ← ofReal_lowerIncompleteGamma_eq_partialGamma hx, ← Complex.ofReal_cpow hx s,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_inj] at key
  rw [key]
  ring

/-- The regularized form of the recurrence,
$`P(s + 1, x) = P(s, x) - x^s \cdot \exp (-x) / \Gamma(s + 1)`, for $`0 < s` and $`0 \le x`. The
factor {lean}`s` of {name}`TauCeti.lowerIncompleteGamma_add_one` is absorbed by
{name}`Real.Gamma_add_one`. -/
theorem regularizedGamma_add_one (hs : 0 < s) (hx : 0 ≤ x) :
    regularizedGamma (s + 1) x =
      regularizedGamma s x - x ^ s * Real.exp (-x) / Real.Gamma (s + 1) := by
  rw [regularizedGamma_eq_div, regularizedGamma_eq_div, lowerIncompleteGamma_add_one hs hx,
    Real.Gamma_add_one hs.ne', sub_div, mul_div_mul_left _ _ hs.ne']

/-! ### The limit at infinity -/

/-- For $`0 < s`, $`\gamma(s, x)` tends to the complete Euler integral {lean}`Real.Gamma s` as
$`x \to \infty`; it increases in $`x` by {name}`TauCeti.lowerIncompleteGamma_monotone`. -/
theorem tendsto_lowerIncompleteGamma_atTop (hs : 0 < s) :
    Tendsto (lowerIncompleteGamma s) atTop (𝓝 (Real.Gamma s)) := by
  have hmax : Tendsto (fun x : ℝ => max x 0) atTop atTop :=
    tendsto_atTop_mono (fun x => le_max_left x 0) tendsto_id
  -- Mathlib's `Real.GammaIntegral_convergent` and `Real.Gamma_eq_integral` write Euler's integrand
  -- as `exp (-t) * t ^ (s - 1)`; both are used here in this file's factor order.
  have hint : IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-t)) (Ioi 0) :=
    (Real.GammaIntegral_convergent hs).congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
  have hGamma : ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-t) = Real.Gamma s := by
    rw [Real.Gamma_eq_integral hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => mul_comm _ _
  rw [lowerIncompleteGamma_eq_comp hs, ← hGamma]
  exact (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).comp hmax

/-- A truncated Euler integral is at most the complete one. -/
theorem lowerIncompleteGamma_le_Gamma (hs : 0 < s) (x : ℝ) :
    lowerIncompleteGamma s x ≤ Real.Gamma s :=
  (lowerIncompleteGamma_monotone s).ge_of_tendsto (tendsto_lowerIncompleteGamma_atTop hs) x

/-- For $`0 < s`, $`P(s, x)` tends to $`1` as $`x \to \infty`: the limit at $`+\infty` of the
cumulative distribution function of the unit-rate gamma law of shape {lean}`s`. That $`P(s, \cdot)`
is this cumulative distribution function is
{name (scope := "TauCeti.Probability.Distributions.Gamma.Cdf")}`TauCeti.Probability.cdf_gammaMeasure_eq`;
monotonicity is {name}`TauCeti.regularizedGamma_monotone`. -/
theorem tendsto_regularizedGamma_atTop (hs : 0 < s) :
    Tendsto (regularizedGamma s) atTop (𝓝 1) := by
  rw [funext fun x => regularizedGamma_eq_div s x]
  have := (tendsto_lowerIncompleteGamma_atTop hs).div_const (Real.Gamma s)
  rwa [div_self (Real.Gamma_pos_of_pos hs).ne'] at this

/-- $`P(s, x)` is at most $`1`, for every parameter value. -/
theorem regularizedGamma_le_one (s x : ℝ) : regularizedGamma s x ≤ 1 := by
  rcases le_or_gt s 0 with hs | hs
  · rw [regularizedGamma_eq_zero_of_nonpos_left hs]
    exact zero_le_one
  · rw [regularizedGamma_eq_div]
    exact (div_le_one (Real.Gamma_pos_of_pos hs)).2 (lowerIncompleteGamma_le_Gamma hs x)

/-! ### The exponential case $`s = 1` -/

/-- $`\gamma(1, x) = 1 - \exp (-x)` for $`0 \le x`. -/
@[simp]
theorem lowerIncompleteGamma_one (hx : 0 ≤ x) :
    lowerIncompleteGamma 1 x = 1 - Real.exp (-x) := by
  rw [lowerIncompleteGamma_eq_integral hx]
  simp only [sub_self, Real.rpow_zero, one_mul]
  rw [intervalIntegral.integral_comp_neg fun t => Real.exp t, integral_exp]
  simp

/-- $`P(1, x) = 1 - \exp (-x)` for $`0 \le x`: the regularized lower incomplete gamma function at
shape $`1` is the cumulative distribution function of the standard exponential law. -/
@[simp]
theorem regularizedGamma_one (hx : 0 ≤ x) : regularizedGamma 1 x = 1 - Real.exp (-x) := by
  rw [regularizedGamma_eq_div, lowerIncompleteGamma_one hx, Real.Gamma_one, div_one]

/-- *The Erlang form.* For a positive integer shape {lean}`n` and $`0 \le x`,
$`P(n, x) = 1 - \exp(-x) \sum_{j < n} x^j / j!`: the regularized lower incomplete gamma function
at integer shape is the cumulative distribution function of an Erlang law. -/
theorem regularizedGamma_natCast {n : ℕ} (hn : n ≠ 0) (hx : 0 ≤ x) :
    regularizedGamma n x =
      1 - Real.exp (-x) * ∑ j ∈ Finset.range n, x ^ j / (j.factorial : ℝ) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn'
    · simp [regularizedGamma_one hx]
    rw [Nat.cast_succ, regularizedGamma_add_one (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn')) hx,
      ih hn', Real.rpow_natCast, Real.Gamma_nat_eq_factorial, Finset.sum_range_succ]
    ring

/-- $`\int_0^x t^n e^{-t}\,dt = n! \left(1 - e^{-x} \sum_{k \le n} x^k / k!\right)` for every real
{lean}`x`: for $`0 \le x` this is the lower incomplete gamma function $`\gamma(n + 1, x)` at a
natural shape, the unregularized form of {name}`TauCeti.regularizedGamma_natCast`. The proof is the
fundamental theorem of calculus, since $`-n! e^{-t} \sum_{k \le n} t^k / k!` is an antiderivative of
$`t^n e^{-t}`. -/
theorem integral_pow_mul_exp_neg (n : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, t ^ n * Real.exp (-t) =
      n.factorial *
        (1 - Real.exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)) := by
  have hderiv (m : ℕ) (t : ℝ) : HasDerivAt
      (fun s => -(m.factorial *
        (Real.exp (-s) * ∑ k ∈ Finset.range (m + 1), s ^ k / (k.factorial : ℝ))))
      (t ^ m * Real.exp (-t)) t := by
    have hexp := (hasDerivAt_neg t).exp
    induction m with
    | zero =>
      convert hexp.neg using 1
      · funext s
        simp
      · simp
    | succ m ih =>
      have key : (fun s => -((m + 1).factorial *
          (Real.exp (-s) * ∑ k ∈ Finset.range (m + 1 + 1), s ^ k / (k.factorial : ℝ)))) =
          fun s => ((m : ℝ) + 1) * -(m.factorial *
            (Real.exp (-s) * ∑ k ∈ Finset.range (m + 1), s ^ k / (k.factorial : ℝ))) -
            s ^ (m + 1) * Real.exp (-s) := by
        funext s
        rw [Finset.sum_range_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      rw [key]
      convert (ih.const_mul ((m : ℝ) + 1)).sub ((hasDerivAt_pow (m + 1) t).mul hexp) using 1
      push_cast
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv n t)
    ((by fun_prop : Continuous fun t : ℝ => t ^ n * Real.exp (-t)).intervalIntegrable _ _)]
  have h0 : ∑ k ∈ Finset.range (n + 1), (0 : ℝ) ^ k / (k.factorial : ℝ) = 1 := by
    simp [Finset.sum_range_succ']
  rw [neg_zero, Real.exp_zero, one_mul, h0]
  ring

/-- $`e^{-x} \sum_{k \le n} x^k / k! \le 1` for $`0 \le x`, from {name}`Real.sum_le_exp_of_nonneg`.
-/
theorem exp_neg_mul_sum_pow_div_factorial_le_one (n : ℕ) (hx : 0 ≤ x) :
    Real.exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ) ≤ 1 := by
  calc Real.exp (-x) * ∑ k ∈ Finset.range (n + 1), x ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-x) * Real.exp x := by
        gcongr; exact Real.sum_le_exp_of_nonneg hx _
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-! ### Relation with the error function -/

/-- On the positive half-line, the regularized incomplete gamma function of shape $`1 / 2`,
composed with squaring, has the Gaussian derivative which defines the error function. -/
theorem hasDerivAt_regularizedGamma_half_sq {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => regularizedGamma (1 / 2) (y ^ 2))
      (2 / Real.sqrt Real.pi * Real.exp (-x ^ 2)) x := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpow : (x ^ 2) ^ ((1 : ℝ) / 2 - 1) = x⁻¹ := by
    rw [← Real.rpow_two x, ← Real.rpow_mul hx.le]
    norm_num
    rw [Real.rpow_neg hx.le, Real.rpow_one]
  have hgamma : HasDerivAt (fun y : ℝ => regularizedGamma (1 / 2) (y ^ 2))
      (((x ^ 2) ^ ((1 : ℝ) / 2 - 1) * Real.exp (-x ^ 2) / Real.Gamma (1 / 2)) *
        (2 * x)) x := by
    have houter := hasDerivAt_regularizedGamma (s := (1 : ℝ) / 2) (x := x ^ 2)
      hhalf (sq_pos_of_pos hx)
    have hinner := hasDerivAt_pow 2 x
    simpa only [Function.comp_apply, Nat.reduceSub, pow_one] using!
      houter.comp_of_eq x hinner rfl
  convert hgamma using 1
  rw [hpow, Real.Gamma_one_half_eq]
  field_simp [hx.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- For $`0 \le x`, the error function is the regularized lower incomplete gamma function of shape
$`1 / 2` evaluated at $`x^2`. The restriction is necessary because the right-hand side is even,
whereas the error function is odd. -/
theorem Real.erf_eq_regularizedGamma_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.erf x = regularizedGamma (1 / 2) (x ^ 2) := by
  let g : ℝ → ℝ := Real.erf - fun y => regularizedGamma (1 / 2) (y ^ 2)
  have hgdiff : DifferentiableOn ℝ g (Set.Ioi 0) := fun y hy =>
    ((Real.hasDerivAt_erf y).sub (hasDerivAt_regularizedGamma_half_sq hy)).differentiableAt
      |>.differentiableWithinAt
  have hgderiv : Set.EqOn (deriv g) 0 (Set.Ioi 0) := fun y hy => by
    simpa [g] using
      ((Real.hasDerivAt_erf y).sub (hasDerivAt_regularizedGamma_half_sq hy)).deriv
  obtain ⟨c, hc⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hgdiff hgderiv
  have hgcont : Continuous g :=
    Real.continuous_erf.sub ((continuous_regularizedGamma _).comp (continuous_id.pow 2))
  have hlim : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hg0 : g 0 = 0 := by simp [g]
    have ht : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (g 0)) :=
      hgcont.continuousAt.mono_left inf_le_left
    simpa only [hg0] using ht
  have heq : g =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => c := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hc y hy
  have hc0 : c = 0 :=
    tendsto_nhds_unique (Tendsto.congr' heq.symm tendsto_const_nhds) hlim
  rcases hx.eq_or_lt with rfl | hx
  · simp
  · exact sub_eq_zero.mp (by simpa [g] using (hc x hx).trans hc0)

/-! ### Strict monotonicity, range and measurability -/

/-- $`\gamma(s, \cdot)` is strictly increasing on $`[0, \infty)`, for $`0 < s`: its derivative
$`x^{s - 1} \cdot \exp (-x)` is positive on $`(0, \infty)`. -/
theorem strictMonoOn_lowerIncompleteGamma (hs : 0 < s) :
    StrictMonoOn (lowerIncompleteGamma s) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (continuous_lowerIncompleteGamma s).continuousOn fun x hx => ?_
  rw [interior_Ici] at hx
  rw [deriv_lowerIncompleteGamma hs hx]
  exact mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)

/-- $`P(s, \cdot)` is strictly increasing on $`[0, \infty)`, for $`0 < s`. -/
theorem strictMonoOn_regularizedGamma (hs : 0 < s) :
    StrictMonoOn (regularizedGamma s) (Ici 0) := fun u hu v hv huv => by
  rw [regularizedGamma_eq_div, regularizedGamma_eq_div]
  gcongr
  exact strictMonoOn_lowerIncompleteGamma hs hu hv huv

/-- For $`0 < s`, $`P(s, x)` is positive exactly on the open half-line $`0 < x`. -/
theorem regularizedGamma_pos_iff (hs : 0 < s) : 0 < regularizedGamma s x ↔ 0 < x := by
  refine ⟨fun h => not_le.1 fun hx => h.ne' (regularizedGamma_eq_zero_of_nonpos_right s hx),
    fun hx => ?_⟩
  simpa using strictMonoOn_regularizedGamma hs (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx

/-- $`P(s, x)` is positive for $`0 < s` and $`0 < x`. -/
theorem regularizedGamma_pos (hs : 0 < s) (hx : 0 < x) : 0 < regularizedGamma s x :=
  (regularizedGamma_pos_iff hs).2 hx

/-- $`P(s, x)` is strictly less than $`1`, for every parameter value: for $`0 < s` it stays strictly
below its limit $`1`. -/
theorem regularizedGamma_lt_one (s x : ℝ) : regularizedGamma s x < 1 := by
  rcases le_or_gt s 0 with hs | hs
  · rw [regularizedGamma_eq_zero_of_nonpos_left hs]
    exact zero_lt_one
  calc regularizedGamma s x ≤ regularizedGamma s (max x 0) :=
        regularizedGamma_monotone s (le_max_left x 0)
    _ < regularizedGamma s (max x 0 + 1) :=
        strictMonoOn_regularizedGamma hs (le_max_right x 0)
          ((le_max_right x 0).trans (le_add_of_nonneg_right zero_le_one)) (lt_add_one _)
    _ ≤ 1 := regularizedGamma_le_one s _

/-- $`\gamma(s, x)` is jointly measurable in the shape parameter and the argument. -/
@[fun_prop]
theorem measurable_lowerIncompleteGamma :
    Measurable fun p : ℝ × ℝ => lowerIncompleteGamma p.1 p.2 := by
  -- Read as an integral over `ℝ` of an integrand that is jointly measurable in `(s, x, t)`, the
  -- truncation at `max x 0` becoming an indicator.
  have key : (fun p : ℝ × ℝ => lowerIncompleteGamma p.1 p.2) = fun p => if 0 < p.1 then
      ∫ t, (Ioc 0 (max p.2 0)).indicator (fun t => t ^ (p.1 - 1) * Real.exp (-t)) t else 0 := by
    ext ⟨s, x⟩
    simp only [lowerIncompleteGamma]
    rw [intervalIntegral.integral_of_le (le_max_right x 0), integral_indicator measurableSet_Ioc]
  have hS : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Ioc 0 (max q.1.2 0)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (by fun_prop))
  have hF : Measurable fun q : (ℝ × ℝ) × ℝ =>
      (Ioc 0 (max q.1.2 0)).indicator (fun t => t ^ (q.1.1 - 1) * Real.exp (-t)) q.2 := by
    simp only [indicator_apply]
    exact Measurable.ite hS (by fun_prop) measurable_const
  rw [key]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    hF.stronglyMeasurable.integral_prod_right'.measurable measurable_const

/-- $`P(s, x)` is jointly measurable in the shape parameter and the argument. -/
@[fun_prop]
theorem measurable_regularizedGamma :
    Measurable fun p : ℝ × ℝ => regularizedGamma p.1 p.2 := by
  simp only [regularizedGamma_eq_div]
  exact measurable_lowerIncompleteGamma.div (Real.measurable_Gamma.comp measurable_fst)
end TauCeti

end
