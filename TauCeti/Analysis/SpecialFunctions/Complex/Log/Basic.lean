/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic identities for the complex principal logarithm

The real part of $`\log (x / y)` is always $`\log \|x\| - \log \|y\|`, so the quotient rule
$`\log (x / y) = \log x - \log y` for the principal logarithm holds exactly when the corresponding
rule $`\arg (x / y) = \arg x - \arg y` holds for the principal argument, that is, when
$`\arg x - \arg y \in (-\pi, \pi]`.

When $`p_0` lies in {name}`Complex.slitPlane`, its argument lies strictly in $`(-\pi, \pi)`.
Multiplying $`p_0` by a perturbation $`1 + u(x)` with $`u \to 0` shifts the argument by an amount
tending to $`0`, so the sum of arguments eventually stays in $`(-\pi, \pi]` and the principal
logarithm splits locally as $`\log(p_0 (1 + u(x))) = \log p_0 + \log(1 + u(x))`.

Where $`\log` is continuous within a set, it maps punctured neighbourhoods to punctured
neighbourhoods. This supports identity theorems after lifting an accumulating set to logarithmic
coordinates, including one-sided approaches to the branch cut.

## Main results

* {forward}`Complex.log_div_eq_sub_log_iff`: $`\log (x / y) = \log x - \log y` exactly when
  $`\arg x - \arg y \in (-\pi, \pi]`.
* {forward}`Complex.log_div_of_re_pos`: if {forward_lean (ns := Complex)}`0 < (x : ℂ).re` and
  {forward_lean (ns := Complex)}`0 < (y : ℂ).re`, then $`\log (x / y) = \log x - \log y`.
* {forward}`Complex.log_sq`: $`\log (z^2) = 2 \cdot \log z` for $`-\pi/2 < \arg z \le \pi/2`.
* {forward}`Complex.log_div_ofReal`: {forward_lean (ns := Real)}`log (x / r) = log x - Real.log r`
  for $`x \ne 0` and $`r > 0`.
* {forward}`Complex.log_neg_eq_log_sub_pi_mul_I_iff`: $`\log (-z) = \log z - \pi I` exactly when
  $`z` lies in the open upper half-plane or on the negative real axis.
* {forward}`Real.re_log_one_sub_exp_ofReal_mul_I` gives the real part of the logarithm of a chord
  from $`1` using {name}`Complex.norm_exp_I_mul_ofReal_sub_one`.
* {forward}`Complex.eq_mul_one_add_cexp_neg_log_mul_sub_one`: scalar reconstruction
  {forward_lean (ns := Real)}`y = p₀ * (1 + (exp (-log p₀) * y - 1))` for $`p_0 \ne 0`.
* {forward}`Complex.exp_neg_natCast_mul_log_mul_pow`: $`\exp (-(n \cdot \log z)) \cdot z^n = 1` for
  $`z \ne 0`, the cancellation of $`z^{-n}` against $`z^n` written through the logarithm.
* {forward}`Complex.eventually_log_mul_one_add`: for {forward_lean}`p₀ ∈ Complex.slitPlane` and
  $`u \to 0` along a filter, eventually
  $`\log(p_0 (1 + u(x))) = \log p_0 + \log(1 + u(x))`.
* {forward}`Complex.tendsto_log_nhdsWithin_inter_compl`: continuity within a set gives convergence
  of $`\log` from punctured neighbourhoods to punctured neighbourhoods.
-/

public section

open Filter Topology
open scoped Real

namespace Complex

/-- The principal logarithm of a quotient is the difference of the principal logarithms exactly
when the difference of the arguments lies in $`(-\pi, \pi]`. -/
theorem log_div_eq_sub_log_iff {x y : ℂ} (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    log (x / y) = log x - log y ↔ arg x - arg y ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [← arg_div_eq_sub_arg_iff hx₀ hy₀, Complex.ext_iff]
  simp only [log_re, log_im, norm_div, sub_re, sub_im,
    Real.log_div (norm_ne_zero_iff.mpr hx₀) (norm_ne_zero_iff.mpr hy₀), true_and]

/-- The principal logarithm of the quotient of two points of the open right half-plane is the
difference of their principal logarithms. -/
theorem log_div_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    log (x / y) = log x - log y := by
  have hx₀ : x ≠ 0 := fun h ↦ hx.ne' (by rw [h, zero_re])
  have hy₀ : y ≠ 0 := fun h ↦ hy.ne' (by rw [h, zero_re])
  exact (log_div_eq_sub_log_iff hx₀ hy₀).2 <|
    (arg_div_eq_sub_arg_iff hx₀ hy₀).1 (arg_div_of_re_pos hx hy)

/-- The principal logarithm of $`-z` is that of {lean}`z` minus $`\pi I` exactly when the argument
drops by $`\pi`, that is, when {lean}`z` lies in the open upper half-plane or on the negative real
axis. -/
theorem log_neg_eq_log_sub_pi_mul_I_iff {z : ℂ} :
    log (-z) = log z - π * I ↔ 0 < z.im ∨ z.im = 0 ∧ z.re < 0 := by
  rw [← arg_neg_eq_arg_sub_pi_iff, Complex.ext_iff]
  simp [log_re, log_im]

/-- On the negative imaginary axis, the principal logarithm has imaginary part $`-\pi / 2`. -/
theorem log_ofReal_mul_neg_I {r : ℝ} (hr : 0 < r) :
    log ((r : ℂ) * (-I)) = Real.log r - π / 2 * I := by
  rw [log_ofReal_mul hr (neg_ne_zero.mpr I_ne_zero), log_neg_I, neg_mul, sub_eq_add_neg]

/-- The principal logarithm of a square is twice the principal logarithm for
$`-\pi/2 < \arg z \le \pi/2`, the arguments for which {lean}`2 * arg z` stays in $`(-\pi, \pi]`. At
$`z = 0` both sides are $`0`. -/
theorem log_sq {z : ℂ} (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    log (z ^ 2) = 2 * log z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have him : (2 * log z).im = 2 * arg z := by simp [log_im]
  have hexp : exp (2 * log z) = z ^ 2 := by rw [two_mul, exp_add, exp_log hz, sq]
  rw [← hexp, log_exp (by rw [him]; linarith) (by rw [him]; linarith)]

/-- Dividing a nonzero complex number by a positive real number subtracts the real logarithm from
its principal logarithm. -/
theorem log_div_ofReal {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : x ≠ 0) :
    log (x / r) = log x - Real.log r := by
  rw [div_eq_mul_inv, ← ofReal_inv, log_mul_ofReal _ (inv_pos.2 hr) _ hx, Real.log_inv, ofReal_neg,
    neg_add_eq_sub]

/-- Scalar reconstruction of $`y : \mathbb{C}` relative to a nonzero base point $`p_0 : \mathbb{C}`:
{lean}`y = p₀ * (1 + (Complex.exp (-Complex.log p₀) * y - 1))`. -/
theorem eq_mul_one_add_cexp_neg_log_mul_sub_one (p₀ : ℂ) (hp₀ : p₀ ≠ 0) (y : ℂ) :
    y = p₀ * (1 + (exp (-log p₀) * y - 1)) := by
  rw [exp_neg, exp_log hp₀]
  field_simp [hp₀]
  ring

/-- {lean}`exp (-(n * log z)) * z ^ n = 1` for $`z \ne 0` and $`n : \mathbb{N}`:
{lean}`exp (-(n * log z))` is the inverse of $`z^n`. -/
theorem exp_neg_natCast_mul_log_mul_pow {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    exp (-(n * log z)) * z ^ n = 1 := by
  rw [exp_neg, exp_natCast_mul, exp_log hz, inv_mul_cancel₀ (pow_ne_zero _ hz)]

/-- Local branch law for the principal complex logarithm: when {lean}`p₀ ∈ Complex.slitPlane` and
$`u \to 0` along {lean}`l`, eventually
$`\log(p_0 (1 + u(x))) = \log p_0 + \log(1 + u(x))`. -/
theorem eventually_log_mul_one_add {α : Type*} {l : Filter α} (p₀ : ℂ)
    (hp₀ : p₀ ∈ slitPlane) {u : α → ℂ} (hu : Tendsto u l (𝓝 0)) :
    ∀ᶠ x in l, log (p₀ * (1 + u x)) = log p₀ + log (1 + u x) := by
  have harg_ne : p₀.arg ≠ π := (mem_slitPlane_iff_arg.mp hp₀).1
  have hp₀_ne : p₀ ≠ 0 := (mem_slitPlane_iff_arg.mp hp₀).2
  have harg_lt : p₀.arg < π := lt_of_le_of_ne (arg_le_pi p₀) harg_ne
  have harg_gt : -π < p₀.arg := neg_pi_lt_arg p₀
  set ε : ℝ := min (π - p₀.arg) (p₀.arg + π)
  have hε : 0 < ε := lt_min (sub_pos.mpr harg_lt) (by linarith)
  have h1u : Tendsto (fun x => 1 + u x) l (𝓝 (1 : ℂ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hu
  have harg1u : Tendsto (fun x => (1 + u x).arg) l (𝓝 0) := by
    simpa only [arg_one, Function.comp_def] using
      (continuousAt_arg one_mem_slitPlane).tendsto.comp h1u
  filter_upwards [h1u.eventually_ne one_ne_zero, harg1u.eventually (Metric.ball_mem_nhds 0 hε)]
    with x hxne hxarg
  rw [log_mul_eq_add_log_iff hp₀_ne hxne]
  rw [Real.dist_eq, sub_zero, abs_lt] at hxarg
  have hε1 : ε ≤ π - p₀.arg := min_le_left _ _
  have hε2 : ε ≤ p₀.arg + π := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

open Set in
/-- Where {name}`log` is continuous within {lean}`S` at {lean}`z₀`, it maps {lean}`S \ {z₀}` near
{lean}`z₀` to points near {lean}`log z₀` other than {lean}`log z₀`, since $`\exp \circ \log` is the
identity on nonzero numbers. -/
theorem tendsto_log_nhdsWithin_inter_compl {z₀ : ℂ} {S : Set ℂ}
    (hS : ContinuousWithinAt log S z₀) : Tendsto log (𝓝[S ∩ {z₀}ᶜ] z₀) (𝓝[≠] (log z₀)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(hS.mono inter_subset_left).tendsto, ?_⟩
  -- near `z₀` and off it, `z` avoids every given point, in particular `0` and `exp (log z₀)`
  have hne (w : ℂ) : ∀ᶠ z in 𝓝[S ∩ {z₀}ᶜ] z₀, z ≠ w := by
    rcases eq_or_ne w z₀ with rfl | hw
    · exact eventually_nhdsWithin_of_forall fun z hz => mem_compl_singleton_iff.1 hz.2
    · exact eventually_nhdsWithin_of_eventually_nhds (eventually_ne_nhds hw.symm)
  filter_upwards [hne 0, hne (exp (log z₀))] with z hz0 hz
  exact mem_compl_singleton_iff.2 fun hlog => hz (by rw [← hlog, exp_log hz0])

end Complex

namespace Real

/-- For any real angle {lean}`θ`, the real part of $`\log(1 - \exp(\theta(i)))` is the logarithm of
the chord length {lean}`|2 * sin (θ / 2)|`. The absolute value may be omitted by
{name}`Real.log_abs`. The identity includes the zero chord because {lean}`Real.log 0 = 0`. -/
theorem re_log_one_sub_exp_ofReal_mul_I (θ : ℝ) :
    (Complex.log (1 - Complex.exp (θ * Complex.I))).re = log (2 * sin (θ / 2)) := by
  rw [Complex.log_re, norm_sub_rev, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, log_abs]

end Real
