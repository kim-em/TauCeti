/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex powers of hyperbolic functions

For real $`t`, $`1 \pm \operatorname{tanh}(t) = \exp(\pm t) / \operatorname{cosh}(t)` is positive
({name}`Real.one_add_tanh`, {name}`Real.one_sub_tanh`), so its complex powers are computed through
the real logarithm: $`(1 \pm \operatorname{tanh}(t))^q = \operatorname{cosh}(t)^{-q} e^{\pm q t}`,
with $`\operatorname{cosh}(t)^{-q}` written as
{forward_lean (ns := Complex)}`exp (-(q * log (cosh t)))`. These powers appear when closed forms of
Gauss functions at {forward_lean (ns := Complex)}`z = tanh t`, such as DLMF 15.4.7 and 15.4.9, are
rewritten in terms of {forward_lean (ns := Complex)}`cosh t` and $`e^{\pm t}`.

The file also gives the derivative of $`(2 \operatorname{cosh}(s))^\sigma` and the first and second
derivatives of $`(2 \operatorname{cosh}(s))^\sigma K w(\operatorname{cosh}^{-2}(s))`, assuming
respectively complex differentiability and analyticity of $`w` at $`\operatorname{cosh}^{-2}(s)`.
These formulas support changes of variable in hypergeometric equations.

## Main results

* {forward}`Complex.one_add_ofReal_tanh_cpow`:
  {forward_lean (ns := Complex)}`(1 + tanh t) ^ q = exp (-(q * log (cosh t))) * exp (q * t)`.
* {forward}`Complex.one_sub_ofReal_tanh_cpow`:
  {forward_lean (ns := Complex)}`(1 - tanh t) ^ q = exp (-(q * log (cosh t))) * exp (-(q * t))`.
* {forward}`Complex.hasDerivAt_ofReal_two_mul_cosh_cpow`: the derivative of
  $`(2 \operatorname{cosh}(s))^\sigma`.
* {forward}`Complex.hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq` and
  {forward}`Complex.deriv_deriv_cpow_mul_comp_inv_ofReal_cosh_sq`: the first and second derivatives
  of $`(2 \operatorname{cosh}(s))^\sigma K w(\operatorname{cosh}^{-2}(s))` under pointwise
  regularity assumptions on $`w`.
-/

public section

namespace Complex

open scoped Real Topology

/-- A complex power of {lean}`1 + tanh t = exp t / cosh t` for real {lean}`t`:
{lean}`(1 + tanh t) ^ q = exp (-(q * log (cosh t))) * exp (q * t)`, that is,
$`\operatorname{cosh}(t)^{-q} e^{qt}`. -/
theorem one_add_ofReal_tanh_cpow (q : ℂ) (t : ℝ) :
    (1 + (Real.tanh t : ℂ)) ^ q = exp (-(q * Real.log (Real.cosh t))) * exp (q * t) := by
  rw [← ofReal_one, ← ofReal_add, Real.one_add_tanh,
    cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity),
    Real.log_div (Real.exp_pos t).ne' (Real.cosh_pos t).ne', Real.log_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-- A complex power of {lean}`1 - tanh t = exp (-t) / cosh t` for real {lean}`t`:
{lean}`(1 - tanh t) ^ q = exp (-(q * log (cosh t))) * exp (-(q * t))`, that is,
$`\operatorname{cosh}(t)^{-q} e^{-qt}`. -/
theorem one_sub_ofReal_tanh_cpow (q : ℂ) (t : ℝ) :
    (1 - (Real.tanh t : ℂ)) ^ q = exp (-(q * Real.log (Real.cosh t))) * exp (-(q * t)) := by
  have h := one_add_ofReal_tanh_cpow q (-t)
  rwa [Real.cosh_neg, Real.tanh_neg, ofReal_neg, ← sub_eq_add_neg, ofReal_neg, mul_neg] at h

/-- The derivative of the complex power $`(2 \operatorname{cosh}(s))^\sigma` along the real axis:
its logarithmic derivative is $`\sigma \operatorname{tanh}(s)`. -/
theorem hasDerivAt_ofReal_two_mul_cosh_cpow (σ : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ)
      (((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (σ * Real.tanh s)) s := by
  have hc : Complex.cosh s ≠ 0 := by
    rw [← ofReal_cosh]
    exact ofReal_ne_zero.mpr (Real.cosh_pos s).ne'
  have hslit : (2 : ℂ) * Complex.cosh s ∈ slitPlane := by
    rw [← ofReal_cosh, ← ofReal_ofNat, ← ofReal_mul]
    exact ofReal_mem_slitPlane.mpr (mul_pos two_pos (Real.cosh_pos s))
  have h := (((Complex.hasDerivAt_cosh s).const_mul (2 : ℂ)).cpow_const (c := σ) hslit).comp_ofReal
  push_cast
  refine h.congr_deriv ?_
  rw [sub_eq_add_neg σ, cpow_add _ _ (mul_ne_zero two_ne_zero hc), cpow_neg_one,
    tanh_eq_sinh_div_cosh]
  field_simp

/-- The first derivative of
$`s \mapsto (2 \operatorname{cosh}(s))^\sigma K w(\operatorname{cosh}^{-2}(s))`, for {lean}`w`
complex differentiable at $`\operatorname{cosh}^{-2}(s)`. -/
theorem hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq (σ K : ℂ) {w : ℂ → ℂ}
    {s : ℝ} (hw : DifferentiableAt ℂ w ((Real.cosh s : ℂ) ^ 2)⁻¹) :
    HasDerivAt (fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (K * w ((Real.cosh s : ℂ) ^ 2)⁻¹))
      (K * (((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (σ * Real.tanh s * w ((Real.cosh s : ℂ) ^ 2)⁻¹ -
        2 * ((Real.cosh s : ℂ) ^ 2)⁻¹ * Real.tanh s * deriv w ((Real.cosh s : ℂ) ^ 2)⁻¹))) s :=
  ((hasDerivAt_ofReal_two_mul_cosh_cpow σ s).mul
    ((hw.hasDerivAt.comp s (hasDerivAt_inv_ofReal_cosh_sq s)).const_mul K)).congr_deriv
    (by simp only [Function.comp_apply]; ring)

/-- The second derivative of
$`s \mapsto (2 \operatorname{cosh}(s))^\sigma K w(\operatorname{cosh}^{-2}(s))`, for {lean}`w`
analytic at $`q = \operatorname{cosh}^{-2}(t)`, in terms of {forward_lean}`T = tanh t` and
{lean}`w`, $`w'`, $`w''` at $`q`. -/
theorem deriv_deriv_cpow_mul_comp_inv_ofReal_cosh_sq (σ K : ℂ) {w : ℂ → ℂ}
    {t : ℝ} (hw : AnalyticAt ℂ w ((Real.cosh t : ℂ) ^ 2)⁻¹) :
    let q : ℂ := ((Real.cosh t : ℂ) ^ 2)⁻¹
    let T : ℂ := Real.tanh t
    deriv (deriv fun s : ℝ => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ * (K * w ((Real.cosh s : ℂ) ^ 2)⁻¹))
      t = K * (((2 * Real.cosh t : ℝ) : ℂ) ^ σ * (σ * T * (σ * T * w q - 2 * q * T * deriv w q) +
        σ * q * w q - 2 * σ * q * T ^ 2 * deriv w q + 4 * q * T ^ 2 * deriv w q -
        2 * q ^ 2 * deriv w q + 4 * q ^ 2 * T ^ 2 * deriv^[2] w q)) := by
  intro q T
  set p : ℝ → ℂ := fun s => ((2 * Real.cosh s : ℝ) : ℂ) ^ σ
  set Q : ℝ → ℂ := fun s => ((Real.cosh s : ℂ) ^ 2)⁻¹
  set R : ℝ → ℂ := fun s => (Real.tanh s : ℂ)
  have hq (s : ℝ) : HasDerivAt Q (-2 * Q s * R s) s := hasDerivAt_inv_ofReal_cosh_sq s
  have hT : HasDerivAt R (Q t) t :=
    (Real.hasDerivAt_tanh t).ofReal_comp.congr_deriv (by simp only [Q]; push_cast; rw [one_div])
  have hwq : HasDerivAt (fun s => w (Q s)) (deriv w q * (-2 * q * T)) t :=
    hw.differentiableAt.hasDerivAt.comp t (hq t)
  have hw'q : HasDerivAt (fun s => deriv w (Q s)) (deriv^[2] w q * (-2 * q * T)) t := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hw.deriv.differentiableAt.hasDerivAt.comp t (hq t)
  -- Near `t` the first derivative is `K p V` with `V = σ T w(Q) - 2 Q T w'(Q)`.
  have hd1 : deriv (fun s : ℝ => p s * (K * w (Q s))) =ᶠ[𝓝 t]
      fun s => K * (p s * (σ * R s * w (Q s) - 2 * Q s * R s * deriv w (Q s))) :=
    ((hq t).continuousAt.eventually hw.eventually_analyticAt).mono fun s hs =>
      (hasDerivAt_cpow_mul_comp_inv_ofReal_cosh_sq σ K hs.differentiableAt).deriv
  rw [hd1.deriv_eq]
  exact (((hasDerivAt_ofReal_two_mul_cosh_cpow σ t).mul ((((hT.const_mul σ).mul hwq).sub
    ((((hq t).const_mul 2).mul hT).mul hw'q)))).const_mul K).deriv.trans
    (by simp only [Pi.mul_apply, Pi.sub_apply, Q, R, q, T]; ring)

end Complex
