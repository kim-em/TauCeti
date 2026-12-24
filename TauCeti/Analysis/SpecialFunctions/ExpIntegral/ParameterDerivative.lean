/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Series
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.MellinTransform.UpperTail
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives of the exponential integrals in the order

This file differentiates the generalized exponential integral $`E_p(z)`
({name}`TauCeti.expIntegralE`) and Tricomi's function $`\gamma\cdot(a, z)`
({name}`Complex.tricomiIncompleteGamma`) with respect to the order and the parameter.

## Main results

* {forward}`TauCeti.hasDerivAt_expIntegralE_left` and
  {forward}`TauCeti.iteratedDeriv_expIntegralE_left`: DLMF 8.19.15,
  $`\partial^j E_p(z)/\partial p^j = (-1)^j \int_1^\infty (\ln t)^j e^{-zt} t^{-p}\, dt` for
  $`\operatorname{Re} z > 0` and every $`j`; at $`j = 0` this is DLMF 8.19.3
  ({name}`TauCeti.expIntegralE_eq_integral`).
* {forward}`TauCeti.hasDerivAt_tricomiIncompleteGamma_left_zero` and
  {forward}`TauCeti.deriv_tricomiIncompleteGamma_left_zero`: DLMF 8.8.14,
  $`\partial\gamma\cdot(a, z)/\partial a = -E_1(z) - ln z` at $`a = 0`, for $`z` in
  {name}`Complex.slitPlane`.

The derivatives in $`p` come from differentiating the Laplace-type integral 8.19.3 under the
integral sign, which is the upper Mellin tail {name}`TauCeti.hasDerivAt_integral_mul_cpow_of_isBigO`
applied to the kernels $`(ln t)^j e^{-zt}`. For DLMF 8.8.14, the identity
$`\gamma\cdot(1 - p, z) = z^{p-1} - E_p(z)/\Gamma(1 - p)`
({name}`TauCeti.tricomiIncompleteGamma_one_sub`) reads
$`\gamma\cdot(a, z) = z^{-a} - E_{1-a}(z) \cdot a/\Gamma(a + 1)`, and the factor $`a/\Gamma(a + 1)`
vanishes at $`a = 0` with derivative $`1`.

## References

* NIST _Digital Library of Mathematical Functions_, §8.8 and §8.19,
  {url}`https://dlmf.nist.gov/8.19`.
-/

public section

noncomputable section

open Complex Filter Set Asymptotics MeasureTheory
open scoped Real Topology

namespace TauCeti

/-- Differentiation under the integral sign in DLMF 8.19.3: for $`\operatorname{Re} z > 0` the order
derivative of $`\int_1^\infty (\ln t)^j e^{-zt} t^{-p}\, dt` is
$`-\int_1^\infty (\ln t)^{j+1} e^{-zt} t^{-p}\, dt`. -/
private theorem hasDerivAt_integral_log_pow_mul_exp_mul_cpow (j : ℕ) {z : ℂ} (hz : 0 < z.re)
    (p : ℂ) :
    HasDerivAt
      (fun p => ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ j * cexp (-(z * t)) * (t : ℂ) ^ (-p))
      (-∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ (j + 1) * cexp (-(z * t)) * (t : ℂ) ^ (-p)) p := by
  have hg : LocallyIntegrableOn (fun t : ℝ => (Real.log t : ℂ) ^ j * cexp (-(z * t))) (Ici 1) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    refine ((continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono ?_)).pow j).mul
      (by fun_prop)
    exact fun t ht => (zero_lt_one.trans_le ht).ne'
  have h := (hasDerivAt_integral_mul_cpow_of_isBigO one_pos hg
    (log_pow_mul_cexp_neg_mul_isLittleO_rpow_atTop j hz (p.re - 2)).isBigO (s := p - 1)
    (by rw [sub_re, one_re]; linarith)).comp_sub_const p 1
  simp only [sub_add_cancel] at h
  refine h.congr_deriv ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ring

/-- *DLMF 8.19.15* for the first derivative: for $`\operatorname{Re} z > 0`,
$`\partial E_p(z)/\partial p = -\int_1^\infty \ln t \cdot e^{-zt} t^{-p}\, dt`. -/
theorem hasDerivAt_expIntegralE_left (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun p => expIntegralE p z)
      (-∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * cexp (-(z * t)) * (t : ℂ) ^ (-p)) p := by
  have h := hasDerivAt_integral_log_pow_mul_exp_mul_cpow 0 hz p
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  convert h using 2 with q
  exact expIntegralE_eq_integral q hz

/-- *DLMF 8.19.15*: for $`\operatorname{Re} z > 0` and every {lean}`j`,
$`\partial^j E_p(z)/\partial p^j = (-1)^j \int_1^\infty (\ln t)^j e^{-zt} t^{-p}\, dt`. DLMF states
it for $`j \ge 1`; at $`j = 0` it is DLMF 8.19.3. -/
theorem iteratedDeriv_expIntegralE_left (j : ℕ) (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv j (fun p => expIntegralE p z) p =
      (-1) ^ j * ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ j * cexp (-(z * t)) * (t : ℂ) ^ (-p) := by
  set F : ℕ → ℂ → ℂ := fun k p =>
    (-1) ^ k * ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) ^ k * cexp (-(z * t)) * (t : ℂ) ^ (-p)
  have hF0 : F 0 = fun p => expIntegralE p z := by
    funext q
    simp only [F, pow_zero, one_mul]
    exact (expIntegralE_eq_integral q hz).symm
  have h := iteratedDeriv_eqOn_of_derivative_tower (F := F) isOpen_univ (n := j)
    (fun k _ q _ => ((hasDerivAt_integral_log_pow_mul_exp_mul_cpow k hz q).const_mul
      ((-1) ^ k)).congr_deriv (by simp only [F]; ring)) (mem_univ p)
  rwa [hF0] at h

/-- *DLMF 8.8.14*: for {lean}`z ∈ slitPlane`, the derivative of Tricomi's function in the parameter
at $`a = 0` is $`\partial\gamma\cdot(a, z)/\partial a = -E_1(z) - ln z`. -/
theorem hasDerivAt_tricomiIncompleteGamma_left_zero {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun a => tricomiIncompleteGamma a z) (-expIntegralE 1 z - log z) 0 := by
  -- `γ*(a, z) = z^{−a} − E_{1−a}(z) · a/Γ(a + 1)`, from `γ*(1 − p, z) = z^{p−1} − E_p(z)/Γ(1 − p)`
  have hid : (fun a => tricomiIncompleteGamma a z) =
      fun a => z ^ (-a) - expIntegralE (1 - a) z * (a * (Gamma (a + 1))⁻¹) := by
    funext a
    have h := tricomiIncompleteGamma_one_sub (1 - a) hz
    rw [sub_sub_cancel, sub_sub_cancel_left] at h
    rw [h, div_eq_mul_inv]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [Gamma_zero, inv_zero, zero_mul, mul_zero]
    · rw [Gamma_add_one a ha, mul_inv, mul_inv_cancel_left₀ ha]
  have h₁ : HasDerivAt (fun a : ℂ => z ^ (-a)) (z ^ (-(0 : ℂ)) * log z * (-1)) 0 :=
    (hasDerivAt_neg 0).const_cpow (Or.inl (slitPlane_ne_zero hz))
  have h₂ : DifferentiableAt ℂ (fun a => expIntegralE (1 - a) z) 0 :=
    ((differentiable_expIntegralE_left hz).comp (differentiable_id.const_sub 1)) 0
  have h₃ : HasDerivAt (fun a : ℂ => a * (Gamma (a + 1))⁻¹) 1 0 := by
    have hd : DifferentiableAt ℂ (fun a : ℂ => (Gamma (a + 1))⁻¹) 0 :=
      (differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)) 0
    refine ((hasDerivAt_id 0).mul hd.hasDerivAt).congr_deriv ?_
    simp
  rw [hid]
  convert h₁.sub (h₂.hasDerivAt.mul h₃) using 1
  simp only [neg_zero, cpow_zero, sub_zero, zero_mul, zero_add, mul_one, one_mul]
  ring

/-- *DLMF 8.8.14*: for {lean}`z ∈ slitPlane`,
$`\partial\gamma\cdot(a, z)/\partial a = -E_1(z) - ln z` at $`a = 0`. -/
@[simp]
theorem deriv_tricomiIncompleteGamma_left_zero {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (fun a => tricomiIncompleteGamma a z) 0 = -expIntegralE 1 z - log z :=
  (hasDerivAt_tricomiIncompleteGamma_left_zero hz).deriv

end TauCeti
