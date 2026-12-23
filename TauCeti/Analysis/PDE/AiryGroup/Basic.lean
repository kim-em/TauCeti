/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Fourier.RieszDerivative.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierTransformDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Airy group on Schwartz functions

The Airy group $`W(t) = e^{-t\partial_x^3}` on the real line is the Fourier multiplier with symbol
$`\exp(i t (2\pi\xi)^3)`: since $`\partial_x` has symbol $`2\pi i\xi`, the function $`u(t) = W(t) f`
solves the Airy equation $`\partial_t u + \partial_x^3 u = 0`, the linear part of the Korteweg–de
Vries equation. Composed with the Riesz derivative $`D^{\sigma}` of symbol $`(2\pi|\xi|)^{\sigma}`,
the operator $`D^{\sigma} W(t)` acts on a Schwartz function $`f` by the inverse Fourier integral

$`D^{\sigma} W(t) f (x) = \int \mathbf{e}(x\xi) (2\pi|\xi|)^{\sigma} \exp(i t (2\pi\xi)^3) \mathcal{F}f(\xi) \, d\xi`,

which converges absolutely for $`\sigma > -1`. This file defines it as
{forward_lean}`SchwartzMap.rieszAiry f σ t`. At time $`0` it is the Riesz derivative
{forward_lean}`SchwartzMap.rieszDeriv f σ`, and in particular
{forward_lean (ns := SchwartzMap)}`rieszAiry f 0 0 = f`. For $`\sigma > -1` it is linear in $`f` and
differentiable in the space variable, the derivative being $`D^{\sigma} \partial_x W(t) f`, the
inverse Fourier integral with the extra factor $`2\pi i\xi`.

## Main definitions

* {forward_lean}`SchwartzMap.rieszAiry f σ t`: the function $`D^{\sigma} W(t) f` on $`\mathbb{R}`.

## Main statements

* {forward}`SchwartzMap.rieszAiry_zero_time`: at time $`0`,
  {forward_lean (ns := SchwartzMap)}`rieszAiry f σ 0` is the Riesz derivative.
* {forward}`SchwartzMap.hasDerivAt_rieszAiry`: for $`\sigma > -1`,
  {forward_lean (ns := SchwartzMap)}`rieszAiry f σ t` is differentiable, with derivative the inverse
  Fourier integral of $`2\pi i\xi (2\pi|\xi|)^{\sigma} \exp(i t (2\pi\xi)^3) \mathcal{F}f(\xi)`.

## References

* C. E. Kenig, G. Ponce, L. Vega, _Oscillatory integrals and regularity of dispersive equations_,
  Indiana Univ. Math. J. 40 (1991), Section 4.
-/

public section

open FourierTransform MeasureTheory Real
open scoped SchwartzMap

namespace SchwartzMap

/-- The symbol $`(2\pi|\xi|)^{\sigma} \exp(i t (2\pi\xi)^3)` of $`D^{\sigma} W(t)` times the Fourier
transform of {lean}`f`. -/
private noncomputable def rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) (ξ : ℝ) : ℂ :=
  (2 * π * ‖ξ‖) ^ σ • (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ)

/-- $`D^{\sigma} W(t) f` for the Airy group $`W(t) = e^{-t\partial_x^3}`: the inverse Fourier
integral of $`(2\pi|\xi|)^{\sigma} \exp(i t (2\pi\xi)^3) \mathcal{F}f(\xi)`. For $`\sigma = 0` it is
the Airy evolution $`W(t) f`, the solution of $`\partial_t u + \partial_x^3 u = 0` with $`u(0) = f`
written on the Fourier side. The integral converges absolutely for $`\sigma > -1`. -/
noncomputable def rieszAiry (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) : ℝ → ℂ :=
  𝓕⁻ fun ξ ↦
    (2 * π * ‖ξ‖) ^ σ • (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ)

private theorem rieszAiry_eq_fourierInv_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) :
    f.rieszAiry σ t = 𝓕⁻ (rieszAirySymbol f σ t) :=
  rfl

/-- Evaluating {name}`rieszAiry` at {lean}`x` evaluates the inverse Fourier integral of its symbol
times {lean}`𝓕 f` at {lean}`x`. Like {name}`SchwartzMap.rieszDeriv_apply`, it stays out of the simp
set. -/
theorem rieszAiry_apply (f : 𝓢(ℝ, ℂ)) (σ t x : ℝ) :
    f.rieszAiry σ t x =
      𝓕⁻ (fun ξ ↦ (2 * π * ‖ξ‖) ^ σ •
        (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ)) x := by
  rw [rieszAiry]

/-- At time $`0`, $`D^{\sigma} W(0) f` is the Riesz derivative $`D^{\sigma} f`. -/
@[simp] theorem rieszAiry_zero_time (f : 𝓢(ℝ, ℂ)) (σ : ℝ) :
    f.rieszAiry σ 0 = f.rieszDeriv σ := by
  funext x
  simp only [rieszAiry_apply, rieszDeriv_apply, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
    one_mul]

/-- The norm of the Airy symbol times {lean}`𝓕 f` is the norm of the Riesz symbol times {lean}`𝓕 f`:
the factor $`\exp(i t (2\pi\xi)^3)` is unimodular. -/
private theorem norm_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t ξ : ℝ) :
    ‖rieszAirySymbol f σ t ξ‖ = ‖(2 * π * ‖ξ‖) ^ σ • 𝓕 f ξ‖ := by
  rw [rieszAirySymbol, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_smul]

private theorem aestronglyMeasurable_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) :
    AEStronglyMeasurable (rieszAirySymbol f σ t) volume := by
  unfold rieszAirySymbol
  exact ((measurable_const.mul measurable_norm).pow_const σ).aestronglyMeasurable.smul
    ((Continuous.mul (by fun_prop) (𝓕 f).continuous).aestronglyMeasurable)

/-- For $`\sigma > -1`, the symbol of $`D^{\sigma} W(t)` times {lean}`𝓕 f` is integrable. -/
private theorem integrable_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    Integrable (rieszAirySymbol f σ t) := by
  have h := f.integrable_rieszDeriv_symbol_smul_fourier (s := σ) (by simpa using hσ)
  exact h.congr' (aestronglyMeasurable_rieszAirySymbol f σ t)
    (Filter.Eventually.of_forall fun ξ ↦ (norm_rieszAirySymbol f σ t ξ).symm)

/-- For $`\sigma > -1`, the first moment of the symbol of $`D^{\sigma} W(t)` times {lean}`𝓕 f` is
integrable. -/
private theorem integrable_smul_rieszAirySymbol (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    Integrable fun ξ : ℝ ↦ ξ • rieszAirySymbol f σ t ξ := by
  have h := (f.integrable_rieszDeriv_symbol_smul_fourier (s := σ + 1)
    (by simp only [Module.finrank_self, Nat.cast_one]; linarith)).smul (2 * π)⁻¹
  refine h.mono ((measurable_id.aestronglyMeasurable).smul
    (aestronglyMeasurable_rieszAirySymbol f σ t)) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hξ : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  -- The `σ + 1` symbol divided by `2π` is `‖ξ‖` times the `σ` symbol.
  have key : (2 * π)⁻¹ • ((2 * π * ‖ξ‖) ^ (σ + 1) • 𝓕 f ξ) =
      ‖ξ‖ • ((2 * π * ‖ξ‖) ^ σ • 𝓕 f ξ) := by
    rw [Real.rpow_add_one' hξ (by linarith), smul_smul, smul_smul]
    congr 1
    field_simp
  simp only [Pi.smul_apply]
  rw [key, norm_smul, norm_smul, norm_norm, norm_rieszAirySymbol]

/-- For $`\sigma > -1`, $`D^{\sigma} W(t)` preserves sums of Schwartz functions. -/
theorem rieszAiry_add (f g : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    (f + g).rieszAiry σ t = f.rieszAiry σ t + g.rieszAiry σ t := by
  have h : rieszAirySymbol (f + g) σ t = rieszAirySymbol f σ t + rieszAirySymbol g σ t := by
    funext ξ
    simp only [rieszAirySymbol, FourierTransform.fourier_add, _root_.add_apply, Pi.add_apply,
      mul_add, smul_add]
  simp only [rieszAiry_eq_fourierInv_rieszAirySymbol, h]
  exact (integrable_rieszAirySymbol f hσ t).fourierInv_add (integrable_rieszAirySymbol g hσ t)

/-- $`D^{\sigma} W(t)` commutes with complex scalar multiplication at every order. -/
@[simp] theorem rieszAiry_smul (c : ℂ) (f : 𝓢(ℝ, ℂ)) (σ t : ℝ) :
    (c • f).rieszAiry σ t = c • f.rieszAiry σ t := by
  have h : rieszAirySymbol (c • f) σ t = c • rieszAirySymbol f σ t := by
    funext ξ
    simp only [rieszAirySymbol, FourierTransform.fourier_smul, _root_.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [mul_left_comm, mul_smul_comm]
  rw [rieszAiry_eq_fourierInv_rieszAirySymbol, rieszAiry_eq_fourierInv_rieszAirySymbol, h,
    Real.fourierInv_const_smul]

/-- $`D^{\sigma} W(t)` maps the zero Schwartz function to zero at every order. -/
@[simp] theorem zero_rieszAiry (σ t : ℝ) : (0 : 𝓢(ℝ, ℂ)).rieszAiry σ t = 0 := by
  simpa only [zero_smul] using rieszAiry_smul (0 : ℂ) (0 : 𝓢(ℝ, ℂ)) σ t

/-- For $`\sigma > -1`, $`D^{\sigma} W(t) f` is differentiable at every point, and its derivative is
$`D^{\sigma} \partial_x W(t) f`: the inverse Fourier integral of
$`2\pi i\xi (2\pi|\xi|)^{\sigma} \exp(i t (2\pi\xi)^3) \mathcal{F}f(\xi)`. -/
theorem hasDerivAt_rieszAiry (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t x : ℝ) :
    HasDerivAt (f.rieszAiry σ t)
      (𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • ((2 * π * ‖ξ‖) ^ σ •
        (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ))) x) x := by
  rw [rieszAiry_eq_fourierInv_rieszAirySymbol]
  simpa only [rieszAirySymbol] using Real.hasDerivAt_fourierInv
    (integrable_rieszAirySymbol f hσ t) (integrable_smul_rieszAirySymbol f hσ t) x

/-- For $`\sigma > -1`, the derivative of $`D^{\sigma} W(t) f` is the inverse Fourier integral of
$`2\pi i\xi (2\pi|\xi|)^{\sigma} \exp(i t (2\pi\xi)^3) \mathcal{F}f(\xi)`. -/
theorem deriv_rieszAiry (f : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : -1 < σ) (t : ℝ) :
    deriv (f.rieszAiry σ t) =
      𝓕⁻ (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) • ((2 * π * ‖ξ‖) ^ σ •
        (Complex.exp (((t * (2 * π * ξ) ^ 3 : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ))) := by
  funext x
  exact (f.hasDerivAt_rieszAiry hσ t x).deriv

end SchwartzMap
