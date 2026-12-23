/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Mellin transforms of dilations and exponentials

{forward}`HasMellin.comp_mul_right` transports a convergent Mellin transform under a positive
dilation, combining Mathlib's {name}`MellinConvergent.comp_mul_left` and
{name}`mellin_comp_mul_right`.

For $`c > 0` the Mellin transform of $`t \mapsto e^{-c t}` converges on $`0 < \operatorname{Re} z`
({forward}`TauCeti.mellinConvergent_exp_neg_mul`). At $`c = 1` this is the convergence of Euler's
integral for $`\Gamma(z)` ({name}`Complex.GammaIntegral_convergent`), and the scaling
$`t \mapsto c t` is Mathlib's {name}`MellinConvergent.comp_mul_left`. Its value $`c^{-z} \Gamma(z)`
is Mathlib's {name}`Complex.integral_cpow_mul_exp_neg_mul_Ioi`; at $`c = 1` it is $`\Gamma(z)`
({forward}`TauCeti.hasMellin_exp_neg`). Written against the multiplicative Haar measure $`dt / t`
({name}`TauCeti.multHaar`), these give integrability and evaluation of $`t^z e^{-c t}`
({forward}`TauCeti.integrable_multHaar_cpow_mul_exp_neg_mul`,
{forward}`TauCeti.integral_multHaar_cpow_mul_exp_neg_mul`) and their $`\Gamma_{\mathbb{R}}`
specialization for $`t^{z / 2} e^{-\pi a^2 t}`
({forward}`TauCeti.integrable_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq`,
{forward}`TauCeti.integral_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq`), which are the one-place
gamma integrals produced by Gaussians in Hecke's integral representations of zeta and L-functions.
The substitution $`u = t^2` gives the Gaussian form
$`\int t^w e^{-b t^2} \, dt / t = \Gamma(w / 2) b^{-w / 2} / 2`
({forward}`TauCeti.integral_multHaar_cpow_mul_exp_neg_mul_sq`).
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-- For $`c > 0` the Mellin transform of $`t \mapsto e^{-c t}` converges on
$`0 < \operatorname{Re} z`. -/
theorem mellinConvergent_exp_neg_mul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    MellinConvergent (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) z := by
  refine (MellinConvergent.comp_mul_left (f := fun t : ℝ ↦ (Real.exp (-t) : ℂ)) hc).mpr ?_
  exact (GammaIntegral_convergent hz).congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi

/-- Euler's integral as a Mellin transform: on $`0 < \operatorname{Re} z` the Mellin transform of
$`t \mapsto e^{-t}` converges and equals $`\Gamma(z)`. -/
theorem hasMellin_exp_neg {z : ℂ} (hz : 0 < z.re) :
    HasMellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) z (Gamma z) :=
  ⟨(GammaIntegral_convergent hz).congr_fun (fun t _ ↦ mul_comm _ _) measurableSet_Ioi,
    by rw [← GammaIntegral_eq_mellin, Gamma_eq_integral hz]⟩

/-- For $`c > 0` and $`0 < \operatorname{Re} z`,
{lean}`fun t : ℝ ↦ (t : ℂ) ^ z * (Real.exp (-(c * t)) : ℂ)` is integrable against $`dt / t`. -/
theorem integrable_multHaar_cpow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ z * (Real.exp (-(c * t)) : ℂ)) multHaar := by
  simpa only [smul_eq_mul] using integrable_multHaar_cpow_smul_iff.mpr
    (mellinConvergent_exp_neg_mul hc hz)

/-- For $`c \ge 0` and $`0 < \operatorname{Re} z`,
$`\int t^z \exp(-c t) \, dt / t = c^{-z} \Gamma(z)`. When $`c = 0`, $`t \mapsto t^z` is not
integrable against $`dt / t` and both sides vanish. -/
theorem integral_multHaar_cpow_mul_exp_neg_mul {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ, (t : ℂ) ^ z * (Real.exp (-(c * t)) : ℂ) ∂multHaar =
      (c : ℂ) ^ (-z) * Gamma z := by
  rcases hc.eq_or_lt with rfl | hc'
  · have hz0 : -z ≠ 0 := neg_ne_zero.mpr fun h ↦ by simp [h] at hz
    simp [integral_multHaar_cpow_eq_zero, zero_cpow hz0]
  · have h := integral_multHaar_cpow_smul (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) z
    simp only [smul_eq_mul, mellin, ofReal_exp, ofReal_neg, ofReal_mul c] at h ⊢
    rw [h, integral_cpow_mul_exp_neg_mul_Ioi hz hc', one_div, inv_cpow_ofReal_nonneg hc'.le,
      ← cpow_neg]

/-- For $`a \ne 0` and $`0 < \operatorname{Re} z`, $`t \mapsto t^{z / 2} \exp(-\pi a^2 t)` is
integrable against $`dt / t`. -/
theorem integrable_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq {a : ℝ} (ha : a ≠ 0) {z : ℂ}
    (hz : 0 < z.re) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ (z / 2) * (Real.exp (-(π * a ^ 2 * t)) : ℂ)) multHaar :=
  integrable_multHaar_cpow_mul_exp_neg_mul (by positivity) (by rw [div_ofNat_re]; exact half_pos hz)

/-- For $`a : \mathbb{R}` and $`0 < \operatorname{Re} z`,
$`\int t^{z / 2} \exp(-\pi a^2 t) \, dt / t = \Gamma_{\mathbb{R}}(z) |a|^{-z}`. When $`a = 0`,
$`t \mapsto t^{z / 2}` is not integrable against $`dt / t` and both sides vanish. -/
theorem integral_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq (a : ℝ) {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ, (t : ℂ) ^ (z / 2) * (Real.exp (-(π * a ^ 2 * t)) : ℂ) ∂multHaar =
      Gammaℝ z * ((|a| : ℝ) : ℂ) ^ (-z) := by
  have hz2 : 0 < (z / 2).re := by rw [div_ofNat_re]; exact half_pos hz
  rw [integral_multHaar_cpow_mul_exp_neg_mul (by positivity) hz2, ← sq_abs a, ofReal_mul,
    Complex.ofReal_mul_cpow Real.pi_pos.le, ofReal_pow, ofReal_pow_cpow (abs_nonneg a), Gammaℝ_def,
    neg_div, Nat.cast_ofNat, mul_neg, mul_div_cancel₀ _ two_ne_zero]
  ring

/-- $`\int t^w e^{-b t^2} \, dt / t = \Gamma(w / 2) b^{-w / 2} / 2` for $`b > 0` and
{lean}`re w > 0`: the substitution $`u = t^2` halves $`dt / t`. -/
theorem integral_multHaar_cpow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) {w : ℂ} (hw : 0 < w.re) :
    ∫ t, (t : ℂ) ^ w * (Real.exp (-(b * t ^ 2)) : ℂ) ∂multHaar =
      (1 / 2 : ℂ) * ((b : ℂ) ^ (-(w / 2)) * Gamma (w / 2)) := by
  have hw2 : 0 < (w / 2).re := by rw [div_ofNat_re]; exact half_pos hw
  set h : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (w / 2) * (Real.exp (-(b * u)) : ℂ)
  have hmap := map_multHaar_rpow (γ := 2) two_ne_zero
  have hh : AEStronglyMeasurable h (multHaar.map (· ^ (2 : ℝ))) :=
    ((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const_mul b).neg))).aestronglyMeasurable
  have key := integral_map (μ := multHaar) (measurable_id'.pow_const (2 : ℝ)).aemeasurable hh
  rw [hmap, integral_smul_measure, integral_multHaar_cpow_mul_exp_neg_mul hb.le hw2] at key
  rw [← integral_congr_ae (ae_pos_multHaar.mono fun t (ht : 0 < t) ↦ ?_)]
  · rw [← key]
    norm_num
  · simp only [h, Real.rpow_two]
    rw [ofReal_pow, ofReal_pow_cpow ht.le, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]

end TauCeti

namespace HasMellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Dilation of the Mellin variable preserves convergence and multiplies the transform by
$`a^{-s}`. -/
theorem comp_mul_right {f : ℝ → E} {s : ℂ} {m : E} (h : HasMellin f s m)
    {a : ℝ} (ha : 0 < a) : HasMellin (fun t ↦ f (t * a)) s ((a : ℂ) ^ (-s) • m) := by
  constructor
  · simpa only [mul_comm] using (MellinConvergent.comp_mul_left (f := f) (s := s) ha).mpr h.1
  · rw [mellin_comp_mul_right f s ha, h.2]

/-- Replacing $`f(t)` by $`c \cdot f(t / a)` for positive {lean}`a` preserves Mellin convergence
and multiplies the transform at {lean}`s` by $`c \cdot a^s`. -/
theorem const_smul_comp_div {f : ℝ → E} {s : ℂ} {m : E} (h : HasMellin f s m)
    (c : ℂ) {a : ℝ} (ha : 0 < a) :
    HasMellin (fun t ↦ c • f (t / a)) s ((c * (a : ℂ) ^ s) • m) := by
  have hd := h.comp_mul_right (inv_pos.mpr ha)
  have hc := hasMellin_const_smul hd.1 c
  rw [hd.2, ofReal_inv, inv_cpow_ofReal_nonneg ha.le, cpow_neg, inv_inv, ← mul_smul] at hc
  simpa only [div_eq_mul_inv] using hc

end HasMellin
