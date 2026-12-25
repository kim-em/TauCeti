/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import scripts.DocRoles

set_option doc.verso true

/-!
# Centred complex Gaussians with a prescribed pseudo-variance

A centred complex random variable $`w` with finite second moment has two second-order moments: its
variance $`E |w|^2` and its pseudo-variance $`E w^2`. The Cauchy–Schwarz inequality gives
$`\|E w^2\| \le E |w|^2`. This file constructs, for every $`v \ge 0` and $`\sigma` with
$`\|\sigma\| \le v`, a centred Gaussian law on $`\mathbb{C}` whose variance is $`v` and whose
pseudo-variance is $`\sigma`. Write $`\omega = \exp(i \arg(\sigma) / 2)`, so that
$`\omega^2 \|\sigma\| = \sigma`. The law is that of $`\omega (x + y i)` for independent real
Gaussians $`x` and $`y` of variances $`(v + \|\sigma\|) / 2` and $`(v - \|\sigma\|) / 2`.

At $`v = 1` and $`\sigma = 0` it is the standard proper complex Gaussian
{name}`TauCeti.Probability.properComplexGaussianScalar`. A general $`\sigma` gives the Gaussian
reference law for the Lindeberg replacement of random matrices with i.i.d. entries whose
pseudo-variance does not vanish.

## Main results

* {forward_lean (ns := TauCeti.Probability)}`complexGaussianScalar v σ`: the law of
  $`\omega (x + y i)` above, with
  {forward (full := TauCeti.Probability.complexGaussianScalar_def)}`complexGaussianScalar_def`.
* {forward (full := TauCeti.Probability.isGaussian_complexGaussianScalar)}`isGaussian_complexGaussianScalar`:
  it is a Gaussian measure on $`\mathbb{C}`, regarded as a real vector space.
* {forward (full := TauCeti.Probability.integral_id_complexGaussianScalar)}`integral_id_complexGaussianScalar`:
  its mean is $`0`.
* {forward (full := TauCeti.Probability.integral_sq_complexGaussianScalar)}`integral_sq_complexGaussianScalar`:
  for $`\|\sigma\| \le v`, its pseudo-variance $`E w^2` is $`\sigma`.
* {forward (full := TauCeti.Probability.integral_norm_sq_complexGaussianScalar)}`integral_norm_sq_complexGaussianScalar`:
  for $`\|\sigma\| \le v`, its variance $`E |w|^2` is $`v`.
* {forward (full := TauCeti.Probability.complexGaussianScalar_one_zero)}`complexGaussianScalar_one_zero`:
  the parameters $`v = 1`, $`\sigma = 0` give the standard proper complex Gaussian.

## References

* B. Picinbono, _Second-order complex random vectors and normal distributions_, IEEE Trans.
  Signal Process. 44 (1996), 2637–2640.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- The centred Gaussian law on $`\mathbb{C}` with variance {lean}`v` and pseudo-variance {lean}`σ`.
It is the law of $`\exp(i \arg(\sigma) / 2) (x + y i)` for independent real Gaussians $`x` and $`y`
of variances $`(v + \|\sigma\|) / 2` and $`(v - \|\sigma\|) / 2`. The moments are {lean}`v` and
{lean}`σ` only when $`\|\sigma\| \le v`; otherwise the second variance is truncated to $`0`. -/
def complexGaussianScalar (v : ℝ≥0) (σ : ℂ) : Measure ℂ :=
  ((gaussianReal 0 ((v + ‖σ‖) / 2).toNNReal).prod
      (gaussianReal 0 ((v - ‖σ‖) / 2).toNNReal)).map
    fun p ↦ exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I)

/-- A complex Gaussian with prescribed pseudo-variance is the law of the rotated complex
combination of two independent centred real Gaussians. -/
theorem complexGaussianScalar_def (v : ℝ≥0) (σ : ℂ) :
    complexGaussianScalar v σ =
      ((gaussianReal 0 ((v + ‖σ‖) / 2).toNNReal).prod
          (gaussianReal 0 ((v - ‖σ‖) / 2).toNNReal)).map
        fun p ↦ exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I) :=
  (rfl)

/-- The defining map is the real-linear map $`p \mapsto \omega (p_1 + p_2 i)`. -/
private theorem complexGaussianScalar_eq_map_clm (v : ℝ≥0) (σ : ℂ) :
    complexGaussianScalar v σ =
      ((gaussianReal 0 ((v + ‖σ‖) / 2).toNNReal).prod
          (gaussianReal 0 ((v - ‖σ‖) / 2).toNNReal)).map
        ⇑(exp ((arg σ / 2 : ℝ) * I) • (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) := by
  rw [complexGaussianScalar_def]
  congr 1
  ext p
  simp [equivRealProdCLM_symm_apply]

/-- A complex Gaussian with prescribed pseudo-variance is a Gaussian measure on $`\mathbb{C}`,
regarded as a real vector space. -/
instance isGaussian_complexGaussianScalar (v : ℝ≥0) (σ : ℂ) :
    IsGaussian (complexGaussianScalar v σ) := by
  rw [complexGaussianScalar_eq_map_clm]
  infer_instance

/-- The second moment of a complex Gaussian with prescribed pseudo-variance is finite. -/
theorem integrable_norm_sq_complexGaussianScalar (v : ℝ≥0) (σ : ℂ) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ 2) (complexGaussianScalar v σ) :=
  (IsGaussian.memLp_id (complexGaussianScalar v σ) 2 (by simp)).integrable_norm_pow (by simp)

/-- The first and second moments of the real coordinates under a product of centred real
Gaussians. -/
private theorem integral_prod_gaussianReal (a b : ℝ≥0) :
    let γ := (gaussianReal 0 a).prod (gaussianReal 0 b)
    (∫ p, p.1 ∂γ) = 0 ∧ (∫ p, p.2 ∂γ) = 0 ∧ (∫ p, p.1 ^ 2 ∂γ) = a ∧
      (∫ p, p.2 ^ 2 ∂γ) = b ∧ ∫ p, p.1 * p.2 ∂γ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [integral_fun_fst (f := fun x : ℝ ↦ x)]
  · simp [integral_fun_snd (f := fun x : ℝ ↦ x)]
  · simp [integral_fun_fst (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  · simp [integral_fun_snd (f := fun x : ℝ ↦ x ^ 2), integral_sq_gaussianReal]
  · simp [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]

/-- Integrability of the real coordinates and their squares under a product of real
Gaussians. -/
private theorem integrable_prod_gaussianReal (a b : ℝ≥0) :
    let γ := (gaussianReal 0 a).prod (gaussianReal 0 b)
    Integrable (fun p : ℝ × ℝ ↦ p.1) γ ∧ Integrable (fun p : ℝ × ℝ ↦ p.2) γ ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) γ ∧ Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) γ ∧
      Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) γ := by
  have h1 (c : ℝ≥0) : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 c) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h2 (c : ℝ≥0) : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 c) :=
    (memLp_id_gaussianReal 2).integrable_sq
  exact ⟨(h1 a).comp_fst _, (h1 b).comp_snd _, (h2 a).comp_fst _, (h2 b).comp_snd _,
    (h1 a).mul_prod (h1 b)⟩

/-- For $`\|\sigma\| \le v`, neither coordinate variance in {lean}`complexGaussianScalar v σ` is
truncated. -/
private theorem coe_toNNReal_variances_of_norm_le {v : ℝ≥0} {σ : ℂ} (hσ : ‖σ‖ ≤ v) :
    (((v + ‖σ‖) / 2).toNNReal : ℝ) = (v + ‖σ‖) / 2 ∧
      (((v - ‖σ‖) / 2).toNNReal : ℝ) = (v - ‖σ‖) / 2 :=
  ⟨Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by linarith)⟩

/-- A complex Gaussian with prescribed pseudo-variance is centred. -/
@[simp]
theorem integral_id_complexGaussianScalar (v : ℝ≥0) (σ : ℂ) :
    ∫ w, w ∂complexGaussianScalar v σ = 0 := by
  obtain ⟨h₁, h₂, -, -, -⟩ := integral_prod_gaussianReal ((v + ‖σ‖) / 2).toNNReal
    ((v - ‖σ‖) / 2).toNNReal
  obtain ⟨i₁, i₂, -, -, -⟩ := integrable_prod_gaussianReal ((v + ‖σ‖) / 2).toNNReal
    ((v - ‖σ‖) / 2).toNNReal
  rw [complexGaussianScalar_def, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_ofReal_add_ofReal_mul_I i₁ i₂]
  simp [h₁, h₂]

/-- For $`\|\sigma\| \le v`, the pseudo-variance $`E w^2` of {lean}`complexGaussianScalar v σ` is
{lean}`σ`. -/
theorem integral_sq_complexGaussianScalar {v : ℝ≥0} {σ : ℂ} (hσ : ‖σ‖ ≤ v) :
    ∫ w, w ^ 2 ∂complexGaussianScalar v σ = σ := by
  obtain ⟨ha, hb⟩ := coe_toNNReal_variances_of_norm_le hσ
  set a := ((v + ‖σ‖) / 2).toNNReal
  set b := ((v - ‖σ‖) / 2).toNNReal
  obtain ⟨-, -, h₁₁, h₂₂, h₁₂⟩ := integral_prod_gaussianReal a b
  obtain ⟨-, -, i₁₁, i₂₂, i₁₂⟩ := integrable_prod_gaussianReal a b
  have hab : (a : ℝ) - b = ‖σ‖ := by
    rw [ha, hb]
    ring
  have hω : exp ((arg σ / 2 : ℝ) * I) ^ 2 * ‖σ‖ = σ := by
    have h2 : ((2 : ℕ) : ℂ) * ((arg σ / 2 : ℝ) * I) = arg σ * I := by
      push_cast
      ring
    rw [← exp_natCast_mul, h2, mul_comm, norm_mul_exp_arg_mul_I]
  have hpt (p : ℝ × ℝ) : (exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I)) ^ 2 =
      exp ((arg σ / 2 : ℝ) * I) ^ 2 *
        (((p.1 ^ 2 - p.2 ^ 2 : ℝ) : ℂ) + ((2 * (p.1 * p.2) : ℝ) : ℂ) * I) := by
    generalize exp ((arg σ / 2 : ℝ) * I) = ω
    push_cast
    linear_combination ω ^ 2 * (p.2 : ℂ) ^ 2 * I_sq
  rw [complexGaussianScalar_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hpt]
  rw [integral_const_mul, integral_ofReal_add_ofReal_mul_I (i₁₁.sub' i₂₂) (i₁₂.const_mul 2),
    integral_sub i₁₁ i₂₂]
  simpa [integral_const_mul, h₁₁, h₂₂, h₁₂, hab] using hω

/-- For $`\|\sigma\| \le v`, the variance $`E |w|^2` of {lean}`complexGaussianScalar v σ` is
{lean}`v`. -/
theorem integral_norm_sq_complexGaussianScalar {v : ℝ≥0} {σ : ℂ} (hσ : ‖σ‖ ≤ v) :
    ∫ w, ‖w‖ ^ 2 ∂complexGaussianScalar v σ = v := by
  obtain ⟨ha, hb⟩ := coe_toNNReal_variances_of_norm_le hσ
  set a := ((v + ‖σ‖) / 2).toNNReal
  set b := ((v - ‖σ‖) / 2).toNNReal
  obtain ⟨-, -, h₁₁, h₂₂, -⟩ := integral_prod_gaussianReal a b
  obtain ⟨-, -, i₁₁, i₂₂, -⟩ := integrable_prod_gaussianReal a b
  have hpt (p : ℝ × ℝ) :
      ‖exp ((arg σ / 2 : ℝ) * I) * (p.1 + p.2 * I)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, ← normSq_eq_norm_sq, normSq_add_mul_I]
  rw [complexGaussianScalar_def, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [hpt]
  rw [integral_add i₁₁ i₂₂]
  linarith

/-- The complex Gaussian with variance $`1` and pseudo-variance $`0` is the standard proper complex
Gaussian. -/
@[simp]
theorem complexGaussianScalar_one_zero :
    complexGaussianScalar 1 0 = properComplexGaussianScalar := by
  have h : properComplexGaussianScalar =
      (properComplexGaussianScalar.map fun z ↦ (z.re, z.im)).map
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, re_add_im]
  have hhalf : ((1 / 2 : ℝ)).toNNReal = 1 / 2 := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by norm_num)]
    norm_num
  rw [h, map_re_im_properComplexGaussianScalar, complexGaussianScalar_def]
  norm_num [hhalf]

end TauCeti.Probability
