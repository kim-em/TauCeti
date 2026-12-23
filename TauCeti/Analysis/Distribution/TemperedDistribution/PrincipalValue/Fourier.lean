/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.PrincipalValue.Basic
public import TauCeti.MeasureTheory.Measure.TemperateGrowth
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transforms of $`1 / (x \pm i_0)` and $`\operatorname{PV}(1/x)`

With Mathlib's Fourier transform $`\mathcal{F} f(\xi) = \int e^{-2\pi i x \xi} f(x) \, dx`, the
boundary values of $`1 / z` on the real axis have the Fourier transforms

$`\mathcal{F}(1 / (x - i_0)) = 2\pi i \, 1_{\xi < 0}`,
$`\mathcal{F}(1 / (x + i_0)) = -2\pi i \, 1_{\xi > 0}`

({forward}`TemperedDistribution.fourier_invSubI0` and
{forward}`TemperedDistribution.fourier_invAddI0`), where $`1_{\xi < 0}` and $`1_{\xi > 0}` are the
indicator functions of the two half-lines, that is, the tempered distributions of Lebesgue measure
restricted to them. Averaging, the principal value has the Fourier transform
$`\mathcal{F} \operatorname{PV}(1/x) = -\pi i \operatorname{sign} \xi`
({forward}`TemperedDistribution.fourier_principalValueInv`). Dually, the inverse Fourier transforms
of these indicator functions are $`(2\pi i)^{-1} / (x - i_0)` and $`-(2\pi i)^{-1} / (x + i_0)`
({forward}`TemperedDistribution.fourierInv_toTemperedDistribution_restrict_Iio` and
{forward}`TemperedDistribution.fourierInv_toTemperedDistribution_restrict_Ioi`). These are the
distributions with one-sided spectrum on the line: the positive- and negative-frequency parts of
$`\delta`, which add up to $`\delta` by {name}`TemperedDistribution.invAddI0_sub_invSubI0`.

The angular transform $`F_p u(p) = \int e^{-ipx} u(x) \, dx` is $`\mathcal{F} u(p / 2\pi)`, and the
half-lines are invariant under this rescaling, so the same formulas hold for $`F_p` with $`\xi`
replaced by $`p`.

The proof regularizes. For $`\varepsilon > 0`,

$`1 / (x - i\varepsilon) = 2\pi i \int_{\xi < 0} e^{2\pi (\varepsilon + i x) \xi} \, d\xi`

({name}`TauCeti.inv_ofReal_sub_ofReal_mul_I_eq_integral`), so by Fubini and Fourier inversion,
$`\int \mathcal{F} g(x) / (x - i\varepsilon) \, dx = 2\pi i \int_{\xi < 0} e^{2\pi\varepsilon\xi} g(\xi) \, d\xi`
for every Schwartz function $`g`
({forward}`TemperedDistribution.integral_fourier_mul_inv_sub_mul_I`): the Fourier transform of
$`1 / (x - i\varepsilon)` is $`2\pi i \, e^{2\pi\varepsilon\xi} 1_{\xi < 0}`. As
$`\varepsilon \to 0^+` the left side tends to $`(1 / (x - i_0)) (\mathcal{F} g)` by the
Sokhotski–Plemelj formula ({name}`TemperedDistribution.tendsto_integral_mul_inv_sub_mul_I`) and the
right side to $`2\pi i \int_{\xi < 0} g(\xi) \, d\xi` by dominated convergence. The transform of
$`1 / (x + i_0)` then follows from the jump $`1 / (x + i_0) - 1 / (x - i_0) = -2\pi i \, \delta` and
$`\mathcal{F} \delta = 1`.

## References

* I. M. Gel'fand, G. E. Shilov, _Generalized Functions, Volume 1_, Chapter II, §2.3.
* R. E. Borcherds, A. Barnard, _Lectures on quantum field theory_, §6.
-/

public section

noncomputable section

open Filter MeasureTheory Set Complex Topology
open scoped SchwartzMap Real FourierTransform

namespace TemperedDistribution

/-- The kernel $`\mathcal{F} g(x) e^{2\pi (\varepsilon + i x) \xi}` is integrable on
$`\mathbb{R} \times (-\infty, 0)` for $`\varepsilon > 0`. -/
private theorem integrable_fourier_mul_cexp (g : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (Function.uncurry fun (x ξ : ℝ) ↦ 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ))
      (volume.prod (volume.restrict (Iio 0))) := by
  have hexp : IntegrableOn (fun ξ : ℝ ↦ Real.exp (2 * π * ε * ξ)) (Iio 0) :=
    (integrableOn_exp_mul_Iic (by positivity) 0).mono_set Iio_subset_Iic_self
  refine ((𝓕 g).integrable.norm.mul_prod hexp).mono' (by fun_prop) (.of_forall fun p ↦ ?_)
  obtain ⟨x, ξ⟩ := p
  simp [Complex.norm_exp]

/-- Fourier inversion against a damped exponential:
$`\int \mathcal{F} g(x) e^{2\pi (\varepsilon + i x) \xi} \, dx = e^{2\pi\varepsilon\xi} g(\xi)`. -/
private theorem integral_fourier_mul_cexp_eq (g : 𝓢(ℝ, ℂ)) (ε ξ : ℝ) :
    ∫ x : ℝ, 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ) = (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by
  have hinv : 𝓕⁻ (𝓕 (g : ℝ → ℂ)) ξ = g ξ := by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
      FourierTransform.fourierInv_fourier_eq]
  rw [← hinv, Real.fourierInv_eq', ← SchwartzMap.fourier_coe, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, Real.inner_apply, ofReal_exp]
  rw [← mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  ring

/-- *The Fourier transform of $`1 / (x - i\varepsilon)`, pairing form.* For $`\varepsilon > 0` and a
Schwartz function {lean}`g`,
$`\int \mathcal{F} g(x) / (x - i\varepsilon) \, dx = 2\pi i \int_{\xi < 0} e^{2\pi\varepsilon\xi} g(\xi) \, d\xi`:
the Fourier transform of $`1 / (x - i\varepsilon)` is
$`2\pi i \, e^{2\pi\varepsilon\xi} 1_{\xi < 0}`. -/
theorem integral_fourier_mul_inv_sub_mul_I (g : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, 𝓕 g x * ((x : ℂ) - ε * I)⁻¹ =
      2 * π * I * ∫ ξ in Iio (0 : ℝ), (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by
  -- Write `1 / (x - iε)` as an integral over `ξ < 0` and exchange the integrals.
  calc ∫ x : ℝ, 𝓕 g x * ((x : ℂ) - ε * I)⁻¹
      = 2 * π * I * ∫ x : ℝ, ∫ ξ in Iio (0 : ℝ), 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [TauCeti.inv_ofReal_sub_ofReal_mul_I_eq_integral hε, integral_const_mul]
        ring
    _ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), ∫ x : ℝ, 𝓕 g x * cexp (2 * π * (ε + x * I) * ξ) := by
        rw [integral_integral_swap (integrable_fourier_mul_cexp g hε)]
    _ = 2 * π * I * ∫ ξ in Iio (0 : ℝ), (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by
        congr 1
        exact integral_congr_ae (.of_forall fun ξ ↦ integral_fourier_mul_cexp_eq g ε ξ)

/-- As $`\varepsilon \to 0^+`,
$`\int_{\xi < 0} e^{2\pi\varepsilon\xi} g(\xi) \, d\xi \to \int_{\xi < 0} g(\xi) \, d\xi`, by
dominated convergence. -/
private theorem tendsto_setIntegral_Iio_exp_mul (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ in Iio (0 : ℝ), (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ in Iio (0 : ℝ), g ξ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖g ξ‖)
    (.of_forall fun ε ↦ by fun_prop) ?_ g.integrable.norm.integrableOn
    (.of_forall fun ξ ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_restrict_of_forall_mem measurableSet_Iio fun ξ (hξ : ξ < 0) ↦ ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hξ.le
  · have h : Continuous fun ε : ℝ ↦ (Real.exp (2 * π * ε * ξ) : ℂ) * g ξ := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- *The Fourier transform of $`1 / (x - i_0)`*:
$`\mathcal{F}(1 / (x - i_0)) = 2\pi i \, 1_{\xi < 0}`, where $`1_{\xi < 0}` is the tempered
distribution of Lebesgue measure on the negative half-line. -/
theorem fourier_invSubI0 :
    𝓕 invSubI0 = (2 * π * I) • (volume.restrict (Iio (0 : ℝ))).toTemperedDistribution := by
  ext g
  have h : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, 𝓕 g x * ((x : ℂ) - ε * I)⁻¹) (𝓝[>] 0)
      (𝓝 (2 * π * I * ∫ ξ in Iio (0 : ℝ), g ξ)) := by
    refine ((tendsto_setIntegral_Iio_exp_mul g).const_mul (2 * π * I)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integral_fourier_mul_inv_sub_mul_I g hε).symm
  have hlim := tendsto_integral_mul_inv_sub_mul_I (𝓕 g)
  rw [← invSubI0_apply] at hlim
  rw [fourier_apply, tendsto_nhds_unique hlim h]
  simp

/-- *The Fourier transform of $`1 / (x + i_0)`*:
$`\mathcal{F}(1 / (x + i_0)) = -2\pi i \, 1_{\xi > 0}`, where $`1_{\xi > 0}` is the tempered
distribution of Lebesgue measure on the positive half-line. -/
theorem fourier_invAddI0 :
    𝓕 invAddI0 = (-2 * π * I) • (volume.restrict (Ioi (0 : ℝ))).toTemperedDistribution := by
  have h := congrArg 𝓕 invAddI0_sub_invSubI0
  rw [FourierTransform.fourier_sub, FourierTransform.fourier_smul, fourier_delta_zero,
    fourier_invSubI0, sub_eq_iff_eq_add] at h
  rw [h]
  ext g
  -- Split `∫ g` into the integrals over `ξ < 0` and `ξ ≥ 0`.
  have hsplit :=
    integral_add_compl (measurableSet_Iio (a := (0 : ℝ))) (g.integrable (μ := volume))
  rw [compl_Iio, integral_Ici_eq_integral_Ioi] at hsplit
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.toTemperedDistribution_apply]
  linear_combination (-2 * π * I) * hsplit.symm

/-- *The Fourier transform of $`\operatorname{PV}(1/x)`*:
$`\mathcal{F} \operatorname{PV}(1/x) = \pi i (1_{\xi < 0} - 1_{\xi > 0}) = -\pi i \operatorname{sign} \xi`.
-/
theorem fourier_principalValueInv :
    𝓕 principalValueInv = (π * I) • ((volume.restrict (Iio (0 : ℝ))).toTemperedDistribution -
      (volume.restrict (Ioi (0 : ℝ))).toTemperedDistribution) := by
  have h := congrArg 𝓕 invAddI0_add_invSubI0
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, fourier_invAddI0,
    fourier_invSubI0] at h
  ext g
  have hg := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u g) h
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul] at hg ⊢
  linear_combination -hg / 2

/-- The inverse Fourier transform of the indicator function $`1_{\xi < 0}` of the negative half-line
is $`(2\pi i)^{-1} / (x - i_0)`. -/
theorem fourierInv_toTemperedDistribution_restrict_Iio :
    𝓕⁻ (volume.restrict (Iio (0 : ℝ))).toTemperedDistribution = (2 * π * I)⁻¹ • invSubI0 := by
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢'(ℝ, ℂ)) ((2 * π * I)⁻¹ • invSubI0),
    FourierTransform.fourier_smul, fourier_invSubI0, smul_smul, inv_mul_cancel₀ h2πI, one_smul]

/-- The inverse Fourier transform of the indicator function $`1_{\xi > 0}` of the positive half-line
is $`-(2\pi i)^{-1} / (x + i_0)`. -/
theorem fourierInv_toTemperedDistribution_restrict_Ioi :
    𝓕⁻ (volume.restrict (Ioi (0 : ℝ))).toTemperedDistribution = -(2 * π * I)⁻¹ • invAddI0 := by
  have h2πI : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢'(ℝ, ℂ)) (-(2 * π * I)⁻¹ • invAddI0),
    FourierTransform.fourier_smul, fourier_invAddI0, smul_smul,
    show -(2 * π * I)⁻¹ * (-2 * π * I) = 1 by field_simp [h2πI], one_smul]

end TemperedDistribution
