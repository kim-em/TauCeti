/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Weighted
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# The Littlewood–Paley form of the homogeneous Sobolev seminorm

Let $`\varphi` be a bump function on a finite-dimensional real inner product space $`V`, and let
$`P_j`, $`j \in \mathbb{Z}`, be the $`L^2` Fourier multipliers whose symbols are the homogeneous
Littlewood–Paley cutoffs $`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)`
({name}`ContDiffBump.littlewoodPaley`). For $`f \in L^2(V, F)` and a real $`s`, the homogeneous
Sobolev norm of $`f` has two standard expressions: the Fourier-side seminorm

$`|f|_{\dot H^s} = \| \|2\pi\xi\|^s \mathcal{F} f \|_{L^2}`
({name}`MeasureTheory.Lp.eHomogeneousSobolevNorm`),

and the Littlewood–Paley form $`(\sum_j 2^{2js} \|P_j f\|_2^2)^{1/2}`, which is the norm of $`f` in
the homogeneous Besov space $`\dot B^s_{2,2}` written through its blocks. This file proves that they
are equivalent, with constants depending only on $`\varphi` and $`s`:

$`(\sum_j 2^{2js} \|P_j f\|_2^2)^{1/2} \le C |f|_{\dot H^s}`
({forward}`ContDiffBump.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm`), and, on a nontrivial
space,

$`|f|_{\dot H^s} \le C (\sum_j 2^{2js} \|P_j f\|_2^2)^{1/2}`
({forward}`ContDiffBump.exists_eHomogeneousSobolevNorm_le_mul_tsum_sq_rpow`),

as extended nonnegative reals, so either side is finite exactly when the other is. Both hold for
every real $`s`, of either sign. Estimates stated with the Littlewood–Paley form, such as the
Strichartz estimates of {module -checked}`TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz`, therefore
hold with the Fourier-side seminorm.

## The argument

By Plancherel's theorem, $`\|P_j f\|_2^2 = \int \psi_j(\xi)^2 \|\mathcal{F} f(\xi)\|^2 \, d\xi`, so
by monotone convergence

$`\sum_j 2^{2js} \|P_j f\|_2^2 = \int \left(\sum_j ((2^j)^s \psi_j(\xi))^2\right) \|\mathcal{F} f(\xi)\|^2 \, d\xi`

({forward}`ContDiffBump.tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral`), while
$`|f|^2_{\dot H^s} = \int ((2\pi\|\xi\|)^s)^2 \|\mathcal{F} f(\xi)\|^2 \, d\xi`. The weights are
comparable at every $`\xi \ne 0` ({name}`ContDiffBump.exists_tsum_rpow_mul_littlewoodPaley_sq_le`,
{name}`ContDiffBump.exists_rpow_sq_le_mul_tsum_rpow_mul_littlewoodPaley_sq`), since $`\psi_j` is
supported where $`\|\xi\| \approx 2^j`; the origin is a null set on a nontrivial space.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.4 (homogeneous Besov spaces, $`\dot B^s_{2,2} = \dot H^s`).
-/

public section

open MeasureTheory Filter Real
open scoped FourierTransform ENNReal NNReal

namespace ContDiffBump

variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] (φ : ContDiffBump (0 : V))

/-- *Plancherel's identity for the weighted Littlewood–Paley blocks.* For every real {lean}`s` and
$`f \in L^2(V, F)`,

$`\sum_j ((2^j)^s \|P_j f\|_2)^2 = \int \left(\sum_j ((2^j)^s \psi_j(\xi))^2\right) \|\mathcal{F} f(\xi)\|^2 \, d\xi`

as extended nonnegative reals, where $`P_j` is the $`L^2` Fourier multiplier with any symbol in
$`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral (s : ℝ)
    {m : ℤ → Lp ℂ ∞ (volume : Measure V)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (f : Lp F 2 (volume : Measure V)) :
    ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (∑' j : ℤ, (((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
  -- Each weighted block is a single integral, by Plancherel's theorem.
  have hblock (j : ℤ) :
      (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) * ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 =
        ∫⁻ ξ, ENNReal.ofReal ((((2 : ℝ) ^ j) ^ s * φ.littlewoodPaley j ξ) ^ 2) *
          ‖(𝓕 f : Lp F 2 (volume : Measure V)) ξ‖ₑ ^ 2 := by
    have hw : 0 ≤ ((2 : ℝ) ^ j) ^ s := Real.rpow_nonneg (zpow_pos two_pos j).le s
    have hP : ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ =
        eLpNorm (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure V)) ξ)
          2 volume := by
      rw [← Lp.eLpNorm_fourier_eq, Lp.fourier_fourierMultiplierCLM]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (m j) (𝓕 f), hm j] with ξ h₁ h₂
      rw [h₁, Pi.smul_apply', h₂]
    have hmeas : AEStronglyMeasurable
        (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure V)) ξ) volume :=
      (φ.contDiff_ofReal_littlewoodPaley (n := 0) j).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable _)
    rw [hP, mul_pow, TauCeti.eLpNorm_two_sq_eq_lintegral hmeas,
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun ξ ↦ ?_
    -- Write both weights as extended norms of reals.
    simp [← Real.eNorm_of_nonneg hw, ENNReal.ofReal_mul (sq_nonneg _),
      ← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_smul, ← Complex.coe_algebraMap, mul_pow,
      mul_assoc, -littlewoodPaley_apply]
  simp only [hblock]
  rw [← lintegral_tsum fun j ↦ ?_]
  · refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg _)
      (φ.summable_rpow_mul_littlewoodPaley_sq s ξ)]
  · exact (ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (φ.contDiff_littlewoodPaley (n := 0) j).continuous.measurable).pow_const 2)).aemeasurable.mul
        ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)

/-- *The Littlewood–Paley form is bounded by the homogeneous Sobolev seminorm.* For every real
{lean}`s` there is $`C`, depending only on {lean}`φ` and {lean}`s`, such that for every
$`f \in L^2(V, F)`,

$`(\sum_j 2^{2js} \|P_j f\|_2^2)^{1/2} \le C |f|_{\dot H^s}`,

where $`P_j` is the $`L^2` Fourier multiplier with any symbol in $`L^{\infty}` almost everywhere
equal to $`\psi_j`. -/
theorem exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (s : ℝ) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) ≤
          C * Lp.eHomogeneousSobolevNorm f s := by
  obtain ⟨A, hA0, hA⟩ := φ.exists_tsum_rpow_mul_littlewoodPaley_sq_le s
  have h2π : 0 < 2 * π := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = A / ((2 * π) ^ s) ^ 2 := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨NNReal.sqrt K, fun m hm f ↦ ?_⟩
  -- Squared, this compares the integrals of `𝓕 f` against the two weights.
  have hsq : ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
      ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 ≤ K * Lp.eHomogeneousSobolevNorm f s ^ 2 := by
    rw [φ.tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral s hm,
      Lp.eHomogeneousSobolevNorm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    rw [← mul_assoc]
    gcongr
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hA ξ).trans_eq ?_)
    rw [Real.mul_rpow h2π.le (norm_nonneg ξ), hK]
    field_simp
  calc _ ≤ (K * Lp.eHomogeneousSobolevNorm f s ^ 2) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = NNReal.sqrt K * Lp.eHomogeneousSobolevNorm f s := by
        rw [ENNReal.coe_mul_rpow_inv_two, ← one_div (2 : ℝ), ENNReal.sq_rpow_one_half]

/-- *The homogeneous Sobolev seminorm is bounded by the Littlewood–Paley form.* On a nontrivial
space, for every real {lean}`s` there is $`C`, depending only on {lean}`φ` and {lean}`s`, such that
for every $`f \in L^2(V, F)`,

$`|f|_{\dot H^s} \le C (\sum_j 2^{2js} \|P_j f\|_2^2)^{1/2}`,

where $`P_j` is the $`L^2` Fourier multiplier with any symbol in $`L^{\infty}` almost everywhere
equal to $`\psi_j`. On the zero space every cutoff vanishes, so the Littlewood–Paley form is $`0`,
while $`|f|_{\dot H^0} = \|f\|_2`. -/
theorem exists_eHomogeneousSobolevNorm_le_mul_tsum_sq_rpow [Nontrivial V] (s : ℝ) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure V),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp F 2 (volume : Measure V),
        Lp.eHomogeneousSobolevNorm f s ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
            ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := φ.exists_rpow_sq_le_mul_tsum_rpow_mul_littlewoodPaley_sq s
  have h2π : 0 < 2 * π := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ) = ((2 * π) ^ s) ^ 2 * B := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨NNReal.sqrt K, fun m hm f ↦ ?_⟩
  set X := ∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
    ‖Lp.fourierMultiplierCLM F (m j) f‖ₑ) ^ 2 with hX
  -- Squared, this compares the integrals of `𝓕 f` against the two weights, which are comparable
  -- off the origin, a null set.
  have hsq : Lp.eHomogeneousSobolevNorm f s ^ 2 ≤ K * X := by
    rw [hX, φ.tsum_sq_ofReal_rpow_mul_enorm_fourierMultiplierCLM_eq_lintegral s hm,
      Lp.eHomogeneousSobolevNorm_sq_eq_lintegral, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : V))] with ξ hξ
    rw [← mul_assoc]
    gcongr
    rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow h2π.le (norm_nonneg ξ), hK, mul_pow, mul_assoc]
    gcongr
    exact hB ξ hξ
  calc _ = (Lp.eHomogeneousSobolevNorm f s ^ 2) ^ (2⁻¹ : ℝ) := by
        rw [← one_div (2 : ℝ), ENNReal.sq_rpow_one_half]
    _ ≤ (K * X) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = NNReal.sqrt K * X ^ (2⁻¹ : ℝ) := ENNReal.coe_mul_rpow_inv_two K X

end ContDiffBump
