/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Scattering.Plancherel.Equality
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Translation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import scripts.DocRoles

set_option doc.verso true

/-!
# Convergence of truncations of the non-linear Fourier transform

Let $`q` be square-integrable on $`[0, \infty)` and let $`q^*` be the boundary function of its
non-linear Fourier transform ({name}`TauCeti.diracNonlinearFourierBoundary`). For $`T \ge 0` the
truncated potential $`q \cdot 1_{(0, T)}` has transform with boundary function
$`\rho(T, x) = b(T, x) / a(T, x)` ({name}`TauCeti.diracNonlinearFourierBoundary_eq_of_ae_eq_zero`).
This file proves that these truncated transforms converge to $`q^*` as $`T \to \infty`, with a rate,
and that the logarithmic moduli $`\log |a(T, \cdot)|` of the finite-time transmission coefficients
converge to the boundary values $`\log |a(\infty, \cdot)|` in $`L^1(\mathbb{R})`.

## Main results

* {forward}`TauCeti.lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le`: the
  rate $`\|q^* - \rho(T, \cdot)\|^2_{L^2(\mathbb{R})} \le 4\pi \int_T^\infty |q|^2`;
* {forward}`TauCeti.tendsto_lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq`
  and {forward}`TauCeti.tendstoInMeasure_diracScatteringRho`: hence $`\rho(T, \cdot) \to q^*` in
  $`L^2(\mathbb{R})`, and in measure for every measure $`\mu \le dx` on $`\mathbb{R}`, such as the
  Poisson measure $`dx / (1 + x^2)` or Lebesgue measure on a bounded interval;
* {forward}`TauCeti.ae_eq_diracNonlinearFourierBoundary_of_tendsto`: up to null sets, $`q^*` is the
  only $`L^2(\mathbb{R})` limit of the truncated transforms;
* {forward}`TauCeti.exists_diracNonlinearFourier_plancherel`: *the non-linear Plancherel theorem*,
  in a form which does not mention the upper half-plane: there is a measurable $`F` with $`|F| < 1`
  almost everywhere, $`\|F - \rho(T, \cdot)\|^2_{L^2(\mathbb{R})} \le 4\pi \int_T^\infty |q|^2` for
  every $`T \ge 0` and $`\int_{\mathbb{R}} -\log(1 - |F(x)|^2) \, dx = \pi \int_0^\infty |q|^2`;
* {forward}`TauCeti.tendsto_integral_abs_log_norm_diracScatteringABoundary_sub_log_norm_diracScatteringA`:
  $`\log |a(T, \cdot)| \to \log |a(\infty, \cdot)|` in $`L^1(\mathbb{R})`.

## Implementation notes

By the concatenation law at the boundary
({name}`TauCeti.ae_diracNonlinearFourierBoundary_eq_add_div`), almost everywhere
$`q^* = (u \rho_2 + \rho_1) / (1 + u \rho_2 \overline{\rho_1})`, where $`\rho_1 = \rho(T, \cdot)`,
$`|u| = 1` and $`\rho_2` is the boundary function of the transform of the tail $`q(T + \cdot)`. The
Moebius bound {name}`TauCeti.norm_div_one_sub_conj_mul_add_le` gives
$`|q^* - \rho_1| \le |\rho_2| (1 + |\rho_1|) \le 2 |\rho_2|`, and
$`|\rho_2|^2 \le -\log(1 - |\rho_2|^2) \le 2 \log |a_2|`, where $`a_2` is the boundary transmission
of the tail. The Plancherel inequality for the tail bounds $`\int \log |a_2|` by
$`(\pi/2) \int_T^\infty |q|^2`.

For the logarithms,
$`\log |a(\infty, \cdot)| - \log |a(T, \cdot)| = \log |a_2| + \log |1 + u \rho_2 \overline{\rho_1}|`,
and for every $`\varepsilon > 0` the cross term is at most
$`\varepsilon \log |a(T, \cdot)| + \varepsilon^{-1} \log |a_2|` in absolute value
({name}`TauCeti.ae_abs_log_norm_diracScatteringABoundary_sub_sub_le`). Integrating,
$`\int \bigl|\log |a(\infty, x)| - \log |a(T, x)|\bigr| \, dx \le (\pi/2) \left(\varepsilon \int_0^\infty |q|^2 + (1 + \varepsilon^{-1}) \int_T^\infty |q|^2\right)`.

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §5: the convergence of truncations in measure and of $`\log |a(T, \cdot)|`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Real Topology

namespace TauCeti

variable {q : ℝ → ℂ}

variable (hq : MemLp q 2 (volume.restrict (Ici 0)))
include hq

/-- For a square-integrable potential, a time $`T \ge 0` and almost every real $`x`, the boundary
function $`q^*` of the non-linear Fourier transform differs from the truncated transform
$`\rho(T, x)` by at most twice the boundary function of the transform of the tail $`q(T + \cdot)`.
-/
theorem ae_norm_diracNonlinearFourierBoundary_sub_diracScatteringRho_le {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ x : ℝ, ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ ≤
      2 * ‖diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x‖ := by
  have hI : IntegrableOn q (Icc 0 T) := hq.integrableOn_Icc_of_Ici one_le_two
  filter_upwards [ae_diracNonlinearFourierBoundary_eq_add_div hq hT,
    ae_norm_diracNonlinearFourierBoundary_lt_one (hq.comp_add_left_restrict_Ici_of_nonneg hT)]
    with x hx hρ₂
  have hu := norm_exp_mul_conj_diracScatteringA_div_eq_one hI hT x
  set u := exp (2 * I * (T * x)) * conj (diracScatteringA q T x) / diracScatteringA q T x
  set ρ₂ := diracNonlinearFourierBoundary (fun u ↦ q (T + u)) x
  set ρ₁ := diracScatteringRho q T x
  have hρ₁ : ‖ρ₁‖ < 1 := norm_diracScatteringRho_lt_one hI hT (by simp)
  have huρ : ‖u * ρ₂‖ = ‖ρ₂‖ := by rw [norm_mul, hu, one_mul]
  have h := norm_div_one_sub_conj_mul_add_le (z := u * ρ₂) (w := -ρ₁) (huρ ▸ hρ₂.le)
    (by rw [norm_neg]; exact hρ₁.le)
  have heq : (u * ρ₂ - -ρ₁) / (1 - conj (-ρ₁) * (u * ρ₂)) + -ρ₁ =
      (u * ρ₂ + ρ₁) / (1 + u * ρ₂ * conj ρ₁) - ρ₁ := by
    rw [map_neg]
    ring
  rw [heq, huρ, norm_neg] at h
  rw [hx]
  nlinarith [norm_nonneg ρ₂]

/-- *The rate of convergence of truncations.* For a potential square-integrable on $`[0, \infty)`
and $`T \ge 0`, the boundary function $`q^*` of the non-linear Fourier transform and the transform
$`\rho(T, \cdot) = b(T, \cdot) / a(T, \cdot)` of the truncation $`q \cdot 1_{(0, T)}` satisfy
$`\|q^* - \rho(T, \cdot)\|^2_{L^2(\mathbb{R})} \le 4\pi \int_T^\infty |q|^2`. -/
theorem lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le {T : ℝ}
    (hT : 0 ≤ T) :
    ∫⁻ x : ℝ, ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hT
  have hL := ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq₂
  have hint := (integrable_log_norm_diracScatteringABoundary hq₂).const_mul 8
  have hnn : 0 ≤ᵐ[volume] fun x ↦
      8 * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖ :=
    hL.mono fun x hx ↦ by
      simp only [Pi.zero_apply]
      linarith [hx.1, hx.2]
  calc ∫⁻ x : ℝ, ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ₑ ^ 2
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal
          (8 * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_norm_diracNonlinearFourierBoundary_sub_diracScatteringRho_le hq hT,
          ae_norm_diracNonlinearFourierBoundary_lt_one hq₂, hL] with x hx hlt hLx
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        -- `|q^* - ρ₁|² ≤ 4 |ρ₂|² ≤ 4 (-log (1 - |ρ₂|²)) ≤ 8 log |a₂|`
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hx 2
        have hlog := Real.neg_log_one_sub_sub_nonneg
          (pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero)
        nlinarith [hLx.2]
    _ = ENNReal.ofReal
          (∫ x, 8 * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ ≤ ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul]
        nlinarith [integral_log_norm_diracScatteringABoundary_comp_add_le hq hT]

/-- *Convergence of truncations in $`L^2(\mathbb{R})`.* For a potential square-integrable on
$`[0, \infty)`, the transforms $`\rho(T, \cdot)` of the truncations converge to $`q^*` in
$`L^2(\mathbb{R})` as $`T \to \infty`. -/
theorem tendsto_lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq :
    Tendsto (fun T ↦ ∫⁻ x : ℝ,
      ‖diracNonlinearFourierBoundary q x - diracScatteringRho q T x‖ₑ ^ 2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2)) atTop
      (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_integral_Ioi_zero (f := fun s ↦ ‖q s‖ ^ 2) (μ := volume)
      tendsto_id).const_mul (4 * π)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ((eventually_ge_atTop 0).mono fun _ hT ↦
      lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le hq hT)

/-- If the truncated transforms $`\rho(T, \cdot)` converge in $`L^2(\mathbb{R})` to an almost
everywhere strongly measurable {lean}`F`, then they converge to {lean}`F` in measure for every
measure $`\mu \le dx`. -/
private theorem tendstoInMeasure_diracScatteringRho_of_tendsto {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F)
    (h : Tendsto (fun T ↦ ∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2) atTop (𝓝 0))
    {μ : Measure ℝ} (hμ : μ ≤ volume) :
    TendstoInMeasure μ (fun T (x : ℝ) ↦ diracScatteringRho q T x) atTop F := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero ?_
  have h' : Tendsto (fun T ↦ (∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2) ^ (1 / (2 : ℝ)))
      atTop (𝓝 0) := by
    have h₁ := ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0).comp h
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hρ : AEStronglyMeasurable (fun x : ℝ ↦ diracScatteringRho q T x) :=
    ((continuousOn_diracScatteringRho (hq.integrableOn_Icc_of_Ici one_le_two) hT).comp_continuous
      continuous_ofReal fun _ ↦ by simp).aestronglyMeasurable
  refine (eLpNorm_mono_measure _ hμ).trans_eq ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hρ.sub hF)]
  simp_rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.sub_apply, eNorm_sub_rev]

/-- *Convergence of truncations in measure.* For a potential square-integrable on $`[0, \infty)`,
the transforms $`\rho(T, \cdot)` of the truncations converge to $`q^*` in measure as
$`T \to \infty`, for every measure $`\mu \le dx` on $`\mathbb{R}`: for instance the Poisson measure
$`dx / (1 + x^2)` ({name}`TauCeti.upperHalfPlanePoissonMeasure_le_volume`) or Lebesgue measure on a
bounded interval.
-/
theorem tendstoInMeasure_diracScatteringRho {μ : Measure ℝ} (hμ : μ ≤ volume) :
    TendstoInMeasure μ (fun T (x : ℝ) ↦ diracScatteringRho q T x) atTop
      (diracNonlinearFourierBoundary q) :=
  tendstoInMeasure_diracScatteringRho_of_tendsto hq
    (aestronglyMeasurable_diracNonlinearFourierBoundary hq)
    (tendsto_lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq hq) hμ

/-- *Uniqueness of the limit of truncations.* For a potential square-integrable on $`[0, \infty)`,
every almost everywhere strongly measurable $`L^2(\mathbb{R})` limit of the truncated transforms
$`\rho(T, \cdot)` agrees almost everywhere with the boundary function $`q^*` of the non-linear
Fourier transform. -/
theorem ae_eq_diracNonlinearFourierBoundary_of_tendsto {F : ℝ → ℂ}
    (hF : AEStronglyMeasurable F)
    (h : Tendsto (fun T ↦ ∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2) atTop (𝓝 0)) :
    F =ᵐ[volume] diracNonlinearFourierBoundary q :=
  tendstoInMeasure_ae_unique (tendstoInMeasure_diracScatteringRho_of_tendsto hq hF h le_rfl)
    (tendstoInMeasure_diracScatteringRho hq le_rfl)

/-- *The non-linear Plancherel theorem.* For a potential {lean}`q` square-integrable on
$`[0, \infty)`, there is an almost everywhere strongly measurable $`F : \mathbb{R} \to \mathbb{C}`
with $`|F| < 1` almost everywhere, with
$`\|F - b(T, \cdot)/a(T, \cdot)\|^2_{L^2(\mathbb{R})} \le 4\pi \int_T^\infty |q|^2` for every
$`T \ge 0`, and with $`\int_{\mathbb{R}} -\log(1 - |F(x)|^2) \, dx = \pi \int_0^\infty |q|^2`. The
function $`F` is the boundary function $`q^*` of the non-linear Fourier transform; by
{name}`TauCeti.ae_eq_diracNonlinearFourierBoundary_of_tendsto`, the bound determines it almost
everywhere. -/
theorem exists_diracNonlinearFourier_plancherel :
    ∃ F : ℝ → ℂ, AEStronglyMeasurable F ∧ (∀ᵐ x : ℝ, ‖F x‖ < 1) ∧
      (∀ T, 0 ≤ T → ∫⁻ x : ℝ, ‖F x - diracScatteringRho q T x‖ₑ ^ 2 ≤
        ENNReal.ofReal (4 * π * ∫ s in Ioi T, ‖q s‖ ^ 2)) ∧
      Integrable (fun x ↦ Real.log (1 - ‖F x‖ ^ 2)) ∧
      ∫ x, -Real.log (1 - ‖F x‖ ^ 2) = π * ∫ s in Ioi 0, ‖q s‖ ^ 2 :=
  ⟨diracNonlinearFourierBoundary q, aestronglyMeasurable_diracNonlinearFourierBoundary hq,
    ae_norm_diracNonlinearFourierBoundary_lt_one hq,
    fun _ hT ↦ lintegral_eNorm_diracNonlinearFourierBoundary_sub_diracScatteringRho_sq_le hq hT,
    by simpa using (integrable_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq hq).neg,
    integral_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq hq⟩

/-- For a square-integrable potential, a time $`T \ge 0` and $`\varepsilon > 0`,
$`\int \bigl|\log |a(\infty, x)| - \log |a(T, x)|\bigr| \, dx \le (\pi/2) \left(\varepsilon \int_0^\infty |q|^2 + (1 + \varepsilon^{-1}) \int_T^\infty |q|^2\right)`.
-/
private theorem integral_abs_log_norm_diracScatteringABoundary_sub_le {T ε : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) :
    ∫ x, |Real.log ‖diracScatteringABoundary q x‖ - Real.log ‖diracScatteringA q T x‖| ≤
      π / 2 * (ε * (∫ s in Ioi 0, ‖q s‖ ^ 2) + (1 + ε⁻¹) * ∫ s in Ioi T, ‖q s‖ ^ 2) := by
  have hq₂ := hq.comp_add_left_restrict_Ici_of_nonneg hT
  have hqT : MemLp q 2 (volume.restrict (Icc 0 T)) :=
    hq.mono_measure (Measure.restrict_mono Icc_subset_Ici_self le_rfl)
  have hint₁ := integrable_log_norm_diracScatteringA hqT hT
  have hint₂ := integrable_log_norm_diracScatteringABoundary hq₂
  -- pointwise, `|log |a(∞)| - log |a(T)|| ≤ ε log |a(T)| + (1 + ε⁻¹) log |a₂|`
  have hpt : (fun x ↦ |Real.log ‖diracScatteringABoundary q x‖ -
        Real.log ‖diracScatteringA q T x‖|) ≤ᵐ[volume]
      fun x ↦ ε * Real.log ‖diracScatteringA q T x‖ +
        (1 + ε⁻¹) * Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖ := by
    filter_upwards [ae_abs_log_norm_diracScatteringABoundary_sub_sub_le hq hT hε,
      ae_neg_log_one_sub_norm_diracNonlinearFourierBoundary_sq_le hq₂] with x hx hL
    have h0 : 0 ≤ Real.log ‖diracScatteringABoundary (fun u ↦ q (T + u)) x‖ := by
      linarith [hL.1, hL.2]
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2, inv_pos.2 hε]
  have hle := integral_mono_ae
    ((integrable_log_norm_diracScatteringABoundary hq).sub hint₁).abs
    ((hint₁.const_mul ε).add (hint₂.const_mul (1 + ε⁻¹))) hpt
  simp only [Pi.add_apply, Pi.sub_apply] at hle
  rw [integral_add (hint₁.const_mul ε) (hint₂.const_mul _), integral_const_mul,
    integral_const_mul, integral_log_norm_diracScatteringA hqT hT] at hle
  have htail := integral_log_norm_diracScatteringABoundary_comp_add_le hq hT
  have hhead : ∫ r in (0 : ℝ)..T, ‖q r‖ ^ 2 ≤ ∫ s in Ioi 0, ‖q s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set
      (IntegrableOn.mono_set (hq.integrable_norm_pow two_ne_zero) Ioi_subset_Ici_self)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioi_self hx)
  have h₁ : ε * (π / 2 * ∫ r in (0 : ℝ)..T, ‖q r‖ ^ 2) ≤
      ε * (π / 2 * ∫ s in Ioi 0, ‖q s‖ ^ 2) := by
    gcongr
  have h₂ := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 1 + ε⁻¹)
  calc _ ≤ _ := hle
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-- *Convergence of the logarithmic moduli of truncations.* For a potential square-integrable on
$`[0, \infty)`, $`\log |a(T, \cdot)| \to \log |a(\infty, \cdot)|` in $`L^1(\mathbb{R})` as
$`T \to \infty`, where $`a(\infty, x)` are the boundary values of the infinite-time transmission
coefficient. -/
theorem tendsto_integral_abs_log_norm_diracScatteringABoundary_sub_log_norm_diracScatteringA :
    Tendsto (fun T ↦ ∫ x, |Real.log ‖diracScatteringABoundary q x‖ -
      Real.log ‖diracScatteringA q T x‖|) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun T ↦
    ha.trans_le (integral_nonneg fun _ ↦ abs_nonneg _), fun δ hδ ↦ ?_⟩
  -- choose `ε > 0` making the head term smaller than `δ / 2`
  obtain ⟨ε, hεQ, hε⟩ : ∃ ε : ℝ, π / 2 * (ε * ∫ s in Ioi 0, ‖q s‖ ^ 2) < δ / 2 ∧ 0 < ε := by
    have hlim : Tendsto (fun ε : ℝ ↦ π / 2 * (ε * ∫ s in Ioi 0, ‖q s‖ ^ 2)) (𝓝[>] 0)
        (𝓝 (π / 2 * (0 * ∫ s in Ioi 0, ‖q s‖ ^ 2))) :=
      ((tendsto_id.mul tendsto_const_nhds).const_mul _).mono_left nhdsWithin_le_nhds
    rw [zero_mul, mul_zero] at hlim
    exact ((hlim.eventually (gt_mem_nhds (half_pos hδ))).and self_mem_nhdsWithin).exists
  -- then the tail term is eventually smaller than `δ / 2`
  have htail : Tendsto (fun T : ℝ ↦ π / 2 * ((1 + ε⁻¹) * ∫ s in Ioi T, ‖q s‖ ^ 2)) atTop
      (𝓝 (π / 2 * ((1 + ε⁻¹) * 0))) :=
    ((tendsto_integral_Ioi_zero tendsto_id).const_mul _).const_mul _
  rw [mul_zero, mul_zero] at htail
  filter_upwards [eventually_ge_atTop 0, htail.eventually (gt_mem_nhds (half_pos hδ))]
    with T hT hT'
  refine (integral_abs_log_norm_diracScatteringABoundary_sub_le hq hT hε).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add hεQ hT').trans_eq (add_halves δ)

end TauCeti
