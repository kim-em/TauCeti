/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.PositiveDefinite.Kernel.GaussianEnergy
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.Probability.Distributions.Gaussian.Density
import scripts.DocRoles

set_option doc.verso true

/-!
# Powers of distances are conditionally strictly negative definite on measures

Let $`E` be a finite-dimensional real inner product space and $`0 < \alpha < 2`. For finite measures
$`\mu` and $`\nu` on $`E` of equal total mass with finite moments of order $`\alpha`, the energies
$`I(\mu, \nu) = \iint \|x - y\|^{\alpha} \, d\mu \, d\nu` satisfy
$`I(\mu, \mu) + I(\nu, \nu) \le 2 I(\mu, \nu)`, with equality only when $`\mu = \nu`. Equivalently,
$`-\|x - y\|^{\alpha}` is strictly positive definite on the signed measures $`\mu - \nu` of total
mass zero whose parts have moments of order $`\alpha`. This is the measure form of
{name (scope := "TauCeti.Analysis.PositiveDefinite.Kernel.NormRpow.Basic")}`Matrix.condNegSemidef_norm_sub_rpow`;
it is the positive definiteness behind the uniqueness of equilibrium measures for the Riesz kernels
$`\|x\|^{-s} / s` with $`-2 < s < 0`.

The proof writes the kernel as a superposition of Gaussian kernels. For $`t \ge 0`,
$`\int_0^\infty u^{-(\alpha + 1)} (1 - \exp(-u^2 t^2)) \, du = C_{\alpha} t^{\alpha}` with
$`C_{\alpha} = \Gamma(1 - \alpha/2) / \alpha > 0`
({name}`TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow`). The Gaussian kernel
$`\exp(-c \|x - y\|^2)` is the characteristic function of the standard Gaussian measure at
$`\sqrt{2c} \cdot (x - y)`, so its double integral against $`(\mu - \nu) \otimes (\mu - \nu)` is
$`\int \|\varphi_{\mu}(\sqrt{2c} \cdot \xi) - \varphi_{\nu}(\sqrt{2c} \cdot \xi)\|^2 \, d\gamma(\xi) \ge 0`
for the characteristic functions $`\varphi_{\mu}`, $`\varphi_{\nu}` and the standard Gaussian
$`\gamma` ({name}`TauCeti.integral_norm_charFun_sub_sq_stdGaussian`). The constant terms cancel
because the masses agree, and Fubini's theorem applies to each of the three energies separately,
since $`\|x - y\|^{\alpha}` is dominated by
$`2^{\max \alpha 1 - 1} (\|x\|^{\alpha} + \|y\|^{\alpha})`. The resulting identity expresses the
energy defect $`2 I(\mu, \nu) - I(\mu, \mu) - I(\nu, \nu)` as $`C_{\alpha}^{-1}` times a
superposition, with positive weights, of these Gaussian energies. It vanishes only if the
characteristic functions agree, which forces $`\mu = \nu`.

## Main results

* {forward}`TauCeti.integrable_norm_sub_rpow_prod`: $`\|x - y\|^{\alpha}` is integrable against
  $`\mu \otimes \nu` when $`\mu` and $`\nu` have moments of order $`\alpha`.
* {forward}`TauCeti.two_mul_integral_norm_sub_rpow_sub_sub`: the energy defect as a superposition of
  Gaussian kernel energies.
* {forward}`TauCeti.integral_norm_sub_rpow_add_le` and
  {forward}`TauCeti.integral_norm_sub_rpow_add_eq_iff`: conditional strict negative definiteness of
  $`\|x - y\|^{\alpha}`.

## References

* I. J. Schoenberg, _Metric spaces and positive definite functions_, Trans. Amer. Math. Soc. 44
  (1938), 522–536.
* S. V. Borodachov, D. P. Hardin and E. B. Saff, _Discrete Energy on Rectifiable Sets_, Springer,
  2019, Theorem 4.4.7 (the kernels $`-\|x\|^{\alpha}`, $`0 < \alpha < 2`, through the complete
  monotonicity of the derivative of $`r \mapsto r^{\alpha / 2}`) and Theorem 4.4.8, p. 158.
* The Gaussian superposition argument and its organisation follow
  {module -checked}`TauCeti.Analysis.PositiveDefinite.Kernel.Logarithmic`, which treats the
  logarithmic kernel on $`\mathbb{R}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal

namespace TauCeti

section Moment

variable {E : Type*} [NormedAddCommGroup E] {α : ℝ}

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ ν : Measure E}

/-- For $`0 \le \alpha` and finite measures {lean}`μ` and {lean}`ν` with moments of order {lean}`α`,
the kernel $`\|x - y\|^{\alpha}` is integrable against $`\mu \otimes \nu`. -/
theorem integrable_norm_sub_rpow_prod [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hα : 0 ≤ α)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ α) (μ.prod ν) := by
  refine (((hμ.comp_fst ν).add (hν.comp_snd μ)).const_mul (2 ^ (max α 1 - 1))).mono'
    ((continuous_fst.sub continuous_snd).norm.rpow_const fun _ ↦ Or.inr hα).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) α)]
  exact (rpow_le_rpow (norm_nonneg _) (norm_sub_le z.1 z.2) hα).trans
    (rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow (norm_nonneg _) (norm_nonneg _) hα)

end Moment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {α : ℝ}

/-! ### Gaussian superposition of the power kernel -/

/-- The Gaussian superposition of the power energy of a finite measure {lean}`ρ` on $`E \times E`,
with its integrability. -/
private theorem integrableOn_and_integral_rpow_mul_sub_integral_exp (hα0 : 0 < α) (hα2 : α < 2)
    {ρ : Measure (E × E)} [IsFiniteMeasure ρ]
    (hρ : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ α) ρ) :
    IntegrableOn (fun u ↦ u ^ (-(α + 1)) *
        (ρ.real univ - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ρ)) (Ioi 0) ∧
      ∫ u in Ioi 0, u ^ (-(α + 1)) *
          (ρ.real univ - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ρ) =
        Real.Gamma (1 - α / 2) / α * ∫ z, ‖z.1 - z.2‖ ^ α ∂ρ := by
  set C := Real.Gamma (1 - α / 2) / α
  let F : (E × E) → ℝ → ℝ := fun z u ↦
    u ^ (-(α + 1)) * (1 - Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)))
  have hFnn (z : E × E) (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ F z u :=
    mul_nonneg (rpow_nonneg (le_of_lt hu) _)
      (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))))
  have hsq (z : E × E) (u : ℝ) : u ^ 2 * ‖z.1 - z.2‖ ^ 2 = (‖z.1 - z.2‖ * u) ^ (2 : ℝ) := by
    rw [rpow_two, mul_pow, mul_comm]
  have hsec (z : E × E) : IntegrableOn (F z) (Ioi 0) ∧
      ∫ u in Ioi 0, F z u = ‖z.1 - z.2‖ ^ α * C := by
    simp only [F, hsq]
    exact ⟨integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow (norm_nonneg _) hα0 hα2,
      integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (norm_nonneg _) hα0 hα2⟩
  have hF : Integrable (Function.uncurry F) (ρ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))).2
      ⟨Eventually.of_forall fun z ↦ (hsec z).1, ?_⟩
    refine (hρ.mul_const C).congr (Eventually.of_forall fun z ↦ ?_)
    simp only
    rw [← (hsec z).2]
    exact (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
      Real.norm_of_nonneg (hFnn z u hu)).symm
  have hinner : ∀ u ∈ Ioi (0 : ℝ), ∫ z, F z u ∂ρ = u ^ (-(α + 1)) *
      (ρ.real univ - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ρ) := by
    intro u _
    simp only [F]
    rw [integral_const_mul, integral_sub (integrable_const _)
      (integrable_exp_neg_mul_sq_norm_sub ρ (sq_nonneg u)), integral_const, smul_eq_mul, mul_one]
  have hR : IntegrableOn (fun u ↦ ∫ z, F z u ∂ρ) (Ioi 0) := hF.integral_prod_right
  constructor
  · exact hR.congr_fun hinner measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi hinner, ← integral_integral_swap hF,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z ↦ by
      simp only [F]; rw [(hsec z).2, mul_comm])

/-- The Gaussian kernel energy of $`\mu - \nu` at width $`u^2`, as a function of {lean}`u`. -/
private abbrev gaussianEnergy (μ ν : Measure E) (u : ℝ) : ℝ :=
  ∫ ξ, ‖charFun μ (√(2 * u ^ 2) • ξ) - charFun ν (√(2 * u ^ 2) • ξ)‖ ^ 2 ∂stdGaussian E

/-- The Gaussian superposition of the power energy defect: the weighted Gaussian kernel energies of
$`\mu - \nu` are nonnegative and integrable on $`(0, \infty)` and integrate to $`C_{\alpha}` times
the defect. -/
private theorem integrableOn_and_integral_rpow_mul_gaussianEnergy [IsFiniteMeasure μ]
    (hmass : μ univ = ν univ) (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    IntegrableOn (fun u ↦ u ^ (-(α + 1)) * gaussianEnergy μ ν u) (Ioi 0) ∧
      (∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ (-(α + 1)) * gaussianEnergy μ ν u) ∧
      ∫ u in Ioi 0, u ^ (-(α + 1)) * gaussianEnergy μ ν u =
        Real.Gamma (1 - α / 2) / α * (2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν) -
          (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) - ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν) := by
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨i₁, e₁⟩ := integrableOn_and_integral_rpow_mul_sub_integral_exp hα0 hα2
    (integrable_norm_sub_rpow_prod hα0.le hμ hμ)
  obtain ⟨i₂, e₂⟩ := integrableOn_and_integral_rpow_mul_sub_integral_exp hα0 hα2
    (integrable_norm_sub_rpow_prod hα0.le hν hν)
  obtain ⟨i₃, e₃⟩ := integrableOn_and_integral_rpow_mul_sub_integral_exp hα0 hα2
    (integrable_norm_sub_rpow_prod hα0.le hμ hν)
  have hm : ν.real univ = μ.real univ := by simp [measureReal_def, hmass]
  have hpm (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      (α.prod β).real univ = α.real univ * β.real univ := by
    rw [← univ_prod_univ, measureReal_prod_prod]
  rw [hpm, hm] at e₂ e₃ i₂ i₃
  rw [hpm] at e₁ i₁
  set m := μ.real univ
  have hcongr : EqOn (fun u ↦ u ^ (-(α + 1)) * gaussianEnergy μ ν u)
      ((fun u ↦ 2 * (u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod ν))) -
        (fun u ↦ u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂μ.prod μ)) -
        fun u ↦ u ^ (-(α + 1)) *
          (m * m - ∫ z, Real.exp (-(u ^ 2 * ‖z.1 - z.2‖ ^ 2)) ∂ν.prod ν)) (Ioi 0) := by
    intro u _
    simp only [gaussianEnergy, Pi.sub_apply]
    rw [integral_norm_charFun_sub_sq_stdGaussian (sq_nonneg u)]
    ring
  have hint := ((i₃.const_mul 2).sub i₁).sub i₂
  refine ⟨IntegrableOn.congr_fun hint hcongr.symm measurableSet_Ioi,
    fun u hu ↦ mul_nonneg (rpow_nonneg (le_of_lt hu) _) (integral_nonneg fun ξ ↦ sq_nonneg _), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub' ((i₃.const_mul 2).sub i₁) i₂,
    integral_sub' (i₃.const_mul 2) i₁, integral_const_mul, e₁, e₂, e₃]
  ring

/-! ### Conditional strict negative definiteness -/

/-- *The power energy defect as a superposition of Gaussian kernel energies.* For $`0 < \alpha < 2`
and finite measures {lean}`μ` and {lean}`ν` on {lean}`E` of equal mass with moments of order
{lean}`α`,
$`2 \iint \|x - y\|^{\alpha} \, d\mu \, d\nu - \iint \|x - y\|^{\alpha} \, d\mu \, d\mu - \iint \|x - y\|^{\alpha} \, d\nu \, d\nu`
equals
$`C_{\alpha}^{-1} \int_0^\infty u^{-(\alpha + 1)} \int \|\varphi_{\mu}(\sqrt{2u^2} \cdot \xi) - \varphi_{\nu}(\sqrt{2u^2} \cdot \xi)\|^2 \, d\gamma(\xi) \, du`,
where $`C_{\alpha} = \Gamma(1 - \alpha/2) / \alpha` and $`\gamma` is the standard Gaussian measure.
-/
theorem two_mul_integral_norm_sub_rpow_sub_sub [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν) - (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) -
        ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν =
      (Real.Gamma (1 - α / 2) / α)⁻¹ * ∫ u in Ioi 0, u ^ (-(α + 1)) *
        ∫ ξ, ‖charFun μ (√(2 * u ^ 2) • ξ) - charFun ν (√(2 * u ^ 2) • ξ)‖ ^ 2
          ∂stdGaussian E := by
  rw [(integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν).2.2,
    inv_mul_cancel_left₀ (gamma_one_sub_div_div_pos hα0 hα2).ne']

/-- *Conditional negative definiteness of $`\|x - y\|^{\alpha}`.* For $`0 < \alpha < 2` and finite
measures {lean}`μ` and {lean}`ν` on {lean}`E` of equal mass with moments of order {lean}`α`,
$`\iint \|x - y\|^{\alpha} \, d\mu \, d\mu + \iint \|x - y\|^{\alpha} \, d\nu \, d\nu \le 2 \iint \|x - y\|^{\alpha} \, d\mu \, d\nu`.
-/
theorem integral_norm_sub_rpow_add_le [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) + ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν ≤
      2 * ∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν := by
  obtain ⟨-, hnn, h⟩ := integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν
  have hnonneg := setIntegral_nonneg (μ := volume) measurableSet_Ioi hnn
  rw [h, mul_nonneg_iff_of_pos_left (gamma_one_sub_div_div_pos hα0 hα2)] at hnonneg
  linarith

/-- *Conditional strict negative definiteness of $`\|x - y\|^{\alpha}`.* For $`0 < \alpha < 2` and
finite measures {lean}`μ` and {lean}`ν` on {lean}`E` of equal mass with moments of order {lean}`α`,
$`\iint \|x - y\|^{\alpha} \, d\mu \, d\mu + \iint \|x - y\|^{\alpha} \, d\nu \, d\nu = 2 \iint \|x - y\|^{\alpha} \, d\mu \, d\nu`
only when $`\mu = \nu`. -/
theorem integral_norm_sub_rpow_add_eq_iff [IsFiniteMeasure μ] (hmass : μ univ = ν univ)
    (hα0 : 0 < α) (hα2 : α < 2)
    (hμ : Integrable (fun x ↦ ‖x‖ ^ α) μ) (hν : Integrable (fun x ↦ ‖x‖ ^ α) ν) :
    (∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod μ) + ∫ z, ‖z.1 - z.2‖ ^ α ∂ν.prod ν =
      2 * ∫ z, ‖z.1 - z.2‖ ^ α ∂μ.prod ν ↔ μ = ν := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; ring⟩
  have : IsFiniteMeasure ν := ⟨hmass ▸ measure_lt_top μ univ⟩
  obtain ⟨hDint, hDnn, h⟩ := integrableOn_and_integral_rpow_mul_gaussianEnergy hmass hα0 hα2 hμ hν
  have hzero : ∫ u in Ioi 0, u ^ (-(α + 1)) * gaussianEnergy μ ν u = 0 := by
    rw [h, ← heq]
    ring
  -- The weighted Gaussian energies vanish almost everywhere on `(0, ∞)`, so at some `u > 0`.
  have hae : (fun u ↦ u ^ (-(α + 1)) * gaussianEnergy μ ν u) =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hDnn)) hDint).1 hzero
  have : (ae (volume.restrict (Ioi (0 : ℝ)))).NeBot :=
    ae_neBot.2 (by simp [Measure.restrict_eq_zero, Real.volume_Ioi])
  obtain ⟨u, hu0, hu⟩ := (hae.and (ae_restrict_mem measurableSet_Ioi)).exists
  have hu : (0 : ℝ) < u := hu
  have hDu : gaussianEnergy μ ν u = 0 := by
    simpa [(rpow_pos_of_pos hu _).ne'] using hu0
  -- At that `u`, the characteristic functions agree at `r • ξ` for almost every, hence (by
  -- continuity and the full support of the standard Gaussian) every, `ξ`.
  set r := √(2 * u ^ 2)
  have hr : r ≠ 0 := by positivity
  have hcont : Continuous fun ξ : E ↦ charFun μ (r • ξ) - charFun ν (r • ξ) :=
    (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r)).sub
      (continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul r))
  have hint : Integrable (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) (stdGaussian E) :=
    (integrable_norm_charFun_sub_sq μ ν _).comp_measurable (measurable_const_smul r)
  have hae' : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) =ᵐ[stdGaussian E] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ξ ↦ sq_nonneg _) hint).1 hDu
  have hall : (fun ξ ↦ ‖charFun μ (r • ξ) - charFun ν (r • ξ)‖ ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq (stdGaussian E) (hcont.norm.pow 2) continuous_const).1 hae'
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have ht := congrFun hall (r⁻¹ • t)
  simpa [smul_inv_smul₀ hr, sub_eq_zero] using ht

end TauCeti
