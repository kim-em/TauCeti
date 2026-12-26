/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density

import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The likelihood ratio of two Poisson laws on a window

For intensity functions $`\rho_0, \rho_1 : S \to \mathbb{R}\ge0` against a reference measure $`\mu`,
the Poisson law with intensity $`\rho_1 \cdot \mu` on a window $`W` has the density
$`\operatorname{poissonLikelihoodRatio}(\mu, W, \rho_0, \rho_1, x) = e^{\int_W (\rho_0 - \rho_1)\, d\mu} \prod_{u \in x} \rho_1(u) / \rho_0(u)`
against the Poisson law with intensity $`\rho_0 \cdot \mu`, as soon as $`\rho_0 > 0` on $`W`, both
intensities have finite integral over $`W`, and $`\mu` has no atoms in $`W`. This is the likelihood
of a Poisson model against a Poisson reference law, from which maximum-likelihood estimation, the
Hellinger affinity and the Kullback–Leibler divergence of Poisson laws are computed.

The ratio is the density of {name}`TauCeti.poissonConfigLaw_withDensity_eq` for the base measure
$`\rho_0 \cdot \mu` and the intensity function $`\rho_1 / \rho_0`, since $`\rho_0 \cdot \mu`
weighted by $`\rho_1 / \rho_0` is $`\rho_1 \cdot \mu` on $`W`.

## Main definitions

* {forward}`TauCeti.poissonLikelihoodRatio` applied to $`\mu, W, \rho_0, \rho_1`: the likelihood
  ratio $`e^{\int_W (\rho_0 - \rho_1)\, d\mu} \prod_{u \in x} \rho_1(u) / \rho_0(u)`.

## Main statements

* {forward}`TauCeti.measurable_poissonLikelihoodRatio`: the likelihood ratio is measurable.
* {forward}`TauCeti.poissonConfigLaw_withDensity_eq_withDensity_poissonLikelihoodRatio`: the Poisson
  law with intensity $`\rho_1 \cdot \mu` is
  $`\operatorname{poissonLikelihoodRatio}(\mu, W, \rho_0, \rho_1)` times the Poisson law with
  intensity $`\rho_0 \cdot \mu`.

## References

* Yu. A. Kutoyants, _Statistical Inference for Spatial Poisson Processes_, Lecture Notes in
  Statistics 134, Springer, 1998, Theorem 1.3, (1.27), p. 28.
* R.-D. Reiss, _A Course on Point Processes_, Springer, 1993, Theorem 3.1.1, p. 78.
* P. Brémaud, _Point Process Calculus in Time and Space_, Springer, 2020, Theorem 3.5.2, p. 92.
-/

public section

noncomputable section

open MeasureTheory Function Finset
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-- The likelihood ratio
$`e^{\int_W (\rho_0 - \rho_1)\, d\mu} \prod_{u \in x} \rho_1(u) / \rho_0(u)` of the Poisson law with
intensity $`\rho_1 \cdot \mu` against the Poisson law with intensity $`\rho_0 \cdot \mu` on the
window {lean}`W`. -/
def poissonLikelihoodRatio (μ : Measure S) (W : Set S) (ρ₀ ρ₁ : S → ℝ≥0) (x : Finset S) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∫ u in W, ((ρ₀ u : ℝ) - ρ₁ u) ∂μ)) *
    ∏ u ∈ x, ((ρ₁ u : ℝ≥0∞) / ρ₀ u)

/-- The defining formula of {name}`TauCeti.poissonLikelihoodRatio`. -/
theorem poissonLikelihoodRatio_def (μ : Measure S) (W : Set S) (ρ₀ ρ₁ : S → ℝ≥0)
    (x : Finset S) :
    poissonLikelihoodRatio μ W ρ₀ ρ₁ x =
      ENNReal.ofReal (Real.exp (∫ u in W, ((ρ₀ u : ℝ) - ρ₁ u) ∂μ)) *
        ∏ u ∈ x, ((ρ₁ u : ℝ≥0∞) / ρ₀ u) :=
  (rfl)

/-- At the empty configuration the likelihood ratio is the normalising constant
$`e^{\int_W (\rho_0 - \rho_1)\, d\mu}`. -/
@[simp] theorem poissonLikelihoodRatio_empty (μ : Measure S) (W : Set S) (ρ₀ ρ₁ : S → ℝ≥0) :
    poissonLikelihoodRatio μ W ρ₀ ρ₁ ∅ =
      ENNReal.ofReal (Real.exp (∫ u in W, ((ρ₀ u : ℝ) - ρ₁ u) ∂μ)) := by
  simp [poissonLikelihoodRatio_def]

/-- Adding a new point {lean}`ξ` to a configuration multiplies the likelihood ratio by
$`\rho_1(\xi) / \rho_0(\xi)`. -/
theorem poissonLikelihoodRatio_insert [DecidableEq S] (μ : Measure S) (W : Set S)
    (ρ₀ ρ₁ : S → ℝ≥0) {x : Finset S} {ξ : S} (hξ : ξ ∉ x) :
    poissonLikelihoodRatio μ W ρ₀ ρ₁ (insert ξ x) =
      (ρ₁ ξ : ℝ≥0∞) / ρ₀ ξ * poissonLikelihoodRatio μ W ρ₀ ρ₁ x := by
  simp only [poissonLikelihoodRatio_def, prod_insert hξ]
  ring

/-- The likelihood ratio of measurable intensity functions is measurable in the configuration,
for a measurable diagonal. -/
@[fun_prop] theorem measurable_poissonLikelihoodRatio [MeasurableEq S] (μ : Measure S) (W : Set S)
    {ρ₀ ρ₁ : S → ℝ≥0} (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁) :
    Measurable (poissonLikelihoodRatio μ W ρ₀ ρ₁) :=
  measurable_const.mul (measurable_prod_config
    ((measurable_coe_nnreal_ennreal.comp hρ₁).div (measurable_coe_nnreal_ennreal.comp hρ₀)))

/-- *The Poisson likelihood ratio.* For a reference measure {lean}`μ` without atoms in the
measurable window {lean}`W`, and measurable intensity functions $`\rho_0, \rho_1` with finite
integrals over {lean}`W` and $`\rho_0 > 0` on {lean}`W`, the Poisson law with intensity
$`\rho_1 \cdot \mu` on {lean}`W` has density {lean}`poissonLikelihoodRatio μ W ρ₀ ρ₁` against the
Poisson law with intensity $`\rho_0 \cdot \mu`. -/
theorem poissonConfigLaw_withDensity_eq_withDensity_poissonLikelihoodRatio [MeasurableEq S]
    (μ : Measure S) {W : Set S} [NullSingletonClass (μ.restrict W)] (hWm : MeasurableSet W)
    {ρ₀ ρ₁ : S → ℝ≥0} (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁) (hpos : ∀ u ∈ W, 0 < ρ₀ u)
    (hρ₀W : ∫⁻ u in W, ρ₀ u ∂μ ≠ ∞) (hρ₁W : ∫⁻ u in W, ρ₁ u ∂μ ≠ ∞) :
    poissonConfigLaw (μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞)) W =
      (poissonConfigLaw (μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞)) W).withDensity
        (poissonLikelihoodRatio μ W ρ₀ ρ₁) := by
  set μ₀ := μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞)
  set h : S → ℝ≥0 := fun u ↦ ρ₁ u / ρ₀ u
  have hh : Measurable h := hρ₁.div hρ₀
  have hμ₀W : μ₀ W = ∫⁻ u in W, ρ₀ u ∂μ := withDensity_apply _ hWm
  have : NullSingletonClass (μ₀.restrict W) := by
    rw [restrict_withDensity hWm]
    exact NullSingletonClass.of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
  -- On `W`, the measure `ρ₀ · μ` weighted by `ρ₁ / ρ₀` is `ρ₁ · μ`.
  have hrestr : (μ₀.withDensity fun u ↦ (h u : ℝ≥0∞)).restrict W =
      (μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞)).restrict W := by
    rw [← withDensity_mul μ (f := fun u ↦ (ρ₀ u : ℝ≥0∞)) (g := fun u ↦ (h u : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp hρ₀) (measurable_coe_nnreal_ennreal.comp hh),
      restrict_withDensity hWm, restrict_withDensity hWm]
    refine withDensity_congr_ae ((ae_restrict_mem hWm).mono fun u hu ↦ ?_)
    simp only [Pi.mul_apply, h, ← ENNReal.coe_mul, mul_div_cancel₀ _ (hpos u hu).ne']
  have hhW : ∫⁻ u in W, h u ∂μ₀ = ∫⁻ u in W, ρ₁ u ∂μ := by
    rw [← withDensity_apply _ hWm, ← withDensity_apply _ hWm, ← Measure.restrict_apply_self,
      hrestr, Measure.restrict_apply_self]
  rw [← poissonConfigLaw_congr hrestr,
    poissonConfigLaw_withDensity_eq μ₀ (hμ₀W ▸ hρ₀W) hh.aemeasurable]
  refine withDensity_congr_ae
    ((ae_subset_poissonConfigLaw μ₀ hWm.nullMeasurableSet).mono fun x hx ↦ ?_)
  -- For an intensity function of finite integral over `W`, the Bochner integral over `W` is
  -- the real part of the lower integral.
  have hint {ρ : S → ℝ≥0} (hρ : Measurable ρ) (hρW : ∫⁻ u in W, ρ u ∂μ ≠ ∞) :
      Integrable (fun u ↦ (ρ u : ℝ)) (μ.restrict W) ∧
        ∫ u in W, (ρ u : ℝ) ∂μ = (∫⁻ u in W, ρ u ∂μ).toReal := by
    have hm := (measurable_coe_nnreal_ennreal.comp hρ).aemeasurable (μ := μ.restrict W)
    exact ⟨by simpa using integrable_toReal_of_lintegral_ne_top hm hρW,
      by simpa using integral_toReal hm (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)⟩
  -- The normalising constant `e^{∫_W ρ₀ dμ} e^{-∫_W ρ₁ dμ}` is `e^{∫_W (ρ₀ - ρ₁) dμ}`.
  have hconst : ENNReal.ofReal (Real.exp (μ₀ W).toReal) *
      (ENNReal.expNeg (∫⁻ u in W, h u ∂μ₀) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (∫ u in W, ((ρ₀ u : ℝ) - ρ₁ u) ∂μ)) := by
    rw [integral_sub (hint hρ₀ hρ₀W).1 (hint hρ₁ hρ₁W).1, (hint hρ₀ hρ₀W).2, (hint hρ₁ hρ₁W).2,
      hμ₀W, hhW]
    exact ENNReal.ofReal_exp_mul_expNeg _ hρ₁W
  -- The points of almost every configuration lie in `W`, where `ρ₀ ≠ 0`.
  have hprod : ∏ u ∈ x, (h u : ℝ≥0∞) = ∏ u ∈ x, ((ρ₁ u : ℝ≥0∞) / ρ₀ u) :=
    prod_congr rfl fun u hu ↦ ENNReal.coe_div (hpos u (hx hu)).ne'
  rw [poissonConfigDensity_def, poissonLikelihoodRatio_def, hconst, hprod]

end TauCeti
