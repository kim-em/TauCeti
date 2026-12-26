/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Basic
public import TauCeti.Probability.PointProcess.Finite.Poisson.Density
import TauCeti.Data.ENNReal.Sqrt
import TauCeti.MeasureTheory.Measure.WithDensity.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hellinger affinity of two Poisson laws on a window

For intensity functions $`\rho_0, \rho_1 : S \to \mathbb{R}\ge0` against a reference measure $`\mu`,
the Poisson laws on a window $`W` with intensities $`\rho_0 \cdot \mu` and $`\rho_1 \cdot \mu` have
the Hellinger affinity
$`\exp\left(-\tfrac{1}{2} \int_W (\sqrt{\rho_1} - \sqrt{\rho_0})^2 \, d\mu\right)`, provided
$`\mu(W) < \infty`, $`\mu` has no atoms in $`W`, and both $`\rho_0` and $`\rho_1` have finite
integral over $`W`. The identity
$`\int \sqrt{f_0 f_1} \, d\pi = \exp\left(-\tfrac{1}{2} \int_W (\sqrt{\rho_1} - \sqrt{\rho_0})^2 \, d\mu\right)`
in $`\mathbb{R}\ge0\infty` for the Poisson densities $`f_i` needs only $`\rho_0` to have finite
integral over $`W`. Neither formula requires $`W` to be measurable. The affinity is therefore $`1`
exactly when $`\rho_0 = \rho_1` almost everywhere on $`W`, and it decays with the $`L^2(\mu|W)`
distance of the square roots of the intensities. It is the quantity behind the large-deviation
bounds for Poisson likelihoods, and on pieces of finite mass it drives the
equivalence-or-singularity dichotomy for Poisson laws of infinite mass.

The identity behind the computation is pointwise: with $`g = \sqrt{\rho_0 \rho_1}`, the geometric
mean $`\sqrt{f_0 f_1}` of the Poisson densities
$`f_i = \operatorname{poissonConfigDensity}(\mu, W, \rho_i)` is the constant
$`\exp\left(-\tfrac{1}{2} \int_W (\sqrt{\rho_1} - \sqrt{\rho_0})^2 \, d\mu\right)` times the Poisson
density of $`g`, because $`(\sqrt{\rho}_1 - \sqrt{\rho}_0)^2 + 2 g = \rho_0 + \rho_1`. The Poisson
density of $`g` integrates to the total mass of the Poisson law with intensity $`g \cdot \mu`, which
is $`1`.

## Main statements

* {forward}`TauCeti.lintegral_sqrt_poissonConfigDensity_mul`:
  $`\int \sqrt{f_0 f_1} \, d\pi = \exp\left(-\tfrac{1}{2} \int_W (\sqrt{\rho_1} - \sqrt{\rho_0})^2 \, d\mu\right)`
  for the Poisson reference law $`\pi = \operatorname{poissonConfigLaw}(\mu, W)`, in
  $`\mathbb{R}\ge0\infty`. When $`\rho_1` has infinite integral over $`W` both sides vanish.
* {forward}`TauCeti.hellingerAffinity_poissonConfigLaw`: the same identity for
  {name}`TauCeti.hellingerAffinity` of the two Poisson laws, as a real number, when both intensities
  have finite integral over $`W`.

## References

* Yu. A. Kutoyants, _Statistical Inference for Spatial Poisson Processes_, Lecture Notes in
  Statistics 134, Springer, 1998, Lemma 1.5, (1.31), p. 29.
* R.-D. Reiss, _A Course on Point Processes_, Springer, 1993, Theorem 3.2.1, p. 86.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

variable {μ : Measure S} {W : Set S} {ρ₀ ρ₁ : S → ℝ≥0}

/-- Integrating the pointwise identity
$`(\sqrt{\rho}_1 - \sqrt{\rho}_0)^2 + 2 \sqrt{\rho_0 \rho_1} = \rho_0 + \rho_1` over {lean}`W`. -/
private theorem lintegral_sq_sub_sqrt_add_two_mul (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁) :
    ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ +
        2 * ∫⁻ u in W, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞) ∂μ =
      (∫⁻ u in W, ρ₀ u ∂μ) + ∫⁻ u in W, ρ₁ u ∂μ := by
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_right _ (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  exact lintegral_congr fun u ↦ ENNReal.ofReal_sq_sqrt_sub_sqrt_add_two_mul_sqrt (ρ₀ u) (ρ₁ u)

/-- The geometric mean of two Poisson densities is
$`\exp\left(-\tfrac{1}{2} \int_W (\sqrt{\rho_1} - \sqrt{\rho_0})^2 \, d\mu\right)` times the Poisson
density of the geometric mean $`\sqrt{\rho_0 \rho_1}` of the intensities. -/
private theorem poissonConfigDensity_mul_eq_sq (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁)
    (x : Finset S) :
    poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x =
      ((ENNReal.expNeg ((1 / 2 : ℝ≥0∞) *
          ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ) : ℝ≥0∞) *
        poissonConfigDensity μ W (fun u ↦ NNReal.sqrt (ρ₀ u * ρ₁ u)) x) ^ 2 := by
  set D := ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ
  set c := ∫⁻ u in W, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞) ∂μ
  -- The normalising constants: `e^{-D/2}² e^{-c}² = e^{-∫ρ₀} e^{-∫ρ₁}`.
  have hexp : ENNReal.expNeg ((1 / 2 : ℝ≥0∞) * D) ^ 2 * ENNReal.expNeg c ^ 2 =
      ENNReal.expNeg (∫⁻ u in W, ρ₀ u ∂μ) * ENNReal.expNeg (∫⁻ u in W, ρ₁ u ∂μ) := by
    have hD : (1 / 2 : ℝ≥0∞) * D * (2 : ℕ) = D := by
      rw [Nat.cast_ofNat, mul_comm, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [← ENNReal.expNeg_mul_natCast, ← ENNReal.expNeg_mul_natCast, hD, Nat.cast_ofNat,
      ← ENNReal.expNeg_add, mul_comm c, lintegral_sq_sub_sqrt_add_two_mul hρ₀ hρ₁,
      ENNReal.expNeg_add]
  -- The products over the points: `(∏ √(ρ₀ ρ₁))² = ∏ ρ₀ ∏ ρ₁`.
  have hprod : (∏ u ∈ x, (NNReal.sqrt (ρ₀ u * ρ₁ u) : ℝ≥0∞)) ^ 2 =
      (∏ u ∈ x, (ρ₀ u : ℝ≥0∞)) * ∏ u ∈ x, (ρ₁ u : ℝ≥0∞) := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun u _ ↦ ?_
    rw [← ENNReal.coe_pow, NNReal.sq_sqrt, ENNReal.coe_mul]
  have hexp' := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hexp
  push_cast at hexp'
  simp only [poissonConfigDensity_def, mul_pow, hprod]
  calc _ = ENNReal.ofReal (Real.exp (μ W).toReal) ^ 2 * (∏ u ∈ x, (ρ₀ u : ℝ≥0∞)) *
          (∏ u ∈ x, (ρ₁ u : ℝ≥0∞)) * (ENNReal.expNeg (∫⁻ u in W, ρ₀ u ∂μ) *
            ENNReal.expNeg (∫⁻ u in W, ρ₁ u ∂μ) : ℝ≥0∞) := by ring
    _ = _ := by rw [← hexp']; ring

/-- *The Hellinger affinity of two Poisson laws.* For a reference measure {lean}`μ` with
$`\mu(W) < \infty` and no atoms in the window {lean}`W`, and measurable intensity functions
$`\rho_0, \rho_1` with $`\int_W \rho_0 \, d\mu < \infty`, the Poisson densities
$`f_i = \operatorname{poissonConfigDensity}(\mu, W, \rho_i)` against the Poisson reference law
$`\pi = \operatorname{poissonConfigLaw}(\mu, W)` satisfy
$`\int \sqrt{f_0 f_1} \, d\pi = \exp\left(-\tfrac{1}{2} \int_W (\sqrt{\rho_1} - \sqrt{\rho_0})^2 \, d\mu\right)`.
When $`\int_W \rho_1 \, d\mu = \infty` both sides are $`0`. -/
theorem lintegral_sqrt_poissonConfigDensity_mul [MeasurableEq S]
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞)
    (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁) (hρ₀W : ∫⁻ u in W, ρ₀ u ∂μ ≠ ∞) :
    ∫⁻ x, (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (1 / 2 : ℝ)
        ∂poissonConfigLaw μ W =
      ENNReal.expNeg ((1 / 2 : ℝ≥0∞) *
        ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ) := by
  set D := ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ
  set g : S → ℝ≥0 := fun u ↦ NNReal.sqrt (ρ₀ u * ρ₁ u)
  have hg : Measurable g := by fun_prop
  -- The square root of `f₀ f₁` is `e^{-D/2}` times the Poisson density of `g`.
  have hsqrt (x : Finset S) :
      (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (1 / 2 : ℝ) =
        ENNReal.expNeg ((1 / 2 : ℝ≥0∞) * D) * poissonConfigDensity μ W g x := by
    rw [poissonConfigDensity_mul_eq_sq hρ₀ hρ₁, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      ENNReal.pow_rpow_inv_natCast two_ne_zero]
  simp_rw [hsqrt]
  rw [lintegral_const_mul _ (measurable_poissonConfigDensity μ W hg)]
  rcases eq_or_ne D ∞ with hD | hD
  · simp [hD, ENNReal.mul_top]
  -- Otherwise `∫_W g dμ ≤ 2 ∫_W ρ₀ dμ + D < ∞`, and the density of `g` integrates to `1`.
  have hgW : ∫⁻ u in W, (g u : ℝ≥0∞) ∂μ ≠ ∞ := by
    have hle : ∫⁻ u in W, (g u : ℝ≥0∞) ∂μ ≤ 2 * ∫⁻ u in W, ρ₀ u ∂μ + D := by
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
      exact lintegral_mono fun u ↦ by
        simpa only [add_comm] using
          ENNReal.coe_sqrt_mul_le_ofReal_sq_sqrt_sub_sqrt_add (ρ₀ u) (ρ₁ u)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hρ₀W, hD⟩) hle
  rw [lintegral_poissonConfigDensity_eq_one μ hW hg.aemeasurable hgW, mul_one]

/-- *The Hellinger affinity of two Poisson laws*, for {name}`TauCeti.hellingerAffinity`. For a
reference measure {lean}`μ` with $`\mu(W) < \infty` and no atoms in the window {lean}`W`, and
measurable intensity functions $`\rho_0, \rho_1` with finite integrals over {lean}`W`, the Poisson
laws on {lean}`W` with intensities $`\rho_0 \cdot \mu` and $`\rho_1 \cdot \mu` have Hellinger
affinity $`\exp\left(-\tfrac{1}{2} \int_W (\sqrt{\rho_1} - \sqrt{\rho_0})^2 \, d\mu\right)`. -/
theorem hellingerAffinity_poissonConfigLaw [MeasurableEq S]
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞)
    (hρ₀ : Measurable ρ₀) (hρ₁ : Measurable ρ₁) (hρ₀W : ∫⁻ u in W, ρ₀ u ∂μ ≠ ∞)
    (hρ₁W : ∫⁻ u in W, ρ₁ u ∂μ ≠ ∞) :
    hellingerAffinity (poissonConfigLaw (μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞)) W)
        (poissonConfigLaw (μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞)) W) =
      Real.exp (-(1 / 2) * ∫ u in W, (√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2 ∂μ) := by
  have := isProbabilityMeasure_poissonConfigLaw μ hW
  have := isProbabilityMeasure_poissonConfigLaw (μ.withDensity fun u ↦ (ρ₀ u : ℝ≥0∞))
    (W := W) ((withDensity_apply_of_ne_top _ hW).trans_ne hρ₀W)
  have := isProbabilityMeasure_poissonConfigLaw (μ.withDensity fun u ↦ (ρ₁ u : ℝ≥0∞))
    (W := W) ((withDensity_apply_of_ne_top _ hW).trans_ne hρ₁W)
  rw [hellingerAffinity_eq_integral_of_eq_withDensity
    (poissonConfigLaw_withDensity_eq μ hW hρ₀.aemeasurable)
    (poissonConfigLaw_withDensity_eq μ hW hρ₁.aemeasurable) (by fun_prop) (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (by fun_prop)]
  -- Both densities are finite, so `√(f₀ f₁)` agrees with its `ℝ≥0∞`-valued counterpart.
  have hcongr (x : Finset S) :
      ENNReal.ofReal √((poissonConfigDensity μ W ρ₀ x).toReal *
          (poissonConfigDensity μ W ρ₁ x).toReal) =
        (poissonConfigDensity μ W ρ₀ x * poissonConfigDensity μ W ρ₁ x) ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.toReal_mul, Real.sqrt_eq_rpow, ENNReal.toReal_rpow,
      ENNReal.ofReal_toReal (by finiteness)]
  simp_rw [hcongr]
  -- The real integral of `(√ρ₁ - √ρ₀)²` is the real part of its lower integral, which is finite.
  rw [lintegral_sqrt_poissonConfigDensity_mul hW hρ₀ hρ₁ hρ₀W,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) (by fun_prop)]
  set D := ∫⁻ u in W, ENNReal.ofReal ((√(ρ₁ u : ℝ) - √(ρ₀ u : ℝ)) ^ 2) ∂μ
  -- `D ≤ ∫_W ρ₀ dμ + ∫_W ρ₁ dμ < ∞` by the integrated identity.
  have hD : D ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hρ₀W, hρ₁W⟩)
    (le_self_add.trans_eq (lintegral_sq_sub_sqrt_add_two_mul hρ₀ hρ₁))
  lift D to ℝ≥0 using hD with d
  rw [show (1 / 2 : ℝ≥0∞) * d = ((2⁻¹ * d : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.expNeg_coe]
  simp [Real.exp_nonneg]

end TauCeti
