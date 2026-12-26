/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.Calculus.Gradient.ParametricIntegral
public import TauCeti.Statistics.MissingData.EM
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import scripts.DocRoles

set_option doc.verso true

/-!
# Fisher's identity for the EM algorithm

The setting is that of {module}`TauCeti.Statistics.MissingData.EM`: the observed data are fixed, the
missing part $`z` ranges over a measurable space $`Z` with a reference measure $`\rho`, and
$`f \theta z` is the complete-data density, now for a parameter $`\theta` in a real Hilbert space
$`E` (in applications a Euclidean space). The *complete-data score* is the gradient in $`\theta` of
the complete-data log-likelihood, $`S(\theta, z) = \nabla_{\theta} \log f \theta z`.

*Fisher's identity* says that the observed-data score is the conditional expectation of the
complete-data score given the observed data:

  $`\nabla \log L(\theta) = E_{k_{\theta}}[S(\theta, \cdot)]`,

with $`L(\theta) = \int f \theta \, d\rho` and $`k_{\theta}` the conditional law of the missing part
(Louis, 1982; see Little–Rubin, Section 8.4; differentiating it once more gives Louis's formula,
their (8.26)–(8.27), p. 198). It holds when the gradients of $`f \cdot z` are dominated near
$`\theta` by a $`\rho`-integrable function, so that $`L` can be differentiated under the integral
sign, and $`f \theta` is almost everywhere positive.

The gradient of the totalized EM criterion $`Q(\cdot | \theta')` at $`\theta` is likewise the
integral of $`S(\theta, \cdot)` under the totalized measure
$`k_{\theta}' = \operatorname{missingLaw}(\rho, f, \theta')`, when the complete-data scores are
dominated under $`k_{\theta}'`. This integral is the conditional expectation
$`E_{k_{\theta}'}[S(\theta, \cdot)]` under the side conditions documented on
{name}`MeasureTheory.Measure.missingLaw` and {name}`MeasureTheory.Measure.emQ`: $`f \theta'` is a
density slice (almost everywhere nonnegative and integrable with $`0 < L(\theta')`) and
$`0 < f \theta` almost everywhere under $`k_{\theta}'`. At $`\theta' = \theta`, under the positivity
hypothesis of Fisher's identity, the two gradients coincide, which is Fisher's identity in the form
$`\nabla \log L(\theta) = \nabla_1 Q(\theta | \theta)`. It discharges the hypothesis of the
stationarity of EM ({name}`MeasureTheory.Measure.IsEMStep.hasGradientAt_obsLogLikelihood_zero`): an
interior fixed point of EM is a stationary point of the observed-data log-likelihood.

## Main definitions

* {forward}`TauCeti.completeScore` $`f \theta z`: the complete-data score
  $`\nabla_{\theta} \log f \theta z`.

## Main results

* {forward}`TauCeti.completeScore_eq_inv_smul`:
  $`S(\theta, z) = (f \theta z)^{-1} \nabla_{\theta} f \theta z` where $`f \theta z \ne 0`.
* {forward}`MeasureTheory.Measure.hasGradientAt_obsLikelihood`:
  $`\nabla L(\theta) = \int \nabla_{\theta} f \theta \, d\rho` under domination.
* {forward}`MeasureTheory.Measure.hasGradientAt_obsLogLikelihood`: *Fisher's identity*,
  $`\nabla \log L(\theta) = E_{k_{\theta}}[S(\theta, \cdot)]`.
* {forward}`MeasureTheory.Measure.hasGradientAt_emQ`:
  $`\nabla_1 Q(\theta | \theta') = \int S(\theta, \cdot) \, dk_{\theta}'` under domination.
* {forward}`MeasureTheory.Measure.IsEMStep.hasGradientAt_obsLogLikelihood_zero_of_dominated`: the
  stationarity of EM at an interior fixed point, with Fisher's identity proved rather than
  assumed.

A closing example computes both sides of Fisher's identity on a two-point missing part.

## References

* R. J. A. Little and D. B. Rubin, _Statistical Analysis with Missing Data_, 3rd ed., Wiley
  (2019), Section 8.4, pp. 193–199.
* T. A. Louis, _Finding the observed information matrix when using the EM algorithm_, J. Roy.
  Statist. Soc. Ser. B 44 (1982), 226–233.
-/

public section

noncomputable section

open MeasureTheory

open scoped Topology Gradient

namespace TauCeti

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → Z → ℝ} {θ : E} {z : Z}

/-- The *complete-data score* $`S(\theta, z) = \nabla_{\theta} \log f \theta z`: the gradient in the
parameter of the complete-data log-likelihood at the missing part {lean}`z`. It is the junk value
$`0` where $`\theta \mapsto \log f \theta z` is not differentiable. For a real parameter the
gradient is the derivative ({name}`gradient_eq_deriv'`), and this is the score
{name (scope := "TauCeti.Statistics.Estimation.Information")}`TauCeti.likelihoodScore` of a
real-parameter likelihood. -/
def completeScore (f : E → Z → ℝ) (θ : E) (z : Z) : E :=
  ∇ (fun θ' ↦ Real.log (f θ' z)) θ

theorem completeScore_def (f : E → Z → ℝ) (θ : E) (z : Z) :
    completeScore f θ z = ∇ (fun θ' ↦ Real.log (f θ' z)) θ := (rfl)

/-- Where the complete-data density is nonzero and has gradient {lean}`g` in the parameter, the
complete-data score is {lean}`(f θ z)⁻¹ • g`. -/
theorem completeScore_eq_inv_smul {g : E} (hf : HasGradientAt (f · z) g θ) (h0 : f θ z ≠ 0) :
    completeScore f θ z = (f θ z)⁻¹ • g :=
  ((Real.hasDerivAt_log h0).comp_hasGradientAt (g := (f · z)) hf).gradient

/-- Where the complete-data density is nonzero and has gradient {lean}`g` in the parameter, the
density times the complete-data score is that gradient: $`f \theta z \cdot S(\theta, z) = g`. -/
theorem smul_completeScore {g : E} (hf : HasGradientAt (f · z) g θ) (h0 : f θ z ≠ 0) :
    f θ z • completeScore f θ z = g := by
  rw [completeScore_eq_inv_smul hf h0, smul_inv_smul₀ h0]

end TauCeti

namespace MeasureTheory.Measure

open TauCeti

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Z] {ρ : Measure Z} {f : E → Z → ℝ} {f' : E → Z → E} {θ θ' : E} {s : Set E}
  {G : Z → ℝ}

/-- The gradient of the observed-data likelihood $`L(\theta) = \int f \theta \, d\rho` is the
integral of the gradients of the complete-data density,
$`\nabla L(\theta) = \int \nabla_{\theta} f \theta z \, d\rho(z)`, when the slices $`f \theta'` near
{lean}`θ` are almost everywhere strongly measurable, {lean}`f θ` is integrable, and for almost every
$`z` the gradients $`f' \theta' z` of $`f \cdot z` at the points $`\theta'` of a neighbourhood
{lean}`s` of {lean}`θ` are dominated by a {lean}`ρ`-integrable $`G(z)`. -/
theorem hasGradientAt_obsLikelihood (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (f θ') ρ) (hf_int : Integrable (f θ) ρ)
    (hf'_meas : AEStronglyMeasurable (f' θ) ρ) (hG : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, ‖f' θ' z‖ ≤ G z)
    (hG_int : Integrable G ρ) (hf' : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, HasGradientAt (f · z) (f' θ' z) θ') :
    HasGradientAt (ρ.obsLikelihood f) (∫ z, f' θ z ∂ρ) θ := by
  rw [funext obsLikelihood_def]
  exact hasGradientAt_integral_of_dominated_of_gradient_le hs hf_meas hf_int hf'_meas hG hG_int
    hf'

/-- *Fisher's identity* (Louis, 1982; Little–Rubin, Section 8.4): the observed-data score is the
conditional expectation of the complete-data score given the observed data,
$`\nabla \log L(\theta) = E_{k_{\theta}}[S(\theta, \cdot)]` with
$`k_{\theta} = \operatorname{missingLaw}(\rho, f, \theta)`. The conditions are those of
{name}`hasGradientAt_obsLikelihood`, under which $`L` is differentiated under the integral sign, and
the almost everywhere positivity of {lean}`f θ`, under which the observed-data likelihood is
positive (unless $`\rho = 0`, when both sides vanish) and
$`f \theta \bullet S(\theta, \cdot) = \nabla_{\theta} f \theta`. -/
theorem hasGradientAt_obsLogLikelihood (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (f θ') ρ) (hf_int : Integrable (f θ) ρ)
    (hpos : ∀ᵐ z ∂ρ, 0 < f θ z) (hf'_meas : AEStronglyMeasurable (f' θ) ρ)
    (hG : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, ‖f' θ' z‖ ≤ G z) (hG_int : Integrable G ρ)
    (hf' : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, HasGradientAt (f · z) (f' θ' z) θ') :
    HasGradientAt (ρ.obsLogLikelihood f) (∫ z, completeScore f θ z ∂ρ.missingLaw f θ) θ := by
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [funext (obsLogLikelihood_zero_measure f)]
    simpa using hasGradientAt_const θ (0 : ℝ)
  rw [funext obsLogLikelihood_def, ← Function.comp_def]
  convert (Real.hasDerivAt_log (obsLikelihood_pos hf_int hpos).ne').comp_hasGradientAt
    (hasGradientAt_obsLikelihood hs hf_meas hf_int hf'_meas hG hG_int hf') using 1
  rw [integral_missingLaw (hpos.mono fun _ hz ↦ hz.le)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpos, hf'] with z hz hz'
  exact smul_completeScore (hz' θ (mem_of_mem_nhds hs)) hz.ne'

/-- The gradient of the totalized EM criterion in its first argument is the integral of the
complete-data score under the totalized measure
$`k_{\theta}' = \operatorname{missingLaw}(\rho, f, \theta')`:
$`\nabla_1 Q(\theta | \theta') = \int S(\theta, z) \, dk_{\theta}'(z)`, when the complete-data
log-likelihoods $`\log f \theta''` for $`\theta''` near {lean}`θ` are almost everywhere strongly
measurable under $`k_{\theta}'`, $`\log f \theta` is $`k_{\theta}'`-integrable, and for
$`k_{\theta}'`-almost every $`z` the log-likelihood $`\log f \cdot z` is differentiable at the
points $`\theta''` of a neighbourhood {lean}`s` of {lean}`θ`, with scores $`S(\theta'', z)`
dominated by a $`k_{\theta}'`-integrable $`H(z)`. The integral is the conditional expectation
$`E_{k_{\theta}'}[S(\theta, \cdot)]` of the complete-data score given the observed data under the
side conditions documented on {name}`missingLaw` and {name}`emQ`: {lean}`f θ'` is a density slice
(almost everywhere nonnegative and integrable with $`0 < L(\theta')`) and {lean}`0 < f θ` almost
everywhere under $`k_{\theta}'`. -/
theorem hasGradientAt_emQ {H : Z → ℝ} (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ'' in 𝓝 θ,
      AEStronglyMeasurable (fun z ↦ Real.log (f θ'' z)) (ρ.missingLaw f θ'))
    (hf_int : Integrable (fun z ↦ Real.log (f θ z)) (ρ.missingLaw f θ'))
    (hS_meas : AEStronglyMeasurable (completeScore f θ) (ρ.missingLaw f θ'))
    (hH : ∀ᵐ z ∂ρ.missingLaw f θ', ∀ θ'' ∈ s, ‖completeScore f θ'' z‖ ≤ H z)
    (hH_int : Integrable H (ρ.missingLaw f θ'))
    (hdiff : ∀ᵐ z ∂ρ.missingLaw f θ', ∀ θ'' ∈ s,
      DifferentiableAt ℝ (fun θ ↦ Real.log (f θ z)) θ'') :
    HasGradientAt (fun θ'' ↦ ρ.emQ f θ'' θ') (∫ z, completeScore f θ z ∂ρ.missingLaw f θ') θ := by
  simp_rw [emQ_def]
  exact hasGradientAt_integral_of_dominated_of_gradient_le hs hf_meas hf_int hS_meas hH hH_int
    (hdiff.mono fun _ hz θ'' hθ'' ↦ (hz θ'' hθ'').hasGradientAt)

/-- *Stationarity of EM* (Little–Rubin, Theorem 8.2, p. 195, by the same argument), with Fisher's
identity proved: at an interior fixed point {lean}`θ` of EM, the observed-data log-likelihood has
gradient $`0`. The conditions are those of Fisher's identity {name}`hasGradientAt_obsLogLikelihood`
at {lean}`θ`, and the integrability, domination and differentiability conditions of
{name}`hasGradientAt_emQ` under the conditional law $`k_{\theta}` (its measurability conditions
follow from those of Fisher's identity, since $`k_{\theta} \ll \rho`), which make
$`\nabla \log L(\theta)` and $`\nabla_1 Q(\theta | \theta)` both equal to
$`E_{k_{\theta}}[S(\theta, \cdot)]`. -/
theorem IsEMStep.hasGradientAt_obsLogLikelihood_zero_of_dominated {Θ : Set E} {H : Z → ℝ}
    (h : ρ.IsEMStep Θ f θ θ) (hΘ : Θ ∈ 𝓝 θ) (hs : s ∈ 𝓝 θ)
    (hf_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (f θ') ρ) (hf_int : Integrable (f θ) ρ)
    (hpos : ∀ᵐ z ∂ρ, 0 < f θ z) (hf'_meas : AEStronglyMeasurable (f' θ) ρ)
    (hG : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, ‖f' θ' z‖ ≤ G z) (hG_int : Integrable G ρ)
    (hf' : ∀ᵐ z ∂ρ, ∀ θ' ∈ s, HasGradientAt (f · z) (f' θ' z) θ')
    (hlog_int : Integrable (fun z ↦ Real.log (f θ z)) (ρ.missingLaw f θ))
    (hH : ∀ᵐ z ∂ρ.missingLaw f θ, ∀ θ' ∈ s, ‖completeScore f θ' z‖ ≤ H z)
    (hH_int : Integrable H (ρ.missingLaw f θ))
    (hdiff : ∀ᵐ z ∂ρ.missingLaw f θ, ∀ θ' ∈ s,
      DifferentiableAt ℝ (fun θ ↦ Real.log (f θ z)) θ') :
    HasGradientAt (ρ.obsLogLikelihood f) 0 θ := by
  have hac := missingLaw_absolutelyContinuous (ρ := ρ) (f := f) θ
  have hlog_meas : ∀ᶠ θ' in 𝓝 θ,
      AEStronglyMeasurable (fun z ↦ Real.log (f θ' z)) (ρ.missingLaw f θ) :=
    hf_meas.mono fun _ h ↦ h.aemeasurable.log.aestronglyMeasurable.mono_ac hac
  have hS_meas : AEStronglyMeasurable (completeScore f θ) (ρ.missingLaw f θ) := by
    refine (AEStronglyMeasurable.congr (f := fun z ↦ (f θ z)⁻¹ • f' θ z)
      (hf_int.aemeasurable.inv.aestronglyMeasurable.smul hf'_meas) ?_).mono_ac hac
    filter_upwards [hpos, hf'] with z hz hz'
    exact (completeScore_eq_inv_smul (hz' θ (mem_of_mem_nhds hs)) hz.ne').symm
  exact h.hasGradientAt_obsLogLikelihood_zero hΘ
    (hasGradientAt_emQ hs hlog_meas hlog_int hS_meas hH hH_int hdiff)
    (hasGradientAt_obsLogLikelihood hs hf_meas hf_int hpos hf'_meas hG hG_int hf')

/-! ### Example: a two-point missing part

The missing part is $`z` of type {name}`Bool` under counting measure, with complete-data density
$`\theta` at {name}`true` and $`1` at {name}`false`, for $`\theta > 0`. Then
$`L(\theta) = \theta + 1`, so $`\nabla \log L(\theta) = (\theta + 1)^{-1}`. The complete-data score
is $`\theta^{-1}` at {name}`true` and $`0` at {name}`false`, and the conditional law gives
{name}`true` the probability $`\theta / (\theta + 1)`, so
$`E_{k_{\theta}}[S(\theta, \cdot)] = (\theta + 1)^{-1}` as well. -/

example {θ : ℝ} (hθ : 0 < θ) :
    HasGradientAt ((count : Measure Bool).obsLogLikelihood fun θ b ↦ if b then θ else 1)
      (θ + 1)⁻¹ θ := by
  set f : ℝ → Bool → ℝ := fun θ b ↦ if b then θ else 1
  have hf' (θ' : ℝ) (b : Bool) : HasGradientAt (f · b) (if b then 1 else 0) θ' := by
    cases b <;> simp only [f, Bool.false_eq_true, ↓reduceIte]
    · exact hasGradientAt_const θ' (1 : ℝ)
    · have h := (hasDerivAt_id θ').hasGradientAt
      simp only [map_one] at h
      exact h
  have h := hasGradientAt_obsLogLikelihood (ρ := count) (f := f) (G := fun _ ↦ 1)
    (Ioi_mem_nhds hθ) (.of_forall fun _ ↦ .of_discrete) (.of_finite)
    (.of_forall fun b ↦ by cases b <;> simp [f, hθ]) .of_discrete
    (.of_forall fun b _ _ ↦ by cases b <;> simp) (integrable_const _)
    (.of_forall fun b θ' _ ↦ hf' θ' b)
  convert h using 1
  rw [integral_missingLaw (.of_forall fun b ↦ by cases b <;> simp [f, hθ.le]), obsLikelihood_def,
    integral_fintype .of_finite, integral_fintype .of_finite]
  simp [f, completeScore_eq_inv_smul (hf' θ true) (by simp [f, hθ.ne']),
    completeScore_eq_inv_smul (hf' θ false) (by simp [f]), hθ.ne']

end MeasureTheory.Measure
