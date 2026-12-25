/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.ScoreBasedDiffusion.Denoiser.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.RankOne
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Kernel.Randomization
import scripts.DocRoles

set_option doc.verso true

/-!
# Tweedie's formula as a conditional expectation

Let $`X` have law $`\mu_0` on {forward_lean}`EuclideanSpace ℝ ι`, let $`Z` be a standard Gaussian
vector independent of $`X`, and observe $`Y = c \cdot X + s \cdot Z` with $`s \ne 0`. Write
$`\varphi_{s^2}` for the density of $`N(0, s^2 \cdot 1)` and
$`p = \operatorname{smoothedDensity}(\mu_0, c, s)` for the density of $`Y`. Given $`Y = y`, the law
of $`X` is the _Gaussian posterior_

$`\operatorname{gaussianPosterior}(\mu_0, c, s, y) = \mu_0` reweighted by
$`x \mapsto \varphi_{s^2}(y - c \cdot x) / p(y)`.

This file proves that this kernel is the Bayesian posterior of the Gaussian observation kernel
$`\operatorname{gaussianKernel}(c, s^2)` for the prior $`\mu_0`, and the conditional distribution of
$`X` given $`Y`. No moment assumption on $`\mu_0` is needed. Conditional expectations given $`Y` of
integrable functions of $`(Y, X)` are therefore integrals against it, and the mean of the posterior
is the denoiser of {module}`TauCeti.Probability.ScoreBasedDiffusion.Denoiser.Basic`. Combined with
the pointwise formulas there, this gives Tweedie's formula as an almost sure identity of conditional
expectations:

* (noise form) $`E[Z | Y] = -s \nabla \log p(Y)`, for every law $`\mu_0`;
* (first order) $`E[X | Y] = c^{-1} (Y + s^2 \nabla \log p(Y))`, for integrable $`X` and $`c \ne 0`;
* (second order) with $`W = X - E[X | Y]`, the conditional covariance is
  $`E[W \otimes W | Y] = (s^2 / c^2) (1 + s^2 D(\nabla \log p)(Y))`, for integrable $`X` and
  $`c \ne 0`.

No second moment of $`X` is needed for the second-order formula: $`W` is $`-(s / c)` times the error
$`Z - E[Z | Y]` of the noise form, which is square integrable because $`Z` is.

The noise form writes the score of the law of $`Y` as a conditional expectation of the noise,
$`\nabla \log p(Y) = E[-Z / s | Y]`; this is the identity behind denoising score matching.

## Main definitions

* $`\operatorname{gaussianPosterior}(\mu_0, c, s)`: the posterior kernel $`y \mapsto` the measure
  $`\mu_0` with density ({name}`MeasureTheory.Measure.withDensity`)
  $`x \mapsto \varphi_{s^2}(y - c \cdot x) / p(y)`.

## Main results

* {forward}`TauCeti.Probability.hasLaw_prodMk_compProd_gaussianKernel`: $`(X, Y)` has law
  $`\mu_0 \otimes_m \operatorname{gaussianKernel}(c, s^2)`.
* {forward}`TauCeti.Probability.compProd_gaussianPosterior_eq_map_swap`: Bayes' rule, the joint law
  of $`(Y, X)` is the law of $`Y` composed with the Gaussian posterior.
* {forward}`TauCeti.Probability.gaussianPosterior_ae_eq_posterior`: the Gaussian posterior is
  Mathlib's posterior $`(\operatorname{gaussianKernel}(c, s^2))^{\dagger}\mu_0`.
* {forward}`TauCeti.Probability.condDistrib_ae_eq_gaussianPosterior`: it is the conditional
  distribution of $`X` given $`c \cdot X + s \cdot Z`.
* {forward}`TauCeti.Probability.condExp_ae_eq_integral_gaussianPosterior`: conditional expectations
  given $`Y` are posterior integrals.
* {forward}`TauCeti.Probability.condExp_ae_eq_denoiser`: $`E[X | Y] = m(Y)` for integrable $`X`,
  with $`m` the denoiser.
* {forward}`TauCeti.Probability.tweedie_noise`: $`E[Z | Y] = -s \nabla \log p(Y)`.
* {forward}`TauCeti.Probability.memLp_noisyScore`: $`\nabla \log p(Y)` is square integrable.
* {forward}`TauCeti.Probability.tweedie`: $`E[X | Y] = c^{-1} (Y + s^2 \nabla \log p(Y))`.
* {forward}`TauCeti.Probability.memLp_sub_denoiser`: the denoising error is square integrable for
  every signal law when $`c \ne 0`.
* {forward}`TauCeti.Probability.tweedie_covariance`:
  $`E[W \otimes W | Y] = (s^2 / c^2) (1 + s^2 D(\nabla \log p)(Y))`.

## References

* H. Robbins, _An empirical Bayes approach to statistics_, Proc. Third Berkeley Symp. Math.
  Statist. Probab. *1* (1956), 157–163, equations (44)–(46), credited there to Tweedie.
* B. Efron, _Tweedie's formula and selection bias_, J. Amer. Statist. Assoc. *106* (2011),
  1602–1614, equations (1.3), (1.4) and (2.8).
* P. Vincent, _A connection between score matching and denoising autoencoders_, Neural Comput.
  *23* (2011), 1661–1674, for the noise form in denoising score matching.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The Gaussian posterior kernel -/

/-- The *Gaussian posterior*: given the observation $`y` of $`c \cdot X + s \cdot Z`, with
$`X \sim \mu_0` and an independent standard Gaussian vector $`Z`, the law {lean}`μ₀` reweighted by
the likelihood ratio $`x \mapsto \varphi_{s^2}(y - c \cdot x) / p(y)`, where $`\varphi_{s^2}` is the
density of $`N(0, s^2 \cdot 1)` and $`p = \operatorname{smoothedDensity}(\mu_0, c, s)`. For a finite
nonzero {lean}`μ₀` and $`s \ne 0` it is a Markov kernel
({forward}`TauCeti.Probability.isMarkovKernel_gaussianPosterior`), the posterior of the Gaussian
observation kernel ({forward}`TauCeti.Probability.gaussianPosterior_ae_eq_posterior`). -/
def gaussianPosterior (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] (c s : ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  Kernel.withDensity (Kernel.const _ μ₀) fun y x ↦
    ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) /
      smoothedDensity μ₀ c s y)

variable {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ}

/-- The posterior weight is jointly measurable. -/
private theorem measurable_posteriorWeight [SFinite μ₀] :
    Measurable (Function.uncurry fun (y x : EuclideanSpace ℝ ι) ↦
      ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x) /
        smoothedDensity μ₀ c s y)) := by
  fun_prop

/-- Evaluating the posterior kernel at {lean}`y` gives the Gaussian posterior measure. -/
@[simp]
theorem gaussianPosterior_apply [SFinite μ₀] (y : EuclideanSpace ℝ ι) :
    gaussianPosterior μ₀ c s y = gaussianPosteriorMeasure μ₀ c s y := by
  rw [gaussianPosterior, Kernel.withDensity_apply _ measurable_posteriorWeight, Kernel.const_apply,
    gaussianPosteriorMeasure_eq_withDensity]

/-- The Gaussian posterior of a finite nonzero measure is a Markov kernel. -/
theorem isMarkovKernel_gaussianPosterior [IsFiniteMeasure μ₀] [NeZero μ₀] (hs : s ≠ 0) :
    IsMarkovKernel (gaussianPosterior μ₀ c s) := by
  refine ⟨fun y ↦ ?_⟩
  rw [gaussianPosterior_apply]
  exact isProbabilityMeasure_gaussianPosteriorMeasure (smoothedDensity_pos hs y)

/-- The Gaussian posterior of a finite measure is a finite kernel. -/
private theorem isFiniteKernel_gaussianPosterior [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    IsFiniteKernel (gaussianPosterior μ₀ c s) := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · refine ⟨⟨0, ENNReal.zero_lt_top, fun y ↦ ?_⟩⟩
    simp
  · have := isMarkovKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
    infer_instance

/-- On a product set {lean}`A ×ˢ B`, the law of $`Y` composed with the posterior gives
$`\int_A \int_B \varphi_{s^2}(y - c \cdot x) \, d\mu_0(x) \, dy`. -/
private theorem compProd_gaussianPosterior_apply_prod [IsFiniteMeasure μ₀] [NeZero μ₀]
    (hs : s ≠ 0) {A B : Set (EuclideanSpace ℝ ι)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((gaussianKernel c (s ^ 2) ∘ₘ μ₀) ⊗ₘ gaussianPosterior μ₀ c s) (A ×ˢ B) =
      ∫⁻ y in A, ∫⁻ x in B,
        ENNReal.ofReal (multivariateGaussianPDFReal 0 (s ^ 2 • 1) (y - c • x)) ∂μ₀ := by
  have := isMarkovKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  have hY : gaussianKernel c (s ^ 2) ∘ₘ μ₀ =
      volume.withDensity fun y ↦ ENNReal.ofReal (smoothedDensity μ₀ c s y) := by
    rw [← bind_multivariateGaussian_eq_withDensity_smoothedDensity hs]
    exact congrArg μ₀.bind (funext (gaussianKernel_apply c (s ^ 2)))
  rw [Measure.compProd_apply_prod hA hB, hY, restrict_withDensity hA,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_smoothedDensity μ₀ c s).ennreal_ofReal
      ((gaussianPosterior μ₀ c s).measurable_coe hB)]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  have hp := smoothedDensity_pos (μ₀ := μ₀) (c := c) hs y
  rw [Pi.mul_apply, gaussianPosterior_apply, gaussianPosteriorMeasure_eq_withDensity,
    withDensity_apply _ hB,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hB fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

/-- *Bayes' rule for the Gaussian observation model.* Drawing $`X \sim \mu_0` and then
$`Y \sim N(c \cdot X, s^2 \cdot 1)` gives the same joint law as drawing $`Y` from its marginal and
then $`X` from the Gaussian posterior at $`Y`. -/
theorem compProd_gaussianPosterior_eq_map_swap [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    (gaussianKernel c (s ^ 2) ∘ₘ μ₀) ⊗ₘ gaussianPosterior μ₀ c s =
      (μ₀ ⊗ₘ gaussianKernel c (s ^ 2)).map Prod.swap := by
  rcases eq_zero_or_neZero μ₀ with rfl | _
  · simp
  have := isMarkovKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [compProd_gaussianPosterior_apply_prod hs hA hB,
    Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hB hA, lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun hB fun x _ ↦ ?_
  rw [gaussianKernel_apply, multivariateGaussian_smul_one_eq_withDensity_sub (by positivity),
    withDensity_apply _ hA]

/-- *The Gaussian posterior is the Bayesian posterior* of the Gaussian observation kernel for
the prior {lean}`μ₀`, up to a null set for the law of the observation. -/
theorem gaussianPosterior_ae_eq_posterior [IsFiniteMeasure μ₀] (hs : s ≠ 0) :
    gaussianPosterior μ₀ c s =ᵐ[gaussianKernel c (s ^ 2) ∘ₘ μ₀] (gaussianKernel c (s ^ 2))†μ₀ :=
  have := isFiniteKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  ae_eq_posterior_of_compProd_eq (compProd_gaussianPosterior_eq_map_swap hs)

/-! ### The Gaussian observation model -/

section Observation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → EuclideanSpace ℝ ι}

/-- *The joint law of a point and its Gaussian observation.* If {lean}`X` has law {lean}`μ₀` and
{lean}`Z` is a standard Gaussian vector independent of {lean}`X`, then $`(X, c \cdot X + s \cdot Z)`
has law {lean}`μ₀ ⊗ₘ gaussianKernel c (s ^ 2)`. -/
theorem hasLaw_prodMk_compProd_gaussianKernel (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) :
    HasLaw (fun ω ↦ (X ω, c • X ω + s • Z ω)) (μ₀ ⊗ₘ gaussianKernel c (s ^ 2)) P := by
  have := hZ.isProbabilityMeasure
  refine ⟨hX.aemeasurable.prodMk ((hX.aemeasurable.const_smul c).add
    (hZ.aemeasurable.const_smul s)), ?_⟩
  rw [hXZ.map_prodMk_eq_compProd_of_map hX.aemeasurable hZ (gaussianKernel c (s ^ 2))
    (fun x z ↦ c • x + s • z) (by fun_prop) fun x ↦ by
      rw [gaussianKernel_apply, EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian],
    hX.map_eq]

/-- *The posterior law of the signal.* If {lean}`X` has law {lean}`μ₀` and {lean}`Z` is a standard
Gaussian vector independent of {lean}`X`, then for $`s \ne 0` the conditional distribution of
{lean}`X` given $`c \cdot X + s \cdot Z = y` is the Gaussian posterior at $`y`, for almost every
$`y`. -/
theorem condDistrib_ae_eq_gaussianPosterior [IsFiniteMeasure P] [SFinite μ₀] (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hs : s ≠ 0) :
    condDistrib X (fun ω ↦ c • X ω + s • Z ω) P =ᵐ[P.map fun ω ↦ c • X ω + s • Z ω]
      gaussianPosterior μ₀ c s := by
  have := hX.isFiniteMeasure_iff.1 inferInstance
  have := isFiniteKernel_gaussianPosterior (μ₀ := μ₀) (c := c) hs
  have hjoint := (hasLaw_prodMk_compProd_gaussianKernel (c := c) (s := s) hX hZ hXZ).map_eq
  have hXa := hX.aemeasurable
  have hYa : AEMeasurable (fun ω ↦ c • X ω + s • Z ω) P :=
    (hXa.const_smul c).add (hZ.aemeasurable.const_smul s)
  have hY : P.map (fun ω ↦ c • X ω + s • Z ω) = gaussianKernel c (s ^ 2) ∘ₘ μ₀ := by
    rw [← Measure.snd_compProd μ₀, ← hjoint, Measure.snd_map_prodMk₀ hXa hYa]
  refine condDistrib_ae_eq_of_measure_eq_compProd hYa hXa ?_
  rw [hY, compProd_gaussianPosterior_eq_map_swap hs, ← hjoint,
    AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hXa.prodMk hYa)]
  simp only [Function.comp_def, Prod.swap_prod_mk]

/-- *Conditional expectations given a Gaussian observation are posterior integrals.* If {lean}`X`
has law {lean}`μ₀`, {lean}`Z` is a standard Gaussian vector independent of {lean}`X`, both are
measurable and $`s \ne 0`, then for every strongly measurable {lean}`f` with $`f(Y, X)` integrable,
where $`Y = c \cdot X + s \cdot Z`, $`E[f(Y, X) | Y] = \int f(Y, x) \, d\pi_Y(x)` almost surely,
with $`\pi` the Gaussian posterior; by {name}`TauCeti.Probability.gaussianPosterior_apply` and
{name}`TauCeti.Probability.integral_gaussianPosteriorMeasure` the right side is
$`p(Y)^{-1} \int \varphi_{s^2}(Y - c \cdot x) f(Y, x) \, d\mu_0(x)`. -/
theorem condExp_ae_eq_integral_gaussianPosterior [SFinite μ₀] (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z)
    (hXm : Measurable X) (hZm : Measurable Z) (hs : s ≠ 0) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → F} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun ω ↦ f (c • X ω + s • Z ω, X ω)) P) :
    P[fun ω ↦ f (c • X ω + s • Z ω, X ω) | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
      inferInstance] =ᵐ[P]
      fun ω ↦ ∫ x, f (c • X ω + s • Z ω, x) ∂gaussianPosterior μ₀ c s (c • X ω + s • Z ω) := by
  have := hZ.isProbabilityMeasure
  have hYm : Measurable fun ω ↦ c • X ω + s • Z ω := by fun_prop
  filter_upwards [condExp_prod_ae_eq_integral_condDistrib hYm hXm.aemeasurable hf hfi,
    ae_of_ae_map hYm.aemeasurable (condDistrib_ae_eq_gaussianPosterior hX hZ hXZ hs)]
    with ω h hω
  rw [h, hω]

/-- *The posterior mean.* If {lean}`X` is integrable with law {lean}`μ₀`, {lean}`Z` is a standard
Gaussian vector independent of {lean}`X`, both are measurable and $`s \ne 0`, then
$`E[X | c \cdot X + s \cdot Z]` is almost surely the denoiser at the observation. This holds for
every signal level {lean}`c`, including $`c = 0`. -/
theorem condExp_ae_eq_denoiser (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z)
    (hXm : Measurable X) (hZm : Measurable Z) (hs : s ≠ 0) (hXi : Integrable X P) :
    P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ denoiser μ₀ c s (c • X ω + s • Z ω) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  exact (condExp_ae_eq_integral_gaussianPosterior hX hZ hXZ hXm hZm hs (f := Prod.snd)
    measurable_snd.stronglyMeasurable hXi).trans
      (.of_forall fun ω ↦ by
         dsimp only
         rw [gaussianPosterior_apply, integral_id_gaussianPosteriorMeasure])

/-- *Tweedie's formula, noise form.* If {lean}`X` has law {lean}`μ₀`, {lean}`Z` is a standard
Gaussian vector independent of {lean}`X`, both are measurable and $`s \ne 0`, then the conditional
expectation of the noise given the observation $`Y = c \cdot X + s \cdot Z` is
$`E[Z | Y] = -s \nabla \log p(Y)` almost surely, with $`p` the density of $`Y`. No moment assumption
on {lean}`μ₀` is needed. -/
theorem tweedie_noise (hX : HasLaw X μ₀ P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X) (hZm : Measurable Z) (hs : s ≠ 0) :
    P[Z | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ -s • noisyScore μ₀ c s (c • X ω + s • Z ω) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  -- The noise is a function of the observation and the signal: `Z = s⁻¹ • (Y - c • X)`.
  have hZY : (fun ω ↦ s⁻¹ • (c • X ω + s • Z ω - c • X ω)) = Z := by
    funext ω
    rw [add_sub_cancel_left, inv_smul_smul₀ hs]
  have h := condExp_ae_eq_integral_gaussianPosterior hX hZ hXZ hXm hZm hs
    (f := fun q ↦ s⁻¹ • (q.1 - c • q.2)) (by fun_prop)
    (hZY ▸ hZ.integrable IsGaussian.integrable_id)
  rw [hZY] at h
  refine h.trans (.of_forall fun ω ↦ ?_)
  have hcoef : -s * -(s ^ 2)⁻¹ = s⁻¹ := by field_simp
  dsimp only
  rw [gaussianPosterior_apply, integral_gaussianPosteriorMeasure]
  simp_rw [smul_comm _ s⁻¹]
  rw [integral_smul, noisyScore_eq_integral, smul_smul (-s), hcoef, smul_comm]

/-- *The score of the observation is square integrable.* If {lean}`X` has law {lean}`μ₀`, {lean}`Z`
is a standard Gaussian vector independent of {lean}`X`, both are measurable and $`s \ne 0`, then
$`\nabla \log p(Y)` is square integrable, where $`Y = c \cdot X + s \cdot Z` and $`p` is the density
of $`Y`: by the noise form of Tweedie's formula it is $`-s^{-1} E[Z | Y]`. No moment assumption on
{lean}`μ₀` is needed. -/
theorem memLp_noisyScore (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) :
    MemLp (fun ω ↦ noisyScore μ₀ c s (c • X ω + s • Z ω)) 2 P := by
  have := hZ.isProbabilityMeasure
  refine (((hZ.memLp IsGaussian.memLp_two_id).condExp
    (m := MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance)
    one_le_two).const_smul (-s⁻¹)).ae_eq ?_
  filter_upwards [tweedie_noise (c := c) hX hZ hXZ hXm hZm hs] with ω hω
  simp [hω, smul_smul, hs]

/-- *Tweedie's formula.* If {lean}`X` is integrable with law {lean}`μ₀`, {lean}`Z` is a standard
Gaussian vector independent of {lean}`X`, both are measurable, $`c \ne 0` and $`s \ne 0`, then the
conditional expectation of the signal given the observation $`Y = c \cdot X + s \cdot Z` is
$`E[X | Y] = c^{-1} (Y + s^2 \nabla \log p(Y))` almost surely, with $`p` the density of $`Y`. -/
theorem tweedie (hX : HasLaw X μ₀ P) (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P)
    (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X) (hZm : Measurable Z) (hc : c ≠ 0) (hs : s ≠ 0)
    (hXi : Integrable X P) :
    P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ c⁻¹ • (c • X ω + s • Z ω + s ^ 2 • noisyScore μ₀ c s (c • X ω + s • Z ω)) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  refine (condExp_ae_eq_denoiser hX hZ hXZ hXm hZm hs hXi).trans (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [noisyScore_eq_denoiser hs, smul_inv_smul₀ (pow_ne_zero 2 hs), add_sub_cancel,
    inv_smul_smul₀ hc]

/-- For nonzero signal and noise levels, the error of the posterior mean is square integrable
even when the signal itself has no first moment. -/
theorem memLp_sub_denoiser (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z)
    (hc : c ≠ 0) (hs : s ≠ 0) :
    MemLp (fun ω ↦ X ω - denoiser μ₀ c s (c • X ω + s • Z ω)) 2 P := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  -- Only the conditional expectation used to bound the score needs measurable representatives.
  have hXm := hX.aemeasurable.ae_eq_mk
  have hZm := hZ.aemeasurable.ae_eq_mk
  have hscore := memLp_noisyScore (c := c) (hX.congr hXm.symm) (hZ.congr hZm.symm)
    (hXZ.congr hXm hZm) hX.aemeasurable.measurable_mk hZ.aemeasurable.measurable_mk hs
  -- The denoising error is -(s / c) times the noise prediction error.
  refine (((hZ.memLp IsGaussian.memLp_two_id).add
    (hscore.const_smul s)).const_smul (-(s / c))).ae_eq ?_
  filter_upwards [hXm, hZm] with ω hx hz
  simp only [Pi.smul_apply, Pi.add_apply, ← hx, ← hz, noisyScore_eq_denoiser hs, smul_smul]
  match_scalars <;> field_simp
  ring

/-- *Tweedie's formula, second order.* If {lean}`X` is integrable with law {lean}`μ₀`, {lean}`Z` is
a standard Gaussian vector independent of {lean}`X`, both are measurable, $`c \ne 0` and $`s \ne 0`,
then with $`Y = c \cdot X + s \cdot Z` and $`W = X - E[X | Y]` the conditional covariance of
{lean}`X` given $`Y` is $`E[W \otimes W | Y] = (s^2 / c^2) (1 + s^2 D(\nabla \log p)(Y))` almost
surely, where $`p` is the density of $`Y` and
$`W \otimes W = \operatorname{rankOne}(\mathbb{R}, W, W)` is the operator
$`v \mapsto \langle W, v \rangle \cdot W`. No second moment of {lean}`X` is assumed. -/
theorem tweedie_covariance (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hc : c ≠ 0) (hs : s ≠ 0) (hXi : Integrable X P) :
    P[fun ω ↦ rankOne ℝ
        (X ω - P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] ω)
        (X ω - P[X | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] ω) |
      MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω) inferInstance] =ᵐ[P]
      fun ω ↦ (s ^ 2 / c ^ 2) •
        (1 + s ^ 2 • fderiv ℝ (noisyScore μ₀ c s) (c • X ω + s • Z ω)) := by
  have := hZ.isProbabilityMeasure
  have := hX.isProbabilityMeasure_iff.1 inferInstance
  have hW := memLp_sub_denoiser hX hZ hXZ hc hs
  have hWW := (hW.aestronglyMeasurable.integrable_rankOne_self_iff (𝕜 := ℝ)).2
    (hW.integrable_norm_pow two_ne_zero)
  have h := condExp_ae_eq_integral_gaussianPosterior hX hZ hXZ hXm hZm hs
    (f := fun q ↦ rankOne ℝ (q.2 - denoiser μ₀ c s q.1) (q.2 - denoiser μ₀ c s q.1))
    (Measurable.stronglyMeasurable (by fun_prop)) hWW
  refine (condExp_congr_ae ?_).trans (h.trans (.of_forall fun ω ↦ ?_))
  · filter_upwards [condExp_ae_eq_denoiser hX hZ hXZ hXm hZm hs hXi] with ω hω
    rw [hω]
  · dsimp only
    rw [gaussianPosterior_apply, integral_rankOne_sub_denoiser_gaussianPosteriorMeasure,
      (hasFDerivAt_noisyScore hs _).fderiv]
    match_scalars <;> field_simp
    ring

end Observation

end TauCeti.Probability
