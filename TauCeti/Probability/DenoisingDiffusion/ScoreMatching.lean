/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import TauCeti.Probability.DenoisingDiffusion.Tweedie

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Distributions.Chi.Gaussian
import scripts.DocRoles

set_option doc.verso true

/-!
# Denoising score matching

Let $`X` have law $`\mu_0` on {forward_lean}`EuclideanSpace ℝ ι`, let $`Z` be a standard Gaussian
vector independent of $`X`, and observe $`Y = c \cdot X + s \cdot Z` with $`s \ne 0`. Write $`p` for
the density of $`Y`, $`\nabla \log p` for its score $`\operatorname{noisyScore}(\mu_0, c, s)`, and
$`d` for the dimension. For a measurable $`f` with $`f(Y)` square integrable, the _explicit_
score-matching objective compares $`f` with the score, which is unknown in practice,

$`J_{\mathrm{ESM}}(f) = E \|f(Y) - \nabla \log p(Y)\|^2`,

while the _denoising_ objective only needs samples of the pair $`(Y, Z)`,

$`J_{\mathrm{DSM}}(f) = E \|f(Y) + s^{-1} Z\|^2`.

By the noise form of Tweedie's formula, $`\nabla \log p(Y) = E[-s^{-1} Z | Y]`, so
$`J_{\mathrm{DSM}}` is the mean squared error of predicting $`-s^{-1} Z` from $`Y`, and the
Pythagorean identity for the conditional expectation splits it as

$`J_{\mathrm{DSM}}(f) = J_{\mathrm{ESM}}(f) + (d / s^2 - E \|\nabla \log p(Y)\|^2)`,

with a constant that does not depend on $`f` and is nonnegative. Hence the two objectives have the
same minimizers, namely the score itself, up to a null set for the law of $`Y`. The same argument
shows that the noise-prediction objective $`E \|g(Y) - Z\|^2` is minimized exactly by
$`g = -s \cdot \nabla \log p`. No moment assumption on $`\mu_0` is needed.

## Main results

* {forward}`TauCeti.Probability.integral_norm_noisyScore_sq_le`:
  $`E \|\nabla \log p(Y)\|^2 \le d / s^2`.
* {forward}`TauCeti.Probability.dsm_eq_esm_add`:
  $`J_{\mathrm{DSM}}(f) = J_{\mathrm{ESM}}(f) + (d / s^2 - E \|\nabla \log p(Y)\|^2)`.
* {forward}`ProbabilityTheory.HasLaw.lintegral_dsm_eq_lintegral_esm_add`: the same identity with
  extended integrals, for every measurable $`f`; for $`s \ne 0` both sides are $`\infty` when
  $`f(Y)` is not square integrable.
* {forward}`TauCeti.Probability.dsm_minimizer`: $`f` minimizes $`J_{\mathrm{DSM}}` if and only if
  $`f = \nabla \log p` almost everywhere for the law of $`Y`.
* {forward}`TauCeti.Probability.noisePrediction_minimizer`: $`g` minimizes $`E \|g(Y) - Z\|^2` if
  and only if $`g = -s \cdot \nabla \log p` almost everywhere for the law of $`Y`.

## References

* A. Hyvärinen, _Estimation of non-normalized statistical models by score matching_, J. Mach.
  Learn. Res. *6* (2005), 695–709, equation (2), for the explicit objective.
* P. Vincent, _A connection between score matching and denoising autoencoders_, Neural Comput.
  *23* (2011), 1661–1674, Section 4.2 and the Appendix, for the equivalence of the explicit and
  denoising objectives.
* J. Ho, A. Jain and P. Abbeel, _Denoising diffusion probabilistic models_, NeurIPS 2020,
  equation (14), for the noise-prediction objective.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → EuclideanSpace ℝ ι}

/-- The mean squared error of predicting a multiple $`a \cdot Z` of the noise by a square integrable
function of the observation $`Y` splits into the error against its conditional expectation
$`-(a \cdot s) \cdot \nabla \log p(Y)` and the irreducible error of that conditional expectation. -/
private theorem integral_norm_sub_smul_noise_sq (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) (a : ℝ) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P) :
    ∫ ω, ‖f (c • X ω + s • Z ω) - a • Z ω‖ ^ 2 ∂P =
      ∫ ω, ‖f (c • X ω + s • Z ω) + (a * s) • noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P +
        ∫ ω, ‖(a * s) • noisyScore μ₀ c s (c • X ω + s • Z ω) + a • Z ω‖ ^ 2 ∂P := by
  have := hZ.isProbabilityMeasure
  have hYm : Measurable fun ω ↦ c • X ω + s • Z ω := by fun_prop
  have hce : P[fun ω ↦ a • Z ω | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
      inferInstance] =ᵐ[P] fun ω ↦ -(a * s) • noisyScore μ₀ c s (c • X ω + s • Z ω) := by
    have hsmul : P[fun ω ↦ a • Z ω | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
        inferInstance] =ᵐ[P] a • P[Z | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
        inferInstance] :=
      condExp_smul a Z _
    filter_upwards [hsmul, tweedie_noise (c := c) hX hZ hXZ hXm hZm hs] with ω h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_smul, mul_neg]
  rw [integral_norm_sub_sq_eq_add_condExp (f := fun ω ↦ f (c • X ω + s • Z ω))
    (g := fun ω ↦ a • Z ω) hYm.comap_le (hf.comp (comap_measurable _)).aestronglyMeasurable hfY
    ((hZ.memLp IsGaussian.memLp_two_id).const_smul a)]
  congr 1 <;> refine integral_congr_ae ?_ <;> filter_upwards [hce] with ω hω
  · rw [hω, neg_smul, sub_neg_eq_add]
  · rw [hω, neg_smul, ← norm_neg, neg_sub, sub_neg_eq_add, add_comm]

/-- *The denoising error of the score.* The denoising objective at the score is the constant
$`d / s^2 - E \|\nabla \log p(Y)\|^2`, with $`Y = c \cdot X + s \cdot Z`. -/
private theorem integral_norm_noisyScore_add_sq (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) :
    ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P =
      Fintype.card ι / s ^ 2 - ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P := by
  have := hZ.isProbabilityMeasure
  -- The second moment of the noise is the dimension.
  have hZ₂ : ∫ ω, ‖Z ω‖ ^ 2 ∂P = Fintype.card ι := by
    rw [← Function.comp_def (fun z ↦ ‖z‖ ^ 2) Z, hZ.integral_comp (by fun_prop),
      integral_norm_sq_stdGaussian, finrank_euclideanSpace]
  have h := integral_norm_sub_smul_noise_sq (c := c) hX hZ hXZ hXm hZm hs (-s⁻¹) measurable_const
    (memLp_const (0 : EuclideanSpace ℝ ι))
  have hneg (ω : Ω) : ‖(-s⁻¹ * s) • noisyScore μ₀ c s (c • X ω + s • Z ω) + -s⁻¹ • Z ω‖ =
      ‖noisyScore μ₀ c s (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ := by
    rw [neg_mul, inv_mul_cancel₀ hs, ← norm_neg]
    congr 1
    module
  simp only [hneg, zero_sub, zero_add, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    integral_const_mul, hZ₂] at h
  field_simp at h ⊢
  linarith

/-- *The score of the observation has second moment at most $`d / s^2`.* If {lean}`X` has law
{lean}`μ₀`, {lean}`Z` is a standard Gaussian vector independent of {lean}`X`, both are measurable
and $`s \ne 0`, then $`E \|\nabla \log p(Y)\|^2 \le d / s^2`, where $`Y = c \cdot X + s \cdot Z`,
$`p` is the density of $`Y` and $`d` is the dimension. The score is square integrable by
{name}`TauCeti.Probability.memLp_noisyScore`. -/
theorem integral_norm_noisyScore_sq_le (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) :
    ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P ≤ Fintype.card ι / s ^ 2 := by
  have h := integral_norm_noisyScore_add_sq (c := c) hX hZ hXZ hXm hZm hs
  have h₀ : 0 ≤ ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ by positivity
  linarith

/-- *Denoising score matching.* Let {lean}`X` have law {lean}`μ₀`, let {lean}`Z` be a standard
Gaussian vector independent of {lean}`X`, both measurable, let $`s \ne 0` and
$`Y = c \cdot X + s \cdot Z`, with density $`p`. For every measurable {lean}`f` with $`f(Y)` square
integrable, the denoising objective $`E \|f(Y) + s^{-1} Z\|^2` is the explicit objective
$`E \|f(Y) - \nabla \log p(Y)\|^2` plus the constant $`d / s^2 - E \|\nabla \log p(Y)\|^2`, which
does not depend on {lean}`f` and is nonnegative by
{name}`TauCeti.Probability.integral_norm_noisyScore_sq_le`. -/
theorem dsm_eq_esm_add (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P) :
    ∫ ω, ‖f (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P =
      ∫ ω, ‖f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P +
        (Fintype.card ι / s ^ 2 - ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P) := by
  have h := integral_norm_sub_smul_noise_sq (c := c) hX hZ hXZ hXm hZm hs (-s⁻¹) hf hfY
  simp only [neg_mul, inv_mul_cancel₀ hs, neg_smul, one_smul, sub_neg_eq_add,
    ← sub_eq_add_neg] at h
  rw [h, ← integral_norm_noisyScore_add_sq (c := c) hX hZ hXZ hXm hZm hs]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← norm_neg]
  congr 2
  abel

/-- *Denoising score matching with extended integrals.* Let {lean}`X` have law {lean}`μ₀`, let
{lean}`Z` be a standard Gaussian vector independent of {lean}`X`, both measurable, and let
$`Y = c \cdot X + s \cdot Z`. For every measurable {lean}`f`, with no integrability assumption,
$`\int^- \|f(Y) + s^{-1} Z\|_e^2 = \int^- \|f(Y) - \nabla \log p(Y)\|_e^2 + (d / s^2 - E \|\nabla \log p(Y)\|^2)`.
For $`s \ne 0`: when $`f(Y)` is square integrable this is
{name}`TauCeti.Probability.dsm_eq_esm_add`, and when $`f(Y)` is not square integrable both sides are
$`\infty`. At $`s = 0` it holds by the conventions $`s^{-1} = 0` and {lean}`noisyScore μ₀ c 0 = 0`,
both sides being $`\int^- \|f(c \cdot X)\|_e^2`, finite or not.
-/
theorem _root_.ProbabilityTheory.HasLaw.lintegral_dsm_eq_lintegral_esm_add (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f) :
    ∫⁻ ω, ‖f (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ‖f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω)‖ₑ ^ 2 ∂P +
        ENNReal.ofReal
          (Fintype.card ι / s ^ 2 - ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have := hZ.isProbabilityMeasure
  have hS := memLp_noisyScore (c := c) hX hZ hXZ hXm hZm hs
  have hN : MemLp (fun ω ↦ s⁻¹ • Z ω) 2 P := (hZ.memLp IsGaussian.memLp_two_id).const_smul s⁻¹
  by_cases hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P
  · rw [← MemLp.ofReal_integral_norm_sq_eq_lintegral_enorm
        (f := fun ω ↦ f (c • X ω + s • Z ω) + s⁻¹ • Z ω) (hfY.add hN),
      ← MemLp.ofReal_integral_norm_sq_eq_lintegral_enorm
        (f := fun ω ↦ f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω))
        (hfY.sub hS),
      ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity)
        (sub_nonneg.2 (integral_norm_noisyScore_sq_le hX hZ hXZ hXm hZm hs)),
      dsm_eq_esm_add hX hZ hXZ hXm hZm hs hf hfY]
  -- Otherwise both objectives are infinite: adding a square integrable function to `f(Y)`
  -- cannot make it square integrable.
  have hfm : AEStronglyMeasurable (fun ω ↦ f (c • X ω + s • Z ω)) P :=
    (hf.comp (by fun_prop)).aestronglyMeasurable
  have hesm : ∫⁻ ω, ‖f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω)‖ₑ ^ 2 ∂P =
      ∞ := by
    simpa only [sub_eq_add_neg] using lintegral_enorm_add_sq_eq_top_of_not_memLp hfm hfY
      (g := fun ω ↦ -noisyScore μ₀ c s (c • X ω + s • Z ω)) hS.neg
  rw [lintegral_enorm_add_sq_eq_top_of_not_memLp hfm hfY hN, hesm, top_add]

/-- *The score minimizes the denoising objective, and only the score does.* Under the hypotheses of
{name}`TauCeti.Probability.dsm_eq_esm_add`, a measurable {lean}`f` with $`f(Y)` square integrable
minimizes $`E \|g(Y) + s^{-1} Z\|^2` among all such $`g` if and only if $`f = \nabla \log p` almost
everywhere for the law of $`Y`. -/
theorem dsm_minimizer (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P) :
    IsMinOn (fun g ↦ ∫ ω, ‖g (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P)
        {g | Measurable g ∧ MemLp (fun ω ↦ g (c • X ω + s • Z ω)) 2 P} f ↔
      f =ᵐ[P.map fun ω ↦ c • X ω + s • Z ω] noisyScore μ₀ c s :=
  isMinOn_iff_ae_eq_of_eq_integral_add (by fun_prop) (measurable_noisyScore μ₀ c s)
    (memLp_noisyScore hX hZ hXZ hXm hZm hs) hf hfY
    fun _ hg hgY ↦ dsm_eq_esm_add hX hZ hXZ hXm hZm hs hg hgY

/-- *Noise prediction.* Let {lean}`X` have law {lean}`μ₀`, let {lean}`Z` be a standard Gaussian
vector independent of {lean}`X`, both measurable, let $`s \ne 0` and $`Y = c \cdot X + s \cdot Z`,
with density $`p`. A measurable {lean}`g` with $`g(Y)` square integrable minimizes the
noise-prediction error $`E \|h(Y) - Z\|^2` among all such $`h` if and only if
$`g = -s \cdot \nabla \log p` almost everywhere for the law of $`Y`. -/
theorem noisePrediction_minimizer (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : Measurable g) (hgY : MemLp (fun ω ↦ g (c • X ω + s • Z ω)) 2 P) :
    IsMinOn (fun h ↦ ∫ ω, ‖h (c • X ω + s • Z ω) - Z ω‖ ^ 2 ∂P)
        {h | Measurable h ∧ MemLp (fun ω ↦ h (c • X ω + s • Z ω)) 2 P} g ↔
      g =ᵐ[P.map fun ω ↦ c • X ω + s • Z ω] -s • noisyScore μ₀ c s := by
  refine isMinOn_iff_ae_eq_of_eq_integral_add (by fun_prop)
    (C := ∫ ω, ‖s • noisyScore μ₀ c s (c • X ω + s • Z ω) + Z ω‖ ^ 2 ∂P)
    ((measurable_noisyScore μ₀ c s).const_smul _)
    ((memLp_noisyScore hX hZ hXZ hXm hZm hs).const_smul (-s)) hg hgY fun h hh hhY ↦ ?_
  have e := integral_norm_sub_smul_noise_sq (c := c) hX hZ hXZ hXm hZm hs 1 hh hhY
  simp only [one_smul, one_mul] at e
  rw [e]
  congr 1
  simp_rw [Pi.smul_apply, neg_smul, sub_neg_eq_add]

end TauCeti.Probability
