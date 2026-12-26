/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DenoisingDiffusion.ScoreMatching
import scripts.DocRoles

set_option doc.verso true

/-!
# Time-integrated score matching

Let $`X` have law $`\mu_0` on {forward_lean}`EuclideanSpace ℝ ι` and let $`Z` be a standard Gaussian
vector independent of $`X`. A noising path is a pair of measurable functions
$`c s : T \to \mathbb{R}` of time, and at time $`t` the data are observed as
$`Y_t = c t \cdot X + s t \cdot Z`. A score model is a measurable $`F : T \times E \to E`, and the
weighted denoising objective of continuous-time score-based diffusion integrates the denoising
score-matching loss over time against a measure $`\nu` and a weight $`w`:

$`\int^{-} w(t) \cdot \int^{-} \lVert F(t, Y_t) + (s(t))^{-1} \cdot Z \rVert_e^2 \, \partial P \, \partial \nu(t)`.

At each time this loss is the explicit score-matching loss of $`F (t, \cdot)` plus a constant of the
path and the data ({name}`ProbabilityTheory.HasLaw.lintegral_dsm_eq_lintegral_esm_add`). Integrating
in time, the weighted denoising objective is the weighted explicit objective
$`\int^{-} w(t) \cdot \int^{-} \lVert F(t, Y_t) - \nabla \log p_t(Y_t) \rVert_e^2 \, \partial P \, \partial \nu(t)`
plus the weighted constant
$`\int^{-} w(t) \cdot \left(\frac{d}{s(t)^2} - E \lVert \nabla \log p_t(Y_t) \rVert^2\right) \partial \nu(t)`,
which does not depend on $`F` and may be infinite. Here $`\nabla \log p_t` is
{name}`TauCeti.Probability.noisyScore` applied to μ₀, $`c t` and $`s t`, the score of the
Gaussian-smoothed density $`p_t`; where $`s t \ne 0`, $`p_t` is the density of the law of $`Y_t`,
while at times with $`s(t) = 0` (where $`Y_t = c t \cdot X` may have a singular law) the score is
$`0` by convention. Extended integrals are used throughout, so that no integrability is needed to
state the identity. The time integral can be split because the score is jointly measurable in the
signal level, the noise level and the observation ({name}`Measurable.noisyScore`).

The usual continuous-time objective takes $`\nu` the Lebesgue measure restricted to a set of times
$`I`; a finite sum over a grid of times is the case of a counting measure.

## Main results

* {forward}`ProbabilityTheory.HasLaw.weighted_dsm_eq_weighted_esm_add`: the weighted denoising
  objective is the weighted explicit objective plus a constant that does not depend on the model.

## References

* Y. Song, J. Sohl-Dickstein, D. P. Kingma, A. Kumar, S. Ermon and B. Poole, *Score-based
  generative modeling through stochastic differential equations*, ICLR 2021, equation (7), for the
  weighted denoising objective in continuous time.
* P. Vincent, _A connection between score matching and denoising autoencoders_, Neural Comput.
  *23* (2011), 1661–1674, for the equivalence of the explicit and denoising objectives at one
  noise level.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → EuclideanSpace ℝ ι}
  {T : Type*} [MeasurableSpace T]

/-- *Time-integrated denoising score matching.* Let {lean}`X` have law {lean}`μ₀`, let {lean}`Z` be
a standard Gaussian vector independent of {lean}`X`, both measurable, and let
$`Y_t = c t \cdot X + s t \cdot Z` for measurable signal and noise levels $`c s : T \to \mathbb{R}`.
For every measure {lean}`ν` of times, every almost everywhere measurable weight {lean}`w` and every
measurable score model {lean}`F`, the weighted denoising objective
$`\int^{-} w(t) \cdot \int^{-} \lVert F(t, Y_t) + (s(t))^{-1} \cdot Z \rVert_e^2 \, \partial P \, \partial \nu(t)`
is the weighted explicit objective
$`\int^{-} w(t) \cdot \int^{-} \lVert F(t, Y_t) - \nabla \log p_t(Y_t) \rVert_e^2 \, \partial P \, \partial \nu(t)`
plus the weighted constant
$`\int^{-} w(t) \cdot \left(\frac{d}{s(t)^2} - E \lVert \nabla \log p_t(Y_t) \rVert^2\right) \partial \nu(t)`,
where $`d` is the dimension and $`\nabla \log p_t` is {name}`TauCeti.Probability.noisyScore` applied
to μ₀, $`c t` and $`s t`, the score of the Gaussian-smoothed density $`p_t`, which is the density of
the law of $`Y_t` when $`s t \ne 0`. The constant does not depend on {lean}`F`, and its integrand is
nonnegative where $`s t \ne 0` by {name}`TauCeti.Probability.integral_norm_noisyScore_sq_le`. Times
with $`s(t) = 0` contribute equally to both objectives and nothing to the constant, by the
conventions $`0^{-1} = 0` and $`\operatorname{noisyScore}(\mu_0, c, 0) = 0`. -/
theorem _root_.ProbabilityTheory.HasLaw.weighted_dsm_eq_weighted_esm_add (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (ν : Measure T) {c s : T → ℝ} (hc : Measurable c) (hs : Measurable s)
    {w : T → ℝ≥0∞} (hw : AEMeasurable w ν)
    {F : T × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : Measurable F) :
    ∫⁻ t, w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) + (s t)⁻¹ • Z ω‖ₑ ^ 2 ∂P ∂ν =
      ∫⁻ t, w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) -
        noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ₑ ^ 2 ∂P ∂ν +
      ∫⁻ t, w t * ENNReal.ofReal (Fintype.card ι / s t ^ 2 -
        ∫ ω, ‖noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ ^ 2 ∂P) ∂ν := by
  have := hZ.isProbabilityMeasure
  have : IsFiniteMeasure μ₀ := hX.isFiniteMeasure_iff.1 inferInstance
  have hesm : AEMeasurable (fun t ↦ w t * ∫⁻ ω, ‖F (t, c t • X ω + s t • Z ω) -
      noisyScore μ₀ (c t) (s t) (c t • X ω + s t • Z ω)‖ₑ ^ 2 ∂P) ν :=
    hw.mul (Measurable.lintegral_prod_right' (f := fun q : T × Ω ↦
      ‖F (q.1, c q.1 • X q.2 + s q.1 • Z q.2) -
        noisyScore μ₀ (c q.1) (s q.1) (c q.1 • X q.2 + s q.1 • Z q.2)‖ₑ ^ 2)
      (by fun_prop)).aemeasurable
  rw [← lintegral_add_left' hesm]
  refine lintegral_congr fun t ↦ ?_
  rw [← mul_add]
  exact congrArg (w t * ·) (hX.lintegral_dsm_eq_lintegral_esm_add (f := fun y ↦ F (t, y)) hZ
    hXZ hXm hZm (hF.comp measurable_prodMk_left))

end TauCeti.Probability
