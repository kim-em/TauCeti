/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Probability.ScoreBasedDiffusion.Denoiser.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Joint continuity of the denoiser

Let $`\mu_0` be a measure on {forward_lean}`EuclideanSpace ℝ ι` with a finite first moment,
$`\int^{-} \|x\|_e \, \partial\mu_0 < \infty`. The denoiser
$`m(c, s, y) = p(c, s, y)^{-1} \int \varphi_{s^2}(y - c \cdot x)\, x \, d\mu_0(x)`, with
$`p(c, s, y) = \int \varphi_{s^2}(y - c \cdot x) \, d\mu_0(x)` the smoothed density, is jointly
continuous in the signal level $`c`, the noise level $`s` and the point $`y` wherever $`s \ne 0`,
including at the signal level $`c = 0`. If $`\mu_0` is a probability measure, then $`m(c, s, y)` is
the posterior mean of $`X \sim \mu_0` given the observation $`c \cdot X + s \cdot Z = y`, for an
independent standard Gaussian $`Z`.

The numerator is continuous by dominated convergence
({name (full := TauCeti.Probability.continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable)}`continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable`
with $`g = \operatorname{id}`): near a point with $`s_0 \ne 0` the Gaussian densities
$`\varphi_{s^2}` are uniformly bounded, so the integrand is bounded by a constant times $`\|x\|`.
For a finite nonzero $`\mu_0` the smoothed density is continuous and positive, so its inverse is
continuous. The zero measure is treated separately: there $`p = 0` and the totalized denoiser is the
constant $`0`. The same holds for a measure of infinite mass with a finite first moment
({name (full := TauCeti.Probability.smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_lintegral_enorm_lt_top)}`smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_lintegral_enorm_lt_top`).

## Main results

* {forward}`TauCeti.Probability.continuousOn_denoiser`: joint continuity of the denoiser on
  $`\{s \ne 0\}`, for a finite first moment.
* {forward}`ContinuousOn.denoiser`: the denoiser composed with continuous signal levels, noise
  levels and points, $`x \mapsto m(\alpha x, \beta x, y x)`, is continuous where $`\beta x \ne 0`;
  for instance $`(t, y) \mapsto m(\alpha t, \beta t, y)` along continuous signal and noise
  schedules.

## References

* S. Chen, S. Chewi, J. Li, Y. Li, A. Salim and A. Zhang,
  *Sampling is as easy as learning the score: theory for diffusion models with minimal data
  assumptions*, ICLR (2023), Appendix B.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)}

/-- *Joint continuity of the denoiser.* For a data measure with a finite first moment, the denoiser
$`m(c, s, y)` is jointly continuous in $`(c, s, y)` on $`\{s \ne 0\}`; this includes the signal
level $`c = 0`, where for a probability measure it is the mean of the data. For the zero measure,
and for a measure of infinite mass, the totalized denoiser is the constant $`0`. -/
theorem continuousOn_denoiser (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞) :
    ContinuousOn (fun p : ℝ × ℝ × EuclideanSpace ℝ ι ↦ denoiser μ₀ p.1 p.2.1 p.2.2)
      {p | p.2.1 ≠ 0} := by
  by_cases hμ : IsFiniteMeasure μ₀
  · rcases eq_zero_or_neZero μ₀ with rfl | _
    · simpa [denoiser_def] using continuousOn_const
    simp only [denoiser_def]
    exact (continuousOn_smoothedDensity.inv₀ fun p hp ↦ (smoothedDensity_pos hp _).ne').smul
      (continuousOn_integral_multivariateGaussianPDFReal_smul_of_integrable
        ⟨aestronglyMeasurable_id, hμ₀⟩)
  · exact continuousOn_const.congr fun p _ ↦ denoiser_eq_zero_of_smoothedDensity_eq_zero
      (smoothedDensity_eq_zero_of_not_isFiniteMeasure_of_lintegral_enorm_lt_top hμ hμ₀ _)

end TauCeti.Probability

open TauCeti.Probability in
/-- *The denoiser along continuous parameters.* For a data measure with a finite first moment and
functions {lean}`α`, {lean}`β`, {lean}`y` continuous on a set {lean}`S` with {lean}`β x ≠ 0` there,
$`x \mapsto m(\alpha x, \beta x, y x)` is continuous on {lean}`S`. With signal and noise schedules
{lean}`α`, {lean}`β` on a set of times {lean}`S`, this gives the continuity of
$`(t, y) \mapsto m(\alpha t, \beta t, y)` on {lean}`S ×ˢ univ`. -/
theorem ContinuousOn.denoiser {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ₀ : Measure (EuclideanSpace ℝ ι)} (hμ₀ : ∫⁻ x, ‖x‖ₑ ∂μ₀ < ∞)
    {X : Type*} [TopologicalSpace X] {α β : X → ℝ} {y : X → EuclideanSpace ℝ ι} {S : Set X}
    (hα : ContinuousOn α S) (hβ : ContinuousOn β S) (hy : ContinuousOn y S)
    (hβS : ∀ x ∈ S, β x ≠ 0) :
    ContinuousOn (fun x ↦ denoiser μ₀ (α x) (β x) (y x)) S :=
  (continuousOn_denoiser hμ₀).comp (hα.prodMk (hβ.prodMk hy)) hβS
