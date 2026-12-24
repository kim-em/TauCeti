/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise inner products of the slices of a form on a product

A smooth form $`\sigma` on a product $`N \times M` is read as the family of its slices
$`\sigma_p = \iota_p^* \sigma`, the forms on $`M` pulled back along the inclusions
$`\iota_p : y \mapsto (p, y)`. On a manifold $`M` with a continuous Riemannian metric, the pointwise
inner product $`\langle\sigma_p, \tau_p\rangle_y` ({name}`TauCeti.alternatingFormInner`) of the
slices of two smooth forms is jointly continuous in the parameter $`p` and the point $`y`
({forward}`TauCeti.SmoothForm.continuous_alternatingFormInner_mpullback_prodMk`). The slices form
continuous sections of the bundle of forms on $`M` along the projection $`(p, y) \mapsto y`
({name}`TauCeti.SmoothForm.contMDiff_mpullback_prodMk`), and the inner product of such sections is
continuous ({name}`ContMDiff.alternatingFormInner_bundle`).

For a time-dependent family, a smooth form $`\sigma` on $`\mathbb{R} \times M`, this joint
continuity bounds the velocities $`\partial_t \sigma_t` ({name}`TauCeti.SmoothForm.timeDeriv`)
uniformly on compact sets of times when $`M` is compact. So the integrated inner product with a
fixed smooth form $`\theta` can be differentiated under the integral sign: for every finite measure
$`\mu` on a compact $`M`,

$`\frac{d}{dt} \int_M \langle\sigma_t, \theta\rangle \, d\mu = \int_M \langle\partial_t \sigma_t, \theta\rangle \, d\mu`

({forward}`TauCeti.SmoothForm.hasDerivAt_integral_alternatingFormInner_mpullback_prodMk`). With the
Riemannian volume as $`\mu` this is the derivative of the $`L^2` pairing of the slices with
$`\theta`, through which the harmonic projections of the slices are compared with those of the
velocities.

## Main results

* {forward}`TauCeti.SmoothForm.continuous_alternatingFormInner_mpullback_prodMk`: the inner product
  of the slices of two smooth forms on $`N \times M` is jointly continuous.
* {forward}`TauCeti.SmoothForm.hasDerivAt_integral_alternatingFormInner_mpullback_prodMk`: the
  integrated inner product of the slices of a smooth form on $`\mathbb{R} \times M` with a fixed
  smooth form has the integrated inner product of the velocity as its derivative.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

/-- *The inner product of the slices of two forms is jointly continuous.* For smooth forms {lean}`σ`
and {lean}`τ` on $`N \times M`, the pointwise inner product $`\langle\sigma_p, \tau_p\rangle_y` of
their slices $`\sigma_p = \iota_p^* \sigma` and $`\tau_p = \iota_p^* \tau` is continuous in
$`(p, y)`. -/
theorem continuous_alternatingFormInner_mpullback_prodMk {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] [IsManifold J ∞ N] (σ τ : SmoothForm (J.prod I) (N × M) ℝ k) :
    Continuous fun p : N × M ↦ alternatingFormInner (TangentSpace I p.2) k
      ((mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) σ).val p.2)
      ((mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) τ).val p.2) := by
  -- `ContMDiff.alternatingFormInner_bundle` is applied at `n = 0`, so it needs a `C⁰` Riemannian
  -- bundle; a continuous metric is one, but by a theorem rather than an instance.
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  exact ((σ.contMDiff_mpullback_prodMk.of_le (m := 0) zero_le).alternatingFormInner_bundle
    (τ.contMDiff_mpullback_prodMk.of_le (m := 0) zero_le)).continuous

/-- The inner product of the slices of a smooth form on $`N \times M` with a fixed smooth form on
{lean}`M` is jointly continuous in the parameter and the point. -/
theorem continuous_alternatingFormInner_mpullback_prodMk_left {EN HN N : Type*}
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
    (σ : SmoothForm (J.prod I) (N × M) ℝ k) (θ : SmoothForm I M ℝ k) :
    Continuous fun p : N × M ↦ alternatingFormInner (TangentSpace I p.2) k
      ((mpullback (Prod.mk p.1) (contMDiff_const.prodMk contMDiff_id) σ).val p.2) (θ.val p.2) := by
  simpa only [mpullback_prodMk_mpullback_snd] using
    continuous_alternatingFormInner_mpullback_prodMk σ (mpullback Prod.snd contMDiff_snd θ)

variable [I.Boundaryless]

/-- *Differentiation of the integrated inner product of a family of forms.* For a smooth form
{lean}`σ` on $`\mathbb{R} \times M`, with slices $`\sigma_t`, a smooth form {lean}`θ` on the compact
manifold {lean}`M` and a finite measure {lean}`μ`, the function
$`t \mapsto \int_M \langle\sigma_t, \theta\rangle \, d\mu` has derivative
$`\int_M \langle\partial_t \sigma_t, \theta\rangle \, d\mu`, where $`\partial_t \sigma` is the time
derivative of {lean}`σ`. -/
theorem hasDerivAt_integral_alternatingFormInner_mpullback_prodMk [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) ℝ k) (θ : SmoothForm I M ℝ k) (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ x, alternatingFormInner (TangentSpace I x) k
        ((mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ).val x) (θ.val x) ∂μ)
      (∫ x, alternatingFormInner (TangentSpace I x) k
        ((mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv).val x)
        (θ.val x) ∂μ) t := by
  -- The slices and velocities pair continuously with `θ` on the compact `M`, so the integral can be
  -- differentiated under the integral sign with the whole of `M` as the fixed compact support.
  -- Unifying the integrands with the goal is higher-order, so the derivative family `D₁` is named
  -- and the result is elaborated first and then checked against the goal by `(· :)`.
  refine (hasDerivAt_integral_of_compact_support (μ := μ) (t₀ := t) (U := univ) (K := univ)
    Filter.univ_mem isCompact_univ
    (fun u _ ↦ (continuous_alternatingFormInner_mpullback_prodMk_left σ θ).comp
      (Continuous.prodMk_right u))
    (D₁ := fun u x ↦ alternatingFormInner (TangentSpace I x) k
        ((mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv).val x) (θ.val x))
    (continuous_alternatingFormInner_mpullback_prodMk_left σ.timeDeriv θ).continuousOn
    (fun u _ x ↦ ?_) (by simp) :)
  -- Pointwise, pairing with `θ x` is a linear functional on the finite-dimensional fibre, so it
  -- carries the velocity of the slices at `x` to the velocity of the pairing.
  have h := (LinearMap.toContinuousLinearMap
    ((alternatingFormInner (TangentSpace I x) k).flip (θ.val x))).hasFDerivAt.comp_hasDerivAt u
    (σ.hasDerivAt_mpullback_prodMk_timeDeriv u x)
  simpa [Function.comp_def] using h

end TauCeti.SmoothForm
