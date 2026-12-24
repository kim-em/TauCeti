/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Deriv.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of the Riemannian volume density

Let $`g_{\tau}` be a one-parameter family of Riemannian metrics on $`M`, and suppose that at a point
$`x` the metrics have parameter derivative $`h = \partial_{\tau} g_{\tau}` at $`\tau = t`, a
bilinear form on $`T_x M`. In the frame of a chart, the volume density of $`g_{\tau}` is
$`\rho_{\tau} = \sqrt{\det G_{\tau}}`, where $`G_{\tau}` is the Gram matrix of $`g_{\tau}` in that
frame. Jacobi's formula gives
$`\partial_{\tau} \det G = \det G \cdot \operatorname{trace}(G^{-1} \partial_{\tau} G)`, and the
trace of $`G^{-1} \partial_{\tau} G` is the metric trace $`tr_g h = g^{ij} h_{ij}`, so

$`\partial_{\tau} \rho = \tfrac{1}{2} \operatorname{tr}_g(h) \rho`.

That is, the Riemannian volume form varies by
$`\partial_{\tau} d\mu_g = \tfrac{1}{2} \operatorname{tr}_g(h) \, d\mu_g`. No orientation is
involved, and the identity holds in every chart containing $`x`. Since
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume")}`TauCeti.riemannianVolume`
is the coordinate Haar measure weighted by {name}`TauCeti.chartVolumeDensity` on each chart, this is
the pointwise form of the variation of the Riemannian volume measure.

Each metric $`g_{\tau}` is installed in turn as the {name}`Bundle.RiemannianBundle` instance of the
tangent bundle, so that {name}`TauCeti.chartVolumeDensity` and
{name}`LinearMap.BilinMap.metricTrace` are computed for it. Only the inner products at the single
point $`x` need to be differentiable in the parameter, and derivatives within a set of parameters
cover one-sided derivatives at the ends of an interval.

For a conformal variation $`h = \mu g` this gives $`\partial_{\tau} \rho = (n \mu / 2) \rho` in real
dimension $`n`. Along a Ricci flow, $`h = -2 \operatorname{Ric}(g)` and
$`\operatorname{tr}_g \operatorname{Ric} = \operatorname{Scal}`, so the volume form evolves by
$`\partial_{\tau} d\mu_g = -\operatorname{Scal}(g) \, d\mu_g`.

## Main results

* {forward}`TauCeti.hasDerivWithinAt_chartVolumeDensity`,
  {forward}`TauCeti.hasDerivAt_chartVolumeDensity`: the variation
  $`\partial_{\tau} \rho = \tfrac{1}{2} \operatorname{tr}_g(h) \rho` of the chart volume density.
* {forward}`TauCeti.hasDerivWithinAt_chartVolumeDensity_of_conformal`: under
  $`\partial_{\tau} g = \mu g` the density varies by $`(n \mu / 2) \rho`.
* {forward}`TauCeti.hasDerivWithinAt_chartVolumeDensity_of_ricciFlow`: under
  $`\partial_{\tau} g = -2 \operatorname{Ric}(g)` the density varies by
  $`-\operatorname{Scal}(g) \rho`.

## References

* P. Topping, _Lectures on the Ricci Flow_, LMS Lecture Note Series 325, Cambridge University
  Press (2006), Section 2.3 (variations of geometric quantities, including the volume form).
* A. L. Besse, _Einstein Manifolds_, Springer (1987), Section 1.K.
-/

public section

open Bundle Riemannian.Tensor
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {s : Set ℝ} {t : ℝ} {x : M}

section Variation

variable [IsManifold I 1 M] {g : ℝ → RiemannianMetric (fun x : M ↦ TangentSpace I x)}

/-- *The variation of the volume density.* If the metrics $`g_{\tau}` have parameter derivative
{lean}`h` at {lean}`x` at $`\tau = t` within {lean}`s`, then in every chart containing {lean}`x` the
volume density $`\rho_{\tau} = \sqrt{\det G_{\tau}}` has derivative
$`\tfrac{1}{2} \operatorname{tr}_g(h) \rho` there, with the trace and the density computed for
$`g_t`. -/
theorem hasDerivWithinAt_chartVolumeDensity (α : M) (hx : x ∈ (chartAt H α).source)
    {h : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hg : ∀ v w, HasDerivWithinAt (fun τ ↦ (g τ).inner x v w) (h v w) s t) :
    HasDerivWithinAt
      (fun τ ↦ letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g τ⟩;
        chartVolumeDensity (I := I) α x)
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g t⟩;
        2⁻¹ * LinearMap.BilinMap.metricTrace h * chartVolumeDensity (I := I) α x) s t := by
  have hx' : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  -- `G τ` is the Gram matrix of `g τ` in the chart frame `e`, and `G'` that of `h`.
  let e := fun i ↦ chartLocalFrame (I := I) α i x
  let G : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun τ ↦ Matrix.of fun i j ↦ (g τ).inner x (e i) (e j)
  let G' : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j ↦ h (e i) (e j)
  have hG (τ : ℝ) : (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g τ⟩;
      chartGramMatrix (I := I) α x) = G τ := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g τ⟩
    ext i j
    -- The inner product installed by `⟨g τ⟩` is `(g τ).inner` by definition of the instance.
    exact chartGramMatrix_apply α x i j
  have hρ (τ : ℝ) : (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g τ⟩;
      chartVolumeDensity (I := I) α x) = √(G τ).det := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g τ⟩
    rw [chartVolumeDensity_def, hG τ]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g t⟩
  have hGt : G t = chartGramMatrix (I := I) α x := (hG t).symm
  have hdet : 0 < (G t).det := hGt ▸ chartGramMatrix_det_pos α hx'
  have hsqrt := HasDerivWithinAt.sqrt (Matrix.hasDerivWithinAt_det_of_entries (A := G)
    (A' := G') (fun i j ↦ hg _ _) hdet.ne'.isUnit) hdet.ne'
  -- The chart frame `e` is the basis `b` of the tangent space given by the trivialization, in
  -- which `G t` is the Gram matrix and `G'` the matrix of `h`, so `tr (G⁻¹ G')` is `tr_g h`.
  have htr : ((G t)⁻¹ * G').trace = LinearMap.BilinMap.metricTrace h := by
    let b := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E) hx'
    have hb (i) : b i = e i := (chartLocalFrame_apply_of_mem_chart_source α hx i).symm
    have hgram : Matrix.gram ℝ b = G t := by
      rw [hGt]
      simpa using Riemannian.Tensor.gram_basisAt_finBasis_reindex (I := I) (Equiv.refl _) α hx'
    have hmat : LinearMap.BilinForm.toMatrix b h = G' := by
      ext i j
      simp only [LinearMap.BilinForm.toMatrix_apply, hb, G', Matrix.of_apply]
    rw [LinearMap.BilinMap.metricTrace_eq_trace_inv_gram_mul_toMatrix h b, hgram, hmat]
  convert hsqrt using 1
  · exact funext hρ
  rw [htr, hρ t]
  field_simp [(Real.sqrt_pos.2 hdet).ne']
  rw [Real.sq_sqrt hdet.le]

/-- *The variation of the volume density.* If the metrics $`g_{\tau}` have parameter derivative
{lean}`h` at {lean}`x` at $`\tau = t`, then in every chart containing {lean}`x` the volume density
$`\rho_{\tau} = \sqrt{\det G_{\tau}}` has derivative $`\tfrac{1}{2} \operatorname{tr}_g(h) \rho` at
{lean}`t`, with the trace and the density computed for $`g_t`. -/
theorem hasDerivAt_chartVolumeDensity (α : M) (hx : x ∈ (chartAt H α).source)
    {h : LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hg : ∀ v w, HasDerivAt (fun τ ↦ (g τ).inner x v w) (h v w) t) :
    HasDerivAt
      (fun τ ↦ letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g τ⟩;
        chartVolumeDensity (I := I) α x)
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g t⟩;
        2⁻¹ * LinearMap.BilinMap.metricTrace h * chartVolumeDensity (I := I) α x) t :=
  hasDerivWithinAt_univ.1 <|
    hasDerivWithinAt_chartVolumeDensity α hx fun v w ↦ (hg v w).hasDerivWithinAt

/-- *The volume density under a conformal variation.* If $`\partial_{\tau} g = \mu g` at {lean}`x`
at $`\tau = t` within {lean}`s`, then in real dimension $`n` the chart volume density has derivative
$`(n \mu / 2) \rho` there. -/
theorem hasDerivWithinAt_chartVolumeDensity_of_conformal (α : M)
    (hx : x ∈ (chartAt H α).source) {μ : ℝ}
    (hg : ∀ v w, HasDerivWithinAt (fun τ ↦ (g τ).inner x v w) (μ * (g t).inner x v w) s t) :
    HasDerivWithinAt
      (fun τ ↦ letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g τ⟩;
        chartVolumeDensity (I := I) α x)
      (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g t⟩;
        Module.finrank ℝ E * μ / 2 * chartVolumeDensity (I := I) α x) s t := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g t⟩
  convert hasDerivWithinAt_chartVolumeDensity α hx (h := μ • innerₗ (TangentSpace I x)) hg
    using 1
  -- The tangent space `T_x M` is the model space `E` by definition.
  have hn : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := (rfl)
  rw [map_smul, LinearMap.BilinMap.metricTrace_inner, smul_eq_mul, hn]
  ring

end Variation

section RicciFlow

variable [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

/-- *The volume density along a Ricci flow.* If the metrics satisfy the Ricci flow equation
$`\partial_{\tau} g = -2 \operatorname{Ric}(g)` at {lean}`x` at $`\tau = t` within {lean}`s`, then
in every chart containing {lean}`x` the volume density has derivative
$`-\operatorname{Scal}(g_t)(x) \rho` there; that is,
$`\partial_{\tau} d\mu_g = -\operatorname{Scal}(g) \, d\mu_g`. -/
theorem hasDerivWithinAt_chartVolumeDensity_of_ricciFlow (α : M)
    (hx : x ∈ (chartAt H α).source)
    (hg : ∀ v w, HasDerivWithinAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w)) s t) :
    HasDerivWithinAt
      (fun τ ↦ letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g τ).toRiemannianMetric⟩;
        chartVolumeDensity (I := I) α x)
      (-(g t).scalarCurvature x *
        letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩;
        chartVolumeDensity (I := I) α x) s t := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨(g t).toRiemannianMetric⟩
  convert hasDerivWithinAt_chartVolumeDensity (g := fun τ ↦ (g τ).toRiemannianMetric) α hx
    (h := (-2 : ℝ) • (CovariantDerivative.leviCivitaConnection I M).ricciTensor x) hg using 1
  rw [map_smul, ContMDiffRiemannianMetric.scalarCurvature_def,
    CovariantDerivative.scalarCurvature_apply, smul_eq_mul]
  ring

end RicciFlow

end TauCeti
