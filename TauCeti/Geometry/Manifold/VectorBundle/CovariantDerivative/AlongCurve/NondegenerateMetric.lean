/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Analysis.Calculus.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatibility with a nondegenerate metric along a curve

Let $`g` be a smooth symmetric nondegenerate metric on $`M`, of any signature, and let $`\nabla` be
a covariant derivative on $`TM` compatible with $`g`. This file proves the product rule

$`\frac{d}{dt} g(V, W) = g\left(\frac{DV}{dt}, W\right) + g\left(V, \frac{DW}{dt}\right)`

for tangent fields $`V`, $`W` along a curve, and its two standard consequences:

* along a curve, the pairing $`g(V, W)` of two parallel fields is constant, so parallel transport
  preserves $`g`;
* the pairing $`g(\gamma', \gamma')` of the velocity of a geodesic of $`\nabla` with itself is
  constant. For a Lorentzian metric this says that a geodesic is timelike, null or spacelike
  throughout.

These are stated for any connection compatible with $`g`; in particular they hold for every
Levi-Civita connection of $`g`, through
{name}`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.isMetricCompatible`. The
product rule is the specialization of
{name}`CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin` to the pairing $`g`.

## Main results

All results except the last live in the namespace
{name}`TauCeti.Manifold.ContMDiffNondegenerateMetric`.

* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.hasDerivWithinAt_apply_alongCurveWithin)}`IsMetricCompatible.hasDerivWithinAt_apply_alongCurveWithin`
  and
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.hasDerivAt_apply_alongCurve)}`IsMetricCompatible.hasDerivAt_apply_alongCurve`:
  the product rule within a parameter set and with unrestricted derivatives, with the
  differentiability and {name}`derivWithin`/{name}`deriv` forms
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.differentiableWithinAt_apply)}`IsMetricCompatible.differentiableWithinAt_apply`,
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.derivWithin_apply_alongCurveWithin)}`IsMetricCompatible.derivWithin_apply_alongCurveWithin`,
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.differentiableAt_apply)}`IsMetricCompatible.differentiableAt_apply`
  and
  {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.deriv_apply_alongCurve)}`IsMetricCompatible.deriv_apply_alongCurve`.
* {forward (full := TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.apply_eq_of_alongCurveWithin_eq_zero)}`IsMetricCompatible.apply_eq_of_alongCurveWithin_eq_zero`:
  parallel fields along a curve have constant pairing on a preconnected parameter set.
* {forward}`CovariantDerivative.IsGeodesicOn.apply_curveVelocityWithin_self_eq`: a geodesic of the
  connection has constant $`g(\gamma', \gamma')` on a preconnected parameter set.

## References

* B. O'Neill, _Semi-Riemannian Geometry with Applications to Relativity_, Academic Press, 1983,
  Ch. 3: covariant differentiation along curves, parallel translation and geodesics.
* {module -checked}`TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed`: the
  positive-definite argument for constant speed, followed here with $`g` in place of the inner
  product.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {V W : ∀ r, TangentSpace I (γ r)}

/-- *The product rule along a curve* for a covariant derivative compatible with a nondegenerate
metric: for two tangent fields along a differentiable real curve whose coordinate readings are
differentiable within {lean}`s` at {lean}`t`,
$`\frac{d}{dt} g(V, W) = g\left(\frac{DV}{dt}, W\right) + g\left(V, \frac{DW}{dt}\right)` within
{lean}`s` at {lean}`t`. -/
theorem IsMetricCompatible.hasDerivWithinAt_apply_alongCurveWithin (h : g.IsMetricCompatible cov)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) :
    HasDerivWithinAt (fun r ↦ g (γ r) (V r) (W r))
      (g (γ t) (alongCurveWithin cov γ V s t) (W t) +
        g (γ t) (V t) (alongCurveWithin cov γ W s t)) s t :=
  CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin
    (fun _ _ hY hZ ↦ g.mdifferentiableAt_apply (by simp) hY hZ)
    (fun _ _ hY hZ v ↦ h.mvfderiv_eq hY hZ v)
    hγ hV hW

/-- The pairing $`g(V, W)` of two tangent fields along a differentiable real curve, whose coordinate
readings are differentiable within {lean}`s` at {lean}`t`, is differentiable within {lean}`s` at
{lean}`t`. -/
theorem IsMetricCompatible.differentiableWithinAt_apply (h : g.IsMetricCompatible cov)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) :
    DifferentiableWithinAt ℝ (fun r ↦ g (γ r) (V r) (W r)) s t :=
  (h.hasDerivWithinAt_apply_alongCurveWithin hγ hV hW).differentiableWithinAt

/-- The product rule along a curve for a covariant derivative compatible with a nondegenerate
metric, as an identity for {name}`derivWithin`. -/
theorem IsMetricCompatible.derivWithin_apply_alongCurveWithin (h : g.IsMetricCompatible cov)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ s t)
    (hV : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t) :
    derivWithin (fun r ↦ g (γ r) (V r) (W r)) s t =
      g (γ t) (alongCurveWithin cov γ V s t) (W t) +
        g (γ t) (V t) (alongCurveWithin cov γ W s t) := by
  by_cases hu : UniqueDiffWithinAt ℝ s t
  · exact (h.hasDerivWithinAt_apply_alongCurveWithin hγ hV hW).derivWithin hu
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu,
      alongCurveWithin_of_not_uniqueDiffWithinAt cov γ _ hu]

/-- The product rule along a curve for a covariant derivative compatible with a nondegenerate
metric, with unrestricted derivatives:
$`\frac{d}{dt} g(V, W) = g\left(\frac{DV}{dt}, W\right) + g\left(V, \frac{DW}{dt}\right)`. -/
theorem IsMetricCompatible.hasDerivAt_apply_alongCurve (h : g.IsMetricCompatible cov)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) :
    HasDerivAt (fun r ↦ g (γ r) (V r) (W r))
      (g (γ t) (alongCurve cov γ V t) (W t) + g (γ t) (V t) (alongCurve cov γ W t)) t := by
  apply hasDerivWithinAt_univ.mp
  simpa only [alongCurveWithin_univ] using
    h.hasDerivWithinAt_apply_alongCurveWithin (s := Set.univ)
      hγ.mdifferentiableWithinAt hV.differentiableWithinAt hW.differentiableWithinAt

/-- The pairing $`g(V, W)` of two tangent fields along a differentiable real curve, whose coordinate
readings are differentiable at {lean}`t`, is differentiable at {lean}`t`. -/
theorem IsMetricCompatible.differentiableAt_apply (h : g.IsMetricCompatible cov)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) :
    DifferentiableAt ℝ (fun r ↦ g (γ r) (V r) (W r)) t :=
  (h.hasDerivAt_apply_alongCurve hγ hV hW).differentiableAt

/-- The product rule along a curve for a covariant derivative compatible with a nondegenerate
metric, as an identity for {name}`deriv`. -/
theorem IsMetricCompatible.deriv_apply_alongCurve (h : g.IsMetricCompatible cov)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t)
    (hW : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) :
    deriv (fun r ↦ g (γ r) (V r) (W r)) t =
      g (γ t) (alongCurve cov γ V t) (W t) + g (γ t) (V t) (alongCurve cov γ W t) :=
  (h.hasDerivAt_apply_alongCurve hγ hV hW).deriv

/-- *Parallel transport preserves a compatible nondegenerate metric.* On a preconnected parameter
set {lean}`s`, two tangent fields along a differentiable curve that have differentiable coordinate
readings and are parallel, $`\frac{DV}{dt} = \frac{DW}{dt} = 0` on {lean}`s`, have the same pairing
$`g(V, W)` at every two parameters of {lean}`s`. -/
theorem IsMetricCompatible.apply_eq_of_alongCurveWithin_eq_zero (h : g.IsMetricCompatible cov)
    (hconn : IsPreconnected s) (hγ : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s)
    (hV : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) s t)
    (hW : ∀ t ∈ s, DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) s t)
    (hV₀ : ∀ t ∈ s, alongCurveWithin cov γ V s t = 0)
    (hW₀ : ∀ t ∈ s, alongCurveWithin cov γ W s t = 0) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (γ a) (V a) (W a) = g (γ b) (V b) (W b) := by
  have hderiv (t : ℝ) (ht : t ∈ s) :
      HasDerivWithinAt (fun r ↦ g (γ r) (V r) (W r)) 0 s t := by
    simpa only [hV₀ t ht, hW₀ t ht, map_zero, zero_apply, add_zero] using
      h.hasDerivWithinAt_apply_alongCurveWithin (hγ t ht) (hV t ht) (hW t ht)
  exact IsPreconnected.eq_of_hasDerivWithinAt_zero hconn hderiv ha hb

/-- *A geodesic of a compatible connection has constant $`g(\gamma', \gamma')`.* Along a geodesic of
a connection compatible with a nondegenerate metric {lean}`g` of any signature, on a preconnected
parameter set, the pairing of the velocity with itself takes the same value at every two parameters.
In particular its sign is constant: for a Lorentzian metric a geodesic is timelike throughout, or
nowhere. -/
theorem _root_.CovariantDerivative.IsGeodesicOn.apply_curveVelocityWithin_self_eq
    (h : cov.IsGeodesicOn γ s) (hg : g.IsMetricCompatible cov) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    g (γ a) (curveVelocityWithin I γ s a) (curveVelocityWithin I γ s a) =
      g (γ b) (curveVelocityWithin I γ s b) (curveVelocityWithin I γ s b) := by
  have hcoord (t : ℝ) (ht : t ∈ s) :
      DifferentiableWithinAt ℝ
        (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn h.contMDiffOn ht
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hpar (t : ℝ) (ht : t ∈ s) :
      alongCurveWithin cov γ (curveVelocityWithin I γ s) s t = 0 := by
    rw [← accelerationWithin_def, h.accelerationWithin_eq_zero t ht]
  exact hg.apply_eq_of_alongCurveWithin_eq_zero hconn h.mdifferentiableOn hcoord hcoord hpar hpar
    ha hb

end TauCeti.Manifold.ContMDiffNondegenerateMetric
