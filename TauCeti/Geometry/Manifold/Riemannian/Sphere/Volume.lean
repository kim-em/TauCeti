/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Hausdorff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemannian volume of the round sphere

The round metric on the unit sphere $`S^n` of a real inner product space $`E` of dimension $`n + 1`
({name}`TauCeti.sphereRoundMetric`) is induced by the inclusion of the sphere into $`E`. Its
Riemannian volume is therefore the extrinsic surface measure of the sphere: the inclusion carries it
to the normalized $`n`-dimensional Hausdorff measure $`\mu_{HE}[n]` of $`E` restricted to the
sphere. In particular the round sphere has total volume $`|S^n| =` {name}`TauCeti.roundSphereVolume`
$`n`, the constant in the Yamabe invariant $`Y(S^n) = n (n - 1) |S^n|^{2 / n}` of the round sphere.

The antipodal map preserves this volume. For mean-zero cancellation, also import
{module -checked}`TauCeti.MeasureTheory.Integral.OddSymmetric` and apply
{name (scope := "TauCeti.MeasureTheory.Integral.OddSymmetric")}`MeasureTheory.integral_eq_zero_of_odd`;
the instance {forward}`TauCeti.isNegInvariant_riemannianVolume_sphere` supplies negation invariance.
For a pointwise odd function, pass {name}`Filter.Eventually.of_forall` applied to the oddness
hypothesis as the symmetry hypothesis.
This gives the mean-zero step in the stability calculation for the projective equator.

## Main results

* {forward}`TauCeti.isNegInvariant_riemannianVolume_sphere`: native Riemannian volume on the round
  unit sphere is invariant under negation.
* {forward}`TauCeti.map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure`:
  the inclusion of the sphere carries its Riemannian volume to $`\mu_{HE}[n]` restricted to the
  sphere.
* {forward}`TauCeti.riemannianTotalVolume_sphere`: the round sphere has total volume $`|S^n|`.

The proof of antipodal invariance originated in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/1666783/ForTauCeti/Geometry/Manifold/Riemannian/Examples/Immersion/ProjectiveEquator/OddMean.lean).

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (the round metric as an induced metric, and the Riemannian density).
-/

public noncomputable section

open MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- Native Riemannian volume on the round unit sphere is invariant under negation. -/
instance isNegInvariant_riemannianVolume_sphere :
    letI := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
    (riemannianVolume (𝓡 n) (Metric.sphere (0 : E) 1)).IsNegInvariant := by
  have := FiniteDimensional.of_fact_finrank_eq_succ (K := ℝ) (V := E) n
  let Φ := (LinearIsometryEquiv.neg ℝ (E := E)).unitSphereRiemannianIsometry
    (n := n) (k := n)
  have hΦ : (Φ : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) = fun x => -x := by
    funext x
    rw [← RiemannianIsometry.coe_toDiffeomorph Φ]
    rw [LinearIsometryEquiv.unitSphereRiemannianIsometry_toDiffeomorph]
    exact LinearIsometryEquiv.unitSphereDiffeomorph_neg_apply x
  exact ⟨by simpa only [Measure.neg_def, hΦ] using Φ.measurePreserving_riemannianVolume.map_eq⟩

section SurfaceMeasure

open Metric Module Set

variable [FiniteDimensional ℝ E]

/-- *The Riemannian volume of the round sphere is its surface measure.* The inclusion of the unit
sphere $`S^n` into {lean}`E` carries the Riemannian volume of the round metric to the normalized
{lean}`n`-dimensional Hausdorff measure of {lean}`E` restricted to the sphere. -/
theorem map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure :
    (riemannianVolume (𝓡 n) (sphere (0 : E) 1)).map ((↑) : sphere (0 : E) 1 → E) =
      (μHE[n]).restrict (sphere (0 : E) 1) := by
  have h := map_riemannianVolume_eq_restrict_euclideanHausdorffMeasure_of_inner_mfderiv
    (I := 𝓡 n) (M := sphere (0 : E) 1) Subtype.val_injective fun x v w ↦ by
      rw [inner_tangentSpace_sphere, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
      -- The two sides use the inner products of `TangentSpace 𝓘(ℝ, E) x` and of `E`, which agree.
      rfl
  rwa [finrank_euclideanSpace_fin, Subtype.range_coe] at h

/-- *The volume of the round sphere.* The unit sphere $`S^n` with its round metric has total volume
$`|S^n| = 2 \pi^{(n + 1) / 2} / \Gamma((n + 1) / 2)`. -/
@[simp]
theorem riemannianTotalVolume_sphere :
    riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) = roundSphereVolume n := by
  have h := congr($(map_subtypeVal_riemannianVolume_sphere_eq_restrict_euclideanHausdorffMeasure
    (E := E) (n := n)) univ)
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter,
    euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume Fact.out] at h
  rw [riemannianTotalVolume_def, measureReal_def, h,
    ENNReal.toReal_ofReal (roundSphereVolume_pos n).le]

end SurfaceMeasure

end TauCeti
