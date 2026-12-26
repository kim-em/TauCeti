/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Integrated.Lie.Basic
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Weighted
import scripts.DocRoles

set_option doc.verso true

/-!
# Gårding smoothing

Let $`\pi` be a strongly continuous representation of a Lie group $`G` on a complex Banach space
$`V` and $`\mu` a left-invariant measure on $`G`, finite on compact sets. For a test function $`a`
and a vector $`v`, the vector $`\pi(a) v = \int a(y) \cdot \pi(y) v \, d\mu(y)` is smooth: by left
invariance its orbit map is
$`x \mapsto \pi(x)(\pi(a) v) = \int a(x^{-1} y) \cdot \pi(y) v \, d\mu(y)`, and such a weighted
parametric integral is smooth because $`a` is
({name}`ContinuousLinearMap.contMDiff_integral_comp_inv_mul`).

Along the smooth approximate identities $`u_U`, $`\pi(u_U) v \to v` for a Haar measure $`\mu`. Hence
the smooth vectors are dense in $`V`.

## Main results

* {forward}`ContRepresentation.isLieSmoothVector_lieIntegratedOperator`: $`\pi(a) v` is a smooth
  vector.
* {forward}`ContRepresentation.dense_lieSmoothVectors`: the smooth vectors are dense.

## References

* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, §2.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (π : ContRepresentation ℂ G V) (hπ : ∀ v, Continuous fun g ↦ π g v)

/-- *Gårding smoothing.* For a left-invariant measure, $`\pi(a) v` is a smooth vector for every
test function {lean}`a`: its orbit map {lean}`fun x => ∫ y, a (x⁻¹ * y) • π y v ∂μ` is smooth. -/
theorem isLieSmoothVector_lieIntegratedOperator [LocallyCompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [μ.IsMulLeftInvariant] (a : LieTestFunction I G) (v : V) :
    IsLieSmoothVector I π (lieIntegratedOperator π hπ μ a v) := by
  have hsmooth := ContinuousLinearMap.contMDiff_integral_comp_inv_mul (ν := μ) (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] V →L[ℝ] V) a.contMDiff a.hasCompactSupport (hπ v)
  refine (isLieSmoothVector_iff I π).2 (hsmooth.congr fun x ↦ ?_)
  rw [apply_lieIntegratedOperator, lieIntegratedOperator_apply]
  simp [LieTestFunction.leftTranslate_apply]

include hπ in
/-- *The smooth vectors are dense* in a strongly continuous representation of a Lie group on a
complex Banach space: for a Haar measure $`\mu`, each $`v` is the limit of the smooth vectors
$`\pi(u_U) v` along the smooth approximate identities. -/
theorem dense_lieSmoothVectors [FiniteDimensional ℝ E] :
    Dense (lieSmoothVectors I π : Set V) := fun v ↦ by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  borelize G
  exact mem_closure_of_tendsto
    (tendsto_lieIntegratedOperator_smoothApproximateIdentity I hπ Measure.haar v)
    (Eventually.of_forall fun _ ↦ (mem_lieSmoothVectors I π).2
      (isLieSmoothVector_lieIntegratedOperator π hπ Measure.haar _ v))

end ContRepresentation
