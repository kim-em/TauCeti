/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Sum.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Sum
import TauCeti.Geometry.Manifold.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Curvature of a disjoint union of Riemannian manifolds

Let $`g_1` and $`g_2` be smooth Riemannian metrics on manifolds $`M` and $`M'` modelled on the same
space, and let $`g_1 \sqcup g_2` be the metric on the disjoint union $`M \oplus M'` which is $`g_1`
on $`M` and $`g_2` on $`M'` ({name}`Bundle.ContMDiffRiemannianMetric.sumTangentSpace`). The
inclusions of $`M` and $`M'` into $`M \oplus M'` are local Riemannian isometries, so every curvature
quantity of $`g_1 \sqcup g_2` at a point of a summand is that of the metric of the summand. In
particular the scalar curvature of $`g_1 \sqcup g_2` is $`\operatorname{Scal}(g_1)` on $`M` and
$`\operatorname{Scal}(g_2)` on $`M'`.

## Main results

* {forward}`Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_sumInl` and
  {forward}`Bundle.ContMDiffRiemannianMetric.isLocalRiemannianIsometry_sumInr`: the inclusions of
  the summands are local Riemannian isometries.
* {forward}`TauCeti.isLocalRiemannianIsometry_sumInl` and
  {forward}`TauCeti.isLocalRiemannianIsometry_sumInr`: the same for the metric
  {name}`Bundle.instRiemannianBundleSum` of the disjoint union of two Riemannian manifolds.
* {forward}`Bundle.ContMDiffRiemannianMetric.scalarCurvature_sumTangentSpace_inl` and
  {forward}`Bundle.ContMDiffRiemannianMetric.scalarCurvature_sumTangentSpace_inr`: the scalar
  curvature of the disjoint union metric on each summand is that of the metric of the summand.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (local isometries) and Proposition 7.6 (naturality of the curvature tensor).
-/

public section

open Bundle Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M' ↦ TangentSpace I x)]

/-- For Riemannian manifolds {lean}`M` and {lean}`M'`, the inclusion of {lean}`M` into the
Riemannian manifold $`M \oplus M'` ({name}`Bundle.instRiemannianBundleSum`) is a local Riemannian
isometry. -/
theorem isLocalRiemannianIsometry_sumInl :
    IsLocalRiemannianIsometry I I (Sum.inl : M → M ⊕ M') where
  contMDiff := ContMDiff.inl
  isInvertible_mfderiv := isInvertible_mfderiv_sumInl
  inner_mfderiv x v w := by
    rw [mfderiv_sumInl (p := Sum.inl x), RiemannianMetric.inner_riemannianBundle (Sum.inl x),
      riemannianBundle_g_inner_sum_inl, RiemannianMetric.inner_riemannianBundle x]
    -- The differential of the inclusion is the identity of the model space `E`. `mfderiv_sumInl`
    -- gives it as the identity of a tangent space of `M ⊕ M'` applied to tangent vectors of `M`,
    -- a goal that is not type-correct at reducible transparency, so no `id_apply` rewrite fires.
    rfl

/-- For Riemannian manifolds {lean}`M` and {lean}`M'`, the inclusion of {lean}`M'` into the
Riemannian manifold $`M \oplus M'` ({name}`Bundle.instRiemannianBundleSum`) is a local Riemannian
isometry. -/
theorem isLocalRiemannianIsometry_sumInr :
    IsLocalRiemannianIsometry I I (Sum.inr : M' → M ⊕ M') where
  contMDiff := ContMDiff.inr
  isInvertible_mfderiv := isInvertible_mfderiv_sumInr
  inner_mfderiv y v w := by
    rw [mfderiv_sumInr (M := M) (q' := y), RiemannianMetric.inner_riemannianBundle (Sum.inr y),
      riemannianBundle_g_inner_sum_inr, RiemannianMetric.inner_riemannianBundle y]
    -- The differential of the inclusion is the identity of the model space `E`. `mfderiv_sumInr`
    -- gives it as the identity of a tangent space of `M ⊕ M'` applied to tangent vectors of `M'`,
    -- a goal that is not type-correct at reducible transparency, so no `id_apply` rewrite fires.
    rfl

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']

section LocalIsometry

variable [IsManifold I 1 M] [IsManifold I 1 M'] {n : ℕ∞ω}
  (g₁ : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g₂ : ContMDiffRiemannianMetric I n E (fun x : M' ↦ TangentSpace I x))

/-- The inclusion of {lean}`M` into $`M \oplus M'` is a local Riemannian isometry from {lean}`g₁` to
the disjoint union of {lean}`g₁` and {lean}`g₂`. -/
theorem isLocalRiemannianIsometry_sumInl :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
    letI : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
      ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (Sum.inl : M → M ⊕ M') := by
  rw [toRiemannianMetric_sumTangentSpace]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  -- With these summand metrics, `instRiemannianBundleSum` is by definition
  -- `⟨g₁.toRiemannianMetric.sumTangentSpace g₂.toRiemannianMetric⟩`, the metric of the goal.
  exact TauCeti.isLocalRiemannianIsometry_sumInl

/-- The inclusion of {lean}`M'` into $`M \oplus M'` is a local Riemannian isometry from {lean}`g₂`
to the disjoint union of {lean}`g₁` and {lean}`g₂`. -/
theorem isLocalRiemannianIsometry_sumInr :
    letI : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
    letI : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
      ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry I I (Sum.inr : M' → M ⊕ M') := by
  rw [toRiemannianMetric_sumTangentSpace]
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  -- With these summand metrics, `instRiemannianBundleSum` is by definition
  -- `⟨g₁.toRiemannianMetric.sumTangentSpace g₂.toRiemannianMetric⟩`, the metric of the goal.
  exact TauCeti.isLocalRiemannianIsometry_sumInr

end LocalIsometry

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [T2Space M'] [IsManifold I ∞ M']
  (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
  (g₂ : ContMDiffRiemannianMetric I ∞ E (fun x : M' ↦ TangentSpace I x))

/-- The scalar curvature of the disjoint union of metrics {lean}`g₁` and {lean}`g₂` at a point of
{lean}`M` is the scalar curvature of {lean}`g₁` there. -/
@[simp]
theorem scalarCurvature_sumTangentSpace_inl (x : M) :
    (g₁.sumTangentSpace g₂).scalarCurvature (Sum.inl x) = g₁.scalarCurvature x := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
  rw [scalarCurvature_def, scalarCurvature_def,
    (g₁.isLocalRiemannianIsometry_sumInl g₂).scalarCurvature_map x]

/-- The scalar curvature of the disjoint union of metrics {lean}`g₁` and {lean}`g₂` at a point of
{lean}`M'` is the scalar curvature of {lean}`g₂` there. -/
@[simp]
theorem scalarCurvature_sumTangentSpace_inr (y : M') :
    (g₁.sumTangentSpace g₂).scalarCurvature (Sum.inr y) = g₂.scalarCurvature y := by
  let _ : RiemannianBundle (fun x : M' ↦ TangentSpace I x) := ⟨g₂.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun p : M ⊕ M' ↦ TangentSpace I p) :=
    ⟨(g₁.sumTangentSpace g₂).toRiemannianMetric⟩
  rw [scalarCurvature_def, scalarCurvature_def,
    (g₁.isLocalRiemannianIsometry_sumInr g₂).scalarCurvature_map y]

end Bundle.ContMDiffRiemannianMetric
