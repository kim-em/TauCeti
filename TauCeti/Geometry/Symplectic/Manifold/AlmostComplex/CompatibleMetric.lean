/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Pullback.Average
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Symplectic.Manifold.Flat
import scripts.DocRoles

set_option doc.verso true

/-!
# The metric of a smooth compatible pair

A smooth two-form $`\sigma` on a manifold $`M` compatible with a smooth almost complex structure
$`J` ({name}`TauCeti.SmoothTwoForm.Compatible`: $`\sigma(J u, J w) = \sigma(u, w)` and
$`\sigma(u, J u) > 0` for $`u \ne 0`) determines the smooth Riemannian metric

$`g(u, w) = \sigma(u, J w)`

({forward}`TauCeti.SmoothTwoForm.Compatible.metric`). It is the unique metric with this property,
and once it is installed as the metric of $`M`, $`J` is orthogonal and the Kähler two-form
$`\langle J \cdot, \cdot \rangle` of $`J`
({name}`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`) is $`\sigma`. Conversely, the Kähler
two-form of an orthogonal smooth almost complex structure is compatible with it, and its compatible
metric is the metric one started from. Thus, for a fixed $`J`, the compatible two-forms and the
smooth metrics making $`J` orthogonal determine each other.

This is how symplectic data, on which pseudoholomorphic curves are defined, become the almost-Kähler
data $`(g, J, \omega)` on which the Seiberg–Witten equations of a symplectic four-manifold are set
up (for instance
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.ComplexDeformation.Basic")}`TauCeti.SeibergWitten.complexDeformationOperator`,
which takes an oriented Riemannian four-manifold with an orthogonal $`J` satisfying
{name}`TauCeti.SmoothAlmostComplexStructure.IsCompatibleOrientation`). On a Hausdorff σ-compact
four-manifold every nondegenerate smooth two-form $`\sigma` admits a compatible $`J`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`); with the metric of
$`(\sigma, J)`, $`J` is compatible with the symplectic orientation of $`\sigma` and has Kähler
two-form $`\sigma`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isCompatibleOrientation_and_kahlerTwoForm_eq`).

Conversely, starting from a metric, averaging any metric $`g` with its pullback by $`J`,

$`g'(u, w) = \frac{1}{2} (g(u, w) + g(J u, J w))`,

gives a metric for which $`J` is an isometry
({forward}`TauCeti.SmoothAlmostComplexStructure.compatibleAverage`), so such metrics exist whenever
metrics do, for instance over a σ-compact Hausdorff base. No dimension or orientation hypothesis is
needed.

## Main definitions

* {forward}`TauCeti.SmoothTwoForm.Compatible.metric`: the smooth Riemannian metric
  $`\sigma(\cdot, J \cdot)` of a smooth compatible pair $`(\sigma, J)`.
* {forward}`TauCeti.SmoothAlmostComplexStructure.compatibleAverage`: the average of a metric and its
  pullback by $`J`, for which $`J` is an isometry
  ({forward}`TauCeti.SmoothAlmostComplexStructure.compatibleAverage_inner_apply_apply`). It is the
  instance $`A = J` of {name}`Bundle.ContMDiffRiemannianMetric.pullbackAverage`, and fixes exactly
  the metrics for which $`J` is an isometry
  ({forward}`TauCeti.SmoothAlmostComplexStructure.compatibleAverage_eq_self_iff`).
* {forward}`TauCeti.ContMDiffAlmostComplexStructure.jAverage`: the $`J`-invariant form
  $`\beta(u, v) + \beta(J u, J v)` built from any field $`\beta` of bilinear forms, for a structure
  $`J` of finite regularity; it is $`C^n` where $`\beta` is, for $`n \le \mathcal{l}`
  ({forward}`TauCeti.ContMDiffAlmostComplexStructure.contMDiffAt_jAverage`).

## Main results

* {forward}`TauCeti.SmoothTwoForm.Compatible.metric_inner` and
  {forward}`TauCeti.SmoothTwoForm.Compatible.eq_metric_iff`: $`g(u, w) = \sigma(u, J w)`, and this
  characterizes the metric.
* {forward}`TauCeti.SmoothTwoForm.Compatible.inner_eq_eval₂`: the same identity for the installed
  metric.
* {forward}`TauCeti.SmoothAlmostComplexStructure.metric_compatible_kahlerTwoForm`: the Kähler
  two-form of an orthogonal $`J` is compatible with $`J`
  ({name}`TauCeti.SmoothAlmostComplexStructure.compatible_kahlerTwoForm`), and its compatible metric
  is the metric of $`M`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.exists_isCompatibleOrientation_and_kahlerTwoForm_eq`:
  almost-Kähler data with Kähler form a prescribed nondegenerate two-form on a four-manifold.
* {forward}`TauCeti.SmoothAlmostComplexStructure.exists_contMDiffRiemannianMetric_compatible`:
  metrics for which $`J` is an isometry exist over a σ-compact Hausdorff manifold.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford (2017),
  Chapter 4.
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (j : SmoothAlmostComplexStructure I M)

variable {n : ℕ∞ω} [ENat.LEInfty n]

/-- *The compatible average of a metric.* The mean of a metric {lean}`g` and its pullback by
{lean}`j`, $`\frac{1}{2} (g(u, v) + g(j u, j v))`. It is compatible with {lean}`j`
({forward}`TauCeti.SmoothAlmostComplexStructure.compatibleAverage_inner_apply_apply`). -/
def compatibleAverage (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  g.pullbackAverage j.tangentEquiv j.contMDiff_tangentEquiv

/-- The compatible average is the half-sum of the metric and its pullback by {lean}`j`. -/
@[simp]
theorem compatibleAverage_inner
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) :
    (j.compatibleAverage g).inner x u v = 2⁻¹ * (g.inner x u v + g.inner x (j x u) (j x v)) := by
  simp [compatibleAverage]

/-- The compatible average is compatible with {lean}`j`: {lean}`j` is an isometry for it. -/
theorem compatibleAverage_inner_apply_apply
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x : M)
    (u v : TangentSpace I x) :
    (j.compatibleAverage g).inner x (j x u) (j x v) = (j.compatibleAverage g).inner x u v := by
  simpa [compatibleAverage] using g.pullbackAverage_inner_apply_apply _ j.contMDiff_tangentEquiv
    (by simp) x u v

/-- A metric is its own compatible average exactly when it is compatible with {lean}`j`. -/
theorem compatibleAverage_eq_self_iff
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    j.compatibleAverage g = g ↔
      ∀ x (u v : TangentSpace I x), g.inner x (j x u) (j x v) = g.inner x u v := by
  simpa [compatibleAverage] using g.pullbackAverage_eq_self_iff _ j.contMDiff_tangentEquiv

/-- Compatible averaging is idempotent. -/
@[simp]
theorem compatibleAverage_compatibleAverage
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    j.compatibleAverage (j.compatibleAverage g) = j.compatibleAverage g :=
  (j.compatibleAverage_eq_self_iff _).2 (j.compatibleAverage_inner_apply_apply g)

/-- The structures {lean}`j` and $`-j` have the same compatible averages. -/
@[simp]
theorem neg_compatibleAverage
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    (-j).compatibleAverage g = j.compatibleAverage g := by
  ext x u v
  simp

/-- Compatible averaging commutes with lowering the smoothness of the metric. -/
@[simp]
theorem compatibleAverage_ofLE {m : ℕ∞ω} [ENat.LEInfty m]
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hmn : m ≤ n) :
    j.compatibleAverage (g.ofLE hmn) = (j.compatibleAverage g).ofLE hmn := by
  ext x u v
  simp

/-- *Existence of compatible metrics.* A σ-compact Hausdorff manifold modelled on a
finite-dimensional space with a smooth almost complex structure {lean}`j` carries a $`C^n`
Riemannian metric for which {lean}`j` is an isometry. -/
theorem exists_contMDiffRiemannianMetric_compatible [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] {n : ℕ∞} :
    ∃ g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x),
      ∀ x (u v : TangentSpace I x), g.inner x (j x u) (j x v) = g.inner x u v := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := n) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  exact ⟨j.compatibleAverage g, j.compatibleAverage_inner_apply_apply g⟩

end SmoothAlmostComplexStructure

namespace ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ℓ : ℕ∞} (J : ContMDiffAlmostComplexStructure I ℓ M)
  {β : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

/-- The tangent spaces of {lean}`M` are normable, being the model space {lean}`E`. -/
local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (IsNormableSpace ℝ E)

/-- *The {lean}`J`-average of a field of bilinear forms.* The field
$`(u, v) \mapsto \beta(u, v) + \beta(J u, J v)` of bilinear forms on the tangent spaces, which is
invariant under {lean}`J` ({forward}`TauCeti.ContMDiffAlmostComplexStructure.jAverage_apply_apply`).
Unlike {name}`TauCeti.SmoothAlmostComplexStructure.compatibleAverage`, it applies to a structure
{lean}`J` of finite regularity and to any field {lean}`β`, for instance one that is only a metric
near a point. -/
def jAverage (β : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  β x + (β x).bilinearComp (J.toEndomorphism x) (J.toEndomorphism x)

/-- The {lean}`J`-average is $`\beta(u, v) + \beta(J u, J v)`. -/
@[simp]
theorem jAverage_apply (x : M) (u v : TangentSpace I x) :
    J.jAverage β x u v = β x u v + β x (J x u) (J x v) := by
  simp [jAverage]

/-- {lean}`J` is an isometry of the {lean}`J`-average. -/
theorem jAverage_apply_apply (x : M) (u v : TangentSpace I x) :
    J.jAverage β x (J x u) (J x v) = J.jAverage β x u v := by
  simp [add_comm]

/-- The {lean}`J`-average of a symmetric form is symmetric. -/
theorem jAverage_comm {x : M} (hβ : ∀ u v, β x u v = β x v u) (u v : TangentSpace I x) :
    J.jAverage β x u v = J.jAverage β x v u := by
  rw [jAverage_apply, jAverage_apply, hβ u, hβ (J x u)]

/-- The {lean}`J`-average of a positive semidefinite form is positive at every vector at which the
form is positive. -/
theorem jAverage_self_pos {x : M} (hβ : ∀ u, 0 ≤ β x u u) {u : TangentSpace I x}
    (hu : 0 < β x u u) : 0 < J.jAverage β x u u := by
  rw [jAverage_apply]
  exact add_pos_of_pos_of_nonneg hu (hβ _)

/-- The {lean}`J`-average of a field of bilinear forms that is $`C^n` at a point is $`C^n` there,
for $`n \le \mathcal{l}`. -/
theorem contMDiffAt_jAverage {n : ℕ∞ω} (hn : n ≤ ℓ) {x : M}
    (hβ : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (β x)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (J.jAverage β x)) x :=
  hβ.add_section (hβ.bilinearComp_bundle ((J.toEndomorphism.contMDiff x).of_le hn))

end ContMDiffAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

namespace SmoothTwoForm.Compatible

omit [FiniteDimensional ℝ E] in
/-- The bilinear forms $`\sigma(-J \cdot, \cdot)` of a compatible pair are
$`\sigma(\cdot, J \cdot)`. -/
private theorem flatComp_neg_apply (h : σ.Compatible J) (x : M) (u w : TangentSpace I x) :
    σ.flatComp (-J.toEndomorphism) x u w = σ.eval₂ x u (J x w) := by
  rw [flatComp_apply, ← h.invariant.apply x u (J x w), SmoothAlmostComplexStructure.apply_apply,
    SmoothBundleForm.eval₂_neg_right]
  simp [flat_apply]

omit [FiniteDimensional ℝ E] in
/-- The bilinear forms $`\sigma(\cdot, J \cdot)` of a compatible pair are symmetric and positive
definite. -/
private theorem flatComp_neg_mem_positiveDefiniteBilinearSections (h : σ.Compatible J) :
    σ.flatComp (-J.toEndomorphism) ∈ Manifold.positiveDefiniteBilinearSections I ∞ E
      (fun x : M ↦ TangentSpace I x) := by
  refine (Manifold.mem_positiveDefiniteBilinearSections _).2
    ⟨(Manifold.mem_symmetricBilinearSections _).2 fun x u w ↦ ?_, fun x u hu ↦ ?_⟩
  · rw [h.flatComp_neg_apply, h.flatComp_neg_apply, SmoothBundleForm.eval₂_swap,
      ← h.invariant.apply x (J x w) u, SmoothAlmostComplexStructure.apply_apply,
      SmoothBundleForm.eval₂_neg_left, neg_neg]
  · rw [h.flatComp_neg_apply]
    exact tames_iff.1 h.tames x u hu

/-- *The metric of a compatible pair.* A smooth two-form {lean}`σ` compatible with a smooth almost
complex structure {lean}`J` determines the smooth Riemannian metric $`g(u, w) = \sigma(u, J w)`
({forward}`TauCeti.SmoothTwoForm.Compatible.metric_inner`). -/
def metric (h : σ.Compatible J) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  .ofPositiveDefiniteSection (σ.flatComp (-J.toEndomorphism))
    h.flatComp_neg_mem_positiveDefiniteBilinearSections

@[simp]
theorem metric_inner (h : σ.Compatible J) (x : M) (u w : TangentSpace I x) :
    h.metric.inner x u w = σ.eval₂ x u (J x w) := by
  rw [metric, ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, h.flatComp_neg_apply]

/-- The metric of a compatible pair $`(\sigma, J)` is the only smooth metric with
$`g(u, w) = \sigma(u, J w)`. -/
theorem eq_metric_iff (h : σ.Compatible J)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    g = h.metric ↔ ∀ x u w, g.inner x u w = σ.eval₂ x u (J x w) := by
  refine ⟨fun hg x u w ↦ by rw [hg, metric_inner], fun hg ↦ ?_⟩
  ext x u w
  rw [hg, metric_inner]

/-- Once the metric of a compatible pair $`(\sigma, J)` is installed as the metric of {lean}`M`, its
inner product is $`\langle u, w \rangle = \sigma(u, J w)`. -/
theorem inner_eq_eval₂ (h : σ.Compatible J) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨h.metric.toRiemannianMetric⟩
    ∀ x u w, ⟪u, w⟫ = σ.eval₂ x u (J x w) :=
  fun x u w ↦ by
    rw [ContMDiffRiemannianMetric.inner_riemannianBundle, metric_inner]

end SmoothTwoForm.Compatible

namespace SmoothAlmostComplexStructure

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The metric of the compatible pair formed by an orthogonal smooth almost complex structure and
its Kähler two-form is the metric of {lean}`M`. -/
theorem metric_compatible_kahlerTwoForm
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) :
    (compatible_kahlerTwoForm hJ).metric =
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E) := by
  refine (((compatible_kahlerTwoForm hJ).eq_metric_iff _).2 fun x u w ↦ ?_).symm
  rw [ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  exact inner_eq_eval₂_kahlerTwoForm hJ x u w

end SmoothAlmostComplexStructure

namespace SmoothTwoForm.IsNondegenerate

/-- *Almost-Kähler data of a nondegenerate two-form on a four-manifold.* Let {lean}`σ` be a
nondegenerate smooth two-form, for instance a symplectic form, on a Hausdorff σ-compact
four-manifold oriented by the symplectic orientation of {lean}`σ`. Then {lean}`σ` has a compatible
smooth almost complex structure $`J` such that, for the metric $`\sigma(\cdot, J \cdot)`, $`J` is
orthogonal, compatible with the orientation, and has Kähler two-form {lean}`σ`. -/
theorem exists_isCompatibleOrientation_and_kahlerTwoForm_eq [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M (Fin 4)) (hσ : σ.IsNondegenerate)
    (ho : ∀ x : M,
      (letI : Fact (finrank ℝ (TangentSpace I x) = 4) := o.fact_finrank_tangentSpace x
       (hσ.symplecticFormAt x).orientation Fact.out) = o.orientationAt x) :
    ∃ (J : SmoothAlmostComplexStructure I M) (h : σ.Compatible J),
      letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨h.metric.toRiemannianMetric⟩
      letI : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle h.metric
      J.IsCompatibleOrientation o ∧
        J.kahlerTwoForm
          (SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq h.inner_eq_eval₂) = σ := by
  obtain ⟨J, h⟩ := hσ.exists_compatible
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨h.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle h.metric
  exact ⟨J, h, SmoothAlmostComplexStructure.isCompatibleOrientation_of_symplectic o hσ
    h.inner_eq_eval₂ ho, SmoothAlmostComplexStructure.kahlerTwoForm_eq_of_inner_eq h.inner_eq_eval₂⟩

end SmoothTwoForm.IsNondegenerate

end TauCeti
