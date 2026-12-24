/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.TensorProduct.Cone
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity and hypocontinuity of the tensor product of scalar distributions on manifolds

Let $`M` and $`N` be manifolds without boundary modelled on finite-dimensional real inner product
spaces $`E` and $`E'`, with $`M \times N` given the Euclidean product model
$`\operatorname{prodWithLp}(I, J)`, and let $`\Gamma_1` and $`\Gamma_2` be cones of nonzero
covectors of $`M` and $`N`, closed in the complements of the zero sections. For
$`u \in \mathcal{D}'_{\Gamma_1}(M)` and $`v \in \mathcal{D}'_{\Gamma_2}(N)`, the wave front set of
the tensor product $`u \otimes v` ({name}`TauCeti.BundleDistribution.tensorProduct`) lies in the
fixed cone $`\Gamma_1 \boxtimes \Gamma_2` ({name}`TauCeti.BundleDistribution.tensorCone`,
{name}`TauCeti.BundleDistribution.waveFrontSet_tensorProduct_subset_tensorCone`), again closed in
the complement of the zero section ({name}`TauCeti.BundleDistribution.isOpen_diff_tensorCone`). This
file proves that the tensor product is separately continuous for the normal topologies of
Hörmander's spaces on $`M`, $`N` and $`M \times N`: for fixed $`v`, and for fixed $`u`,

$`\cdot \otimes v`, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma_1}(M)` to
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`),
$`u \otimes \cdot`, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma_2}(N)` to
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`).

The tensor product is moreover *hypocontinuous*: the maps $`v \mapsto (u \mapsto u \otimes v)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductRightCLM`) and
$`u \mapsto (v \mapsto u \otimes v)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductLeftCLM`) are
continuous into the spaces of continuous linear maps with the topology of uniform convergence on
bounded sets. As one factor tends to $`0`, $`u \otimes v` tends to $`0` uniformly for the other
factor in a bounded set. The tensor product is not jointly continuous in general, so this is the
form of continuity in both variables that holds.

This is the manifold version of {name}`TauCeti.WaveFrontSpace.tensorProductRightCLM`,
{name}`TauCeti.WaveFrontSpace.tensorProductLeftCLM` and their hypocontinuity
({name}`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`,
{name}`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`) on open subsets of Euclidean spaces.

## The argument

The normal topology of $`\mathcal{D}'_{\Gamma}(M \times N)` is the coarsest topology making the
readings in the preferred charts continuous into the Euclidean spaces
$`\mathcal{D}'_{\Gamma_{\alpha}}` of the chart targets
({name}`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_iff`). The reading of $`u \otimes v` in
the preferred chart at $`\alpha` is the Euclidean tensor product
$`u_{\alpha_1} \otimes v_{\alpha_2}` of the readings of $`u` at $`\alpha_1` and of $`v` at
$`\alpha_2`, moved to {forward_lean}`WithLp 2 (E × E')` and multiplied by a constant
({name}`TauCeti.BundleDistribution.chartReading_tensorProduct`). The readings of $`\Gamma_1` and
$`\Gamma_2` are closed cones of nonzero vectors
({name}`TauCeti.BundleDistribution.isOpen_diff_chartCone`), and over the chart target the Euclidean
tensor cone of the readings is the reading of $`\Gamma_1 \boxtimes \Gamma_2`
({name}`TauCeti.BundleDistribution.chartCone_tensorCone`). So the reading of $`\cdot \otimes v` at
$`\alpha` is the continuous $`\mathbb{C}`-linear Euclidean map
$`\cdot \otimes v_{\alpha_2} : \mathcal{D}'_{(\Gamma_1)_{\alpha_1}} \to \mathcal{D}'_{(\Gamma_1)_{\alpha_1} \boxtimes (\Gamma_2)_{\alpha_2}}`
composed with the reading of $`u` at $`\alpha_1`, which is continuous; similarly for
$`u \otimes \cdot`.

For hypocontinuity, the readings in all the preferred charts together induce the normal topology of
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)`, so they also induce the topology of
bounded convergence of continuous linear maps into it
({name}`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_clm_iff`). The composition of
$`\cdot \otimes v` with the reading at $`\alpha` is the Euclidean map $`\cdot \otimes v_{\alpha_2}`,
which depends continuously on $`v_{\alpha_2}` for the topology of bounded convergence by the
Euclidean hypocontinuity, precomposed with the reading at $`\alpha_1`, which preserves bounded sets.

The proof follows the one for the pointwise product of distributions on a manifold
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Product")}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productRightCLM`,
with its private chart helpers
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Product")}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.chartProductRightCLM`
and
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Product")}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.readingCLM_productRightₗ`,
in
{module -checked}`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Product`),
with the Euclidean tensor product in place of the Euclidean product.

## Main declarations

* {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`,
  {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`: the tensor
  product as a continuous linear map in each factor, with
  {forward (full := TauCeti.BundleDistribution.ScalarWaveFrontSpace.toFunctional_tensorProductRightCLM)}`toFunctional_tensorProductRightCLM`,
  {forward (full := TauCeti.BundleDistribution.ScalarWaveFrontSpace.toFunctional_tensorProductLeftCLM)}`toFunctional_tensorProductLeftCLM`
  and
  {forward (full := TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM_apply)}`tensorProductLeftCLM_apply`.
* {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductRightCLM`,
  {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductLeftCLM`:
  hypocontinuity of the tensor product.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.9 (the wave front set of a tensor product) and §8.2 (the space
  $`\mathcal{D}'_{\Gamma}` and its definition on a manifold through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §4, Theorem 4.6 (the tensor product in the normal topology, and its
  hypocontinuity).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

open BundleTest.ChartWaveFrontSpace (readingCLM toDistribution_readingCLM)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {Γ₁ : Set (CotangentBundle I M)} {Γ₂ : Set (CotangentBundle J N)}
  [T2Space M] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E']
  [BorelSpace E']

/-- The tensor product $`(u, v) \mapsto u \otimes v` from
$`\mathcal{D}'_{\Gamma_1}(M) \times \mathcal{D}'_{\Gamma_2}(N)` into
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)`, as a bilinear map, before its separate
continuity is proved. -/
private def tensorProductₗ :
    ScalarWaveFrontSpace Γ₁ →ₗ[ℝ] ScalarWaveFrontSpace Γ₂ →ₗ[ℝ]
      ScalarWaveFrontSpace (tensorCone Γ₁ Γ₂) :=
  LinearMap.mk₂ ℝ (fun u v ↦ BundleTest.ChartWaveFrontSpace.mk
      (tensorProduct u.toFunctional v.toFunctional)
      (waveFrontSet_tensorProduct_subset_tensorCone u.waveFrontSet_toFunctional_subset
        v.waveFrontSet_toFunctional_subset))
    (fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp))
    (fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp))
    (fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp))
    fun _ _ _ ↦ BundleTest.ChartWaveFrontSpace.ext (by simp)

private theorem toFunctional_tensorProductₗ (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    (tensorProductₗ u v).toFunctional = tensorProduct u.toFunctional v.toFunctional :=
  (rfl)

/-- The reading of $`u \otimes v` in the preferred chart at {lean}`α` is the Euclidean tensor
product of the readings of {lean}`u` at {lean}`α.1` and of {lean}`v` at {lean}`α.2`, moved to the
Euclidean product and scaled by the constant {name}`TauCeti.BundleDistribution.tensorProductScale`.
-/
private theorem toDistribution_readingCLM_tensorProductₗ (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) (α : M × N) :
    (readingCLM α (tensorProductₗ u v)).toDistribution =
      (tensorProductScale E E' : ℂ) •
        Distribution.transportCLM (prodContinuousLinearEquiv 2 ℝ E E')
          (mapsTo_scalarDensityChart_prodWithLp_target α)
          ((readingCLM α.1 u).toDistribution.tensorProduct
            (readingCLM α.2 v).toDistribution (Opens.coe_prod _ _).subset) := by
  rw [toDistribution_readingCLM, scalarChartReadings_read, toFunctional_tensorProductₗ,
    chartReading_tensorProduct, toDistribution_readingCLM, toDistribution_readingCLM,
    scalarChartReadings_read, scalarChartReadings_read]
  ext φ
  simp [Complex.real_smul]

variable
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : N ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)

/-- The tensor product with the reading of {lean}`v` at {lean}`α.2` in the preferred chart at
{lean}`α`: the Euclidean map $`\cdot \otimes c\, v_{\alpha_2}`, for the constant $`c` of
{name}`TauCeti.BundleDistribution.chartReading_tensorProduct`, followed by the restriction of the
Euclidean tensor cone of the readings of {lean}`Γ₁` and {lean}`Γ₂` to the reading of
$`\Gamma_1 \boxtimes \Gamma_2`. -/
private def chartTensorProductRightCLM (α : M × N) (v : ScalarWaveFrontSpace Γ₂) :
    TauCeti.WaveFrontSpace ⟨(scalarDensityChart I α.1).target,
        (scalarDensityChart I α.1).open_target⟩ (chartCone I Γ₁ α.1) →L[ℂ]
      TauCeti.WaveFrontSpace ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩
        (chartCone (I.prodWithLp J) (tensorCone Γ₁ Γ₂) α) :=
  TauCeti.WaveFrontSpace.restrictCLM (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset ∘L
    TauCeti.WaveFrontSpace.tensorProductRightCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
      ((tensorProductScale E E' : ℂ) • readingCLM α.2 v)

omit [T2Space M] in
/-- The tensor product in the preferred chart at {lean}`α` depends continuously on $`v`, for the
topology of bounded convergence, by hypocontinuity of the Euclidean tensor product
({name}`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`). -/
private theorem continuous_chartTensorProductRightCLM (α : M × N) :
    Continuous (chartTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α) :=
  (ContinuousLinearMap.postcomp _ (TauCeti.WaveFrontSpace.restrictCLM
    (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset)).continuous.comp
    ((TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)).comp
      ((continuous_const_smul _).comp (readingCLM α.2).continuous))

/-- The reading of $`u \otimes v` in the preferred chart at {lean}`α` is the tensor product of the
reading of {lean}`u` at {lean}`α.1` with the reading of {lean}`v` at {lean}`α.2`
({name}`TauCeti.BundleDistribution.chartReading_tensorProduct`). -/
private theorem readingCLM_tensorProductₗ_eq_right (α : M × N) (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    readingCLM α (tensorProductₗ u v) =
      chartTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α v (readingCLM α.1 u) :=
  TauCeti.WaveFrontSpace.ext (by
    rw [toDistribution_readingCLM_tensorProductₗ]
    simp only [chartTensorProductRightCLM, ContinuousLinearMap.comp_apply,
      WaveFrontSpace.toDistribution_restrictCLM, Distribution.restrictCLM_self,
      WaveFrontSpace.toDistribution_tensorProductRightCLM, Distribution.transportCLM_smul,
      Distribution.tensorProduct_smul, map_smul])

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- *Continuity of the tensor product in the normal topology.* Let {lean}`Γ₁` and {lean}`Γ₂` be
cones of nonzero covectors of {lean}`M` and {lean}`N`, closed in the complements of the zero
sections. For a fixed $`v \in \mathcal{D}'_{\Gamma_2}(N)`, the tensor product
$`u \mapsto u \otimes v` ({name}`TauCeti.BundleDistribution.tensorProduct`) is a continuous linear
map from $`\mathcal{D}'_{\Gamma_1}(M)` to $`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)`,
where $`\Gamma_1 \boxtimes \Gamma_2` ({name}`TauCeti.BundleDistribution.tensorCone`) consists of the
nonzero covectors $`\zeta` at points $`(x, y)` with $`\zeta \circ \iota_1` either $`0` or a covector
of {lean}`Γ₁` at $`x`, and $`\zeta \circ \iota_2` either $`0` or a covector of {lean}`Γ₂` at $`y`
(Brouder, Dang and Hélein, Theorem 4.6, on manifolds). -/
def tensorProductRightCLM (v : ScalarWaveFrontSpace Γ₂) :
    ScalarWaveFrontSpace Γ₁ →L[ℝ] ScalarWaveFrontSpace (tensorCone Γ₁ Γ₂) :=
  ⟨tensorProductₗ.flip v, BundleTest.ChartWaveFrontSpace.continuous_iff.2 fun α ↦
    ((chartTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α v).restrictScalars ℝ ∘L
      readingCLM α.1).continuous.congr
      fun u ↦ (readingCLM_tensorProductₗ_eq_right hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm⟩

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toFunctional_tensorProductRightCLM (v : ScalarWaveFrontSpace Γ₂)
    (u : ScalarWaveFrontSpace Γ₁) :
    (tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u).toFunctional =
      tensorProduct u.toFunctional v.toFunctional :=
  toFunctional_tensorProductₗ u v

/-- The tensor product with the reading of {lean}`u` at {lean}`α.1` in the preferred chart at
{lean}`α`: the Euclidean map $`c\, u_{\alpha_1} \otimes \cdot`, for the constant $`c` of
{name}`TauCeti.BundleDistribution.chartReading_tensorProduct`, followed by the restriction of the
Euclidean tensor cone of the readings of {lean}`Γ₁` and {lean}`Γ₂` to the reading of
$`\Gamma_1 \boxtimes \Gamma_2`. -/
private def chartTensorProductLeftCLM (α : M × N) (u : ScalarWaveFrontSpace Γ₁) :
    TauCeti.WaveFrontSpace ⟨(scalarDensityChart J α.2).target,
        (scalarDensityChart J α.2).open_target⟩ (chartCone J Γ₂ α.2) →L[ℂ]
      TauCeti.WaveFrontSpace ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩
        (chartCone (I.prodWithLp J) (tensorCone Γ₁ Γ₂) α) :=
  TauCeti.WaveFrontSpace.restrictCLM (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset ∘L
    TauCeti.WaveFrontSpace.tensorProductLeftCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
      ((tensorProductScale E E' : ℂ) • readingCLM α.1 u)

omit [T2Space N] in
/-- The tensor product in the preferred chart at {lean}`α` depends continuously on $`u`, for the
topology of bounded convergence, by hypocontinuity of the Euclidean tensor product
({name}`TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM`). -/
private theorem continuous_chartTensorProductLeftCLM (α : M × N) :
    Continuous (chartTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α) :=
  (ContinuousLinearMap.postcomp _ (TauCeti.WaveFrontSpace.restrictCLM
    (chartCone_tensorCone (Γ₁ := Γ₁) (Γ₂ := Γ₂) α).superset)).continuous.comp
    ((TauCeti.WaveFrontSpace.continuous_tensorProductLeftCLM (Opens.coe_prod _ _)
      (W := ⟨(scalarDensityChart (I.prodWithLp J) α).target,
        (scalarDensityChart (I.prodWithLp J) α).open_target⟩)
      (mapsTo_scalarDensityChart_prodWithLp_target α)
      (isOpen_diff_chartCone hΓ₁ α.1) (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α.2)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)).comp
      ((continuous_const_smul _).comp (readingCLM α.1).continuous))

/-- The reading of $`u \otimes v` in the preferred chart at {lean}`α` is the tensor product of the
reading of {lean}`u` at {lean}`α.1` with the reading of {lean}`v` at {lean}`α.2`, regarded as a
function of the second factor. -/
private theorem readingCLM_tensorProductₗ_eq_left (α : M × N) (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    readingCLM α (tensorProductₗ u v) =
      chartTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u (readingCLM α.2 v) :=
  TauCeti.WaveFrontSpace.ext (by
    rw [toDistribution_readingCLM_tensorProductₗ]
    simp only [chartTensorProductLeftCLM, ContinuousLinearMap.comp_apply,
      WaveFrontSpace.toDistribution_restrictCLM, Distribution.restrictCLM_self,
      WaveFrontSpace.toDistribution_tensorProductLeftCLM, Distribution.transportCLM_smul,
      Distribution.smul_tensorProduct, map_smul])

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- *Continuity of the tensor product in the second factor.* Under the hypotheses of
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`, for a fixed
$`u \in \mathcal{D}'_{\Gamma_1}(M)` the tensor product $`v \mapsto u \otimes v`
({name}`TauCeti.BundleDistribution.tensorProduct`) is a continuous linear map from
$`\mathcal{D}'_{\Gamma_2}(N)` to $`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)`. Together
with {name}`tensorProductRightCLM`, the tensor product is separately continuous
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM_apply`). -/
def tensorProductLeftCLM (u : ScalarWaveFrontSpace Γ₁) :
    ScalarWaveFrontSpace Γ₂ →L[ℝ] ScalarWaveFrontSpace (tensorCone Γ₁ Γ₂) :=
  ⟨tensorProductₗ u, BundleTest.ChartWaveFrontSpace.continuous_iff.2 fun α ↦
    ((chartTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u).restrictScalars ℝ ∘L
      readingCLM α.2).continuous.congr
      fun v ↦ (readingCLM_tensorProductₗ_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm⟩

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
@[simp]
theorem toFunctional_tensorProductLeftCLM (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    (tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v).toFunctional =
      tensorProduct u.toFunctional v.toFunctional :=
  toFunctional_tensorProductₗ u v

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- The two partial maps of the tensor product agree:
{lean}`tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v` and
{lean}`tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u` are both $`u \otimes v`. -/
theorem tensorProductLeftCLM_apply (u : ScalarWaveFrontSpace Γ₁) (v : ScalarWaveFrontSpace Γ₂) :
    tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 u v =
      tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 v u :=
  BundleTest.ChartWaveFrontSpace.ext (by simp)

/-! ### Hypocontinuity -/

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- *Hypocontinuity of the tensor product in the normal topology, second factor.* Under the
hypotheses of {name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`, the map
$`v \mapsto (u \mapsto u \otimes v)` is continuous from $`\mathcal{D}'_{\Gamma_2}(N)` to the
continuous linear maps from $`\mathcal{D}'_{\Gamma_1}(M)` to
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)` (continuous $`\mathbb{R}`-linear) with the
topology of uniform convergence on bounded sets: as $`v` tends to $`0`, $`u \otimes v` tends to $`0`
uniformly for $`u` in a bounded set of $`\mathcal{D}'_{\Gamma_1}(M)`. In each preferred chart it is
the hypocontinuous Euclidean tensor product
({name}`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`) with the reading of $`v`. -/
theorem continuous_tensorProductRightCLM :
    Continuous (tensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  -- The topology of bounded convergence of maps into `𝓓'_{Γ₁ ⊠ Γ₂}(M × N)` is induced by
  -- composing with the readings in the preferred charts.
  BundleTest.ChartWaveFrontSpace.continuous_clm_iff.2 fun α ↦
    ((ContinuousLinearMap.precomp _ (readingCLM α.1)).continuous.comp
      ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp
        (continuous_chartTensorProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α))).congr
      fun v ↦ ContinuousLinearMap.ext fun u ↦
        (readingCLM_tensorProductₗ_eq_right hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- *Hypocontinuity of the tensor product in the normal topology, first factor.* Under the
hypotheses of {name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductRightCLM`, the map
$`u \mapsto (v \mapsto u \otimes v)`
({name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.tensorProductLeftCLM`) is continuous from
$`\mathcal{D}'_{\Gamma_1}(M)` to the continuous linear maps from $`\mathcal{D}'_{\Gamma_2}(N)` to
$`\mathcal{D}'_{\Gamma_1 \boxtimes \Gamma_2}(M \times N)` (continuous $`\mathbb{R}`-linear) with the
topology of uniform convergence on bounded sets: as $`u` tends to $`0`, $`u \otimes v` tends to $`0`
uniformly for $`v` in a bounded set of $`\mathcal{D}'_{\Gamma_2}(N)`. Together with
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_tensorProductRightCLM`, the tensor
product is hypocontinuous (Brouder, Dang and Hélein, Theorem 4.6). -/
theorem continuous_tensorProductLeftCLM :
    Continuous (tensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0) :=
  BundleTest.ChartWaveFrontSpace.continuous_clm_iff.2 fun α ↦
    ((ContinuousLinearMap.precomp _ (readingCLM α.2)).continuous.comp
      ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp
        (continuous_chartTensorProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α))).congr
      fun u ↦ ContinuousLinearMap.ext fun v ↦
        (readingCLM_tensorProductₗ_eq_left hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 α u v).symm

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
