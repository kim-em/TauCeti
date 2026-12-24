/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.Cone
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the product of scalar distributions on a manifold in the normal topology

Let $`M` be a manifold without boundary modelled on a finite-dimensional real inner product space
$`E`, and let $`\Gamma_1` and $`\Gamma_2` be cones of nonzero covectors of $`M`, closed in the
complement of the zero section, such that no covector $`(x, \xi)` of $`\Gamma_1` is opposite to a
covector $`(x, -\xi)` of $`\Gamma_2`. Then any $`u \in \mathcal{D}'_{\Gamma_1}(M)` and
$`v \in \mathcal{D}'_{\Gamma_2}(M)` satisfy Hörmander's condition for the product
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.noOppositeCovectors_toFunctional`), so
their product $`u v` ({name}`TauCeti.BundleDistribution.product`) is defined, and its wave front set
lies in the fixed cone $`\Gamma_1 + \Gamma_2` ({name}`TauCeti.BundleDistribution.productCone`,
{name}`TauCeti.BundleDistribution.waveFrontSet_product_subset_productCone`), again closed in the
complement of the zero section ({name}`TauCeti.BundleDistribution.isOpen_diff_productCone`). This
file proves that the product is separately continuous for the normal topologies of Hörmander's
spaces on $`M`: for fixed $`v`, and for fixed $`u`,

$`\cdot v`, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma_1}(M)` to
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productRightCLM`), $`u \cdot`, a
continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma_2}(M)` to
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productLeftCLM`).

This is the manifold version of {name}`TauCeti.WaveFrontSpace.productRightCLM` and
{name}`TauCeti.WaveFrontSpace.productLeftCLM` on open subsets of Euclidean space.

The product is moreover *hypocontinuous*, as in the Euclidean case
({name}`TauCeti.WaveFrontSpace.continuous_productRightCLM`): the maps $`u \mapsto (v \mapsto u v)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productLeftCLM`) and
$`v \mapsto (u \mapsto u v)`
({forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productRightCLM`) are
continuous into the spaces of continuous linear maps with the topology of uniform convergence on
bounded sets. So as one factor tends to $`0`, the product tends to $`0` uniformly for the other
factor in a bounded set. The product is not jointly continuous in general, so this is the form of
continuity in both factors that holds.

## The argument

The normal topology of $`\mathcal{D}'_{\Gamma}(M)` is the coarsest topology making the readings in
the preferred charts continuous into the Euclidean spaces $`\mathcal{D}'_{\Gamma_{\alpha}}` of the
chart targets ({name}`TauCeti.BundleTest.ChartWaveFrontSpace.continuous_iff`), and the reading of
$`u v` in the preferred chart at $`\alpha` is the Euclidean product $`u_{\alpha} v_{\alpha}` of the
readings ({name}`TauCeti.BundleDistribution.chartReading_product`). The readings of $`\Gamma_1` and
$`\Gamma_2` are closed cones of nonzero vectors
({name}`TauCeti.BundleDistribution.isOpen_diff_chartCone`) without opposite vectors
({name}`TauCeti.BundleDistribution.chartCone_neg_notMem_chartCone`), and the reading of
$`\Gamma_1 + \Gamma_2` is the Euclidean product cone of the readings
({name}`TauCeti.BundleDistribution.chartCone_productCone`). So the reading of $`\cdot v` at
$`\alpha` is the Euclidean map $`\cdot v_{\alpha}`, a continuous complex-linear map
from $`\mathcal{D}'_{(\Gamma_1)_{\alpha}}` to
$`\mathcal{D}'_{(\Gamma_1)_{\alpha} + (\Gamma_2)_{\alpha}}`, composed with the reading of $`u`,
which is continuous.

For hypocontinuity, the readings in all the preferred charts together induce the normal topology of
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)`, so the topology of bounded convergence of maps into it is
induced by composing with the readings ({name}`ContinuousLinearMap.isInducing_postcomp`). The
reading of $`\cdot v` at $`\alpha` is the Euclidean map $`\cdot v_{\alpha}`, which depends
continuously on $`v_{\alpha}` for bounded convergence, and so on $`v`, followed by restriction of
scalars to $`\mathbb{R}` and composition with the reading of the first factor; both are continuous
for bounded convergence. Restriction of scalars uses that a set of
$`\mathcal{D}'_{(\Gamma_1)_{\alpha}}` bounded over $`\mathbb{R}` is bounded over $`\mathbb{C}`,
since $`\mathcal{D}'_{(\Gamma_1)_{\alpha}}` is a complex topological vector space.

## Main declarations

* {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.noOppositeCovectors_toFunctional`:
  elements of $`\mathcal{D}'_{\Gamma_1}(M)` and $`\mathcal{D}'_{\Gamma_2}(M)` satisfy Hörmander's
  condition for the product.
* {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productRightCLM`,
  {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productLeftCLM`: the product as a
  continuous linear map in each factor, with
  {forward (full := TauCeti.BundleDistribution.ScalarWaveFrontSpace.toFunctional_productRightCLM)}`toFunctional_productRightCLM`,
  {forward (full := TauCeti.BundleDistribution.ScalarWaveFrontSpace.toFunctional_productLeftCLM)}`toFunctional_productLeftCLM`
  and
  {forward (full := TauCeti.BundleDistribution.ScalarWaveFrontSpace.productLeftCLM_apply)}`productLeftCLM_apply`.
* {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productRightCLM`,
  {forward}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productLeftCLM`:
  hypocontinuity of the product.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set) and §8.2
  (the space $`\mathcal{D}'_{\Gamma}` and its definition on a manifold through local coordinates).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §6 (the continuity of the product in the normal topology).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.BundleDistribution.ScalarWaveFrontSpace

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {Γ₁ Γ₂ : Set (CotangentBundle I M)}

/-- Cones without opposite covectors give scalar distributions satisfying Hörmander's condition for
the product. -/
theorem noOppositeCovectors_toFunctional
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    NoOppositeCovectors u.toFunctional v.toFunctional :=
  noOppositeCovectors_iff.2 fun _ _ hu hv ↦ hopp _ (u.waveFrontSet_toFunctional_subset hu)
    (v.waveFrontSet_toFunctional_subset hv)

variable [MeasurableSpace E] [BorelSpace E]
  (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)
  (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂)

include hopp in
/-- The product with a fixed element {lean}`v` of $`\mathcal{D}'_{\Gamma_2}(M)`, as a linear map
from $`\mathcal{D}'_{\Gamma_1}(M)` into $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)`. -/
private def productRightₗ (v : ScalarWaveFrontSpace Γ₂) :
    ScalarWaveFrontSpace Γ₁ →ₗ[ℝ] ScalarWaveFrontSpace (productCone Γ₁ Γ₂) where
  toFun u := BundleTest.ChartWaveFrontSpace.mk
    (product u.toFunctional v.toFunctional (noOppositeCovectors_toFunctional hopp u v))
    (waveFrontSet_product_subset_productCone _ u.waveFrontSet_toFunctional_subset
      v.waveFrontSet_toFunctional_subset)
  map_add' u u' := BundleTest.ChartWaveFrontSpace.ext (by
    simp only [BundleTest.ChartWaveFrontSpace.toFunctional_add]
    exact product_add_left _ _)
  map_smul' a u := BundleTest.ChartWaveFrontSpace.ext (by
    simp only [BundleTest.ChartWaveFrontSpace.toFunctional_smul, RingHom.id_apply]
    exact product_smul_left a _)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- The product in the preferred chart at {lean}`α`: the Euclidean product
({name}`TauCeti.WaveFrontSpace.productRightCLM`) on the chart target with the reading of {lean}`v`
divided by the constant $`c_E` of {name}`TauCeti.BundleDistribution.chartReading_product`, followed
by the inclusion of the Euclidean product cone of the readings of {lean}`Γ₁` and {lean}`Γ₂` into the
reading of $`\Gamma_1 + \Gamma_2`. -/
private def chartProductRightCLM (α : M) (v : ScalarWaveFrontSpace Γ₂) :=
  TauCeti.WaveFrontSpace.inclusionCLM (chartCone_productCone α).superset ∘L
    TauCeti.WaveFrontSpace.productRightCLM (isOpen_diff_chartCone hΓ₁ α)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
      (fun _ _ _ hξ ↦ chartCone_neg_notMem_chartCone hopp α hξ)
      (((MeasureTheory.Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar
        MeasureTheory.volume : ℝ) : ℂ)⁻¹ • BundleTest.ChartWaveFrontSpace.readingCLM α v)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- The product in the preferred chart at {lean}`α` depends continuously on $`v`, for the topology
of bounded convergence, by hypocontinuity of the Euclidean product
({name}`TauCeti.WaveFrontSpace.continuous_productRightCLM`). -/
private theorem continuous_chartProductRightCLM (α : M) :
    Continuous (chartProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp α) :=
  (ContinuousLinearMap.postcomp _
    (TauCeti.WaveFrontSpace.inclusionCLM (chartCone_productCone α).superset)).continuous.comp
    ((TauCeti.WaveFrontSpace.continuous_productRightCLM (isOpen_diff_chartCone hΓ₁ α)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₁ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₁0 hp) (isOpen_diff_chartCone hΓ₂ α)
      (fun _ hp _ ht ↦ smul_mem_chartCone hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_chartCone hΓ₂0 hp)
      (fun _ _ _ hξ ↦ chartCone_neg_notMem_chartCone hopp α hξ)).comp
      ((continuous_const_smul _).comp (BundleTest.ChartWaveFrontSpace.readingCLM α).continuous))

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- The reading of the product $`u v` in the preferred chart at {lean}`α` is the Euclidean product
of the readings ({name}`TauCeti.BundleDistribution.chartReading_product`). -/
private theorem readingCLM_productRightₗ (α : M) (v : ScalarWaveFrontSpace Γ₂)
    (u : ScalarWaveFrontSpace Γ₁) :
    BundleTest.ChartWaveFrontSpace.readingCLM α (productRightₗ hopp v u) =
      chartProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp α v
        (BundleTest.ChartWaveFrontSpace.readingCLM α u) :=
  TauCeti.WaveFrontSpace.ext (by
    simp only [chartProductRightCLM, productRightₗ, ContinuousLinearMap.comp_apply,
      WaveFrontSpace.toDistribution_inclusionCLM, WaveFrontSpace.toDistribution_productRightCLM,
      BundleTest.ChartWaveFrontSpace.toDistribution_readingCLM, scalarChartReadings_read,
      map_smul]
    rw [Distribution.product_smul_right (noOppositeCovectorsOn_chartReading
      (noOppositeCovectors_toFunctional hopp u v) α)]
    ext
    simp [Complex.real_smul])

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Continuity of the product in the normal topology.* Let {lean}`Γ₁` and {lean}`Γ₂` be cones of
nonzero covectors of {lean}`M`, closed in the complement of the zero section, with no covector of
{lean}`Γ₁` opposite to a covector of {lean}`Γ₂`. For a fixed $`v \in \mathcal{D}'_{\Gamma_2}(M)`,
the product $`u \mapsto u v` ({name}`TauCeti.BundleDistribution.product`) is a continuous linear map
from $`\mathcal{D}'_{\Gamma_1}(M)` to $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)`, where
$`\Gamma_1 + \Gamma_2` ({name}`TauCeti.BundleDistribution.productCone`) consists of the nonzero
covectors $`\xi + \eta` at points $`x`, with $`\xi` either $`0` or a covector of {lean}`Γ₁` at $`x`,
and $`\eta` either $`0` or a covector of {lean}`Γ₂` at $`x`. -/
def productRightCLM (v : ScalarWaveFrontSpace Γ₂) :
    ScalarWaveFrontSpace Γ₁ →L[ℝ] ScalarWaveFrontSpace (productCone Γ₁ Γ₂) :=
  ⟨productRightₗ hopp v, BundleTest.ChartWaveFrontSpace.continuous_iff.2 fun α ↦
    ((chartProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp α v).restrictScalars ℝ ∘L
      BundleTest.ChartWaveFrontSpace.readingCLM α).continuous.congr
      fun u ↦ (readingCLM_productRightₗ hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp α v u).symm⟩

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
@[simp]
theorem toFunctional_productRightCLM (v : ScalarWaveFrontSpace Γ₂)
    (u : ScalarWaveFrontSpace Γ₁) :
    (productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u).toFunctional =
      product u.toFunctional v.toFunctional (noOppositeCovectors_toFunctional hopp u v) :=
  (rfl)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Continuity of the product in the second factor.* Under the hypotheses of
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productRightCLM`, for a fixed
$`u \in \mathcal{D}'_{\Gamma_1}(M)` the product $`v \mapsto u v`
({name}`TauCeti.BundleDistribution.product`) is a continuous linear map from
$`\mathcal{D}'_{\Gamma_2}(M)` to $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)`. Since the product is
commutative, it is {name}`productRightCLM` with the roles of {lean}`Γ₁` and {lean}`Γ₂` exchanged. -/
def productLeftCLM (u : ScalarWaveFrontSpace Γ₁) :
    ScalarWaveFrontSpace Γ₂ →L[ℝ] ScalarWaveFrontSpace (productCone Γ₁ Γ₂) :=
  BundleTest.ChartWaveFrontSpace.inclusionCLM productCone_comm.subset ∘L
    productRightCLM hΓ₂ hcone₂ hΓ₂0 hΓ₁ hcone₁ hΓ₁0
      (fun p h₂ h₁ ↦ hopp _ h₁ (by rwa [neg_neg])) u

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
@[simp]
theorem toFunctional_productLeftCLM (u : ScalarWaveFrontSpace Γ₁)
    (v : ScalarWaveFrontSpace Γ₂) :
    (productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v).toFunctional =
      product u.toFunctional v.toFunctional (noOppositeCovectors_toFunctional hopp u v) := by
  simp only [productLeftCLM, ContinuousLinearMap.comp_apply,
    BundleTest.ChartWaveFrontSpace.toFunctional_inclusionCLM, toFunctional_productRightCLM]
  exact product_comm _

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- The two partial maps of the product agree:
{lean}`productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v = productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u`,
both being the product $`u v`. -/
theorem productLeftCLM_apply (u : ScalarWaveFrontSpace Γ₁) (v : ScalarWaveFrontSpace Γ₂) :
    productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v =
      productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u :=
  BundleTest.ChartWaveFrontSpace.ext (by simp)

/-! ### Hypocontinuity -/

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Hypocontinuity of the product in the normal topology, second factor.* Under the hypotheses of
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productRightCLM`, the map
$`v \mapsto (u \mapsto u v)` is continuous from $`\mathcal{D}'_{\Gamma_2}(M)` to the continuous
linear maps from $`\mathcal{D}'_{\Gamma_1}(M)` to $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)` with the
topology of uniform convergence on bounded sets: as $`v` tends to $`0`, $`u v` tends to $`0`
uniformly for $`u` in a bounded set of $`\mathcal{D}'_{\Gamma_1}(M)`. In each preferred chart it is
the hypocontinuous Euclidean product ({name}`TauCeti.WaveFrontSpace.continuous_productRightCLM`)
with the reading of $`v`. -/
theorem continuous_productRightCLM :
    Continuous (productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) := by
  -- The normal topology of `𝓓'_{Γ₁ + Γ₂}(M)` is induced by the readings in the preferred charts,
  -- so the topology of bounded convergence of maps into it is induced by composing with them.
  let R : ScalarWaveFrontSpace (productCone Γ₁ Γ₂) →L[ℝ] _ :=
    ContinuousLinearMap.pi fun α : M ↦
      BundleTest.ChartWaveFrontSpace.readingCLM (Γ := productCone Γ₁ Γ₂) α
  have hα (α : M) : Continuous fun v ↦
      (BundleTest.ChartWaveFrontSpace.readingCLM (Γ := productCone Γ₁ Γ₂) α).comp
        (productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v) := by
    -- The reading at `α` is the Euclidean product with the rescaled reading of `v`, composed
    -- with the reading of the first factor.
    refine ((ContinuousLinearMap.precomp _
      (BundleTest.ChartWaveFrontSpace.readingCLM α)).continuous.comp
      ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp
        (continuous_chartProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp α))).congr
      fun v ↦ ?_
    ext1 u
    exact (readingCLM_productRightₗ hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp α v u).symm
  refine (ContinuousLinearMap.isInducing_postcomp (E := ScalarWaveFrontSpace Γ₁) R
    BundleTest.ChartWaveFrontSpace.isInducing_pi_readingCLM |>.continuous_iff).2 <|
    ((ContinuousLinearMap.piEquivL ℝ (ScalarWaveFrontSpace Γ₁) _).continuous.comp
      (continuous_pi hα)).congr fun v ↦ ?_
  ext u α
  simp [R]

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Hypocontinuity of the product in the normal topology, first factor.* Under the hypotheses of
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productRightCLM`, the map
$`u \mapsto (v \mapsto u v)`
({name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.productLeftCLM`) is continuous from
$`\mathcal{D}'_{\Gamma_1}(M)` to the continuous linear maps from $`\mathcal{D}'_{\Gamma_2}(M)` to
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)` with the topology of uniform convergence on bounded sets:
as $`u` tends to $`0`, $`u v` tends to $`0` uniformly for $`v` in a bounded set of
$`\mathcal{D}'_{\Gamma_2}(M)`. Together with
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productRightCLM`, the product is
hypocontinuous (Brouder, Dang and Hélein, Theorem 6.3). -/
theorem continuous_productLeftCLM :
    Continuous (productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) :=
  -- `u ↦ (v ↦ u v)` is `productRightCLM` with the roles of `Γ₁` and `Γ₂` exchanged.
  (ContinuousLinearMap.postcomp _ _).continuous.comp (continuous_productRightCLM _ _ _ _ _ _ _)

end TauCeti.BundleDistribution.ScalarWaveFrontSpace
