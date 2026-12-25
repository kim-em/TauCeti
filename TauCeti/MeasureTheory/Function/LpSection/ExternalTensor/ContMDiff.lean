/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor
import scripts.DocRoles

set_option doc.verso true

/-!
# Classes of smooth pure tensors in $`L^2` sections of an external tensor product

Let $`V \to M` and $`W \to N` be smooth complex vector bundles with Hermitian fibres and continuous
fibre norms over compact manifolds, with finite measures $`\mu` and $`\nu`. A smooth section
$`\sigma` of the complex external tensor product $`V \boxtimes W` over $`M \times N` whose values
are the pure tensors $`\sigma (x, y) = u x \otimes v y` of smooth sections $`u` of $`V` and $`v` of
$`W` has as class in $`L^2(V \boxtimes W, \mu \otimes \nu)` the pointwise tensor
{name}`TauCeti.LpSection.prodTmul` $`[u]` $`[v]` of the classes of $`u` and $`v`
({forward}`ContMDiffSection.toLp_eq_prodTmul`).

The statement allows any charts on $`M \times N` for which $`\sigma` is smooth: the product model,
or the Euclidean charts
{name (scope := "TauCeti.Geometry.Manifold.Instances.EuclideanProd")}`TauCeti.prodEuclideanChartedSpace`
for which pseudodifferential operators on $`M \times N` are defined. Examples of such sections are
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex")}`ContMDiffSection.externalTensorComplex`,
and its reading
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd")}`ContMDiffSection.prodEuclideanChartedSpace`
in Euclidean charts.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold TensorProduct

namespace ContMDiffSection

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {ν : Measure N} [IsFiniteMeasure ν]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {K : ModelWithCorners ℝ EK HK} [ChartedSpace HK (M × N)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, FiniteDimensional ℂ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContinuousFiberNorm F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℂ (W y)] [∀ y, FiniteDimensional ℂ (W y)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContinuousFiberNorm G W]

/-- *Classes of smooth pure tensors.* If a smooth section {lean}`σ` of the complex external tensor
product $`V \boxtimes W`, for any charts on $`M \times N`, is the pure tensor
$`\sigma (x, y) = u x \otimes v y` of smooth sections {lean}`u` of {lean}`V` and {lean}`v` of
{lean}`W`, then its class in $`L^2(V \boxtimes W, \mu \otimes \nu)` is the pointwise tensor
{name}`TauCeti.LpSection.prodTmul` $`[u]` $`[v]` of the classes of {lean}`u` and {lean}`v`. -/
theorem toLp_eq_prodTmul
    (u : Cₛ^∞⟮I; F, V⟯) (v : Cₛ^∞⟮J; G, W⟯)
    (σ : Cₛ^∞⟮K; ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    toLp 2 (μ.prod ν) σ = LpSection.prodTmul (toLp 2 μ u) (toLp 2 ν v) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  rw [LpSection.ext_iff]
  filter_upwards [coeFn_toLp 2 (μ.prod ν) σ, LpSection.coeFn_prodTmul (toLp 2 μ u) (toLp 2 ν v),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_toLp 2 μ u),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_toLp 2 ν v)] with p h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hσ]

end ContMDiffSection
