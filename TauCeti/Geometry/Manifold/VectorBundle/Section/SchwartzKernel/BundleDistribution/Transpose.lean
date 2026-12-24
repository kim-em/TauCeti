/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.DistributionTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# The support of the transposed kernel with values in densities

Let $`M` and $`N` be boundaryless Hausdorff $`\sigma`-compact smooth manifolds with
finite-dimensional models, with density lines $`|\Lambda|_M` and $`|\Lambda|_N`, and let $`V \to M`
and $`W \to N` be finite-rank smooth real vector bundles. The transposed kernel $`K^t`
({name}`TauCeti.BundleDistribution.transposeKernel`) of a distributional section $`K` of
$`V \boxtimes \operatorname{Hom}(W, |\Lambda|_N)` over $`M \times N` is a distributional section of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
over $`N \times M`. This file shows that $`(y, x)` lies in the support of $`K^t` exactly when
$`(x, y)` lies in that of $`K` ({forward}`TauCeti.BundleDistribution.dsupport_transposeKernel`).

## Implementation notes

Instance search runs out of budget on the bundle structures of the external tensor products of
double dual-density bundles that occur here,
$`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N) \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`
and
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`.
Their topologies and fibre, vector and smooth vector bundle structures are therefore registered as
instances scoped to the namespace {name}`TauCeti.BundleDistribution`, given by the tensor-product
constructions {name}`Bundle.TensorProduct.topologicalSpaceTotalSpace`,
{name}`Bundle.TensorProduct.fiberBundle`, {name}`Bundle.TensorProduct.vectorBundle` and
{name}`ContMDiffVectorBundle.tensorProduct` that instance search finds for external tensor products
of bundles in general. For the transposed coefficient bundle
{name}`TauCeti.DensityBundle.KernelCoeff` applied to $`I`, $`DW` and $`DV` these are
{forward}`TauCeti.BundleDistribution.topologicalSpaceTransposeKernelCoeff`,
{forward}`TauCeti.BundleDistribution.fiberBundleTransposeKernelCoeff`,
{forward}`TauCeti.BundleDistribution.vectorBundleTransposeKernelCoeff` and
{forward}`TauCeti.BundleDistribution.contMDiffVectorBundleTransposeKernelCoeff`; for
$`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N) \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`
they are {forward}`TauCeti.BundleDistribution.topologicalSpaceDoubleDualExternalTensor`,
{forward}`TauCeti.BundleDistribution.fiberBundleDoubleDualExternalTensor`,
{forward}`TauCeti.BundleDistribution.vectorBundleDoubleDualExternalTensor` and
{forward}`TauCeti.BundleDistribution.contMDiffVectorBundleDoubleDualExternalTensor`. Statements
about the support of the transposed kernel outside this namespace need
{lit}`open scoped TauCeti.BundleDistribution`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose and the support of the kernel) and §6.3
  (kernels of operators between sections of vector bundles, with values in densities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "PKᵗ" => ProjectiveTensor ℝ (G →L[ℝ] ℝ) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
local notation "PSᵗ" => ProjectiveTensor ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ) (F →L[ℝ] ℝ)
local notation "DV" => fun x : M ↦ V x →L[ℝ] DensityBundle I M x
local notation "DW" => fun y : N ↦ W y →L[ℝ] DensityBundle J N y
local notation "DDV" => fun x : M ↦ (V x →L[ℝ] DensityBundle I M x) →L[ℝ] DensityBundle I M x
local notation "DDW" => fun y : N ↦ (W y →L[ℝ] DensityBundle J N y) →L[ℝ] DensityBundle J N y

namespace TauCeti.BundleDistribution

/-! ### Bundle structures of the transposed coefficient bundles -/

/-- The total-space topology of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
over $`N \times M`. -/
scoped instance topologicalSpaceTransposeKernelCoeff :
    TopologicalSpace (TotalSpace PKᵗ (KernelCoeff I DW DV)) :=
  Bundle.TensorProduct.topologicalSpaceTotalSpace ℝ (G →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DW) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- The fibre bundle structure of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
over $`N \times M`. -/
scoped instance fiberBundleTransposeKernelCoeff : FiberBundle PKᵗ (KernelCoeff I DW DV) :=
  Bundle.TensorProduct.fiberBundle ℝ (G →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DW) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- The vector bundle structure of
$`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`
over $`N \times M`. -/
scoped instance vectorBundleTransposeKernelCoeff : VectorBundle ℝ PKᵗ (KernelCoeff I DW DV) :=
  Bundle.TensorProduct.vectorBundle ℝ (G →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DW) ((F →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- $`\operatorname{Hom}(W, |\Lambda|_N) \boxtimes E`, where
$`E = \operatorname{Hom}(\operatorname{Hom}(V, |\Lambda|_M), |\Lambda|_M)`, is a smooth
vector bundle over $`N \times M`. -/
scoped instance contMDiffVectorBundleTransposeKernelCoeff :
    ContMDiffVectorBundle ∞ PKᵗ (KernelCoeff I DW DV) (J.prod I) :=
  ContMDiffVectorBundle.tensorProduct (𝕜 := ℝ) (F₁ := G →L[ℝ] ℝ)
    (E₁ := (ContinuousMap.fst : C(N × M, N)) *ᵖ DW) (F₂ := (F →L[ℝ] ℝ) →L[ℝ] ℝ)
    (E₂ := (ContinuousMap.snd : C(N × M, M)) *ᵖ DDV)

/-- The total-space topology of
$`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N) \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`
over $`N \times M`. -/
scoped instance topologicalSpaceDoubleDualExternalTensor :
    TopologicalSpace (TotalSpace PSᵗ (ExternalTensor ℝ DDW DV)) :=
  Bundle.TensorProduct.topologicalSpaceTotalSpace ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-- The fibre bundle structure of
$`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N) \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`
over $`N \times M`. -/
scoped instance fiberBundleDoubleDualExternalTensor :
    FiberBundle PSᵗ (ExternalTensor ℝ DDW DV) :=
  Bundle.TensorProduct.fiberBundle ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-- The vector bundle structure of
$`\operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N) \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`
over $`N \times M`. -/
scoped instance vectorBundleDoubleDualExternalTensor :
    VectorBundle ℝ PSᵗ (ExternalTensor ℝ DDW DV) :=
  Bundle.TensorProduct.vectorBundle ℝ ((G →L[ℝ] ℝ) →L[ℝ] ℝ)
    ((ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F →L[ℝ] ℝ)
    ((ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-- $`E \boxtimes \operatorname{Hom}(V, |\Lambda|_M)`, where
$`E = \operatorname{Hom}(\operatorname{Hom}(W, |\Lambda|_N), |\Lambda|_N)`, is a smooth
vector bundle over $`N \times M`. -/
scoped instance contMDiffVectorBundleDoubleDualExternalTensor :
    ContMDiffVectorBundle ∞ PSᵗ (ExternalTensor ℝ DDW DV) (J.prod I) :=
  ContMDiffVectorBundle.tensorProduct (𝕜 := ℝ) (F₁ := (G →L[ℝ] ℝ) →L[ℝ] ℝ)
    (E₁ := (ContinuousMap.fst : C(N × M, N)) *ᵖ DDW) (F₂ := F →L[ℝ] ℝ)
    (E₂ := (ContinuousMap.snd : C(N × M, M)) *ᵖ DV)

/-! ### The support of the transposed kernel -/

/-- *The support of the transposed kernel* is the swap of the support of the kernel: $`(y, x)`
lies in the support of $`K^t` exactly when $`(x, y)` lies in the support of {lean}`K`. -/
theorem dsupport_transposeKernel
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    dsupport (transposeKernel K) = Prod.swap ⁻¹' dsupport K := by
  -- Read on the tests of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)`, `Kᵗ` is the transposed kernel
  -- on tests precomposed with a support-preserving isomorphism of tests, and the transposed kernel
  -- on tests has the swapped support.
  have h := funext (transposeKernel_apply_dualDensityExternalTensorEquiv K)
  rw [← dsupport_comp_of_surjective
    (dualDensityExternalTensorEquiv J I (G →L[ℝ] ℝ) DW (F →L[ℝ] ℝ) DV).surjective fun Φ ↦ by simp,
    Function.comp_def, h]
  refine (dsupport_comp_of_surjective (ContinuousLinearEquiv.surjective _)
    (tsupport_doubleDualExternalTensorEquiv (I := I) (J := J) (F' := G) (W := W) (X := DV)
      (G := F →L[ℝ] ℝ))).trans ?_
  rw [BundleTest.dsupport_transposeKernel]
  congr 1
  exact dsupport_comp_of_surjective (T := ⇑K)
    (dualDensityExternalTensorEquiv I J F V G W).surjective fun s ↦ by simp

end TauCeti.BundleDistribution
