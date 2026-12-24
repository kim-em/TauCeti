/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Diagonal
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundlePullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ExternalTensor.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The product of distributional sections as a pullback along the diagonal

Let $`M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
let $`V` and $`W` be smooth real vector bundles of finite rank over $`M`, and let $`S` and $`T` be
distributional sections of $`V` and $`W` with no opposite covectors: if
$`(x, \xi) \in \operatorname{WF}(S)` then $`(x, -\xi) \notin \operatorname{WF}(T)`. Their product
$`S T` ({name}`TauCeti.BundleDistribution.bundleProduct`), a distributional section of
$`V \otimes W`, is the pullback of their external tensor product $`S \boxtimes T`
({name}`TauCeti.BundleDistribution.externalTensorProduct`), a distributional section of
$`V \boxtimes W` over $`M \times M`, along the diagonal $`\Delta : x \mapsto (x, x)`
({name}`TauCeti.diagonalWithLp`):

$`\Delta^* (S \boxtimes T) = S T`

({forward (full := TauCeti.BundleDistribution.mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct)}`BundleDistribution.mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct`).
Here $`\Delta^* (S \boxtimes T)` ({name}`TauCeti.BundleDistribution.bundlePullback`) is a
distributional section of $`\Delta\cdot(V \boxtimes W)`, read in $`V \otimes W` through the
identification of the fibres $`(\Delta^*(V \boxtimes W))_x = V(x) \otimes W(x)`
({name}`TauCeti.ExternalTensor.diagonalEquiv`). This is Hörmander's definition of the product of
distributions (Hörmander I, Theorem 8.2.10) for distributional sections of vector bundles; the
scalar case is {name}`TauCeti.BundleDistribution.pullback_diagonalWithLp_tensorProduct_eq_product`.

*The pullback exists.* The wave front set of $`S \boxtimes T` lies in the tensor cone
$`\operatorname{WF}(S) \boxtimes \operatorname{WF}(T)`
({name}`TauCeti.BundleDistribution.waveFrontSet_externalTensorProduct_subset`), and the tensor cone
of two sets of covectors with no opposite covectors misses the normal set of the diagonal
({name}`TauCeti.BundleDistribution.comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone`): the
derivative of the diagonal is $`v \mapsto (v, v)` ({name}`TauCeti.mfderiv_diagonalWithLp_apply`), so
a covector $`\zeta` at $`(x, x)` with $`\zeta \circ D \Delta(x) = 0` has opposite restrictions
$`\zeta \circ \iota_2 = -(\zeta \circ \iota_1)` to the two factors, both nonzero since $`\zeta` is.

*The identity.* The product is characterized by its contractions with the tensor products
$`\alpha \otimes \beta` of smooth covector fields of $`V` and $`W`
({name}`TauCeti.BundleDistribution.eq_bundleProduct_iff`). Contracting $`\Delta^* (S \boxtimes T)`
with $`\alpha \otimes \beta` is contracting it with the pullback
$`\Delta^* (\alpha \boxtimes \beta)` of their external tensor product, and contraction commutes with
pullback ({name}`TauCeti.BundleDistribution.mapCLM_bundlePullback`) and with the external tensor
product ({name}`TauCeti.BundleDistribution.mapCLM_externalTensorCovector_externalTensorProduct`):

$`\langle \Delta^* (S \boxtimes T), \alpha \otimes \beta \rangle = \Delta^* \langle S \boxtimes T, \alpha \boxtimes \beta \rangle = \Delta^* (\langle S, \alpha \rangle \otimes \langle T, \beta \rangle) = \langle S, \alpha \rangle \langle T, \beta \rangle`,

the last step being the scalar theorem for the contractions, which again have no opposite
covectors.

## Main declarations

All in the namespace {name}`TauCeti.BundleDistribution`.

* {forward (full := TauCeti.BundleDistribution.NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct)}`NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct`:
  the external tensor product of distributional sections with no opposite covectors can be pulled
  back along the diagonal.
* {forward (full := TauCeti.BundleDistribution.mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct)}`mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct`:
  the product is the pullback of the external tensor product along the diagonal.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions as a pullback of their tensor
  product) and §6.3 (distributions on manifolds, with values in vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1.
-/

public section

noncomputable section

open Bundle Set WithLp
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

namespace BundleDistribution

/-! ### The bundle product as a pullback along the diagonal -/

section Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]
  {S : BundleDistribution I M F V} {T : BundleDistribution I M F' W}

omit [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)] in
/-- *The external tensor product can be pulled back along the diagonal.* If the distributional
sections {lean}`S` of {lean}`V` and {lean}`T` of {lean}`W` have no opposite covectors, then no
covector $`\zeta` of the wave front set of $`S \boxtimes T` at a point $`(x, x)` of the diagonal
satisfies $`\zeta \circ D \Delta(x) = 0`: the wave front set of $`S \boxtimes T` lies in the tensor
cone $`\operatorname{WF}(S) \boxtimes \operatorname{WF}(T)`, which misses the normal set of the
diagonal. -/
theorem NoOppositeCovectors.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct
    (h : NoOppositeCovectors S T) :
    ∀ p ∈ BundleTest.waveFrontSet (I.prodWithLp I) (S.externalTensorProduct T), ∀ x,
      diagonalWithLp I M x = p.proj →
        p.snd ∘L mfderiv I (I.prodWithLp I) (diagonalWithLp I M) x ≠ 0 :=
  fun p hp ↦ comp_mfderiv_diagonalWithLp_ne_zero_of_mem_tensorCone (noOppositeCovectors_iff.1 h) p
    (waveFrontSet_externalTensorProduct_subset S T hp)

/-- *The product is the pullback of the external tensor product along the diagonal* (Hörmander I,
Theorem 8.2.10, for distributional sections of vector bundles). If the distributional sections
{lean}`S` of {lean}`V` and {lean}`T` of {lean}`W` have no opposite covectors, then $`S \boxtimes T`
has a pullback along the diagonal $`\Delta : M \to M \times M`, a distributional section of
$`\Delta\cdot(V \boxtimes W)`, and read in $`V \otimes W` through the identification
$`(\Delta^*(V \boxtimes W))_x = V(x) \otimes W(x)` ({name}`TauCeti.ExternalTensor.diagonalEquiv`) it
is the product:

$`\Delta^* (S \boxtimes T) = S T`. -/
theorem mapCLM_bundlePullback_diagonalWithLp_externalTensorProduct_eq_bundleProduct
    (h : NoOppositeCovectors S T) :
    mapCLM ExternalTensor.contMDiff_diagonalEquiv
        ((S.externalTensorProduct T).bundlePullback (diagonalWithLp I M)
          h.comp_mfderiv_diagonalWithLp_ne_zero_externalTensorProduct) =
      S.bundleProduct T h := by
  refine (eq_bundleProduct_iff h).2 fun α β hα hβ ↦ ?_
  have hαβ := contMDiff_externalTensorCovector hα hβ
  have hε := Pullback.contMDiff_dual_comp (V := ExternalTensor ℝ V W) (diagonalWithLp I M) hαβ
  refine (mapCLM_comp _ _ _).trans ((mapCLM_congr
    (V := (ContinuousMap.ofClass (diagonalWithLp I M)) *ᵖ (ExternalTensor ℝ V W))
    (W := Trivial M ℝ) _ hε (fun x ↦ ?_) _).trans ?_)
  · refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ExternalTensor.diagonalEquiv_apply]
    -- Both covector fields send `v ⊗ w ∈ V x ⊗ W x` to `α x v * β x w`. They are compared as
    -- linear maps, since their domains carry different (equal) module topology instances.
    have key : ((bundleTensorCovector α β x : V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x) :
        V x ⊗[ℝ] W x →ₗ[ℝ] ℝ) = (externalTensorCovector α β (diagonalWithLp I M x) :
          ExternalTensor ℝ V W (diagonalWithLp I M x) →ₗ[ℝ] ℝ) :=
      TensorProduct.ext' fun v w ↦ (bundleTensorCovector_tmul α β x v w).trans
        (externalTensorCovector_tmul α β (diagonalWithLp I M x) v w).symm
    exact LinearMap.congr_fun key z
  · -- `⟨Δ^* (S ⊠ T), Δ^* (α ⊠ β)⟩ = Δ^* ⟨S ⊠ T, α ⊠ β⟩ = Δ^* (⟨S, α⟩ ⊗ ⟨T, β⟩) = ⟨S, α⟩ ⟨T, β⟩`.
    rw [mapCLM_bundlePullback _ _ hαβ]
    exact (pullback_congr (mapCLM_externalTensorCovector_externalTensorProduct hα hβ) _
      (h.mapCLM_mapCLM hα hβ).comp_mfderiv_diagonalWithLp_ne_zero).trans
      (pullback_diagonalWithLp_tensorProduct_eq_product _)

end Bundle

end BundleDistribution

end TauCeti
