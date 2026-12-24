/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Gluing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.Cone
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.CutoffFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ReproducingFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of distributional sections of two vector bundles

Let $`M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
and let $`V` and $`W` be smooth real vector bundles of finite rank over $`M`. Let $`S` and $`T` be
distributional sections of $`V` and $`W` ({name}`TauCeti.BundleDistribution`) such that *no covector
of the wave front set of $`S` is opposite to a covector of the wave front set of $`T` at the same
point* ({name}`TauCeti.BundleDistribution.NoOppositeCovectors`). Then they have a product $`S T`
({forward}`TauCeti.BundleDistribution.bundleProduct`), a distributional section of the tensor
product bundle $`V \otimes W`, whose fibre at $`x` is $`V x \otimes W x`. This is Hörmander's
product of distributions (Hörmander I, Theorem 8.2.10) for distributional sections of vector
bundles. The scalar case is {name}`TauCeti.BundleDistribution.product`.

The product is characterized by contraction with tensor products of covector fields. Smooth sections
$`\alpha` of $`V^* = \operatorname{Hom}(V, \mathbb{R})` and $`\beta` of $`W^*` give the covector
field $`\alpha \otimes \beta` of $`V \otimes W`, $`v \otimes w \mapsto \alpha(v) \cdot \beta(w)`
({name}`TauCeti.bundleTensorCovector`, smooth by {name}`TauCeti.contMDiff_bundleTensorCovector`),
which contracts the pure tensor $`e \otimes f` of two smooth sections to the product of the
contractions ({forward}`TauCeti.contractSection_tmul`). They contract $`S` and $`T` to scalar
distributions $`\langle S, \alpha\rangle` and $`\langle T, \beta\rangle`
({name}`TauCeti.BundleDistribution.mapCLM`) which again have no opposite covectors
({forward}`TauCeti.BundleDistribution.NoOppositeCovectors.mapCLM_mapCLM`). Then

$`\langle S T, \alpha \otimes \beta\rangle = \langle S, \alpha\rangle \langle T, \beta\rangle`

for all such $`\alpha` and $`\beta`
({forward}`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleProduct`), and this
determines $`S T` ({forward}`TauCeti.BundleDistribution.eq_bundleProduct_iff`). The product is
bilinear ({forward}`TauCeti.BundleDistribution.bundleProduct_add_left`,
{forward}`TauCeti.BundleDistribution.bundleProduct_smul_left`,
{forward}`TauCeti.BundleDistribution.bundleProduct_zero_left`,
{forward}`TauCeti.BundleDistribution.bundleProduct_sum_left` and their mirrors). Its product with a
smooth section $`u` of $`V` is $`u \otimes T`
({forward}`TauCeti.BundleDistribution.ofSection_bundleProduct`), and with a smooth section $`u` of
$`W` it is $`S \otimes u` ({forward}`TauCeti.BundleDistribution.bundleProduct_ofSection`). Its wave
front set obeys Hörmander's pointwise bound

$`\operatorname{WF}(S T) \subseteq \{(x, \xi + \eta) \mid \xi \in \Sigma_x(S) \cup \{0\}, \eta \in \Sigma_x(T) \cup \{0\}\}`,

where $`\Sigma_x(S)` is the set of covectors $`\xi` at $`x` with
$`(x, \xi) \in \operatorname{WF}(S)`
({forward}`TauCeti.BundleDistribution.waveFrontSet_bundleProduct_subset`). In particular $`S T` is
smooth wherever $`S` and $`T` are
({forward}`TauCeti.BundleDistribution.singularSupport_bundleProduct_subset`).

## The construction

Near a point, take the preferred trivializations of $`V` and $`W` there and smooth cutoffs $`\psi`
and $`\psi'` supported in their base sets, and bases $`(b_i)` and $`(c_j)` of the model fibres. The
cut-off frames $`e_i = \psi t^{-1} b_i` of $`V` and $`f_j` of $`W` and the cut-off dual frames
$`\varepsilon^i = \psi b_i^* \circ t` and $`\varphi^j`
({name}`Bundle.Trivialization.cutoffFrameSection`, {name}`Bundle.Trivialization.cutoffDualFrame`)
satisfy $`\sum_{i,j} (\varepsilon^i \otimes \varphi^j)(u)\, e_i \otimes f_j = \psi^2 \psi'^2 u` for
$`u \in V x \otimes W x`. Over the open set where $`\psi = \psi' = 1` the product is

$`\sum_{i,j} (\langle S, \varepsilon^i\rangle \langle T, \varphi^j\rangle)\, e_i \otimes f_j`,

the scalar products of the contractions spread along the frame $`e_i \otimes f_j` of $`V \otimes W`.
Contracted with $`\alpha \otimes \beta`, this local product is
$`\sum_{i,j} (\alpha(e_i) \langle S, \varepsilon^i\rangle) (\beta(f_j) \langle T, \varphi^j\rangle)`,
since the scalar product commutes with multiplication by smooth functions
({name}`TauCeti.BundleDistribution.smulLeftDualCLM_product`) and is bilinear; and
$`\sum_i \alpha(e_i) \langle S, \varepsilon^i\rangle = \psi^2 \langle S, \alpha\rangle`
({name}`TauCeti.FrameCutoff.sum_smulLeftDualCLM_mapCLM_dualFrame`), so it is
$`\psi^2 \psi'^2 \langle S, \alpha\rangle \langle T, \beta\rangle`, which is
$`\langle S, \alpha\rangle \langle T, \beta\rangle` where $`\psi = \psi' = 1`. Expanding a test in
the frame of a second pair of cutoffs then shows that the local products of two pairs agree on their
overlap, so they glue ({name}`TauCeti.BundleTest.glue`) to $`S T`. Near each point the wave front
set of $`S T` is that of a finite sum of scalar products
$`\langle S, \varepsilon^i\rangle \langle T, \varphi^j\rangle` spread along smooth sections, which
is bounded by the scalar bound {name}`TauCeti.BundleDistribution.waveFrontSet_product_subset`, since
contractions do not enlarge wave front sets.

## Main declarations

* {forward}`TauCeti.BundleDistribution.bundleProduct`: the product $`S T`, a distributional section
  of $`V \otimes W`.
* {forward}`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleProduct`,
  {forward}`TauCeti.BundleDistribution.eq_bundleProduct_iff`:
  $`\langle S T, \alpha \otimes \beta\rangle = \langle S, \alpha\rangle \langle T, \beta\rangle`,
  and this characterizes $`S T`.
* {forward}`TauCeti.BundleDistribution.waveFrontSet_bundleProduct_subset`: Hörmander's bound for the
  wave front set of the product.
* {forward}`TauCeti.BundleDistribution.waveFrontSet_bundleProduct_subset_productCone`: the wave
  front set of $`S T` lies in the fixed cone $`\Gamma_1 + \Gamma_2`
  ({name}`TauCeti.BundleDistribution.productCone`) when those of $`S` and $`T` lie in $`\Gamma_1`
  and $`\Gamma_2`.
* {forward}`TauCeti.BundleDistribution.smulLeftDualCLM_mapCLM_bundleProduct`: the contraction of
  $`S T` with a covector field $`\gamma` of $`V \otimes W`, expanded in a pair of cut-off frames.
* {forward}`TauCeti.BundleDistribution.ofSection_bundleProduct`,
  {forward}`TauCeti.BundleDistribution.bundleProduct_ofSection`: the products with a smooth section
  $`u` are $`u \otimes T` and $`S \otimes u`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles) and
  Theorem 8.2.10 (the product of distributions and its wave front set).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1.
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology CompactConvergenceCLM TensorProduct Pointwise

namespace TauCeti

/-! ### Contraction of pure tensors -/

section Contraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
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

/-- The contraction of the pure tensor $`e \otimes f` of two sections with
$`\varepsilon \otimes \varphi` is the product of the contractions. -/
@[simp]
theorem contractSection_tmul
    {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x} {φ : ∀ x, W x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] Trivial M ℝ x) x (φ x)))
    (e : Cₛ^∞⟮I; F, V⟯) (f : Cₛ^∞⟮I; F', W⟯) :
    contractSection (contMDiff_bundleTensorCovector hε hφ) (ContMDiffSection.tmul e f) =
      contractSection hε e * contractSection hφ f := by
  ext x
  simp

end Contraction

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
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

/-! ### Hörmander's condition for contractions -/

namespace BundleDistribution

open BundleTest

variable {S : BundleDistribution I M F V} {T : BundleDistribution I M F' W}

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)] in
/-- Contracting two distributional sections without opposite covectors with smooth covector fields
gives scalar distributions without opposite covectors, since contraction does not enlarge wave
front sets. -/
theorem NoOppositeCovectors.mapCLM_mapCLM (h : NoOppositeCovectors S T)
    {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x} {φ : ∀ x, W x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] Trivial M ℝ x) x (φ x))) :
    NoOppositeCovectors (mapCLM hε S) (mapCLM hφ T) :=
  noOppositeCovectors_iff.2 fun x ξ hξ hξ' ↦ noOppositeCovectors_iff.1 h x ξ
    (waveFrontSet_mapCLM_subset hε S hξ) (waveFrontSet_mapCLM_subset hφ T hξ')

/-! ### The product over the domain of a pair of cut-off frames -/

variable [MeasurableSpace E] [BorelSpace E] (h : NoOppositeCovectors S T)

/-- The product over the domain of a pair $`(d, d')` of cut-off frames of {lean}`V` and {lean}`W`:
$`\sum_{i,j} (\langle S, \varepsilon^i\rangle \langle T, \varphi^j\rangle)\, e_i \otimes f_j`, for
the cut-off frames $`e_i`, $`f_j` and dual frames $`\varepsilon^i`, $`\varphi^j`. -/
private def localProduct (d : FrameCutoff I F V × FrameCutoff I F' W) :
    BundleDistribution I M (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) :=
  ∑ i, ∑ j, mapCLM (contMDiff_toSpanSingletonSection
      (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j)))
    ((mapCLM (d.1.contMDiff_dualFrame i) S).product (mapCLM (d.2.contMDiff_dualFrame j) T)
      (h.mapCLM_mapCLM _ _))

omit [LindelofSpace M] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul ℝ (W x)] in
/-- *Expansion in a pair of cut-off frames.* The frames $`e_i \otimes f_j` and the dual frames
$`\varepsilon^i \otimes \varphi^j` of a pair of cutoffs $`\psi`, $`\psi'` reproduce a vector of
$`V \otimes W` up to the factor $`\psi^2 \psi'^2`. -/
private theorem sum_sum_bundleTensorCovector_smul_tmul (d : FrameCutoff I F V × FrameCutoff I F' W)
    (x : M) (u : V x ⊗[ℝ] W x) :
    ∑ i, ∑ j, bundleTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) x u •
        (d.1.frame i x ⊗ₜ[ℝ] d.2.frame j x) =
      (d.1.cutoff x ^ 2 * d.2.cutoff x ^ 2) • u := by
  induction u using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [bundleTensorCovector_tmul]
    have hv := d.1.sum_dualFrame_smul_frame x v
    have hw := d.2.sum_dualFrame_smul_frame x w
    calc ∑ i, ∑ j, (d.1.dualFrame i x v * d.2.dualFrame j x w) •
          (d.1.frame i x ⊗ₜ[ℝ] d.2.frame j x)
        = ∑ i, ∑ j, (d.1.dualFrame i x v • d.1.frame i x) ⊗ₜ[ℝ]
            (d.2.dualFrame j x w • d.2.frame j x) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [TensorProduct.smul_tmul_smul]
      _ = (∑ i, d.1.dualFrame i x v • d.1.frame i x) ⊗ₜ[ℝ]
            (∑ j, d.2.dualFrame j x w • d.2.frame j x) := by
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.tmul_sum _ _ _).symm
      _ = _ := by rw [hv, hw, TensorProduct.smul_tmul_smul]
  | add u u' hu hu' =>
    simp only [map_add, add_smul, smul_add, Finset.sum_add_distrib, hu, hu']

include h in
/-- *The local product on contracted tests.* Over the set where the cutoffs of a pair of cut-off
frames are both $`1`, the local product contracted with $`\alpha \otimes \beta` is the product of
the contractions of {lean}`S` with {lean}`α` and of {lean}`T` with {lean}`β`. -/
private theorem localProduct_precompCLM (d : FrameCutoff I F V × FrameCutoff I F' W)
    {α : ∀ x, V x →L[ℝ] Trivial M ℝ x} {β : ∀ x, W x →L[ℝ] Trivial M ℝ x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] Trivial M ℝ x) x (β x)))
    (φ : DualDensityTest I M ℝ (Trivial M ℝ))
    (hφ : ∀ x, φ x ≠ 0 → d.1.cutoff x = 1 ∧ d.2.cutoff x = 1) :
    localProduct h d (precompCLM (contMDiff_bundleTensorCovector hα hβ) φ) =
      (mapCLM hα S).product (mapCLM hβ T) (h.mapCLM_mapCLM hα hβ) φ := by
  set A := fun i ↦ BundleTest.smulLeftDualCLM (contractSection hα (d.1.frame i))
    (mapCLM (d.1.contMDiff_dualFrame i) S)
  set B := fun j ↦ BundleTest.smulLeftDualCLM (contractSection hβ (d.2.frame j))
    (mapCLM (d.2.contMDiff_dualFrame j) T)
  have hAB (i j) : NoOppositeCovectors (A i) (B j) :=
    ((h.mapCLM_mapCLM _ _).smulLeftDualCLM_left _).smulLeftDualCLM_right _
  -- Each term of the local product is the product of the weighted contractions.
  have hterm (i j) : (mapCLM (contMDiff_toSpanSingletonSection
      (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j)))
        ((mapCLM (d.1.contMDiff_dualFrame i) S).product (mapCLM (d.2.contMDiff_dualFrame j) T)
          (h.mapCLM_mapCLM _ _))) (precompCLM (contMDiff_bundleTensorCovector hα hβ) φ) =
      product (A i) (B j) (hAB i j) φ := by
    rw [mapCLM_apply, BundleTest.precompCLM_toSpanSingletonSection_precompCLM, contractSection_tmul,
      ← BundleTest.smulLeftDualCLM_apply, ← BundleTest.smulLeftDualCLM_smulLeftDualCLM,
      ← product_smulLeftDualCLM, ← smulLeftDualCLM_product]
  -- Summing, the weighted contractions add up to `ψ² ⟨S, α⟩` and `ψ'² ⟨T, β⟩`.
  have hA : ∑ i, A i = BundleTest.smulLeftDualCLM (d.1.cutoff * d.1.cutoff) (mapCLM hα S) :=
    d.1.sum_smulLeftDualCLM_mapCLM_dualFrame hα S
  have hB : ∑ j, B j = BundleTest.smulLeftDualCLM (d.2.cutoff * d.2.cutoff) (mapCLM hβ T) :=
    d.2.sum_smulLeftDualCLM_mapCLM_dualFrame hβ T
  calc localProduct h d (precompCLM (contMDiff_bundleTensorCovector hα hβ) φ)
      = ∑ i, ∑ j, product (A i) (B j) (hAB i j) φ := by
        simp only [localProduct, _root_.sum_apply, hterm]
    _ = (product (∑ i, A i) (∑ j, B j)
          (NoOppositeCovectors.sum_left _ fun i ↦ NoOppositeCovectors.sum_right _ (hAB i))) φ := by
        rw [product_sum_left _ _ fun i ↦ NoOppositeCovectors.sum_right _ (hAB i), _root_.sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [product_sum_right _ _ (hAB i), _root_.sum_apply]
    _ = (BundleTest.smulLeftDualCLM (d.1.cutoff * d.1.cutoff * (d.2.cutoff * d.2.cutoff))
          ((mapCLM hα S).product (mapCLM hβ T) (h.mapCLM_mapCLM hα hβ))) φ := by
        rw [product_congr hA hB,
          smulLeftDualCLM_product _ ((h.mapCLM_mapCLM hα hβ).smulLeftDualCLM_right _),
          product_smulLeftDualCLM _ (h.mapCLM_mapCLM hα hβ),
          BundleTest.smulLeftDualCLM_smulLeftDualCLM]
    _ = _ := by
        rw [BundleTest.smulLeftDualCLM_apply]
        congr 1
        refine BundleTest.ext fun x ↦ ?_
        rw [BundleTest.smulLeftCLM_apply]
        by_cases hx : φ x = 0
        · simp [hx]
        · simp [(hφ x hx).1, (hφ x hx).2]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [LindelofSpace M] in
/-- *Expansion in a pair of cut-off frames.* Where the cutoffs of a pair of cut-off frames are
both $`1`, a dual-density test of $`V \otimes W` is the sum over the frames of its contractions with
$`e_i \otimes f_j`, spread back along $`\varepsilon^i \otimes \varphi^j`. -/
private theorem sum_sum_precompCLM_bundleTensorCovector (d : FrameCutoff I F V × FrameCutoff I F' W)
    (τ : DualDensityTest I M (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x))
    (hτ : ∀ x, τ x ≠ 0 → d.1.cutoff x = 1 ∧ d.2.cutoff x = 1) :
    ∑ i, ∑ j, precompCLM (contMDiff_bundleTensorCovector (d.1.contMDiff_dualFrame i)
        (d.2.contMDiff_dualFrame j)) (precompCLM (contMDiff_toSpanSingletonSection
          (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))) τ) = τ := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun u ↦ ?_
  simp only [BundleTest.sum_apply, FunLike.coe_sum, Finset.sum_apply,
    precompCLM_apply, ContinuousLinearMap.comp_apply, toSpanSingletonSection_apply,
    ContMDiffSection.tmul_apply]
  simp_rw [← map_sum]
  calc τ x (∑ i, ∑ j, bundleTensorCovector (d.1.dualFrame i) (d.2.dualFrame j) x u •
        (d.1.frame i x ⊗ₜ[ℝ] d.2.frame j x))
      = τ x ((d.1.cutoff x ^ 2 * d.2.cutoff x ^ 2) • u) := by
        rw [sum_sum_bundleTensorCovector_smul_tmul]
    _ = τ x u := by
        by_cases hx : τ x = 0
        · rw [hx, _root_.zero_apply, _root_.zero_apply]
        · rw [(hτ x hx).1, (hτ x hx).2, one_pow, one_mul, one_smul]

include h in
/-- *Compatibility of local products.* On the tests supported where the cutoffs of two pairs of
cut-off frames are all $`1`, their local products agree. -/
private theorem localProduct_eq_localProduct (d d' : FrameCutoff I F V × FrameCutoff I F' W)
    (τ : DualDensityTest I M (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x))
    (hτ : ∀ x, τ x ≠ 0 →
      (d.1.cutoff x = 1 ∧ d.2.cutoff x = 1) ∧ d'.1.cutoff x = 1 ∧ d'.2.cutoff x = 1) :
    localProduct h d τ = localProduct h d' τ := by
  conv_lhs => rw [← sum_sum_precompCLM_bundleTensorCovector d' τ fun x hx ↦ (hτ x hx).2]
  simp only [map_sum]
  conv_rhs => rw [localProduct, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [localProduct_precompCLM h d _ _ _ fun x hx ↦
    (hτ x fun h0 ↦ hx (precompCLM_apply_eq_zero _ h0)).1, mapCLM_apply]

omit [MeasurableSpace E] [BorelSpace E] [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)]
  [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)] [I.Boundaryless] [LindelofSpace M]
  [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F']
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W I] in
/-- The open set where the cutoffs of a pair of cut-off frames are both $`1`. -/
private def frameSet (d : FrameCutoff I F V × FrameCutoff I F' W) : Opens M :=
  ⟨interior {x | d.1.cutoff x = 1} ∩ interior {x | d.2.cutoff x = 1},
    isOpen_interior.inter isOpen_interior⟩

omit [MeasurableSpace E] [BorelSpace E] [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)]
  [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)] [I.Boundaryless] [LindelofSpace M]
  [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F']
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W I] [∀ x, Module ℝ (V x)] [∀ x, Module ℝ (W x)]
  [∀ x, AddCommGroup (V x)] [∀ x, AddCommGroup (W x)]
  [NormedSpace ℝ F] [NormedSpace ℝ F'] in
variable (I F V F' W) in
/-- The sets of the pairs of cut-off frames cover {lean}`M`. -/
private theorem iSup_frameSet :
    ⨆ d : FrameCutoff I F V × FrameCutoff I F' W, frameSet d = ⊤ := by
  refine top_le_iff.1 fun x _ ↦ ?_
  obtain ⟨d₁, hd₁⟩ := FrameCutoff.exists_mem_interior (I := I) F V x
  obtain ⟨d₂, hd₂⟩ := FrameCutoff.exists_mem_interior (I := I) F' W x
  exact Opens.mem_iSup.2 ⟨(d₁, d₂), hd₁, hd₂⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [I.Boundaryless] [LindelofSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] [VectorBundle ℝ F V] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ F' W I] [∀ x, Module ℝ (V x)]
  [∀ x, Module ℝ (W x)] [∀ x, AddCommGroup (V x)] [∀ x, AddCommGroup (W x)] [T2Space M]
  [IsManifold I ∞ M]
  [NormedSpace ℝ F] [NormedSpace ℝ F'] in
/-- A test supported in the set of a pair of cut-off frames sits where both cutoffs are $`1`. -/
private theorem eq_one_of_tsupport_subset {d : FrameCutoff I F V × FrameCutoff I F' W}
    {U : M → Type*} [∀ x, Zero (U x)] {τ : (x : M) → U x}
    (hτ : closure {x | τ x ≠ 0} ⊆ frameSet d) {x : M} (hx : τ x ≠ 0) :
    d.1.cutoff x = 1 ∧ d.2.cutoff x = 1 :=
  ⟨interior_subset (hτ (subset_closure hx)).1, interior_subset (hτ (subset_closure hx)).2⟩

include h in
/-- The local products agree on the tests supported in the overlaps of the sets of their pairs of
cut-off frames. -/
private theorem localProduct_compatible (d d' : FrameCutoff I F V × FrameCutoff I F' W)
    (τ : DualDensityTest I M (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x))
    (hτ : closure {x | τ x ≠ 0} ⊆ (frameSet d : Set M) ∩ frameSet d') :
    localProduct h d τ = localProduct h d' τ :=
  localProduct_eq_localProduct h d d' τ fun _ hx ↦
    ⟨eq_one_of_tsupport_subset (hτ.trans inter_subset_left) hx,
      eq_one_of_tsupport_subset (hτ.trans inter_subset_right) hx⟩

/-! ### The product -/

variable (S T) in
/-- *The product of distributional sections of two bundles* (Hörmander I, Theorem 8.2.10, for
distributional sections of vector bundles). Let {lean}`S` and {lean}`T` be distributional sections
of vector bundles {lean}`V` and {lean}`W` such that no covector $`(x, \xi)` of the wave front set of
{lean}`S` has its opposite $`(x, -\xi)` in the wave front set of {lean}`T`. Then $`S T` is the
distributional section of $`V \otimes W` whose contraction with the tensor product
$`\varepsilon \otimes \varphi` of smooth covector fields of {lean}`V` and {lean}`W` is the product
$`\langle S, \varepsilon\rangle \langle T, \varphi\rangle` of the scalar contractions
({forward}`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleProduct`,
{forward}`TauCeti.BundleDistribution.eq_bundleProduct_iff`). Near each point it is
$`\sum_{i,j} (\langle S, \varepsilon^i\rangle \langle T, \varphi^j\rangle)\, e_i \otimes f_j` for
local frames $`e_i` of {lean}`V` and $`f_j` of {lean}`W` with dual frames $`\varepsilon^i` and
$`\varphi^j`. -/
def bundleProduct :
    BundleDistribution I M (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) :=
  BundleTest.glue (iSup_frameSet I F V F' W) (localProduct_compatible h)

/-- *The product contracted with a tensor product of covector fields.* For smooth covector fields
{lean}`α` of {lean}`V` and {lean}`β` of {lean}`W`, the contraction of $`S T` with
$`\alpha \otimes \beta` is the product of the contractions $`\langle S, \alpha\rangle` and
$`\langle T, \beta\rangle`. -/
@[simp]
theorem mapCLM_bundleTensorCovector_bundleProduct {α : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    {β : ∀ x, W x →L[ℝ] Trivial M ℝ x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] Trivial M ℝ x) x (β x))) :
    mapCLM (contMDiff_bundleTensorCovector hα hβ) (S.bundleProduct T h) =
      (mapCLM hα S).product (mapCLM hβ T) (h.mapCLM_mapCLM hα hβ) := by
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet I F V F' W) fun d φ hφ ↦ ?_
  rw [mapCLM_apply, bundleProduct, BundleTest.glue_apply_of_tsupport_subset _ _ d,
    localProduct_precompCLM h d hα hβ φ fun x hx ↦ eq_one_of_tsupport_subset hφ hx]
  refine (closure_mono fun x hx ↦ ?_).trans hφ
  -- A contraction of `φ` vanishes where `φ` does.
  exact fun h0 ↦ hx (precompCLM_apply_eq_zero _ h0)

/-- *Characterization of the product.* A distributional section {lean}`R` of $`V \otimes W` is
$`S T` exactly when, for all smooth covector fields $`\alpha` of {lean}`V` and $`\beta` of
{lean}`W`, its contraction with $`\alpha \otimes \beta` is the product of the contractions
$`\langle S, \alpha\rangle` and $`\langle T, \beta\rangle`. -/
theorem eq_bundleProduct_iff
    {R : BundleDistribution I M (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x)} :
    R = S.bundleProduct T h ↔ ∀ (α : ∀ x, V x →L[ℝ] Trivial M ℝ x)
      (β : ∀ x, W x →L[ℝ] Trivial M ℝ x)
      (hα : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (α x)))
      (hβ : ContMDiff I (I.prod 𝓘(ℝ, F' →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (F' →L[ℝ] ℝ) (E := fun x ↦ W x →L[ℝ] Trivial M ℝ x) x (β x))),
      mapCLM (contMDiff_bundleTensorCovector hα hβ) R =
        (mapCLM hα S).product (mapCLM hβ T) (h.mapCLM_mapCLM hα hβ) := by
  refine ⟨fun hR α β hα hβ ↦ hR ▸ mapCLM_bundleTensorCovector_bundleProduct h hα hβ, fun hR ↦ ?_⟩
  refine BundleTest.eq_of_forall_tsupport_subset (iSup_frameSet I F V F' W) fun d τ hτ ↦ ?_
  rw [bundleProduct, BundleTest.glue_apply_of_tsupport_subset _ _ d hτ]
  conv_lhs => rw [← sum_sum_precompCLM_bundleTensorCovector d τ fun x hx ↦
    eq_one_of_tsupport_subset hτ hx]
  simp only [map_sum]
  rw [localProduct, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mapCLM_apply, hR, mapCLM_apply]

/-! ### Contraction with a covector field of $`V \otimes W` -/

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [LindelofSpace M]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- *A covector field of $`V \otimes W` in a pair of cut-off frames.* Where the cutoffs of a pair of
cut-off frames $`e_i` of {lean}`V` and $`f_j` of {lean}`W` are both $`1`, a covector field {lean}`γ`
of $`V \otimes W` is $`\sum_{i,j} \gamma(e_i \otimes f_j)\, \varepsilon^i \otimes \varphi^j`, for
the dual frames $`\varepsilon^i` and $`\varphi^j`. -/
private theorem sum_contractSection_smul_bundleTensorCovector
    (d : FrameCutoff I F V × FrameCutoff I F' W)
    {γ : ∀ x, V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x}
    (hγ : ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun x ↦ V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x) x (γ x)))
    {x : M} (hx : d.1.cutoff x = 1 ∧ d.2.cutoff x = 1) :
    ∑ ij : Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F'),
        contractSection hγ (ContMDiffSection.tmul (d.1.frame ij.1) (d.2.frame ij.2)) x •
          bundleTensorCovector (d.1.dualFrame ij.1) (d.2.dualFrame ij.2) x = γ x := by
  simp only [contractSection_apply, ContMDiffSection.tmul_apply]
  refine ContinuousLinearMap.sum_apply_smul_eq_of_forall_sum_smul_eq (γ x)
    (e := fun ij : Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F') ↦
      d.1.frame ij.1 x ⊗ₜ[ℝ] d.2.frame ij.2 x)
    (δ := fun ij ↦ bundleTensorCovector (d.1.dualFrame ij.1) (d.2.dualFrame ij.2) x)
    (fun u ↦ ?_)
  rw [Fintype.sum_prod_type, sum_sum_bundleTensorCovector_smul_tmul d x u, hx.1, hx.2, one_pow,
    one_mul, one_smul]

/-- *The contraction of a product in a pair of cut-off frames.* Let $`e_i` and $`f_j` be cut-off
frames of {lean}`V` and {lean}`W`, with dual frames $`\varepsilon^i` and $`\varphi^j`, and {lean}`ρ`
a smooth function supported where both cutoffs are $`1`. For every smooth section {lean}`γ` of
$`(V \otimes W)^*`,
$`\rho \langle S T, \gamma\rangle = \sum_{i,j} \rho\, \gamma(e_i \otimes f_j) \langle S, \varepsilon^i\rangle \langle T, \varphi^j\rangle`.
-/
theorem smulLeftDualCLM_mapCLM_bundleProduct (d : FrameCutoff I F V × FrameCutoff I F' W)
    {ρ : C^∞⟮I, M; ℝ⟯}
    (hρ : ∀ x, ρ x ≠ 0 → d.1.cutoff x = 1 ∧ d.2.cutoff x = 1)
    {γ : ∀ x, V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x}
    (hγ : ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun x ↦ V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x) x (γ x))) :
    BundleTest.smulLeftDualCLM ρ (mapCLM hγ (S.bundleProduct T h)) =
      ∑ i, ∑ j, BundleTest.smulLeftDualCLM
        (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j)))
        ((mapCLM (d.1.contMDiff_dualFrame i) S).product (mapCLM (d.2.contMDiff_dualFrame j) T)
          (h.mapCLM_mapCLM _ _)) := by
  let ι := Fin (Module.finrank ℝ F) × Fin (Module.finrank ℝ F')
  -- Where `ρ ≠ 0`, both cutoffs are `1` and the cut-off frames reproduce `γ`.
  have hAB (x : M) : ρ x • γ x = ∑ ij : ι,
      (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame ij.1) (d.2.frame ij.2))) x •
        bundleTensorCovector (d.1.dualFrame ij.1) (d.2.dualFrame ij.2) x := by
    rcases eq_or_ne (ρ x) 0 with hx | hx
    · simp [hx]
    · simp only [ContMDiffMap.coe_mul, Pi.mul_apply, mul_smul, ← Finset.smul_sum]
      rw [sum_contractSection_smul_bundleTensorCovector d hγ (hρ x hx)]
  rw [← mapCLM_eq_smulLeftDualCLM (ρ.contMDiff.smul_section hγ) ρ hγ fun _ ↦ rfl,
    mapCLM_eq_sum_smulLeftDualCLM (ρ.contMDiff.smul_section hγ) Finset.univ _
      (fun ij : ι ↦ contMDiff_bundleTensorCovector (d.1.contMDiff_dualFrame ij.1)
        (d.2.contMDiff_dualFrame ij.2)) hAB, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [mapCLM_bundleTensorCovector_bundleProduct]

/-! ### Linearity -/

omit h in
/-- The product is additive in the first factor. -/
theorem bundleProduct_add_left {S' : BundleDistribution I M F V} (h : NoOppositeCovectors S T)
    (h' : NoOppositeCovectors S' T) :
    (S + S').bundleProduct T (h.add_left h') = S.bundleProduct T h + S'.bundleProduct T h' := by
  refine ((eq_bundleProduct_iff _).2 fun α β hα hβ ↦ ?_).symm
  rw [map_add, mapCLM_bundleTensorCovector_bundleProduct, mapCLM_bundleTensorCovector_bundleProduct,
    product_congr (map_add (mapCLM hα) S S') rfl,
    product_add_left (h.mapCLM_mapCLM hα hβ) (h'.mapCLM_mapCLM hα hβ)]

omit h in
/-- The product is additive in the second factor. -/
theorem bundleProduct_add_right {T' : BundleDistribution I M F' W} (h : NoOppositeCovectors S T)
    (h' : NoOppositeCovectors S T') :
    S.bundleProduct (T + T') (h.add_right h') = S.bundleProduct T h + S.bundleProduct T' h' := by
  refine ((eq_bundleProduct_iff _).2 fun α β hα hβ ↦ ?_).symm
  rw [map_add, mapCLM_bundleTensorCovector_bundleProduct, mapCLM_bundleTensorCovector_bundleProduct,
    product_congr rfl (map_add (mapCLM hβ) T T'),
    product_add_right (h.mapCLM_mapCLM hα hβ) (h'.mapCLM_mapCLM hα hβ)]

/-- The product is homogeneous in the first factor. -/
theorem bundleProduct_smul_left (a : ℝ) :
    (a • S).bundleProduct T (h.smul_left a) = a • S.bundleProduct T h := by
  refine ((eq_bundleProduct_iff _).2 fun α β hα hβ ↦ ?_).symm
  rw [map_smul, mapCLM_bundleTensorCovector_bundleProduct,
    product_congr (map_smul (mapCLM hα) a S) rfl, product_smul_left a (h.mapCLM_mapCLM hα hβ)]

/-- The product is homogeneous in the second factor. -/
theorem bundleProduct_smul_right (a : ℝ) :
    S.bundleProduct (a • T) (h.smul_right a) = a • S.bundleProduct T h := by
  refine ((eq_bundleProduct_iff _).2 fun α β hα hβ ↦ ?_).symm
  rw [map_smul, mapCLM_bundleTensorCovector_bundleProduct,
    product_congr rfl (map_smul (mapCLM hβ) a T), product_smul_right a (h.mapCLM_mapCLM hα hβ)]

omit h in
/-- The product with zero on the left vanishes. -/
@[simp]
theorem bundleProduct_zero_left (h : NoOppositeCovectors (0 : BundleDistribution I M F V) T) :
    bundleProduct 0 T h = 0 := by
  refine ((eq_bundleProduct_iff h).2 fun α β hα hβ ↦ ?_).symm
  rw [map_zero, product_congr (map_zero (mapCLM hα)) rfl, product_zero_left]

omit h in
/-- The product with zero on the right vanishes. -/
@[simp]
theorem bundleProduct_zero_right (h : NoOppositeCovectors S (0 : BundleDistribution I M F' W)) :
    S.bundleProduct 0 h = 0 := by
  refine ((eq_bundleProduct_iff h).2 fun α β hα hβ ↦ ?_).symm
  rw [map_zero, product_congr rfl (map_zero (mapCLM hβ)), product_zero_right]

omit h in
/-- The product is additive over finite sums in the first factor. -/
theorem bundleProduct_sum_left {ι : Type*} (s : Finset ι) (S : ι → BundleDistribution I M F V)
    (h : ∀ i, NoOppositeCovectors (S i) T) :
    (∑ i ∈ s, S i).bundleProduct T (NoOppositeCovectors.sum_left s h) =
      ∑ i ∈ s, (S i).bundleProduct T (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [bundleProduct_add_left (h a) (NoOppositeCovectors.sum_left s h), ih]

omit h in
/-- The product is additive over finite sums in the second factor. -/
theorem bundleProduct_sum_right {ι : Type*} (s : Finset ι) (T : ι → BundleDistribution I M F' W)
    (h : ∀ i, NoOppositeCovectors S (T i)) :
    S.bundleProduct (∑ i ∈ s, T i) (NoOppositeCovectors.sum_right s h) =
      ∑ i ∈ s, S.bundleProduct (T i) (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [bundleProduct_add_right (h a) (NoOppositeCovectors.sum_right s h), ih]

/-! ### The wave front set of the product -/

/-- *The wave front set of a product* (Hörmander I, Theorem 8.2.10, for distributional sections of
vector bundles). If no covector $`(x, \xi)` of the wave front set of {lean}`S` has its opposite
$`(x, -\xi)` in the wave front set of {lean}`T`, then every covector $`(x, \zeta)` of the wave front
set of $`S T` is a sum $`\zeta = \xi + \eta`, where $`\xi` is $`0` or a covector of
$`\operatorname{WF}(S)` at $`x`, and $`\eta` is $`0` or a covector of $`\operatorname{WF}(T)` at
$`x`. -/
theorem waveFrontSet_bundleProduct_subset :
    BundleTest.waveFrontSet I (S.bundleProduct T h) ⊆
      {p | p.snd ∈ insert 0 {ξ | TotalSpace.mk p.proj ξ ∈ BundleTest.waveFrontSet I S} +
        insert 0 {η | TotalSpace.mk p.proj η ∈ BundleTest.waveFrontSet I T}} := by
  rintro ⟨x, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  by_contra hcon
  refine hns ?_
  obtain ⟨d, hd⟩ := Opens.mem_iSup.1
    ((iSup_frameSet I F V F' W).symm ▸ Opens.mem_top x : x ∈ ⨆ d, frameSet d)
  -- Near `x`, the product is the local product of the pair of cut-off frames `d`.
  rw [bundleProduct, BundleTest.isMicrolocallySmoothAt_glue_iff _ _ hd]
  refine BundleTest.IsMicrolocallySmoothAt.sum _ fun i _ ↦
    BundleTest.IsMicrolocallySmoothAt.sum _ fun j _ ↦ ?_
  rw [mapCLM_eq_localOperatorDualCLM]
  refine BundleTest.IsMicrolocallySmoothAt.localOperatorDualCLM_mapLinearMap _ ?_
  -- The product of the contractions is microlocally smooth at `ζ`, by the scalar bound, since the
  -- contractions do not enlarge the wave front sets.
  by_contra hns'
  obtain ⟨a, ha, b, hb, hab⟩ := waveFrontSet_product_subset _
    (BundleTest.mem_waveFrontSet_iff.2 ⟨hζ, hns'⟩)
  refine hcon ⟨a, ?_, b, ?_, hab⟩
  · exact ha.imp_right fun ha ↦ waveFrontSet_mapCLM_subset _ S ha
  · exact hb.imp_right fun hb ↦ waveFrontSet_mapCLM_subset _ T hb

/-- *The singular support of a product.* The product $`S T` is smooth wherever both {lean}`S` and
{lean}`T` are: its singular support lies in the union of theirs. -/
theorem singularSupport_bundleProduct_subset :
    BundleTest.singularSupport I (S.bundleProduct T h) ⊆
      BundleTest.singularSupport I S ∪ BundleTest.singularSupport I T := by
  rw [← BundleTest.proj_image_waveFrontSet, ← BundleTest.proj_image_waveFrontSet,
    ← BundleTest.proj_image_waveFrontSet]
  rintro _ ⟨⟨x, ζ⟩, hp, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := waveFrontSet_bundleProduct_subset h hp
  -- The covector `ζ = a + b` is nonzero, so `a` or `b` is a covector of a wave front set.
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact ((BundleTest.mem_waveFrontSet_iff.1 hp).1 (by simpa using hab.symm)).elim
    · exact Or.inr ⟨_, hb, rfl⟩
  · exact Or.inl ⟨_, ha, rfl⟩

/-- *The wave front set of a product in a fixed cone.* If $`\operatorname{WF}(S) \subseteq \Gamma_1`
and $`\operatorname{WF}(T) \subseteq \Gamma_2`, then the wave front set of the product $`S T` of
distributional sections lies in the cone {lean}`productCone Γ₁ Γ₂`, which does not depend on
{lean}`S` and {lean}`T`. -/
theorem waveFrontSet_bundleProduct_subset_productCone {Γ₁ Γ₂ : Set (CotangentBundle I M)}
    (hS : BundleTest.waveFrontSet I S ⊆ Γ₁) (hT : BundleTest.waveFrontSet I T ⊆ Γ₂) :
    BundleTest.waveFrontSet I (S.bundleProduct T h) ⊆ productCone Γ₁ Γ₂ := by
  intro p hp
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_bundleProduct_subset h hp
  exact mem_productCone.2 ⟨(BundleTest.mem_waveFrontSet_iff.1 hp).1, ξ, η,
    (mem_insert_iff.1 hξ).imp_right fun h ↦ hS h, (mem_insert_iff.1 hη).imp_right fun h ↦ hT h,
    hξη⟩

/-! ### Products with smooth sections -/

section OfSection

variable [SigmaCompactSpace M]

/-- *The product with a smooth section.* The product of a smooth section {lean}`u` of {lean}`V`,
viewed as a distributional section, with a distributional section {lean}`T` of {lean}`W` is
$`u \otimes T`, the image of {lean}`T` under the bundle map $`w \mapsto u x \otimes w`. -/
@[simp]
theorem ofSection_bundleProduct (u : Cₛ^∞⟮I; F, V⟯) (T : BundleDistribution I M F' W)
    (h : NoOppositeCovectors (ofSection I F u) T) :
    (ofSection I F u).bundleProduct T h =
      mapCLM ((contMDiff_bundleTmul (IB := I) (n := ∞) (E₁ := V) (E₂ := W)).clm_bundle_apply
        u.contMDiff) T := by
  refine ((eq_bundleProduct_iff h).2 fun α β hα hβ ↦ ?_).symm
  have hαu : ofSection I ℝ (W := Trivial M ℝ) (fun x ↦ α x (u x)) =
      ofSection I ℝ (W := Trivial M ℝ) (contractSection hα u) :=
    congrArg _ (funext fun x ↦ (contractSection_apply hα u x).symm)
  rw [mapCLM_comp, mapCLM_eq_sum_smulLeftDualCLM _ (Finset.univ : Finset Unit)
      (fun _ ↦ contractSection hα u) (fun _ ↦ hβ) fun x ↦ ?_,
    product_congr ((mapCLM_ofSection hα u.contMDiff.continuous).trans hαu) rfl, ofSection_product]
  · simp
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    simp [bundleTmul_apply]

/-- *The product with a smooth section, on the right.* The product of a distributional section
{lean}`S` of {lean}`V` with a smooth section {lean}`u` of {lean}`W`, viewed as a distributional
section, is $`S \otimes u`, the image of {lean}`S` under the bundle map $`v \mapsto v \otimes u x`.
-/
@[simp]
theorem bundleProduct_ofSection (S : BundleDistribution I M F V) (u : Cₛ^∞⟮I; F', W⟯)
    (h : NoOppositeCovectors S (ofSection I F' u)) :
    S.bundleProduct (ofSection I F' u) h =
      mapCLM (contMDiff_bundleTmulRight (V := V) u.contMDiff) S := by
  refine ((eq_bundleProduct_iff h).2 fun α β hα hβ ↦ ?_).symm
  have hβu : ofSection I ℝ (W := Trivial M ℝ) (fun x ↦ β x (u x)) =
      ofSection I ℝ (W := Trivial M ℝ) (contractSection hβ u) :=
    congrArg _ (funext fun x ↦ (contractSection_apply hβ u x).symm)
  rw [mapCLM_comp, mapCLM_eq_sum_smulLeftDualCLM _ (Finset.univ : Finset Unit)
      (fun _ ↦ contractSection hβ u) (fun _ ↦ hα) fun x ↦ ?_,
    product_congr rfl ((mapCLM_ofSection hβ u.contMDiff.continuous).trans hβu), product_ofSection]
  · simp
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [mul_comm]

end OfSection

end BundleDistribution

end TauCeti
