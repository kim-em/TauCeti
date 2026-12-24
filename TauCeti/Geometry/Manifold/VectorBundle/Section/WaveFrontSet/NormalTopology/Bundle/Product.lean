/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleProduct
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Product
import TauCeti.Geometry.Manifold.BumpFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the product of distributional sections in the normal topology

Let $`M` be a manifold without boundary modelled on a finite-dimensional real inner product space,
$`V` and $`W` smooth real vector bundles of finite rank over $`M`, and $`\Gamma_1` and $`\Gamma_2`
cones of nonzero covectors of $`M`, closed in the complement of the zero section, such that no
covector $`(x, \xi)` of $`\Gamma_1` is opposite to a covector $`(x, -\xi)` of $`\Gamma_2`. Then any
$`S \in \mathcal{D}'_{\Gamma_1}(M; V)` and $`T \in \mathcal{D}'_{\Gamma_2}(M; W)` have a product
$`S T` ({name}`TauCeti.BundleDistribution.bundleProduct`), a distributional section of
$`V \otimes W` whose wave front set lies in the fixed cone $`\Gamma_1 + \Gamma_2`
({name}`TauCeti.BundleDistribution.productCone`,
{name}`TauCeti.BundleDistribution.waveFrontSet_bundleProduct_subset_productCone`). This file proves
that the product is separately continuous for the normal topologies of Hörmander's spaces of
distributional sections: for fixed $`T`, and for fixed $`S`,

$`\cdot\, T`, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma_1}(M; V)` to
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)`
({forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`), $`S\, \cdot`, a
continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_{\Gamma_2}(M; W)` to
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)`
({forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductLeftCLM`),

and that it is *hypocontinuous*: the maps $`T \mapsto (S \mapsto S T)`
({forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`) and
$`S \mapsto (T \mapsto S T)`
({forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductLeftCLM`) are
continuous into the spaces of continuous linear maps with the topology of uniform convergence on
bounded sets. This is the bundle version of the scalar statements
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productRightCLM` and
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_productLeftCLM`.

## The argument

The normal topology of $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)` is induced by the
contractions with the smooth sections $`\gamma` of $`(V \otimes W)^*`
({name}`TauCeti.BundleDistribution.BundleWaveFrontSpace.isInducing_contractCLM`), and that of the
scalar space $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M)` is local on $`M`
({name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.isInducing_smulLeftCLM`), both for the
topologies themselves and for the topologies of bounded convergence of continuous linear maps into
them. Near a point $`x_0`, take cut-off frames $`e_i` of $`V` and $`f_j` of $`W` with dual frames
$`\varepsilon^i` and $`\varphi^j`, and a smooth function $`\rho`, equal to $`1` near $`x_0`,
supported where both cutoffs are $`1`. Then
$`\rho \gamma = \sum_{i j} \rho\, \gamma(e_i \otimes f_j)\, \varepsilon^i \otimes \varphi^j`, and
since the contraction of $`S T` with $`\varepsilon^i \otimes \varphi^j` is the scalar product
$`\langle S, \varepsilon^i\rangle \langle T, \varphi^j\rangle`
({name}`TauCeti.BundleDistribution.mapCLM_bundleTensorCovector_bundleProduct`),

$`\rho \langle S T, \gamma\rangle = \sum_{i j} \rho\, \gamma(e_i \otimes f_j) \langle S, \varepsilon^i\rangle \langle T, \varphi^j\rangle`.

Each term is a contraction, continuous by definition of the normal topology, followed by the
scalar product with a contraction of the other factor, separately continuous and hypocontinuous by
the scalar statements, and multiplication by a smooth function, continuous by
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`.

## Main declarations

* {forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`,
  {forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductLeftCLM`: the product as a
  continuous linear map in each factor, with
  {forward (full := TauCeti.BundleDistribution.BundleWaveFrontSpace.toBundleDistribution_bundleProductRightCLM)}`toBundleDistribution_bundleProductRightCLM`,
  {forward (full := TauCeti.BundleDistribution.BundleWaveFrontSpace.toBundleDistribution_bundleProductLeftCLM)}`toBundleDistribution_bundleProductLeftCLM`
  and
  {forward (full := TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductLeftCLM_apply)}`bundleProductLeftCLM_apply`.
* {forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`,
  {forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductLeftCLM`:
  hypocontinuity of the product.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition, Springer,
  1990, Theorem 8.2.10 (the product of distributions and its wave front set) and §8.2 (the space
  $`\mathcal{D}'_{\Gamma}` on a manifold and for vector bundles, through local coordinates and
  trivializations).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 6.3 (hypocontinuity of the product in the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology TensorProduct

namespace TauCeti.BundleDistribution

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
  [MeasurableSpace E] [BorelSpace E]
  {S : BundleDistribution I M F V} {T : BundleDistribution I M F' W}
  {Γ₁ Γ₂ : Set (CotangentBundle I M)}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [LindelofSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)] [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)]
  [∀ x, AddCommGroup (V x)] [∀ x, AddCommGroup (W x)]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [∀ x, Module ℝ (W x)] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W I] in
/-- Near every point there are cut-off frames of {lean}`V` and {lean}`W` and a smooth function,
equal to $`1` near the point, supported where both cutoffs are $`1`. -/
private theorem exists_frameCutoff_eventuallyEq_one (x₀ : M) :
    ∃ (d : FrameCutoff I F V × FrameCutoff I F' W) (ρ : C^∞⟮I, M; ℝ⟯), ρ =ᶠ[𝓝 x₀] 1 ∧
      ∀ x, ρ x ≠ 0 → d.1.cutoff x = 1 ∧ d.2.cutoff x = 1 := by
  obtain ⟨d₁, hd₁⟩ := FrameCutoff.exists_mem_interior (I := I) F V x₀
  obtain ⟨d₂, hd₂⟩ := FrameCutoff.exists_mem_interior (I := I) F' W x₀
  obtain ⟨ρ, hρs, hρ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I) (n := ∞)
    ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hd₁, hd₂⟩)
  exact ⟨(d₁, d₂), ρ, hρ1, fun x hx ↦ ⟨interior_subset (hρs (subset_tsupport _ hx)).1,
    interior_subset (hρs (subset_tsupport _ hx)).2⟩⟩

namespace BundleWaveFrontSpace

omit [MeasurableSpace E] [BorelSpace E] [∀ x, TopologicalSpace (V x ⊗[ℝ] W x)]
  [∀ x, IsModuleTopology ℝ (V x ⊗[ℝ] W x)] [LindelofSpace M]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- Cones without opposite covectors give distributional sections satisfying Hörmander's condition
for the product. -/
theorem noOppositeCovectors_toBundleDistribution
    (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂) (u : BundleWaveFrontSpace F V Γ₁)
    (v : BundleWaveFrontSpace F' W Γ₂) :
    NoOppositeCovectors u.toBundleDistribution v.toBundleDistribution :=
  noOppositeCovectors_iff.2 fun _ _ hu hv ↦ hopp _ (u.waveFrontSet_toBundleDistribution_subset hu)
    (v.waveFrontSet_toBundleDistribution_subset hv)

variable (hΓ₁ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₁))
  (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₁)
  (hΓ₁0 : ∀ p ∈ Γ₁, p.snd ≠ 0)
  (hΓ₂ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ₂))
  (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ₂)
  (hΓ₂0 : ∀ p ∈ Γ₂, p.snd ≠ 0)
  (hopp : ∀ p ∈ Γ₁, TotalSpace.mk p.proj (-p.snd) ∉ Γ₂)

/-- The product of an element of $`\mathcal{D}'_{\Gamma_1}(M; V)` and an element of
$`\mathcal{D}'_{\Gamma_2}(M; W)`, as an element of
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)`. -/
private def bundleProductMk (u : BundleWaveFrontSpace F V Γ₁) (v : BundleWaveFrontSpace F' W Γ₂) :
    BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x) (productCone Γ₁ Γ₂) :=
  mk (u.toBundleDistribution.bundleProduct v.toBundleDistribution
      (noOppositeCovectors_toBundleDistribution hopp u v))
    (waveFrontSet_bundleProduct_subset_productCone _ u.waveFrontSet_toBundleDistribution_subset
      v.waveFrontSet_toBundleDistribution_subset)

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 in
/-- *The product in a pair of cut-off frames*, on Hörmander's spaces: near every point {lean}`x₀`
there are cut-off frames $`e_i`, $`f_j` and a smooth function $`\rho`, equal to $`1` near
{lean}`x₀`, such that the contraction of $`u v` with {lean}`γ`, multiplied by $`\rho`, is
$`\sum_{i j} \rho\, \gamma(e_i \otimes f_j) \langle u, \varepsilon^i\rangle \langle v, \varphi^j\rangle`.
-/
private theorem exists_smulLeftCLM_contractCLM_bundleProduct
    {γ : ∀ x, V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x}
    (hγ : ContMDiff I (I.prod 𝓘(ℝ, ProjectiveTensor ℝ F F' →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (ProjectiveTensor ℝ F F' →L[ℝ] ℝ)
        (E := fun x ↦ V x ⊗[ℝ] W x →L[ℝ] Trivial M ℝ x) x (γ x)))
    (x₀ : M) :
    ∃ (d : FrameCutoff I F V × FrameCutoff I F' W) (ρ : C^∞⟮I, M; ℝ⟯), ρ =ᶠ[𝓝 x₀] 1 ∧
      ∀ (u : BundleWaveFrontSpace F V Γ₁) (v : BundleWaveFrontSpace F' W Γ₂),
        ScalarWaveFrontSpace.smulLeftCLM ρ (contractCLM hγ (bundleProductMk hopp u v)) =
          ∑ i, ∑ j, ScalarWaveFrontSpace.smulLeftCLM
            (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j)))
            (ScalarWaveFrontSpace.productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
              (contractCLM (d.2.contMDiff_dualFrame j) v)
              (contractCLM (d.1.contMDiff_dualFrame i) u)) := by
  obtain ⟨d, ρ, hρ1, hρ⟩ := exists_frameCutoff_eventuallyEq_one (I := I) (F := F) (V := V)
    (F' := F') (W := W) x₀
  refine ⟨d, ρ, hρ1, fun u v ↦ BundleTest.ChartWaveFrontSpace.ext ?_⟩
  simp only [BundleTest.ChartWaveFrontSpace.toFunctional_sum,
    ScalarWaveFrontSpace.toFunctional_smulLeftCLM, toFunctional_contractCLM,
    ScalarWaveFrontSpace.toFunctional_productRightCLM, bundleProductMk, toBundleDistribution_mk]
  exact smulLeftDualCLM_mapCLM_bundleProduct _ d hρ hγ

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Continuity of the product of distributional sections in the normal topology.* Let {lean}`Γ₁`
and {lean}`Γ₂` be cones of nonzero covectors of {lean}`M`, closed in the complement of the zero
section, with no covector of {lean}`Γ₁` opposite to a covector of {lean}`Γ₂`. For a fixed
$`v \in \mathcal{D}'_{\Gamma_2}(M; W)`, the product $`u \mapsto u v` of distributional sections
({name}`TauCeti.BundleDistribution.bundleProduct`) is a continuous linear map from
$`\mathcal{D}'_{\Gamma_1}(M; V)` to $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)`, where
$`\Gamma_1 + \Gamma_2` ({name}`TauCeti.BundleDistribution.productCone`) consists of the nonzero
covectors $`\xi + \eta` at points $`x`, with $`\xi` either $`0` or a covector of {lean}`Γ₁` at $`x`,
and $`\eta` either $`0` or a covector of {lean}`Γ₂` at $`x`. -/
def bundleProductRightCLM (v : BundleWaveFrontSpace F' W Γ₂) :
    BundleWaveFrontSpace F V Γ₁ →L[ℝ]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x)
        (productCone Γ₁ Γ₂) where
  toFun u := bundleProductMk hopp u v
  map_add' u u' := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_add]
    exact bundleProduct_add_left _ _)
  map_smul' a u := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact bundleProduct_smul_left _ a)
  cont := continuous_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun x₀ ↦ by
      obtain ⟨d, ρ, hρ1, hρ⟩ :=
        exists_smulLeftCLM_contractCLM_bundleProduct hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
      refine ⟨ρ, hρ1, (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))) ∘L
          ScalarWaveFrontSpace.productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
            (contractCLM (d.2.contMDiff_dualFrame j) v) ∘L
          contractCLM (d.1.contMDiff_dualFrame i)).continuous).congr fun u ↦ ?_⟩
      exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
@[simp]
theorem toBundleDistribution_bundleProductRightCLM (v : BundleWaveFrontSpace F' W Γ₂)
    (u : BundleWaveFrontSpace F V Γ₁) :
    (bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u).toBundleDistribution =
      u.toBundleDistribution.bundleProduct v.toBundleDistribution
        (noOppositeCovectors_toBundleDistribution hopp u v) :=
  toBundleDistribution_mk _ _

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Continuity of the product of distributional sections in the second factor.* Under the
hypotheses of {name}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`, for a
fixed $`u \in \mathcal{D}'_{\Gamma_1}(M; V)` the product $`v \mapsto u v`
({name}`TauCeti.BundleDistribution.bundleProduct`) is a continuous linear map from
$`\mathcal{D}'_{\Gamma_2}(M; W)` to $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)`. -/
def bundleProductLeftCLM (u : BundleWaveFrontSpace F V Γ₁) :
    BundleWaveFrontSpace F' W Γ₂ →L[ℝ]
      BundleWaveFrontSpace (ProjectiveTensor ℝ F F') (fun x ↦ V x ⊗[ℝ] W x)
        (productCone Γ₁ Γ₂) where
  toFun v := bundleProductMk hopp u v
  map_add' v v' := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_add]
    exact bundleProduct_add_right _ _)
  map_smul' a v := ext (by
    simp only [bundleProductMk, toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact bundleProduct_smul_right _ a)
  cont := continuous_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun x₀ ↦ by
      obtain ⟨d, ρ, hρ1, hρ⟩ :=
        exists_smulLeftCLM_contractCLM_bundleProduct hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
      refine ⟨ρ, hρ1, (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM
          (ρ * contractSection hγ (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))) ∘L
          ScalarWaveFrontSpace.productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp
            (contractCLM (d.1.contMDiff_dualFrame i) u) ∘L
          contractCLM (d.2.contMDiff_dualFrame j)).continuous).congr fun v ↦ ?_⟩
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ScalarWaveFrontSpace.productLeftCLM_apply]
      exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
@[simp]
theorem toBundleDistribution_bundleProductLeftCLM (u : BundleWaveFrontSpace F V Γ₁)
    (v : BundleWaveFrontSpace F' W Γ₂) :
    (bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v).toBundleDistribution =
      u.toBundleDistribution.bundleProduct v.toBundleDistribution
        (noOppositeCovectors_toBundleDistribution hopp u v) :=
  toBundleDistribution_mk _ _

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- The two partial maps of the product agree:
{lean}`bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v = bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u`,
both being the product $`u v`. -/
theorem bundleProductLeftCLM_apply (u : BundleWaveFrontSpace F V Γ₁)
    (v : BundleWaveFrontSpace F' W Γ₂) :
    bundleProductLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v =
      bundleProductRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u :=
  (rfl)

/-! ### Hypocontinuity -/

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Hypocontinuity of the product of distributional sections, second factor.* Under the hypotheses
of {name}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`, the map
$`v \mapsto (u \mapsto u v)` is continuous from $`\mathcal{D}'_{\Gamma_2}(M; W)` to the continuous
linear maps from $`\mathcal{D}'_{\Gamma_1}(M; V)` to
$`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)` over $`\mathbb{R}` with the topology of
uniform convergence on bounded sets: as $`v` tends to $`0`, $`u v` tends to $`0` uniformly for $`u`
in a bounded set of $`\mathcal{D}'_{\Gamma_1}(M; V)`. -/
theorem continuous_bundleProductRightCLM :
    Continuous (bundleProductRightCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) := by
  refine continuous_clm_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM fun x₀ ↦ ?_
  obtain ⟨d, ρ, hρ1, hρ⟩ :=
    exists_smulLeftCLM_contractCLM_bundleProduct hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
  refine ⟨ρ, hρ1, ?_⟩
  -- In the frames, `v ↦ ρ ⟨(· v), γ⟩` is a finite sum of scalar products with the contractions of
  -- `v`, which depend continuously on `v` by hypocontinuity of the scalar product.
  refine (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((ContinuousLinearMap.precomp _ (contractCLM (d.1.contMDiff_dualFrame i))).continuous.comp
      ((ContinuousLinearMap.postcomp _ (ScalarWaveFrontSpace.smulLeftCLM
        (ρ * contractSection hγ
          (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))))).continuous.comp
        ((ScalarWaveFrontSpace.continuous_productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          hopp).comp (contractCLM (d.2.contMDiff_dualFrame j)).continuous)))).congr fun v ↦ ?_
  ext1 u
  simp only [_root_.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  exact (hρ u v).symm

include hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp in
/-- *Hypocontinuity of the product of distributional sections, first factor.* Under the hypotheses
of {name}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductRightCLM`, the map
$`u \mapsto (v \mapsto u v)`
({name}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundleProductLeftCLM`) is continuous from
$`\mathcal{D}'_{\Gamma_1}(M; V)` to the continuous linear maps from $`\mathcal{D}'_{\Gamma_2}(M; W)`
to $`\mathcal{D}'_{\Gamma_1 + \Gamma_2}(M; V \otimes W)` over $`\mathbb{R}` with the topology of
uniform convergence on bounded sets: as $`u` tends to $`0`, $`u v` tends to $`0` uniformly for $`v`
in a bounded set of $`\mathcal{D}'_{\Gamma_2}(M; W)`. Together with
{name}`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_bundleProductRightCLM`, the
product is hypocontinuous (Brouder, Dang and Hélein, Theorem 6.3). -/
theorem continuous_bundleProductLeftCLM :
    Continuous (bundleProductLeftCLM (F := F) (V := V) (F' := F') (W := W)
      hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) := by
  refine continuous_clm_iff.2 fun γ hγ ↦
    ScalarWaveFrontSpace.continuous_clm_of_forall_continuous_smulLeftCLM fun x₀ ↦ ?_
  obtain ⟨d, ρ, hρ1, hρ⟩ :=
    exists_smulLeftCLM_contractCLM_bundleProduct hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp hγ x₀
  refine ⟨ρ, hρ1, ?_⟩
  -- In the frames, `u ↦ ρ ⟨(u ·), γ⟩` is a finite sum of scalar products with the contractions of
  -- `u`, which depend continuously on `u` by hypocontinuity of the scalar product.
  refine (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    ((ContinuousLinearMap.precomp _ (contractCLM (d.2.contMDiff_dualFrame j))).continuous.comp
      ((ContinuousLinearMap.postcomp _ (ScalarWaveFrontSpace.smulLeftCLM
        (ρ * contractSection hγ
          (ContMDiffSection.tmul (d.1.frame i) (d.2.frame j))))).continuous.comp
        ((ScalarWaveFrontSpace.continuous_productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0
          hopp).comp (contractCLM (d.1.contMDiff_dualFrame i)).continuous)))).congr fun u ↦ ?_
  ext1 v
  simp only [_root_.sum_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans (hρ u v).symm
  exact congrArg (ScalarWaveFrontSpace.smulLeftCLM _)
    (ScalarWaveFrontSpace.productLeftCLM_apply hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp _ _)

end BundleWaveFrontSpace

end TauCeti.BundleDistribution
