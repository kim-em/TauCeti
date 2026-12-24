/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SelfAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor.Density
import TauCeti.LinearAlgebra.LinearPMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The rough Laplacian of an external tensor product is a tensor sum

Let $`M` and $`N` be closed manifolds with smooth Riemannian metrics, give $`M \times N` the product
metric, and let $`\nabla^1` and $`\nabla^2` be smooth connections on vector bundles $`V \to M` and
$`W \to N` with smooth fibre metrics. The rough Laplacians $`\Delta_V`, $`\Delta_W` and
$`\Delta_{V \boxtimes W}` of $`\nabla^1`, $`\nabla^2` and of the external tensor product connection
$`\nabla^1 \boxtimes \nabla^2` are self-adjoint operators on the $`L^2` spaces of sections
({name}`CovariantDerivative.SobolevH1.roughLaplacian`). On smooth sections
$`\nabla\cdot\nabla (s \otimes t) = (\nabla\cdot\nabla s) \otimes t + s \otimes (\nabla\cdot\nabla t)`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ExternalTensor")}`CovariantDerivative.roughLaplacian_externalTensor_tmul`).
This file proves the corresponding identity of self-adjoint operators,

$`\Delta_{V \boxtimes W} = \Delta_V \otimes 1 + 1 \otimes \Delta_W`,

with its natural domain, the intersection of the domains of $`\Delta_V \otimes 1` and
$`1 \otimes \Delta_W`.

* *The Leibniz rule.* If $`f` lies in the domain of $`\Delta_V` and $`g` in that of $`\Delta_W`,
  then the section $`f \otimes g : (x, y) \mapsto f x \otimes g y` of $`V \boxtimes W` lies in the
  domain of $`\Delta_{V \boxtimes W}`, and
  $`\Delta_{V \boxtimes W} (f \otimes g) = \Delta_V f \otimes g + f \otimes \Delta_W g`
  ({forward}`CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_externalTensor`). This is the
  weak Leibniz rule {name}`CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_inner` for the
  energy forms.
* *The eigenbasis.* Let $`b` and $`b'` be Hilbert bases of $`L^2(V)` and $`L^2(W)` of eigenvectors
  of $`\Delta_V` and $`\Delta_W`, with eigenvalues $`\mu i` and $`\nu j`, as provided by
  {name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum")}`CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul`
  for metric connections. Through the unitary
  $`U : L^2(V) \mathbin{\hat{\otimes}} L^2(W) \simeq L^2(V \boxtimes W)` sending $`s \otimes t` to
  $`(x, y) \mapsto s x \otimes t y` ({name}`TauCeti.LpSection.completedTensorProdEquiv`, transported
  to the Riemannian volume of $`M \times N` along {name}`TauCeti.riemannianVolume_prod`), they give
  the Hilbert basis $`B = U \circ (b \otimes b')` of $`L^2(V \boxtimes W)`. By the Leibniz rule
  $`B(i, j)` is an eigenvector of $`\Delta_{V \boxtimes W}` with eigenvalue $`\mu i + \nu j`, and a
  self-adjoint operator with a Hilbert basis of eigenvectors is the diagonal operator of its
  eigenvalues ({name}`IsSelfAdjoint.eq_diagonalPMap`), so $`\Delta_{V \boxtimes W}` is the diagonal
  operator with coefficients $`\mu i + \nu j` in $`B`
  ({forward}`CovariantDerivative.SobolevH1.roughLaplacian_externalTensor_eq_diagonalPMap`).
* *The tensor sum.* As for
  {name (scope := "TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic")}`HilbertBasis.gradedTensorSum`,
  the amplifications $`\Delta_V \otimes 1` and $`1 \otimes \Delta_W` are represented by the diagonal
  operators with coefficients $`\mu i` and $`\nu j` in $`B`. Since the eigenvalues are nonnegative,
  the domain of the diagonal operator with coefficients $`\mu i + \nu j` is the intersection of
  their domains ({name}`HilbertBasis.diagonalPMap_add_diagonalPMap_of_nonneg`), which gives
  $`\Delta_{V \boxtimes W} = \Delta_V \otimes 1 + 1 \otimes \Delta_W` as partial linear maps,
  domains included
  ({forward (full := CovariantDerivative.SobolevH1.roughLaplacian_externalTensor_eq_diagonalPMap_add_diagonalPMap)}`roughLaplacian_externalTensor_eq_diagonalPMap_add_diagonalPMap`
  in the namespace {name}`CovariantDerivative.SobolevH1`).

In particular the vectors $`B(i, j)` are eigenvectors of the shifted Laplacian
$`L = 1 + \nabla\cdot\nabla` of $`V \boxtimes W` with the eigenvalues
$`(\mu i + 1) + (\nu j + 1) - 1` of $`L_V \otimes 1 + 1 \otimes L_W - 1`; the spectral truncations
of
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Truncation")}`CovariantDerivative.SobolevH1.hasFiniteRange_projection_setOf_add_add_one_le`
are the coordinate projections onto those with $`\mu i + \nu j + 1 \le R^2`. No metric compatibility
of the connections is needed.

## Main results

* {forward}`CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_externalTensor`: the Leibniz rule
  $`\Delta (f \otimes g) = \Delta f \otimes g + f \otimes \Delta g` for the $`L^2` realizations.
* {forward}`CovariantDerivative.SobolevH1.roughLaplacian_externalTensor_eq_diagonalPMap`: in the
  product of eigenbases of the factors, $`\Delta_{V \boxtimes W}` is diagonal with eigenvalues
  $`\mu i + \nu j`.
* {forward}`CovariantDerivative.SobolevH1.roughLaplacian_externalTensor_eq_diagonalPMap_add_diagonalPMap`:
  $`\Delta_{V \boxtimes W} = \Delta_V \otimes 1 + 1 \otimes \Delta_W`.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators and the operator
  $`A \otimes 1 + 1 \otimes B`).
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.Manifold UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace HM M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  {cov₁ : CovariantDerivative I F V} {cov₂ : CovariantDerivative J G W}

namespace SobolevH1

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [IsContMDiffRiemannianBundle I ∞ EM (fun x : M ↦ TangentSpace I x)]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N] [IsContMDiffRiemannianBundle J ∞ EN (fun y : N ↦ TangentSpace J y)]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [IsContinuousRiemannianBundle F V]
  [ContMDiffVectorBundle ∞ G W J] [IsContMDiffRiemannianBundle J ∞ G W]
  [IsContinuousRiemannianBundle G W]
  [IsContinuousRiemannianBundle (ProjectiveTensor ℝ F G) (ExternalTensor ℝ V W)]
  [ContMDiffCovariantDerivative cov₁ ∞] [ContMDiffCovariantDerivative cov₂ ∞]

/-- A smooth metric on the tangent bundle of {lean}`M` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTensorSumLeft :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth metric on the tangent bundle of {lean}`N` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceTensorSumRight :
    IsContinuousRiemannianBundle EN (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    (F := EN) (V := fun y : N ↦ TangentSpace J y)

/-- *The Leibniz rule for the rough Laplacian of an external tensor product.* If $`\Delta_V f = f'`
and $`\Delta_W g = g'` for the rough Laplacians of $`\nabla^1` and $`\nabla^2`, then the section
$`f \otimes g : (x, y) \mapsto f x \otimes g y` of $`V \boxtimes W` lies in the domain of the rough
Laplacian of $`\nabla^1 \boxtimes \nabla^2`, with
$`\Delta_{V \boxtimes W} (f \otimes g) = f' \otimes g + f \otimes g'`.
-/
theorem mem_graph_roughLaplacian_externalTensor {f f' : LpSection ℝ F V 2 (riemannianVolume I M)}
    {g g' : LpSection ℝ G W 2 (riemannianVolume J N)} (hf : (f, f') ∈ (roughLaplacian cov₁).graph)
    (hg : (g, g') ∈ (roughLaplacian cov₂).graph) :
    (LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.prodTmul f g),
      LpSection.castₗᵢ riemannianVolume_prod.symm
        (LpSection.prodTmul f' g + LpSection.prodTmul f g')) ∈
      (roughLaplacian (cov₁.externalTensor cov₂)).graph := by
  obtain ⟨u, rfl, hu⟩ := mem_graph_roughLaplacian_iff.1 hf
  obtain ⟨v, rfl, hv⟩ := mem_graph_roughLaplacian_iff.1 hg
  exact mem_graph_roughLaplacian_iff.2 ⟨externalTensor cov₁ cov₂ u v,
    toLp_externalTensor cov₁ cov₂ u v, energyForm_externalTensor_eq_inner cov₁ cov₂ hu hv⟩

variable {ι κ : Type*} {b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}
  {b' : HilbertBasis κ ℝ (LpSection ℝ G W 2 (riemannianVolume J N))} {μ : ι → ℝ} {ν : κ → ℝ}

/-- *The rough Laplacian of an external tensor product in a product eigenbasis.* Let {lean}`b` and
{lean}`b'` be Hilbert bases of $`L^2(V)` and $`L^2(W)` of eigenvectors of the rough Laplacians of
$`\nabla^1` and $`\nabla^2`, with eigenvalues $`\mu i` and $`\nu j`. Then the rough Laplacian of
$`\nabla^1 \boxtimes \nabla^2` is the diagonal operator with coefficients $`\mu i + \nu j` in the
Hilbert basis $`B = U \circ (b \otimes b')` of $`L^2(V \boxtimes W)`, whose vectors are the sections
$`(x, y) \mapsto b i x \otimes b' j y`. -/
theorem roughLaplacian_externalTensor_eq_diagonalPMap
    (hb : ∀ i, ∃ hi : b i ∈ (roughLaplacian cov₁).domain, roughLaplacian cov₁ ⟨b i, hi⟩ = μ i • b i)
    (hb' : ∀ j, ∃ hj : b' j ∈ (roughLaplacian cov₂).domain,
      roughLaplacian cov₂ ⟨b' j, hj⟩ = ν j • b' j) :
    roughLaplacian (cov₁.externalTensor cov₂) =
      ((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
        (LpSection.castₗᵢ riemannianVolume_prod.symm))).diagonalPMap fun p ↦ μ p.1 + ν p.2 := by
  refine isSelfAdjoint_roughLaplacian.eq_diagonalPMap fun p ↦ ?_
  obtain ⟨hi, hbi⟩ := hb p.1
  obtain ⟨hj, hbj⟩ := hb' p.2
  have h := mem_graph_roughLaplacian_externalTensor (hbi ▸ (roughLaplacian cov₁).mem_graph ⟨_, hi⟩)
    (hbj ▸ (roughLaplacian cov₂).mem_graph ⟨_, hj⟩)
  -- The vector `B p` of the product basis is the section `(x, y) ↦ b p.1 x ⊗ b' p.2 y`.
  have hB : (b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
      (LpSection.castₗᵢ riemannianVolume_prod.symm)) p =
        LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.prodTmul (b p.1) (b' p.2)) := by
    simp [HilbertBasis.mapₗᵢ_apply, HilbertBasis.tensorProduct_apply',
      LpSection.completedTensorProdEquiv_coe_tmul]
  rw [LpSection.prodTmul_smul_left, LpSection.prodTmul_smul_right, ← add_smul, map_smul, ← hB]
    at h
  exact (LinearPMap.exists_apply_eq_iff_mem_graph _).2 h

/-- *The rough Laplacian of an external tensor product is a tensor sum:*
$`\Delta_{V \boxtimes W} = \Delta_V \otimes 1 + 1 \otimes \Delta_W`. Let {lean}`b` and {lean}`b'` be
Hilbert bases of $`L^2(V)` and $`L^2(W)` of eigenvectors of the rough Laplacians of $`\nabla^1` and
$`\nabla^2`, with eigenvalues $`\mu i` and $`\nu j`. In the Hilbert basis
$`B = U \circ (b \otimes b')` of $`L^2(V \boxtimes W)`, represent the amplifications
$`\Delta_V \otimes 1` and $`1 \otimes \Delta_W` by the diagonal operators with coefficients $`\mu i`
and $`\nu j`. Then the rough Laplacian of $`\nabla^1 \boxtimes \nabla^2` is their sum, defined on
the intersection of their domains. -/
theorem roughLaplacian_externalTensor_eq_diagonalPMap_add_diagonalPMap
    (hb : ∀ i, ∃ hi : b i ∈ (roughLaplacian cov₁).domain, roughLaplacian cov₁ ⟨b i, hi⟩ = μ i • b i)
    (hb' : ∀ j, ∃ hj : b' j ∈ (roughLaplacian cov₂).domain,
      roughLaplacian cov₂ ⟨b' j, hj⟩ = ν j • b' j) :
    roughLaplacian (cov₁.externalTensor cov₂) =
      ((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm))).diagonalPMap (fun p ↦ μ p.1) +
        ((b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm))).diagonalPMap fun p ↦ ν p.2 := by
  -- The eigenvalues of the nonnegative operators `Δ_V` and `Δ_W` are nonnegative.
  have hμ (i : ι) : 0 ≤ μ i :=
    nonneg_of_roughLaplacian_apply_eq_smul _ (hb i).2 (b.orthonormal.ne_zero i)
  have hν (j : κ) : 0 ≤ ν j :=
    nonneg_of_roughLaplacian_apply_eq_smul _ (hb' j).2 (b'.orthonormal.ne_zero j)
  exact (roughLaplacian_externalTensor_eq_diagonalPMap hb hb').trans
    (HilbertBasis.diagonalPMap_add_diagonalPMap_of_nonneg _ _ _ (fun p : ι × κ ↦ hμ p.1)
      fun p : ι × κ ↦ hν p.2).symm

end SobolevH1

end CovariantDerivative
