/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Distribution.SchwartzSpace.LinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.TensorDensity
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Algebra.Module.Span
import scripts.DocRoles

set_option doc.verso true

/-!
# Density of external tensor products in the Sobolev spaces of a product

Let $`V \to M` and $`W \to N` be smooth complex vector bundles over compact manifolds modelled on
$`\mathbb{R}^n` and $`\mathbb{R}^m`, and chart $`M \times N` on $`\mathbb{R}^{n+m}` by products of
charts ({name}`TauCeti.prodEuclideanChartedSpace`). This file shows that the smooth sections of the
external tensor product $`V \boxtimes W` with pure tensor values $`(x, y) \mapsto u x \otimes v y`
span a dense subspace of the Sobolev space $`H^s(M \times N; V \boxtimes W)` of any chart and frame
data, for every real $`s`
({forward}`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). So a continuous
linear map on $`H^s(M \times N; V \boxtimes W)` is determined by its values on these sections
({forward}`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`).

This is how statements about operators on $`M \times N` that are first proved on pure tensors
$`u \boxtimes v` reach all of $`H^s(M \times N; V \boxtimes W)`. For instance the amplifications
$`P \otimes 1` and $`1 \otimes Q` of operators on the factors act on pure tensors factor by factor,
and the norm of $`H^1(M \times N)` is computed on finite sums of pure tensors from the norms of
$`H^1` and $`L^2` of the factors.

## The argument

Smooth sections are dense in $`H^s(M \times N; V \boxtimes W)`, so it suffices to approximate the
class of one smooth section $`w`. Take chart and frame data of $`V` and $`W` whose chart cutoffs
$`\psi_i` and $`\varphi_j` add up to $`1` on $`M` and on $`N`, and the product data of
$`V \boxtimes W` built from them, whose product cutoffs again add up to $`1`
({name}`OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply`,
{name}`ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one`). For these data $`w` is the sum of
its pieces $`((\chi f_a) \circ c) \sigma_a`, where $`c` runs through the product charts, $`\chi = 1`
on the support of the product cutoff, $`f_a` is a frame coefficient of $`w` read in $`c` and
$`\sigma_a` is a cut-off frame section of the product frame. The reading of the pieces in the given
data is continuous in the Schwartz function $`f_a` ({name}`TauCeti.sectionChartSobolevPullback`),
and tensor products $`g \otimes h` of Schwartz functions span a dense subspace of the Schwartz space
of $`\mathbb{R}^{n+m} = \mathbb{R}^n \times \mathbb{R}^m` ({name}`SchwartzMap.dense_span_prodSMul`).
For $`f_a = g \otimes h` and a product cutoff $`\chi` the piece is a pure tensor: the pullback is
the product of the pullbacks of $`g` and $`h` to $`M` and $`N`
({name}`OpenPartialHomeomorph.complexCutoffPullback_prodEuclideanCutoff_apply`), and the cut-off
frame section of a product frame at a pure tensor $`v \otimes w` of model vectors is the tensor
product of the cut-off frame sections of the factors
({name}`Bundle.Trivialization.cutoffFrameSection_externalTensor_apply`).

## Main results

* {forward}`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`: the smooth sections
  with pure tensor values span a dense subspace of $`H^s(M \times N; V \boxtimes W)`.
* {forward}`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`: continuous linear maps on
  $`H^s(M \times N; V \boxtimes W)` that agree on these sections are equal.

## References

* F. Trèves, _Topological Vector Spaces, Distributions and Kernels_, Chapter 51
  ($`\mathcal{S}(\mathbb{R}^n) \hat{\otimes} \mathcal{S}(\mathbb{R}^m) = \mathcal{S}(\mathbb{R}^{n+m})`,
  so tensor products are dense in $`\mathcal{S}(\mathbb{R}^{n+m})`).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle Set Function TauCeti
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + m))}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + m)) ∞ (M × N))
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (ProjectiveTensor ℂ F G)
    (π (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W))) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace (n + m)), M × N; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ (ProjectiveTensor ℂ F G))

omit [CompactSpace M] [CompactSpace N] in
/-- A piece $`((\chi_1 \boxtimes \chi_2) f \circ c) \sigma` of a section, for a product chart $`c`,
a product cutoff, a Schwartz function {lean}`f` on $`\mathbb{R}^{n+m}` and a cut-off frame section
$`\sigma` of a product frame at a pure tensor of model vectors, lies in the closed span of the
sections with pure tensor values. For {lean}`f` a tensor product of Schwartz functions the piece has
pure tensor values, and these {lean}`f` span a dense subspace of the Schwartz space. -/
private theorem sectionChartSobolevPullback_mem_topologicalClosure_span
    {e₁ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {e₂ : OpenPartialHomeomorph N (CoordinateSpace m)}
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
    (χ₁ : 𝓓(⟨e₁.target, e₁.open_target⟩, ℝ)) (χ₂ : 𝓓(⟨e₂.target, e₂.open_target⟩, ℝ))
    (t₁ : Trivialization F (π F V)) [MemTrivializationAtlas t₁]
    (t₂ : Trivialization G (π G W)) [MemTrivializationAtlas t₂]
    {ρ₁ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ₁ : tsupport ρ₁ ⊆ t₁.baseSet)
    {ρ₂ : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯} (hρ₂ : tsupport ρ₂ ⊆ t₂.baseSet) (v : F) (w : G)
    (s : ℝ) (f : 𝓢(CoordinateSpace (n + m), ℂ)) :
    sectionChartSobolevPullback he ψ t ρ hρ b
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂)
        (e₁.prodEuclideanCutoff e₂ χ₁ χ₂)
        ((t₁.externalTensor ℂ t₂).cutoffFrameSection (ρ₁.prodEuclideanMul ρ₂)
          (Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor hρ₁ hρ₂)
          (ProjectiveTensor.mk (v ⊗ₜ[ℂ] w))) s (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) ∈
      (Submodule.span ℂ (toSectionChartSobolevSpace he ψ t ρ hρ b s ''
        {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
            ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)})).topologicalClosure := by
  -- The tensor products `(g ⊗ h) ∘ Φ`, `Φ = EuclideanSpace.finAddEquivProd`, span a dense subspace.
  have hd := (SchwartzMap.compCLMOfContinuousLinearEquiv_surjective ℂ
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)) (F := ℂ)).denseRange
    |>.dense_span_range_comp (ContinuousLinearMap.continuous _) SchwartzMap.dense_span_prodSMul
  refine (sectionChartSobolevPullback he ψ t ρ hρ b _ _ _ s ∘L
    SchwartzMap.toBesselPotentialSpaceCLM s 2).continuous.apply_mem_of_dense_span hd
      (Submodule.isClosed_topologicalClosure _) ?_ f
  rintro _ ⟨q, rfl⟩
  rw [ContinuousLinearMap.comp_apply, sectionChartSobolevPullback_toBesselPotentialSpaceCLM]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, ⟨e₁.complexCutoffPullback he₁
    χ₁ (ContMDiffMap.ofContDiff q.1 (q.1.smooth ⊤)) • t₁.cutoffFrameSection ρ₁ hρ₁ v,
    e₂.complexCutoffPullback he₂ χ₂ (ContMDiffMap.ofContDiff q.2 (q.2.smooth ⊤)) •
      t₂.cutoffFrameSection ρ₂ hρ₂ w, fun p ↦ ?_⟩, rfl⟩)
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra, ExternalTensor.smul_tmul_smul]
  rw [OpenPartialHomeomorph.complexCutoffPullback_prodEuclideanCutoff_apply he₁ he₂ χ₁ χ₂
    (ContMDiffMap.ofContDiff q.1 (q.1.smooth ⊤)) (ContMDiffMap.ofContDiff q.2 (q.2.smooth ⊤)) _
    fun z ↦ by simp [SchwartzMap.prodSMul_apply],
    Trivialization.cutoffFrameSection_externalTensor_apply hρ₁ hρ₂]

/-- *External tensor products are dense in the Sobolev spaces of a product.* On compact {lean}`M`
and {lean}`N`, the smooth sections $`\sigma` of $`V \boxtimes W` with pure tensor values
$`\sigma (x, y) = u x \otimes v y`, for smooth sections $`u` of {lean}`V` and $`v` of {lean}`W`,
span a dense subspace of the Sobolev space $`H^s(M \times N; V \boxtimes W)` of any chart and frame
data, for every real {lean}`s`. -/
theorem dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul (s : ℝ) :
    Dense (Submodule.span ℂ (toSectionChartSobolevSpace he ψ t ρ hρ b s ''
      {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
        ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)}) :
      Set (sectionChartSobolevSpace he ψ t ρ hρ b s)) := by
  -- Chart and frame data of `V` and of `W` whose chart cutoffs add up to `1`, and cutoffs `χ₁ i`,
  -- `χ₂ j` equal to `1` on the supports of the chart cutoffs.
  obtain ⟨N₁, c₁, ψ₁, ρ₁, hψ₁, hρ₁, hρψ₁⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M) (F := F)
      (V := V)
  obtain ⟨N₂, c₂, ψ₂, ρ₂, hψ₂, hρ₂, hρψ₂⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace m) (M := N) (F := G)
      (V := W)
  obtain ⟨χ₁, hχ₁⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ₁
  obtain ⟨χ₂, hχ₂⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ₂
  have he₁ (i : Fin N₁) : chartAt (CoordinateSpace n) (c₁ i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have he₂ (j : Fin N₂) : chartAt (CoordinateSpace m) (c₂ j) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N := IsManifold.chart_mem_maximalAtlas _
  -- The product data of `V ⊠ W` built from them.
  have hψ (p : M × N) := OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply he₁
    he₂ hψ₁ hψ₂ p
  have hρψ (ij : Fin N₁ × Fin N₂) :=
    ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ₁ ij.1) (hρψ₂ ij.2)
  have hχ (ij : Fin N₁ × Fin N₂) : ∀ z ∈ tsupport
      ((chartAt (CoordinateSpace n) (c₁ ij.1)).prodEuclideanCutoff
        (chartAt (CoordinateSpace m) (c₂ ij.2)) (ψ₁ ij.1) (ψ₂ ij.2)),
      (chartAt (CoordinateSpace n) (c₁ ij.1)).prodEuclideanCutoff
        (chartAt (CoordinateSpace m) (c₂ ij.2)) (χ₁ ij.1) (χ₂ ij.2) z = 1 := fun z hz ↦ by
    have h := OpenPartialHomeomorph.tsupport_prodEuclideanCutoff_subset _ _ hz
    rw [OpenPartialHomeomorph.prodEuclideanCutoff_apply, hχ₁ _ _ h.1, hχ₂ _ _ h.2, mul_one]
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  rintro x -
  refine (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s).induction_on x
    (Submodule.isClosed_topologicalClosure _) fun w ↦ ?_
  -- In the product data, `w` is the sum of the pieces `((χ fₐ) ∘ c) σₐ` of its chart readings `fₐ`.
  have h := sectionChartSobolevReconstruction_sectionChartReading _ _
    (fun ij ↦ (trivializationAt F V (c₁ ij.1)).externalTensor ℂ (trivializationAt G W (c₂ ij.2))) _
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor (hρ₁ ij.1)
      (hρ₂ ij.2))
    (ProjectiveTensor.basis (Module.finBasis ℂ F) (Module.finBasis ℂ G)) _ hψ hρψ hχ s w
  rw [sectionChartSobolevReconstruction_apply] at h
  simp only [sectionChartReading_apply, sectionChartSobolevPullback_toBesselPotentialSpaceCLM,
    ← map_sum] at h
  rw [← toSectionChartSobolevSpace_injective _ _ _ _ _ _ hψ hρψ s h, map_sum]
  refine Submodule.sum_mem _ fun ik _ ↦ ?_
  rw [← sectionChartSobolevPullback_toBesselPotentialSpaceCLM, ProjectiveTensor.basis_apply]
  exact sectionChartSobolevPullback_mem_topologicalClosure_span he ψ t ρ hρ b (he₁ ik.1.1)
    (he₂ ik.1.2) _ _ _ _ (hρ₁ ik.1.1) (hρ₂ ik.1.2) _ _ s _

/-- *Continuous linear maps on $`H^s(M \times N; V \boxtimes W)` are determined on external tensor
products.* On compact {lean}`M` and {lean}`N`, two continuous linear maps from the Sobolev space
$`H^s(M \times N; V \boxtimes W)` into a Hausdorff space that agree on the smooth sections $`\sigma`
with pure tensor values $`\sigma (x, y) = u x \otimes v y` are equal. -/
theorem ext_toSectionChartSobolevSpace_of_forall_eq_tmul {s : ℝ} {X : Type*} [AddCommMonoid X]
    [Module ℂ X] [TopologicalSpace X] [T2Space X]
    {f g : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] X}
    (h : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
      (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
      (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) →
        f (toSectionChartSobolevSpace he ψ t ρ hρ b s σ) =
          g (toSectionChartSobolevSpace he ψ t ρ hρ b s σ)) :
    f = g :=
  ContinuousLinearMap.ext_on
    (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul he ψ t ρ hρ b s)
    (by rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩; exact h σ u v hσ)

end TauCeti
