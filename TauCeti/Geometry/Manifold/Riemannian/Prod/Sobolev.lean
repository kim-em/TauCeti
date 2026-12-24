/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.TensorProduct
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Prod.L2
import TauCeti.Topology.Algebra.InfiniteSum.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The Sobolev space $`H^1` of a closed product as an intersection of tensor products

Let $`M` and $`N` be closed manifolds with smooth Riemannian metrics, and give $`M \times N` the
product metric. The space $`L^2(M \times N)` is the completed Hilbert tensor product
$`L^2(M) \mathbin{\widehat{\otimes}} L^2(N)`, through the unitary $`U` sending $`f \otimes g` to
$`(x, y) \mapsto f(x) \cdot g(y)` ({name}`TauCeti.Manifold.prodL2Equiv`, from
{module}`TauCeti.Geometry.Manifold.Riemannian.Prod.L2`). Inside it lie the two completed tensor
products

$`H^1(M) \mathbin{\widehat{\otimes}} L^2(N)` and $`L^2(M) \mathbin{\widehat{\otimes}} H^1(N)`,

the images of the amplifications $`\iota_M \otimes 1` and $`1 \otimes \iota_N` of the inclusions
$`\iota : H^1 \to L^2` ({name}`ContinuousLinearMap.rTensorCompletion`,
{name}`ContinuousLinearMap.lTensorCompletion`): the functions with one derivative in the
$`M`-direction, respectively in the $`N`-direction. This file proves that $`H^1(M \times N)` is
their intersection,

$`U f \in H^1(M \times N) \iff f \in H^1(M) \mathbin{\widehat{\otimes}} L^2(N) \wedge f \in L^2(M) \mathbin{\widehat{\otimes}} H^1(N)`

({forward}`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`), with the norm identity

$`\|w\|^2_{H^1(M \times N)} + \|w\|^2_{L^2} = \|x\|^2_{H^1(M) \mathbin{\widehat{\otimes}} L^2(N)} + \|y\|^2_{L^2(M) \mathbin{\widehat{\otimes}} H^1(N)}`

for the representatives $`x` and $`y` of $`w` in the two tensor products
({forward}`TauCeti.Manifold.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`). This is the
scalar case of the comparison between $`H^1` of a product and the common domain of amplified first
order operators on the two factors; for sections of vector bundles it is
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.TensorIntersection")}`TauCeti.CovariantDerivative.SobolevH1.castₗᵢ_completedTensorProdEquiv_mem_range_toLp_iff`.
Separately, the products $`(x, y) \mapsto f(x) \cdot g(y)` of smooth functions are dense in
$`H^1(M \times N)`
({forward}`TauCeti.Manifold.SobolevH1.dense_span_ofSmooth_comp_fst_mul_comp_snd`), since the
eigenfunction expansion in the product basis converges in $`H^1(M \times N)`.

## The argument

Choose smooth eigenfunctions $`\Delta u_i = -\mu_i u_i` on $`M` and $`\Delta v_j = -\nu_j v_j` on
$`N` whose classes form Hilbert bases $`b` of $`L^2(M)` and $`b'` of $`L^2(N)`
({name}`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`). The
products $`u_i \boxtimes v_j` are eigenfunctions of the Laplacian of $`M \times N` with eigenvalues
$`\mu_i + \nu_j` ({name}`TauCeti.Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul`), and their
classes are the images under $`U` of the product basis $`b_i \otimes b'_j` of
$`L^2(M) \mathbin{\widehat{\otimes}} L^2(N)`. In the coordinates
$`a_{ij} = \langle b_i \otimes b'_j, f \rangle`, the three spaces are described by weighted square
summability:

* $`U f \in H^1(M \times N)` iff $`\sum (\mu_i + \nu_j + 1) a_{ij}^2 < \infty`
  ({name}`TauCeti.Manifold.SobolevH1.mem_range_toLp_iff_summable`);
* $`f \in H^1(M) \mathbin{\widehat{\otimes}} L^2(N)` iff $`\sum (\mu_i + 1) a_{ij}^2 < \infty`
  ({name}`ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`);
* $`f \in L^2(M) \mathbin{\widehat{\otimes}} H^1(N)` iff $`\sum (\nu_j + 1) a_{ij}^2 < \infty`
  ({name}`ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`).

Since $`\mu_i, \nu_j \ge 0`, the first weight is at least each of the other two and at most their
sum, so the first condition is the conjunction of the other two
({name}`TauCeti.summable_add_add_one_mul_sq_iff`). The squared norms are the same weighted sums, and
$`(\mu_i + \nu_j + 1) + 1 = (\mu_i + 1) + (\nu_j + 1)` gives the norm identity.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`: $`H^1(M \times N)` is the
  intersection of $`H^1(M) \mathbin{\widehat{\otimes}} L^2(N)` and
  $`L^2(M) \mathbin{\widehat{\otimes}} H^1(N)` inside
  $`L^2(M \times N) = L^2(M) \mathbin{\widehat{\otimes}} L^2(N)`.
* {forward}`TauCeti.Manifold.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`: the norm of
  $`H^1(M \times N)` in terms of the norms of the two tensor products.
* {forward}`TauCeti.Manifold.SobolevH1.dense_span_ofSmooth_comp_fst_mul_comp_snd`: products of
  smooth functions on the two factors are dense in $`H^1(M \times N)`.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces), and §VIII.10 (tensor products of
  operators).
* M. Berger, P. Gauduchon, E. Mazet, _Le spectre d'une variété riemannienne_, Lecture Notes in
  Mathematics 194, Springer (1971), Chapter III (the spectrum of a Riemannian product).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti.Manifold

namespace SobolevH1

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [CompactSpace N] [IsManifold J ∞ N]
  [T2Space N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The data of the argument: smooth eigenbases of the two factors, and the product basis of
$`L^2(M \times N)` given by the products of the eigenfunctions, which is the image of the tensor
product basis under the unitary $`L^2(M) \mathbin{\widehat{\otimes}} L^2(N) \simeq L^2(M \times N)`.
-/
private theorem exists_eigenbasis_prod :
    ∃ (ι : Set (Lp ℝ 2 (riemannianVolume I M))) (κ : Set (Lp ℝ 2 (riemannianVolume J N)))
      (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M)))
      (b' : HilbertBasis κ ℝ (Lp ℝ 2 (riemannianVolume J N))) (μ : ι → ℝ) (ν : κ → ℝ)
      (u : ι → SobolevH1 I M) (v : κ → SobolevH1 J N)
      (w : ι × κ → SobolevH1 (I.prod J) (M × N)),
      (∀ i, toLp (u i) = b i) ∧ (∀ i, u i ∈ weakEigenspace I M (μ i)) ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ j, toLp (v j) = b' j) ∧ (∀ j, v j ∈ weakEigenspace J N (ν j)) ∧ (∀ j, 0 ≤ ν j) ∧
      (∀ p, toLp (w p) = (b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N) p) ∧
      (∀ p, w p ∈ weakEigenspace (I.prod J) (M × N) (μ p.1 + ν p.2)) ∧
      ∀ p, ∃ (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯),
        w p = ofSmooth (f.comp ContMDiffMap.fst * g.comp ContMDiffMap.snd) := by
  obtain ⟨s, b, μ, u, hb, hu, hμ, hμ₀, -⟩ :=
    exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := I) (M := M)
  obtain ⟨t, b', ν, v, hb', hv, hν, hν₀, -⟩ :=
    exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := J) (M := N)
  refine ⟨s, t, b, b', μ, ν, fun i ↦ ofSmooth (u i), fun j ↦ ofSmooth (v j),
    fun p ↦ ofSmooth ((u p.1).comp ContMDiffMap.fst * (v p.2).comp ContMDiffMap.snd),
    fun i ↦ by rw [hu, hb], fun i ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hμ i),
    hμ₀, fun j ↦ by rw [hv, hb'],
    fun j ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hν j), hν₀,
    toLp_ofSmooth_prod_mul_eq_mapₗᵢ_tensorProduct (fun i ↦ by rw [hu, hb]) fun j ↦ by rw [hv, hb'],
    fun p ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      (Manifold.smoothLaplaceBeltrami_prod_mul_of_eq_neg_smul (hμ p.1) (hν p.2)),
    fun p ↦ ⟨u p.1, v p.2, rfl⟩⟩

/-- *$`H^1` of a product is the intersection of two tensor products.* Let {lean}`M` and {lean}`N` be
closed manifolds with smooth Riemannian metrics, and identify $`L^2(M \times N)` with the completed
Hilbert tensor product $`L^2(M) \mathbin{\widehat{\otimes}} L^2(N)` through the unitary
$`U = \operatorname{prodL2Equiv}(I, M, J, N)` sending $`f \otimes g` to
$`(x, y) \mapsto f(x) \cdot g(y)`. Then $`U f` lies in $`H^1(M \times N)` if and only if {lean}`f`
lies both in $`H^1(M) \mathbin{\widehat{\otimes}} L^2(N)` and in
$`L^2(M) \mathbin{\widehat{\otimes}} H^1(N)`, the images of the amplifications of the inclusions
$`H^1 \to L^2` of the factors.
-/
theorem mem_range_toLp_prod_iff
    (f : Completion (Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N))) :
    prodL2Equiv I M J N f ∈ Set.range (toLp : SobolevH1 (I.prod J) (M × N) →L[ℝ] _) ↔
      f ∈ Set.range ((toLp : SobolevH1 I M →L[ℝ] _).rTensorCompletion
          (Lp ℝ 2 (riemannianVolume J N))) ∧
        f ∈ Set.range ((toLp : SobolevH1 J N →L[ℝ] _).lTensorCompletion
          (Lp ℝ 2 (riemannianVolume I M))) := by
  obtain ⟨ι, κ, b, b', μ, ν, u, v, w, hu, hμ, hμ₀, hv, hν, hν₀, hw, hwμ, -⟩ :=
    exists_eigenbasis_prod (I := I) (M := M) (J := J) (N := N)
  -- All three conditions are weighted square summability of the coordinates `⟪bᵢ ⊗ b'ⱼ, f⟫`.
  have h := mem_range_toLp_iff_summable hw hwμ (f := prodL2Equiv I M J N f)
  simp only [HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.inner_map_map] at h
  rw [h, TauCeti.summable_add_add_one_mul_sq_iff hμ₀ hν₀,
    ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable b' hu
      fun i ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i),
    ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable b hv
      fun j ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hν j)]

/-- *The norm of $`H^1` of a product.* Let {lean}`M` and {lean}`N` be closed manifolds with smooth
Riemannian metrics, and identify $`L^2(M \times N)` with
$`L^2(M) \mathbin{\widehat{\otimes}} L^2(N)` through the unitary
$`U = \operatorname{prodL2Equiv}(I, M, J, N)` sending $`f \otimes g` to
$`(x, y) \mapsto f(x) \cdot g(y)`. If $`w \in H^1(M \times N)` has the representatives
$`x \in H^1(M) \mathbin{\widehat{\otimes}} L^2(N)` and
$`y \in L^2(M) \mathbin{\widehat{\otimes}} H^1(N)`, then
$`\|w\|^2_{H^1} + \|w\|^2_{L^2} = \|x\|^2 + \|y\|^2`. -/
theorem norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq (w : SobolevH1 (I.prod J) (M × N))
    {x : Completion (SobolevH1 I M ⊗[ℝ] Lp ℝ 2 (riemannianVolume J N))}
    {y : Completion (Lp ℝ 2 (riemannianVolume I M) ⊗[ℝ] SobolevH1 J N)}
    (hx : prodL2Equiv I M J N ((toLp : SobolevH1 I M →L[ℝ] _).rTensorCompletion _ x) = toLp w)
    (hy : prodL2Equiv I M J N ((toLp : SobolevH1 J N →L[ℝ] _).lTensorCompletion _ y) = toLp w) :
    ‖w‖ ^ 2 + ‖toLp w‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  obtain ⟨ι, κ, b, b', μ, ν, u, v, e, hu, hμ, -, hv, hν, -, he, heμ, -⟩ :=
    exists_eigenbasis_prod (I := I) (M := M) (J := J) (N := N)
  set B := (b.tensorProduct b').mapₗᵢ (prodL2Equiv I M J N)
  -- The coordinates of `w` in the product eigenbasis are those of `x` and of `y`.
  have hxB (p : ι × κ) : ⟪B p, toLp w⟫_ℝ =
      ⟪b.tensorProduct b' p, (toLp : SobolevH1 I M →L[ℝ] _).rTensorCompletion _ x⟫_ℝ := by
    rw [← hx, HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.inner_map_map]
  have hyB (p : ι × κ) : ⟪B p, toLp w⟫_ℝ =
      ⟪b.tensorProduct b' p, (toLp : SobolevH1 J N →L[ℝ] _).lTensorCompletion _ y⟫_ℝ := by
    rw [← hy, HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.inner_map_map]
  have hw := hasSum_norm_sq he heμ w
  have hL2 : HasSum (fun p ↦ ⟪B p, toLp w⟫_ℝ ^ 2) (‖toLp w‖ ^ 2) := by
    simpa only [real_inner_comm (toLp w), ← sq, real_inner_self_eq_norm_sq] using
      B.hasSum_inner_mul_inner (toLp w) (toLp w)
  have hxs := ContinuousLinearMap.hasSum_mul_inner_sq_rTensorCompletion b' hu
    (fun i ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i)) toLp_injective x
  have hys := ContinuousLinearMap.hasSum_mul_inner_sq_lTensorCompletion b hv
    (fun j ↦ inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hν j)) toLp_injective y
  simp only [← hxB] at hxs
  simp only [← hyB] at hys
  refine (hw.add hL2).unique ?_
  convert hxs.add hys using 2 with p
  ring

/-- *Products of smooth functions are dense in $`H^1(M \times N)`.* For closed manifolds {lean}`M`
and {lean}`N` with smooth Riemannian metrics, the finite sums of the functions
$`(x, y) \mapsto f(x) \cdot g(y)`, for smooth $`f` on {lean}`M` and $`g` on {lean}`N`, are dense in
$`H^1(M \times N)`. -/
theorem dense_span_ofSmooth_comp_fst_mul_comp_snd :
    Dense (Submodule.span ℝ (Set.range fun p : C^∞⟮I, M; ℝ⟯ × C^∞⟮J, N; ℝ⟯ ↦
      ofSmooth (p.1.comp ContMDiffMap.fst * p.2.comp ContMDiffMap.snd)) :
        Set (SobolevH1 (I.prod J) (M × N))) := by
  obtain ⟨ι, κ, b, b', μ, ν, u, v, w, -, -, -, -, -, -, hw, hwμ, hwf⟩ :=
    exists_eigenbasis_prod (I := I) (M := M) (J := J) (N := N)
  -- Every element of `H¹(M × N)` is the sum of its expansion in the product eigenbasis, whose
  -- terms are multiples of products of smooth functions.
  refine fun z ↦ mem_closure_of_tendsto (hasSum_inner_toLp_smul hw hwμ z)
    (.of_forall fun s ↦ Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_)
  obtain ⟨f, g, hfg⟩ := hwf p
  exact Submodule.subset_span ⟨(f, g), hfg.symm⟩

end SobolevH1

end TauCeti.Manifold
