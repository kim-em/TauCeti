/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.TensorProduct
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.ExternalTensor
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
import TauCeti.Geometry.Manifold.Riemannian.Prod.Sobolev
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Spectrum
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.Multiplication
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Frame
import TauCeti.Topology.Algebra.InfiniteSum.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Density of pure tensors in $`H^1` of an external tensor product

Let $`M` and $`N` be closed manifolds with smooth Riemannian metrics, give $`M \times N` the product
metric, and let $`\nabla^1` and $`\nabla^2` be smooth connections on vector bundles $`V \to M` and
$`W \to N` with smooth fibre metrics. The external tensor product $`V \boxtimes W` over
$`M \times N` carries the connection $`\nabla^1 \boxtimes \nabla^2` and its Sobolev space
$`H^1(V \boxtimes W)` ({name}`CovariantDerivative.SobolevH1`). This file proves:

* *Pure tensors are dense.* The finite sums of the sections $`(x, y) \mapsto s x \otimes t y`, for
  smooth sections $`s` of $`V` and $`t` of $`W`, are dense in $`H^1(V \boxtimes W)`
  ({forward}`CovariantDerivative.SobolevH1.dense_span_ofSmooth_externalTensor`).
* *The Leibniz rule for weak solutions.* If $`\nabla\cdot\nabla [u] = f` and
  $`\nabla\cdot\nabla [v] = g` weakly, for $`u \in H^1(V)` and $`v \in H^1(W)`, then
  $`\nabla\cdot\nabla [u \otimes v] = f \otimes [v] + [u] \otimes g` weakly:
  $`Q(u \otimes v, z) = \langle f \otimes [v] + [u] \otimes g, [z] \rangle` for every
  $`z \in H^1(V \boxtimes W)`, where $`Q` is the energy form and $`f \otimes [v]` the section
  $`(x, y) \mapsto f x \otimes [v] y`
  ({forward}`CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_inner`). In particular the
  external tensor product $`u \otimes v` of weak eigensections of $`\nabla^*\nabla` with eigenvalues
  $`\mu` and $`\nu` is a weak eigensection of $`\nabla^*\nabla` on $`V \boxtimes W` with eigenvalue
  $`\mu + \nu`: $`Q(u \otimes v, z) = (\mu + \nu) \langle [u \otimes v], [z] \rangle`
  ({forward}`CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_add_mul_inner`).
* *$`H^1(V \boxtimes W)` lies in the intersection of two tensor products.* Identify
  $`L^2(V \boxtimes W)` with the completed Hilbert tensor product
  $`L^2(V) \mathbin{\widehat{\otimes}} L^2(W)` through the unitary $`U` sending $`s \otimes t` to
  $`(x, y) \mapsto s x \otimes t y` ({name}`TauCeti.LpSection.completedTensorProdEquiv`, read for
  the Riemannian volume of $`M \times N` along {name}`TauCeti.riemannianVolume_prod`). For metric
  connections, if $`U(f)` is the value of an element of $`H^1(V \boxtimes W)`, then $`f` lies in
  both completed tensor products $`H^1(V) \mathbin{\widehat{\otimes}} L^2(W)` and
  $`L^2(V) \mathbin{\widehat{\otimes}} H^1(W)`, the images of the amplifications of the value maps
  $`H^1 \to L^2` of the factors ({name}`ContinuousLinearMap.rTensorCompletion`,
  {name}`ContinuousLinearMap.lTensorCompletion`)
  ({forward}`CovariantDerivative.SobolevH1.mem_range_rTensorCompletion_of_mem_range_toLp`,
  {forward}`CovariantDerivative.SobolevH1.mem_range_lTensorCompletion_of_mem_range_toLp`): a section
  with one covariant derivative on $`M \times N` has one covariant derivative along $`M` and one
  along $`N`.

The last statement is one inclusion of the bundle form of
{name}`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`. The reverse inclusion is the convergence
in $`H^1(V \boxtimes W)` of the orthogonal expansion $`\sum a_{ij} u_i \otimes v_j` below, which
only uses the identities on pure tensors
({name}`CovariantDerivative.SobolevH1.inner_externalTensor_add_inner_toLp`). The two together
identify $`H^1(V \boxtimes W)` with the common domain of the amplifications $`D_P \otimes 1` and
$`1 \otimes D_Q` of first order elliptic operators on the two factors, the domain of the external
product $`D_P \otimes 1 + \Gamma \otimes D_Q`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.TensorIntersection")}`CovariantDerivative.SobolevH1.castₗᵢ_completedTensorProdEquiv_mem_range_toLp_iff`).

## Density

Pure tensors $`s_k \otimes t_l` of finite Parseval frames of $`V` and $`W` form a Parseval frame of
$`V \boxtimes W`, so every smooth section is $`\zeta = \sum_{kl} f_{kl} (s_k \otimes t_l)` for some
smooth coefficients $`f_{kl}` on $`M \times N`
({name}`TauCeti.exists_forall_eq_sum_smul_externalTensor`). Products $`f(x) g(y)` of smooth
functions are dense in $`H^1(M \times N)`
({name}`TauCeti.Manifold.SobolevH1.dense_span_ofSmooth_comp_fst_mul_comp_snd`), multiplication by
$`s_k \otimes t_l` is continuous from $`H^1(M \times N)` to $`H^1(V \boxtimes W)`
({name}`CovariantDerivative.SobolevH1.smulRight`), and
$`f(x) g(y) (s_k \otimes t_l) = (f s_k) \otimes (g t_l)`
({name}`ContMDiffSection.smul_externalTensor_smul`). The Leibniz rule follows: the identity holds
against pure tensors by {name}`CovariantDerivative.SobolevH1.energyForm_externalTensor`, hence
against everything.

## The inclusion

Choose weak eigensections $`u_i` of $`\nabla^*\nabla` on $`V` and $`v_j` on $`W`, with eigenvalues
$`\mu_i, \nu_j \ge 0`, whose values form Hilbert bases $`b` of $`L^2(V)` and $`b'` of $`L^2(W)`
({name}`CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul`). The
tensors $`u_i \otimes v_j` are weak eigensections on $`V \boxtimes W` with eigenvalues
$`\mu_i + \nu_j`, and their values are the images under $`U` of the product basis
$`b_i \otimes b'_j`. In the coordinates $`a_{ij} = \langle b_i \otimes b'_j, f \rangle`, the three
spaces are described by weighted square summability with the weights $`\mu_i + \nu_j + 1`,
$`\mu_i + 1` and $`\nu_j + 1` ({name}`IsCoercive.mem_range_iff_summable_mul_inner_sq`,
{name}`ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`,
{name}`ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`), and the first condition
implies the other two ({name}`TauCeti.summable_add_add_one_mul_sq_iff`).

## Main results

* {forward}`CovariantDerivative.SobolevH1.dense_span_ofSmooth_externalTensor`: pure tensors of
  smooth sections are dense in $`H^1(V \boxtimes W)`.
* {forward}`CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_inner`: the Leibniz rule for
  the weak rough Laplacian of external tensor products.
* {forward}`CovariantDerivative.SobolevH1.energyForm_externalTensor_eq_add_mul_inner`: external
  tensor products of weak eigensections are weak eigensections.
* {forward}`CovariantDerivative.SobolevH1.mem_range_rTensorCompletion_of_mem_range_toLp`,
  {forward}`CovariantDerivative.SobolevH1.mem_range_lTensorCompletion_of_mem_range_toLp`:
  $`H^1(V \boxtimes W)` lies in the intersection of $`H^1(V) \mathbin{\widehat{\otimes}} L^2(W)` and
  $`L^2(V) \mathbin{\widehat{\otimes}} H^1(W)`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators).
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces) and §VIII.10 (tensor products of
  operators).
-/

public section

open Bundle MeasureTheory TauCeti TauCeti.Manifold UniformSpace TensorProduct
open scoped ContDiff Manifold InnerProductSpace TauCeti

noncomputable section

namespace CovariantDerivative

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, FiniteDimensional ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
  [∀ y, FiniteDimensional ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  (cov₁ : CovariantDerivative I F V) (cov₂ : CovariantDerivative J G W)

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
  [I.Boundaryless] [J.Boundaryless]

/-- A smooth metric on the tangent bundle of {lean}`M` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceLeftIntersection :
    IsContinuousRiemannianBundle EM (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := EM) (V := fun x : M ↦ TangentSpace I x)

/-- A smooth metric on the tangent bundle of {lean}`N` is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRightIntersection :
    IsContinuousRiemannianBundle EN (fun y : N ↦ TangentSpace J y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
    (F := EN) (V := fun y : N ↦ TangentSpace J y)

/-! ### Pure tensors are dense -/

omit [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle G W] in
/-- *Pure tensors of smooth sections are dense in $`H^1(V \boxtimes W)`.* For smooth connections on
vector bundles $`V \to M` and $`W \to N` over closed Riemannian manifolds, the finite sums of the
sections $`(x, y) \mapsto s x \otimes t y`, for smooth sections $`s` of {lean}`V` and {lean}`t` of
{lean}`W`, are dense in the Sobolev space $`H^1(V \boxtimes W)` of the connection
$`\nabla^1 \boxtimes \nabla^2`. -/
theorem dense_span_ofSmooth_externalTensor :
    Dense (Submodule.span ℝ (Set.range fun p : Cₛ^∞⟮I; F, V⟯ × Cₛ^∞⟮J; G, W⟯ ↦
      ofSmooth (cov₁.externalTensor cov₂) (p.1.externalTensor p.2)) :
        Set (cov₁.externalTensor cov₂).SobolevH1) := by
  set S := Submodule.span ℝ (Set.range fun p : Cₛ^∞⟮I; F, V⟯ × Cₛ^∞⟮J; G, W⟯ ↦
    ofSmooth (cov₁.externalTensor cov₂) (p.1.externalTensor p.2))
  -- Multiplying `H¹(M × N)` by a pure tensor lands in the closure of `S`, since products of
  -- smooth functions are dense in `H¹(M × N)` and are sent to pure tensors.
  have hmul (s : Cₛ^∞⟮I; F, V⟯) (t : Cₛ^∞⟮J; G, W⟯) (z : Manifold.SobolevH1 (I.prod J) (M × N)) :
      smulRight (cov := cov₁.externalTensor cov₂) (s.externalTensor t) z ∈ closure (S : Set _) := by
    refine map_mem_closure (smulRight (s.externalTensor t)).continuous
      (Manifold.SobolevH1.dense_span_ofSmooth_comp_fst_mul_comp_snd z) fun x hx ↦ ?_
    refine (Submodule.span_le (p := S.comap (smulRight (s.externalTensor t)).toLinearMap)).2 ?_ hx
    rintro _ ⟨⟨f, g⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe, smulRight_ofSmooth,
      ← ContMDiffSection.smul_externalTensor_smul]
    exact Submodule.subset_span ⟨(f • s, g • t), rfl⟩
  -- Every smooth section is a finite sum of such products, so lies in the closure of `S`.
  obtain ⟨n₁, n₂, s, t, hst⟩ := exists_forall_eq_sum_smul_externalTensor (I := I) (J := J)
    (F := F) (V := V) (G := G) (W := W)
  refine dense_closure.1 ((denseRange_ofSmooth _).mono ?_)
  rintro _ ⟨ζ, rfl⟩
  obtain ⟨f, rfl⟩ := hst ζ
  rw [← S.topologicalClosure_coe, map_sum]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  rw [← smulRight_ofSmooth]
  exact hmul _ _ _

/-! ### The weak rough Laplacian of external tensor products -/

/-- *The Leibniz rule for the weak rough Laplacian of external tensor products.* If $`u \in H^1(V)`
and $`v \in H^1(W)` satisfy $`Q(u, u') = \langle f, [u'] \rangle` and
$`Q(v, v') = \langle g, [v'] \rangle` for all $`u' \in H^1(V)` and $`v' \in H^1(W)`, where $`Q` are
the energy forms and $`[\cdot]` the values in $`L^2`, that is $`\nabla\cdot\nabla [u] = f` and
$`\nabla\cdot\nabla [v] = g` weakly, then

$`Q(u \otimes v, z) = \langle f \otimes [v] + [u] \otimes g, [z] \rangle`

for every $`z \in H^1(V \boxtimes W)`, where $`f \otimes [v]` is the section
$`(x, y) \mapsto f x \otimes [v] y` of $`V \boxtimes W` ({name}`TauCeti.LpSection.prodTmul`,
transported to the Riemannian volume of $`M \times N`). -/
theorem energyForm_externalTensor_eq_inner {u : cov₁.SobolevH1} {v : cov₂.SobolevH1}
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} {g : LpSection ℝ G W 2 (riemannianVolume J N)}
    (hu : ∀ u', energyForm u u' = ⟪f, toLp cov₁ u'⟫_ℝ)
    (hv : ∀ v', energyForm v v' = ⟪g, toLp cov₂ v'⟫_ℝ)
    (z : (cov₁.externalTensor cov₂).SobolevH1) :
    energyForm (externalTensor cov₁ cov₂ u v) z =
      ⟪LpSection.castₗᵢ riemannianVolume_prod.symm
        (LpSection.prodTmul f (toLp cov₂ v) + LpSection.prodTmul (toLp cov₁ u) g), toLp _ z⟫_ℝ := by
  -- Both sides are continuous linear in `z`; they agree on the dense span of pure tensors.
  have h := ContinuousLinearMap.ext_on (dense_span_ofSmooth_externalTensor cov₁ cov₂)
    (f := energyForm (externalTensor cov₁ cov₂ u v))
    (g := (innerSL ℝ (LpSection.castₗᵢ riemannianVolume_prod.symm
      (LpSection.prodTmul f (toLp cov₂ v) + LpSection.prodTmul (toLp cov₁ u) g))).comp
        (toLp _)) <| by
    rintro _ ⟨⟨s, t⟩, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [← externalTensor_ofSmooth_ofSmooth, energyForm_externalTensor, hu, hv, toLp_externalTensor,
      LinearIsometryEquiv.inner_map_map, inner_add_left, LpSection.inner_prodTmul,
      LpSection.inner_prodTmul]
  simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using congrArg (· z) h

/-- *External tensor products of weak eigensections are weak eigensections.* If $`u \in H^1(V)` and
$`v \in H^1(W)` satisfy $`Q(u, u') = \mu \langle [u], [u'] \rangle` and
$`Q(v, v') = \nu \langle [v], [v'] \rangle` for all $`u' \in H^1(V)` and $`v' \in H^1(W)`, where
$`Q` are the energy forms and $`[\cdot]` the values in $`L^2`, then
$`Q(u \otimes v, z) = (\mu + \nu) \langle [u \otimes v], [z] \rangle` for every
$`z \in H^1(V \boxtimes W)`. -/
theorem energyForm_externalTensor_eq_add_mul_inner {u : cov₁.SobolevH1} {v : cov₂.SobolevH1}
    {μ ν : ℝ} (hu : ∀ u', energyForm u u' = μ * ⟪toLp cov₁ u, toLp cov₁ u'⟫_ℝ)
    (hv : ∀ v', energyForm v v' = ν * ⟪toLp cov₂ v, toLp cov₂ v'⟫_ℝ)
    (z : (cov₁.externalTensor cov₂).SobolevH1) :
    energyForm (externalTensor cov₁ cov₂ u v) z =
      (μ + ν) * ⟪toLp _ (externalTensor cov₁ cov₂ u v), toLp _ z⟫_ℝ := by
  rw [energyForm_externalTensor_eq_inner cov₁ cov₂ (f := μ • toLp cov₁ u) (g := ν • toLp cov₂ v)
      (fun u' ↦ by rw [hu, real_inner_smul_left]) (fun v' ↦ by rw [hv, real_inner_smul_left]) z,
    LpSection.prodTmul_smul_left, LpSection.prodTmul_smul_right, ← add_smul, map_smul,
    real_inner_smul_left, toLp_externalTensor]

/-! ### $`H^1(V \boxtimes W)` lies in the intersection of two tensor products -/

/-- The data of the argument: eigensection bases of the rough Laplacians of the two factors, and the
external tensor products of the eigensections, which are weak eigensections on $`V \boxtimes W`
whose values are the image of the tensor product basis under
$`L^2(V) \mathbin{\widehat{\otimes}} L^2(W) \simeq L^2(V \boxtimes W)`. -/
private theorem exists_eigenbasis_externalTensor (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible) :
    ∃ (ι : Set (LpSection ℝ F V 2 (riemannianVolume I M)))
      (κ : Set (LpSection ℝ G W 2 (riemannianVolume J N)))
      (b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M)))
      (b' : HilbertBasis κ ℝ (LpSection ℝ G W 2 (riemannianVolume J N))) (μ : ι → ℝ) (ν : κ → ℝ)
      (u : ι → cov₁.SobolevH1) (v : κ → cov₂.SobolevH1),
      (∀ i, toLp cov₁ (u i) = b i) ∧
      (∀ i u', ⟪u i, u'⟫_ℝ = (μ i + 1) * ⟪toLp cov₁ (u i), toLp cov₁ u'⟫_ℝ) ∧ (∀ i, 0 ≤ μ i) ∧
      (∀ j, toLp cov₂ (v j) = b' j) ∧
      (∀ j v', ⟪v j, v'⟫_ℝ = (ν j + 1) * ⟪toLp cov₂ (v j), toLp cov₂ v'⟫_ℝ) ∧ (∀ j, 0 ≤ ν j) ∧
      (∀ p : ι × κ, toLp _ (externalTensor cov₁ cov₂ (u p.1) (v p.2)) =
        (b.tensorProduct b').mapₗᵢ (LpSection.completedTensorProdEquiv.trans
          (LpSection.castₗᵢ riemannianVolume_prod.symm)) p) ∧
      ∀ (p : ι × κ) z, ⟪externalTensor cov₁ cov₂ (u p.1) (v p.2), z⟫_ℝ =
        (μ p.1 + ν p.2 + 1) * ⟪toLp _ (externalTensor cov₁ cov₂ (u p.1) (v p.2)), toLp _ z⟫_ℝ := by
  obtain ⟨ι, b, μ, u, hb, hμ₀, hJu, hQu, -, -⟩ :=
    exists_hilbertBasis_roughLaplacian_apply_eq_smul hcov₁
  obtain ⟨κ, b', ν, v, hb', hν₀, hJv, hQv, -, -⟩ :=
    exists_hilbertBasis_roughLaplacian_apply_eq_smul hcov₂
  have hu (i : ι) : toLp cov₁ (u i) = b i := by rw [hJu, hb]
  have hv (j : κ) : toLp cov₂ (v j) = b' j := by rw [hJv, hb']
  refine ⟨ι, κ, b, b', μ, ν, u, v, hu, fun i u' ↦ ?_, hμ₀, hv, fun j v' ↦ ?_, hν₀, fun p ↦ ?_,
    fun p z ↦ ?_⟩
  · linarith [energyForm_apply (u i) u', hQu i u']
  · linarith [energyForm_apply (v j) v', hQv j v']
  · rw [toLp_externalTensor, hu, hv, HilbertBasis.mapₗᵢ_apply, HilbertBasis.tensorProduct_apply',
      LinearIsometryEquiv.trans_apply, LpSection.completedTensorProdEquiv_coe_tmul]
  · linarith [energyForm_apply (externalTensor cov₁ cov₂ (u p.1) (v p.2)) z,
      energyForm_externalTensor_eq_add_mul_inner cov₁ cov₂ (hQu p.1) (hQv p.2) z]

/-- The weights of $`H^1(V \boxtimes W)` dominate those of
$`H^1(V) \mathbin{\widehat{\otimes}} L^2(W)` and of $`L^2(V) \mathbin{\widehat{\otimes}} H^1(W)` in
the product eigenbasis, so if $`U(f)` lies in $`H^1(V \boxtimes W)` then {lean}`f` lies in both
tensor products. -/
private theorem mem_range_rTensorCompletion_and_mem_range_lTensorCompletion
    (hcov₁ : cov₁.IsMetricCompatible) (hcov₂ : cov₂.IsMetricCompatible)
    {f : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ]
      LpSection ℝ G W 2 (riemannianVolume J N))}
    (hf : LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.completedTensorProdEquiv f) ∈
      Set.range (toLp (cov₁.externalTensor cov₂))) :
    f ∈ Set.range ((toLp cov₁).rTensorCompletion (LpSection ℝ G W 2 (riemannianVolume J N))) ∧
      f ∈ Set.range ((toLp cov₂).lTensorCompletion (LpSection ℝ F V 2 (riemannianVolume I M))) := by
  obtain ⟨ι, κ, b, b', μ, ν, u, v, hu, hμ, hμ₀, hv, hν, hν₀, hw, hwμ⟩ :=
    exists_eigenbasis_externalTensor cov₁ cov₂ hcov₁ hcov₂
  -- All three conditions are weighted square summability of the coordinates `⟪bᵢ ⊗ b'ⱼ, f⟫`,
  -- with the weights `μᵢ + νⱼ + 1`, `μᵢ + 1` and `νⱼ + 1`.
  have h := (isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq
    (fun v w ↦ real_inner_comm w v) hw (fun p z ↦ (innerSL_apply_apply ℝ _ _).trans (hwμ p z))).1 hf
  simp only [HilbertBasis.mapₗᵢ_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.inner_map_map] at h
  obtain ⟨h₁, h₂⟩ := (TauCeti.summable_add_add_one_mul_sq_iff hμ₀ hν₀ _).1 h
  exact ⟨(ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable b' hu hμ).2 h₁,
    (ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable b hv hν).2 h₂⟩

/-- *$`H^1` of an external tensor product lies in $`H^1(V) \mathbin{\widehat{\otimes}} L^2(W)`.* Let
$`\nabla^1` and $`\nabla^2` be smooth metric connections on vector bundles $`V \to M` and $`W \to N`
with smooth fibre metrics over closed Riemannian manifolds, and identify $`L^2(V \boxtimes W)` with
the completed Hilbert tensor product $`L^2(V) \mathbin{\widehat{\otimes}} L^2(W)` through the
unitary $`U` sending $`s \otimes t` to $`(x, y) \mapsto s x \otimes t y`. If $`U(f)` is the value of
an element of $`H^1(V \boxtimes W)`, then {lean}`f` lies in
$`H^1(V) \mathbin{\widehat{\otimes}} L^2(W)`, the image of the amplification of the value map
$`H^1(V) \to L^2(V)`. -/
theorem mem_range_rTensorCompletion_of_mem_range_toLp (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible)
    {f : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ]
      LpSection ℝ G W 2 (riemannianVolume J N))}
    (hf : LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.completedTensorProdEquiv f) ∈
      Set.range (toLp (cov₁.externalTensor cov₂))) :
    f ∈ Set.range ((toLp cov₁).rTensorCompletion (LpSection ℝ G W 2 (riemannianVolume J N))) :=
  (mem_range_rTensorCompletion_and_mem_range_lTensorCompletion cov₁ cov₂ hcov₁ hcov₂ hf).1

/-- *$`H^1` of an external tensor product lies in $`L^2(V) \mathbin{\widehat{\otimes}} H^1(W)`.* Let
$`\nabla^1` and $`\nabla^2` be smooth metric connections on vector bundles $`V \to M` and $`W \to N`
with smooth fibre metrics over closed Riemannian manifolds, and identify $`L^2(V \boxtimes W)` with
the completed Hilbert tensor product $`L^2(V) \mathbin{\widehat{\otimes}} L^2(W)` through the
unitary $`U` sending $`s \otimes t` to $`(x, y) \mapsto s x \otimes t y`. If $`U(f)` is the value of
an element of $`H^1(V \boxtimes W)`, then {lean}`f` lies in
$`L^2(V) \mathbin{\widehat{\otimes}} H^1(W)`, the image of the amplification of the value map
$`H^1(W) \to L^2(W)`. -/
theorem mem_range_lTensorCompletion_of_mem_range_toLp (hcov₁ : cov₁.IsMetricCompatible)
    (hcov₂ : cov₂.IsMetricCompatible)
    {f : Completion (LpSection ℝ F V 2 (riemannianVolume I M) ⊗[ℝ]
      LpSection ℝ G W 2 (riemannianVolume J N))}
    (hf : LpSection.castₗᵢ riemannianVolume_prod.symm (LpSection.completedTensorProdEquiv f) ∈
      Set.range (toLp (cov₁.externalTensor cov₂))) :
    f ∈ Set.range ((toLp cov₂).lTensorCompletion (LpSection ℝ F V 2 (riemannianVolume I M))) :=
  (mem_range_rTensorCompletion_and_mem_range_lTensorCompletion cov₁ cov₂ hcov₁ hcov₂ hf).2

end SobolevH1

end CovariantDerivative
