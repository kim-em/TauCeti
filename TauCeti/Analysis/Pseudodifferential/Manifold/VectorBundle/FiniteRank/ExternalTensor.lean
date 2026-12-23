/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff
import scripts.DocRoles

set_option doc.verso true

/-!
# Truncated amplifications on external tensor products have order $`-\infty`

Let $`M` and $`N` be compact manifolds modelled on $`\mathbb{R}^n` and $`\mathbb{R}^{n2}`, with
finite measures $`\mu` and $`\nu` having smooth positive densities, and let $`E \to M` and
$`E_2 \to N` be smooth complex vector bundles whose Hermitian metrics are smooth. Chart
$`M \times N` on $`\mathbb{R}^{n+n2}` by products of charts
({name}`TauCeti.prodEuclideanChartedSpace`), so that the classical pseudodifferential operators
between bundles over $`M \times N` are defined, and give the complex external tensor product
$`E \boxtimes E_2` its tensor product Hermitian metric. The space
$`L^2(E \boxtimes E_2, \mu \otimes \nu)` is the completed Hilbert tensor product
$`L^2(E, \mu) \mathbin{\hat\otimes} L^2(E_2, \nu)` through the unitary $`U` sending $`f \otimes g`
to $`(x, y) \mapsto f x \otimes g y` ({name}`TauCeti.LpSection.completedTensorProdEquiv`), so
Hilbert bases $`b` of $`L^2(E, \mu)` and $`b'` of $`L^2(E_2, \nu)` give the product basis
$`B = b \boxtimes b'` of $`L^2(E \boxtimes E_2, \mu \otimes \nu)`
({name}`HilbertBasis.externalTensor`).

This file shows that when the vectors $`b_i` and $`b'_j` involved are classes of smooth sections
$`u_i` and $`v_j`, as for the eigenbases of elliptic operators, every linear map $`T` from
$`L^2(E \boxtimes E_2, \mu \otimes \nu)` to $`L^2(F', \mu \otimes \nu)`, for any smooth complex
bundle $`F'` over $`M \times N`, sending the vectors $`B(i, j)`, $`(i, j) \in s`, of a finite set
$`s` to classes of smooth sections, composed with the projection $`\Pi_s` onto these vectors, is
given on smooth sections by an operator of order $`-\infty` on $`M \times N`
({forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod`).
In particular this holds for the amplification $`S \otimes 1` of a bounded operator
$`S : L^2(E, \mu) \to L^2(F, \mu)`, read on $`L^2(E \boxtimes E_2)` through $`U`, as soon as $`S`
sends the $`b_i` involved to classes of smooth sections $`w_i`, as a smoothing operator does
({forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion`),
and for $`1 \otimes S'` with $`S' : L^2(E_2, \nu) \to L^2(F_2, \nu)`
({forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion`).

Truncations $`T \Pi_R`, with $`\Pi_R` the spectral truncation at $`R^2` of the shifted connection
Laplacian of $`E \boxtimes E_2`, which keeps finitely many products of eigensections, are how the
bounded amplified terms $`S \otimes 1` of the external product of two elliptic operators, such as
the smoothing remainders of the factors, are approximated by finite-rank operators in the operator
norm from $`H^1`; for real bundles the error is at most $`\|S\| / R`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Truncation")}`CovariantDerivative.SobolevH1.norm_comp_toLp_sub_comp_projection_tensorProduct_comp_toLp_le`).
This file does not treat $`\Pi_R` itself: it covers truncations $`\Pi_s` by finitely many
product-basis vectors that are classes of smooth sections, and $`T \Pi_R` is an instance once
$`\Pi_R` is identified with such a projection. The truncated operators $`T \Pi_s` are operators of
order $`-\infty` between bundles over $`M \times N`, so that they may be added to classical
pseudodifferential operators on the product. This is the bundle form of
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Prod.Truncation")}`TauCeti.Manifold.SobolevH1.exists_rTensorCompletion_comp_projection_eq_integralOperatorL2`
for functions.

*Truncations on $`H \mathbin{\hat\otimes} H_2`.* For elliptic $`P` and $`Q`, the product
$`D = D_P \otimes 1 + \Gamma \otimes D_Q` acts on $`H \mathbin{\hat\otimes} H_2` with
$`H = L^2(E_0) \oplus L^2(E_1)` and $`H_2 = L^2(E_{20}) \oplus L^2(E_{21})`
({name (scope := "TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic")}`HilbertBasis.gradedTensorSum`),
diagonally in a product $`b \otimes c` of eigenbases of $`D_P` and $`D_Q` whose vectors are pairs of
classes of smooth sections. Its spectral truncation $`\Pi_C`, the projection onto the vectors
$`b_i \otimes c_j` with $`\lambda_i^2 + \mu_j^2 \le C`, approximates bounded operators such as
$`S \otimes 1` and $`\Gamma \otimes S'` from the graph space of $`D`
({name (scope := "TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Truncation")}`HilbertBasis.norm_comp_graphFst_sub_comp_projection_comp_graphFst_le`),
and keeps finitely many vectors
({name (scope := "TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Truncation")}`HilbertBasis.finite_setOf_sq_add_sq_le`).
This file reads a truncation $`T \Pi_s` by a finite set $`s` on $`H \mathbin{\hat\otimes} H_2`
between external tensor products, through bounded operators $`J : L^2(E) \to H` and
$`J_2 : L^2(E_2) \to H_2` on the source, such as the inclusions of the summands, and shows that it
has order $`-\infty` on $`M \times N` whenever $`J^\dagger b_i`, $`J_2^\dagger c_j` and
$`T (b_i \otimes c_j)` are classes of smooth sections for $`(i, j) \in s`
({forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_mapLCompletion`).
For $`T = L \otimes L_2`, which covers the entries of $`(S \otimes 1) \Pi_s` and
$`(\Gamma \otimes S') \Pi_s`, it suffices that $`L b_i` and $`L_2 c_j` are classes of smooth
sections
({forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_mapLCompletion_projection`).
The results on $`L^2(E \boxtimes E_2)` above are the case $`H = L^2(E)`, $`H_2 = L^2(E_2)` and
$`J = J_2 = 1`, since $`B = b \boxtimes b'` is the transport of $`b \otimes b'` along $`U`
({name}`HilbertBasis.externalTensor_eq_mapₗᵢ`), so that $`\Pi_s` on $`L^2(E \boxtimes E_2)` is the
conjugate by $`U` of $`\Pi_s` on $`L^2(E) \mathbin{\hat\otimes} L^2(E_2)`
({name}`HilbertBasis.projection_mapₗᵢ_apply`).

## The argument

The operator $`T \Pi_s` sends $`f` to $`\sum_{(i, j) \in s} \langle B(i, j), f\rangle \, T B(i, j)`,
where $`B(i, j)` is the class of the smooth section $`(x, y) \mapsto u_i x \otimes v_j y`
({name}`ContMDiffSection.externalTensorComplex`, read in Euclidean charts by
{name}`ContMDiffSection.prodEuclideanChartedSpace`; its class is computed by
{name}`ContMDiffSection.toLp_eq_prodTmul`) and $`T B(i, j)` is the class of a smooth section by
assumption. For the amplifications $`S \otimes 1` and $`1 \otimes S'` the latter is again a pure
tensor $`(x, y) \mapsto w_i x \otimes v_j y`, respectively $`(x, y) \mapsto u_i x \otimes w'_j y`. A
finite sum of rank-one operators $`f \mapsto \langle [\sigma], f\rangle [\tau]` built from smooth
sections is an operator of order $`-\infty`
({name}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_sum_inner_smul`), so
$`T \Pi_s` is one, provided the measure has a smooth density in every chart, which holds for
$`\mu \otimes \nu` since it has a smooth positive density
({name}`TauCeti.HasSmoothPositiveDensity.prod`), and the Hermitian metric of the source bundle is
smooth, which holds for the tensor product metric of $`E \boxtimes E_2`
({name}`IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace`). On
$`H \mathbin{\hat\otimes} H_2` the coordinate of $`(J \otimes J_2) f` along $`b_i \otimes c_j` is
the coordinate of $`f` along $`J^\dagger b_i \otimes J_2^\dagger c_j`
({name}`TensorProduct.adjoint_mapLCompletion`), which $`U` carries to the pointwise tensor of the
smooth sections $`J^\dagger b_i` and $`J_2^\dagger c_j`. The rank-one argument is the truncation
$`T \Pi_s A` by a Hilbert basis of any Hilbert space read through a bounded $`A`
({name}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset`),
applied with $`A = (J \otimes J_2) U^{-1}`, and the results on $`L^2(E \boxtimes E_2)` follow with
$`J = J_2 = 1`.

## Main results

* {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod`:
  $`T \Pi_s` has order $`-\infty` on $`M \times N` when $`T` sends the $`B(i, j)`, $`(i, j) \in s`,
  to classes of smooth sections.
* {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion`,
  {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion`:
  the truncated amplifications $`(S \otimes 1) \Pi_s` and $`(1 \otimes S') \Pi_s` have order
  $`-\infty` on $`M \times N`.
* The truncation $`T \Pi_s (J \otimes J_2)` on a completed tensor product
  $`H \mathbin{\hat\otimes} H_2`, read on $`L^2(E \boxtimes E_2)`, has order $`-\infty`:
  {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_mapLCompletion`.
* The truncation $`(L \otimes L_2) \Pi_s (J \otimes J_2)`, read from $`L^2(E \boxtimes E_2)` to
  $`L^2(F \boxtimes F_2)`, has order $`-\infty`:
  {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_mapLCompletion_projection`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §9 (the product of two elliptic operators, and the approximation of operators by finite-rank
  operators built from eigensections).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold InnerProductSpace TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [∀ x, FiniteDimensional ℂ (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ y, NormedAddCommGroup (F₂ y)]
  [∀ y, InnerProductSpace ℂ (F₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)] [FiberBundle W₂ F₂]
  [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)]

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] [ContinuousFiberNorm V₂ E₂] [ContinuousFiberNorm W₂ F₂]

/-! ### Truncations on completed tensor products of two Hilbert spaces -/

section CompletedTensorProduct

open UniformSpace (Completion)
open TensorProduct (mapLCompletion)

attribute [local instance] prodEuclideanChartedSpace

variable {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  {ι κ : Type*} {b : HilbertBasis ι ℂ H} {c : HilbertBasis κ ℂ H₂}

/-- *Entries of truncations on $`H \mathbin{\hat\otimes} H_2` have order $`-\infty` on
$`M \times N`.* Let {lean}`μ` and {lean}`ν` have smooth positive densities, let the Hermitian
metrics of {lean}`E` and {lean}`E₂` be smooth, and let {lean}`b` and {lean}`c` be Hilbert bases of
Hilbert spaces {lean}`H` and {lean}`H₂`, with product basis $`B = b \otimes c` of
$`H \mathbin{\hat\otimes} H_2`. Read $`L^2(E \boxtimes E_2, \mu \otimes \nu)` in
$`H \mathbin{\hat\otimes} H_2` through the unitary $`U` of
{name}`TauCeti.LpSection.completedTensorProdEquiv` and bounded operators $`J : L^2(E, \mu) \to H`
and $`J_2 : L^2(E_2, \nu) \to H_2`. For a finite set {lean}`s` of pairs of indices such that
$`J^\dagger b_i = [u_i]` and $`J_2^\dagger c_j = [v_j]` are classes of smooth sections for every
$`(i, j) \in s`, and a linear map $`T : H \mathbin{\hat\otimes} H_2 \to L^2(F', \mu \otimes \nu)`
into the $`L^2` sections of any smooth complex bundle {lean}`F'` over $`M \times N` sending each
such $`B(i, j)` to the class of a smooth section $`w_{ij}`, the operator
$`T \circ \Pi_s \circ (J \otimes J_2) \circ U^{-1}`, where $`\Pi_s` =
{name}`HilbertBasis.projection` of $`B` at $`s`, is given on smooth sections of $`E \boxtimes E_2`,
over $`M \times N` charted by {name}`TauCeti.prodEuclideanChartedSpace`, by an operator $`Q` of
order $`-\infty`.

For $`H = L^2(E_0) \oplus L^2(E_1)` and {lean}`J` the inclusion of a summand, $`J^\dagger` is the
projection onto it, so this covers the entries of operators on
$`(L^2(E_0) \oplus L^2(E_1)) \mathbin{\hat\otimes} (L^2(E_{20}) \oplus L^2(E_{21}))` between the
four external tensor products. -/
theorem
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_mapLCompletion
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] {F' : M × N → Type*}
    [TopologicalSpace (TotalSpace W' F')] [∀ p, NormedAddCommGroup (F' p)]
    [∀ p, NormedSpace ℂ (F' p)] [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
    [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace (n + n₂))] [ContinuousFiberNorm W' F']
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {s : Set (ι × κ)} (hs : s.Finite) (J : LpSection ℂ V E 2 μ →L[ℂ] H)
    (J₂ : LpSection ℂ V₂ E₂ 2 ν →L[ℂ] H₂)
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = J.adjoint (b p.1))
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = J₂.adjoint (c p.2))
    (T : Completion (H ⊗[ℂ] H₂) →ₗ[ℂ] LpSection ℂ W' F' 2 (μ.prod ν))
    {w : ι × κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯}
    (hT : ∀ p ∈ s, T (b.tensorProduct c p) = ContMDiffSection.toLp 2 (μ.prod ν) (w p)) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          T ((b.tensorProduct c).projection s (mapLCompletion J J₂
            (LpSection.completedTensorProdEquiv.symm (ContMDiffSection.toLp 2 (μ.prod ν) σ)))) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- Take `A = (J ⊗ J₂) U⁻¹`, whose adjoint `U (J† ⊗ J₂†)` sends `bᵢ ⊗ cⱼ` to `[uᵢ ⊠ vⱼ]`.
  rw [← hs.coe_toFinset]
  exact exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset
    (fun _ he ↦ (hμ.prod hν).exists_contDiffOn_integral_eq he)
    (IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace hE hE₂)
    (b.tensorProduct c) hs.toFinset
    (mapLCompletion J J₂ ∘L ((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := V) (V := E)
      (G := V₂) (W := E₂) (μ := μ) (ν := ν)).symm.toContinuousLinearEquiv : _ →L[ℂ] _))
    (u := fun p ↦ ((u p.1).externalTensorComplex (v p.2)).prodEuclideanChartedSpace)
    (fun p hp ↦ by
      rw [Set.Finite.mem_toFinset] at hp
      simp only [ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm,
        TensorProduct.adjoint_mapLCompletion, ContinuousLinearMap.comp_apply,
        HilbertBasis.tensorProduct_apply', TensorProduct.mapLCompletion_tmul, ← hu p hp, ← hv p hp]
      rw [ContMDiffSection.toLp_eq_prodTmul (u p.1) (v p.2) _ fun _ ↦ by simp]
      simp)
    T fun p hp ↦ hT p (hs.mem_toFinset.1 hp)

/-- *Truncated tensor products of operators have order $`-\infty` on $`M \times N`.* Let {lean}`μ`
and {lean}`ν` have smooth positive densities, let the Hermitian metrics of {lean}`E` and {lean}`E₂`
be smooth, and let {lean}`b` and {lean}`c` be Hilbert bases of Hilbert spaces {lean}`H` and
{lean}`H₂`, with product basis $`B = b \otimes c` of $`H \mathbin{\hat\otimes} H_2`. Let
$`J : L^2(E, \mu) \to H`, $`J_2 : L^2(E_2, \nu) \to H_2`, $`L : H \to L^2(F, \mu)` and
$`L_2 : H_2 \to L^2(F_2, \nu)` be bounded operators, and {lean}`s` a finite set of pairs of indices
such that $`J^\dagger b_i = [u_i]`, $`J_2^\dagger c_j = [v_j]`, $`L b_i = [w_i]` and
$`L_2 c_j = [w'_j]` are classes of smooth sections for every $`(i, j) \in s`. Then the operator
$`U (L \otimes L_2) \Pi_s (J \otimes J_2) U^{-1}`, where $`\Pi_s` = {name}`HilbertBasis.projection`
of $`B` at $`s` and $`U` is the unitary of {name}`TauCeti.LpSection.completedTensorProdEquiv` on
both sides, is given on smooth sections of $`E \boxtimes E_2`, over $`M \times N` charted by
{name}`TauCeti.prodEuclideanChartedSpace`, by an operator $`Q` of order $`-\infty` from
$`E \boxtimes E_2` to $`F \boxtimes F_2`.

With $`L = \pi \circ S` and $`L_2 = \pi_2` for a bounded operator $`S` on {lean}`H` and coordinate
projections $`\pi`, $`\pi_2`, or with $`L = \pi \circ \Gamma` and $`L_2 = \pi_2 \circ S'`, these are
the entries of the truncated amplifications $`(S \otimes 1) \Pi_s` and $`(\Gamma \otimes S') \Pi_s`
between the external tensor products of the summands. The spectral truncation $`\Pi_C` of the graded
tensor sum is the case $`s = \{(i, j) \mid \lambda_i^2 + \mu_j^2 \le C\}`, finite when $`D_P` and
$`D_Q` have compact resolvent
({name (scope := "TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Truncation")}`HilbertBasis.finite_setOf_sq_add_sq_le`).
-/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_mapLCompletion_projection
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {s : Set (ι × κ)} (hs : s.Finite) (J : LpSection ℂ V E 2 μ →L[ℂ] H)
    (J₂ : LpSection ℂ V₂ E₂ 2 ν →L[ℂ] H₂) (L : H →L[ℂ] LpSection ℂ W F 2 μ)
    (L₂ : H₂ →L[ℂ] LpSection ℂ W₂ F₂ 2 ν)
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    {w : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {w' : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = J.adjoint (b p.1))
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = J₂.adjoint (c p.2))
    (hw : ∀ p ∈ s, L (b p.1) = ContMDiffSection.toLp 2 μ (w p.1))
    (hw' : ∀ p ∈ s, L₂ (c p.2) = ContMDiffSection.toLp 2 ν (w' p.2)) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          LpSection.completedTensorProdEquiv (mapLCompletion L L₂
            ((b.tensorProduct c).projection s (mapLCompletion J J₂
              (LpSection.completedTensorProdEquiv.symm
                (ContMDiffSection.toLp 2 (μ.prod ν) σ))))) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- `L ⊗ L₂` sends `bᵢ ⊗ cⱼ` to the class of the smooth section `wᵢ ⊠ w'ⱼ`.
  exact
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_mapLCompletion
      hμ hν hE hE₂ hs J J₂ hu hv
      (((LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := W) (V := F) (G := W₂) (W := F₂)
          (μ := μ) (ν := ν)).toContinuousLinearEquiv : _ →L[ℂ] _) ∘L
        mapLCompletion L L₂).toLinearMap
      (w := fun p ↦ ((w p.1).externalTensorComplex (w' p.2)).prodEuclideanChartedSpace)
      fun p hp ↦ by
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          HilbertBasis.tensorProduct_apply', TensorProduct.mapLCompletion_tmul,
          LpSection.completedTensorProdEquiv_coe_tmul]
        rw [hw p hp, hw' p hp,
          ContMDiffSection.toLp_eq_prodTmul (w p.1) (w' p.2) _ fun _ ↦ by simp]

end CompletedTensorProduct

/-! ### Truncations in the product basis of $`L^2(E \boxtimes E_2)` -/

section General

attribute [local instance] prodEuclideanChartedSpace

/-- *Truncations of operators on external tensor products have order $`-\infty` on $`M \times N`.*
Let {lean}`μ` and {lean}`ν` have smooth positive densities, let the Hermitian metrics of {lean}`E`
and {lean}`E₂` be smooth, and let {lean}`b` and {lean}`b'` be Hilbert bases of $`L^2(E, \mu)` and
$`L^2(E_2, \nu)`, with product basis $`B = b \boxtimes b'` of
$`L^2(E \boxtimes E_2, \mu \otimes \nu)`. Chart $`M \times N` by
{name}`TauCeti.prodEuclideanChartedSpace`. For a finite set {lean}`s` of pairs of indices such that
$`b_i = [u_i]` and $`b'_j = [v_j]` are classes of smooth sections for every $`(i, j) \in s`, and a
linear map $`T : L^2(E \boxtimes E_2, \mu \otimes \nu) \to L^2(F', \mu \otimes \nu)` into the $`L^2`
sections of any smooth complex bundle {lean}`F'` over $`M \times N`, sending each such $`B(i, j)` to
the class of a smooth section $`w_{ij}` of {lean}`F'`, the operator $`T \circ \Pi_s`, where $`\Pi_s`
= {name}`HilbertBasis.projection` of $`B` at $`s`, is given on smooth sections of $`E \boxtimes E_2`
by an operator $`Q` of order $`-\infty` from $`E \boxtimes E_2` to {lean}`F'`:
$`[Q \sigma] = T (\Pi_s [\sigma])`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_prod
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W'] {F' : M × N → Type*}
    [TopologicalSpace (TotalSpace W' F')] [∀ p, NormedAddCommGroup (F' p)]
    [∀ p, NormedSpace ℂ (F' p)] [FiberBundle W' F'] [VectorBundle ℝ W' F'] [VectorBundle ℂ W' F']
    [ContMDiffVectorBundle ∞ W' F' 𝓘(ℝ, CoordinateSpace (n + n₂))] [ContinuousFiberNorm W' F']
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} (s : Finset (ι × κ))
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = b p.1)
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = b' p.2)
    (T : LpSection ℂ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) 2 (μ.prod ν) →ₗ[ℂ]
      LpSection ℂ W' F' 2 (μ.prod ν))
    {w : ι × κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯}
    (hT : ∀ p ∈ s,
      T (LpSection.prodTmul (b p.1) (b' p.2)) = ContMDiffSection.toLp 2 (μ.prod ν) (w p)) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); W', F'⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          T ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- `B = b ⊠ b'` is the transport of `b ⊗ b'` along `U`; take `J = J₂ = 1`.
  obtain ⟨Q, hQ, hQσ⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_mapLCompletion
      hμ hν hE hE₂ s.finite_toSet (.id ℂ _) (.id ℂ _) (b := b) (c := b')
      (fun p hp ↦ by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hu p hp])
      (fun p hp ↦ by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hv p hp])
      (T ∘ₗ LpSection.completedTensorProdEquiv.toLinearEquiv.toLinearMap) (w := w)
      (fun p hp ↦ by
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearIsometryEquiv.coe_toLinearEquiv, ← hT p hp, HilbertBasis.tensorProduct_apply',
          LpSection.completedTensorProdEquiv_coe_tmul])
  refine ⟨Q, hQ, fun σ ↦ ?_⟩
  rw [hQσ, TensorProduct.mapLCompletion_id, ContinuousLinearMap.id_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    HilbertBasis.externalTensor_eq_mapₗᵢ, HilbertBasis.projection_mapₗᵢ_apply]

end General

/-- *The truncated amplification $`(S \otimes 1) \Pi_s` has order $`-\infty` on $`M \times N`.* Let
{lean}`μ` and {lean}`ν` have smooth positive densities, let the Hermitian metrics of {lean}`E` and
{lean}`E₂` be smooth, and let {lean}`b` and {lean}`b'` be Hilbert bases of $`L^2(E, \mu)` and
$`L^2(E_2, \nu)`. For a bounded operator $`S : L^2(E, \mu) \to L^2(F, \mu)` and a finite set
{lean}`s` of pairs of indices such that $`b_i = [u_i]` and $`b'_j = [v_j]` are classes of smooth
sections and $`S b_i` is the class of a smooth section $`w_i` of {lean}`F` for every
$`(i, j) \in s`, as for a smoothing operator, the amplification $`S \otimes 1`, read on
$`L^2(E \boxtimes E_2, \mu \otimes \nu)` through the unitary $`U` of
{name}`TauCeti.LpSection.completedTensorProdEquiv` and composed with the projection $`\Pi_s` onto
the vectors $`B (i, j) = [u_i \boxtimes v_j]`, $`(i, j) \in s`, of the product basis
$`B = b \boxtimes b'`, is given on smooth sections of $`E \boxtimes E_2` over $`M \times N`, charted
by {name}`TauCeti.prodEuclideanChartedSpace`, by an operator $`Q` of order $`-\infty` from
$`E \boxtimes E_2` to $`F \boxtimes E_2`:
$`[Q \sigma] = U ((S \otimes 1) (U^{-1} (\Pi_s [\sigma])))`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_rTensorCompletion
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} (s : Finset (ι × κ))
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = b p.1)
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = b' p.2)
    (S : LpSection ℂ V E 2 μ →L[ℂ] LpSection ℂ W F 2 μ)
    {w : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hw : ∀ p ∈ s, S (b p.1) = ContMDiffSection.toLp 2 μ (w p.1)) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂, ExternalTensor ℂ F E₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          LpSection.completedTensorProdEquiv (S.rTensorCompletion (LpSection ℂ V₂ E₂ 2 ν)
            (LpSection.completedTensorProdEquiv.symm
              ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)))) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- Take `J = J₂ = L₂ = 1` and `L = S`; `B = b ⊠ b'` is the transport of `b ⊗ b'` along `U`.
  obtain ⟨Q, hQ, hQσ⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_mapLCompletion_projection
      hμ hν hE hE₂ s.finite_toSet (.id ℂ _) (.id ℂ _) S (.id ℂ _) (b := b) (c := b')
      (fun p hp ↦ by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hu p hp])
      (fun p hp ↦ by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hv p hp])
      hw fun p hp ↦ (hv p hp).symm
  refine ⟨Q, hQ, fun σ ↦ ?_⟩
  rw [hQσ, TensorProduct.mapLCompletion_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion,
    HilbertBasis.externalTensor_eq_mapₗᵢ, HilbertBasis.projection_mapₗᵢ_apply,
    LinearIsometryEquiv.symm_apply_apply]

/-- *The truncated amplification $`(1 \otimes S') \Pi_s` has order $`-\infty` on $`M \times N`.* Let
{lean}`μ` and {lean}`ν` have smooth positive densities, let the Hermitian metrics of {lean}`E` and
{lean}`E₂` be smooth, and let {lean}`b` and {lean}`b'` be Hilbert bases of $`L^2(E, \mu)` and
$`L^2(E_2, \nu)`. For a bounded operator $`S' : L^2(E_2, \nu) \to L^2(F_2, \nu)` and a finite set
{lean}`s` of pairs of indices such that $`b_i = [u_i]` and $`b'_j = [v_j]` are classes of smooth
sections and $`S' b'_j` is the class of a smooth section $`w'_j` of {lean}`F₂` for every
$`(i, j) \in s`, the amplification $`1 \otimes S'`, read on $`L^2(E \boxtimes E_2, \mu \otimes \nu)`
through the unitary $`U` of {name}`TauCeti.LpSection.completedTensorProdEquiv` and composed with the
projection $`\Pi_s` onto the vectors $`B (i, j) = [u_i \boxtimes v_j]`, $`(i, j) \in s`, of the
product basis $`B = b \boxtimes b'`, is given on smooth sections of $`E \boxtimes E_2` over
$`M \times N`, charted by {name}`TauCeti.prodEuclideanChartedSpace`, by an operator $`Q` of order
$`-\infty` from $`E \boxtimes E_2` to $`E \boxtimes F_2`:
$`[Q \sigma] = U ((1 \otimes S') (U^{-1} (\Pi_s [\sigma])))`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_lTensorCompletion
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {ι κ : Type*} {b : HilbertBasis ι ℂ (LpSection ℂ V E 2 μ)}
    {b' : HilbertBasis κ ℂ (LpSection ℂ V₂ E₂ 2 ν)} (s : Finset (ι × κ))
    {u : ι → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hu : ∀ p ∈ s, ContMDiffSection.toLp 2 μ (u p.1) = b p.1)
    (hv : ∀ p ∈ s, ContMDiffSection.toLp 2 ν (v p.2) = b' p.2)
    (S' : LpSection ℂ V₂ E₂ 2 ν →L[ℂ] LpSection ℂ W₂ F₂ 2 ν)
    {w' : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hw' : ∀ p ∈ s, S' (b' p.2) = ContMDiffSection.toLp 2 ν (w' p.2)) :
    letI := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂, ExternalTensor ℂ E F₂⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ σ,
        ContMDiffSection.toLp 2 (μ.prod ν) (Q σ) =
          LpSection.completedTensorProdEquiv (S'.lTensorCompletion (LpSection ℂ V E 2 μ)
            (LpSection.completedTensorProdEquiv.symm
              ((b.externalTensor b').projection s (ContMDiffSection.toLp 2 (μ.prod ν) σ)))) := by
  let := prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n₂) (M := M) (N := N)
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  -- Take `J = J₂ = L = 1` and `L₂ = S'`; `B = b ⊠ b'` is the transport of `b ⊗ b'` along `U`.
  obtain ⟨Q, hQ, hQσ⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_mapLCompletion_projection
      hμ hν hE hE₂ s.finite_toSet (.id ℂ _) (.id ℂ _) (.id ℂ _) S' (b := b) (c := b')
      (fun p hp ↦ by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hu p hp])
      (fun p hp ↦ by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hv p hp])
      (fun p hp ↦ (hu p hp).symm) hw'
  refine ⟨Q, hQ, fun σ ↦ ?_⟩
  rw [hQσ, TensorProduct.mapLCompletion_id, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.lTensorCompletion_eq_mapLCompletion,
    HilbertBasis.externalTensor_eq_mapₗᵢ, HilbertBasis.projection_mapₗᵢ_apply,
    LinearIsometryEquiv.symm_apply_apply]


end TauCeti
