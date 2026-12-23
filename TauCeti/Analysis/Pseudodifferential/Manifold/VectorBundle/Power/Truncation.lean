/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Truncation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# Spectral truncation of a classical operator on a vector bundle

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density, $`E` a smooth complex vector bundle over $`M` with finite-dimensional model
fibre whose fibres carry Hermitian inner products with continuous norms, and
$`P : \Gamma(E) \to \Gamma(E)` a classical pseudodifferential operator of order $`m \ge 0`. Suppose
its realization $`A` in $`L^2(E, \mu)` has compact resolvent. Let $`B` be a Hilbert basis of
eigenvectors of $`A`, with $`A(B(k)) = \lambda_k B(k)` and real eigenvalues bounded below by a
common constant $`c`. The spectral truncation at $`\Lambda` is the coordinate projection

$`\Pi_{\Lambda}`, the projection {name}`HilbertBasis.projection` of $`B` onto
$`\{k \mid \lambda_k \le \Lambda\}`

onto the eigenvectors with eigenvalues at most $`\Lambda`. For the finite sum and smooth kernel
results suppose $`B` is represented by smooth eigensections $`u_k` of $`P`. When $`m > 0`, the
Hermitian metric is smooth and $`P` is elliptic and formally self-adjoint,
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Spectrum")}`TauCeti.IsSectionClassicalElliptic.exists_hilbertBasis_toLp_eq`
supplies such a basis. The lower bound on the eigenvalues is a separate hypothesis. It can be
negative, for instance for a Laplacian shifted down by a constant.

* *Finite rank.* Only finitely many eigenvalues $`\lambda_k` are at most $`\Lambda`, and
  $`\Pi_{\Lambda} f = \sum_{\lambda_k \le \Lambda} \langle u_k, f \rangle u_k`
  ({forward}`TauCeti.exists_finset_projection_setOf_le_apply_eq_sum`).
* *Smooth kernels.* If the Hermitian metric of $`E` is smooth, then on smooth sections
  $`\Pi_{\Lambda}` agrees in $`L^2` with an operator of order $`-\infty`
  ({forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_projection`).
  More generally, so does $`T \Pi_{\Lambda}` for every linear map $`T` from $`L^2(E, \mu)` to
  $`L^2(F, \mu)` sending the eigensections $`u_k` with $`\lambda_k \le \Lambda` to smooth sections
  $`w_k`
  ({forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection`).
  The operator constructed is
  $`s \mapsto \sum_{\lambda_k \le \Lambda} \left(\int \langle u_k, s \rangle \, d\mu\right) \cdot w_k`,
  which has order $`-\infty` with the smooth kernel
  $`\sum_{\lambda_k \le \Lambda} w_k(x) \langle u_k(y), \cdot \rangle` by
  {name}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_apply_eq_sum_integral_smul`;
  the statements record only its existence.

For the two norm estimates suppose $`A` is self-adjoint and strictly positive. They apply to any
Hilbert eigenbasis, including the one given by
{name}`IsSelfAdjoint.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent`. For a basis
represented by smooth eigensections,
{name}`TauCeti.exists_mem_domain_sectionChartSobolevRealization_eq_smul` gives the eigenvector
equations for $`A`. A typical example is $`L = 1 + \nabla\cdot\nabla` for a metric connection
$`\nabla`, with $`m = 2`.

* *The tail estimate.* For every real $`s \ge 0` there is a constant $`C`, independent of
  $`\Lambda`, with

  $`\|x - \Pi_{\Lambda} x\|_{L^2} \le C \Lambda^{-s} \|x\|_{H^{s m}}` for all $`\Lambda > 0` and
  $`x \in H^{s m}(M; E)`

  ({forward}`IsSelfAdjoint.exists_norm_sub_projection_apply_le`). It combines the abstract estimate
  $`\|u - \Pi_{\Lambda} u\| \le \Lambda^{-s} \|A^s u\|`
  ({name}`LinearPMap.norm_sub_projection_apply_le`) with the one-sided bound
  $`\|A^s x\| \le C \|x\|_{H^{s m}}`
  ({name}`IsSelfAdjoint.exists_norm_posPow_sectionChartSobolevToLpSection_le`). Neither estimate
  requires ellipticity.
* *Finite-rank approximation of bounded operators.* For $`s \ge 0` and every bounded linear map
  $`T : L^2(E, \mu) \to F` into a seminormed complex vector space, the tail estimate gives
  $`\|T - T \Pi_{\Lambda}\|_{H^{s m} \to F} \le C \|T\| \Lambda^{-s}` for $`\Lambda > 0`
  ({forward}`IsSelfAdjoint.exists_norm_comp_sub_comp_projection_comp_le`). For $`s > 0` this gives
  convergence in operator norm as $`\Lambda \to \infty`. At $`s = 0` the bound is uniform in
  $`\Lambda` and convergence can fail, for instance for the identity on an infinite-dimensional
  $`L^2(E, \mu)`.

For $`L = 1 + \nabla\cdot\nabla`, $`s = 1/2` and $`\Lambda = R^2` with $`R > 0` the last estimate
reads $`\|T - T \Pi_{R^2}\|_{H^1 \to F} \le C \|T\| / R`. This is the bundle form of
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Truncation")}`TauCeti.Manifold.SobolevH1.norm_comp_toLp_sub_comp_projection_comp_toLp_le`,
for the Laplacian on functions.

## Main results

* {forward}`TauCeti.exists_finset_projection_setOf_le_apply_eq_sum`: $`\Pi_{\Lambda}` is a finite
  sum of rank-one projections onto smooth eigensections.
* {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection`,
  {forward}`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_projection`:
  $`T \Pi_{\Lambda}` and $`\Pi_{\Lambda}` are given on smooth sections by operators of order
  $`-\infty`.
* {forward}`IsSelfAdjoint.exists_norm_sub_projection_apply_le`: the tail estimate
  from $`H^{s m}(M; E)` to $`L^2(E, \mu)`.
* {forward}`IsSelfAdjoint.exists_norm_comp_sub_comp_projection_comp_le` bounds the truncation error
  in the operator norm of $`H^{s m}(M; E) \to F` for $`s \ge 0`, with decay for $`s > 0`.

## References

* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §8 (the eigenfunction expansion of an elliptic operator) and §10 (its powers).
* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9
  (approximation of operators by finite-rank operators built from eigensections).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

open TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {hm : 0 ≤ m}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).HasCompactResolvent)
  {ν : Type*} {B : HilbertBasis ν ℂ (LpSection ℂ V E 2 μ)} {lam : ν → ℝ}

namespace TauCeti

variable {u : ν → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hB : ∀ k, B k = ContMDiffSection.toLp 2 μ (u k) ∧ P (u k) = (lam k : ℂ) • u k)
  {c : ℝ} (hlam : ∀ k, c ≤ lam k)
include h hB hlam

/-- *The spectral truncation is a finite sum of rank-one maps onto smooth eigensections.* On a
compact manifold, let $`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of
order $`m \ge 0` whose realization in $`L^2(E, \mu)` has compact resolvent. Suppose {lean}`B` is a
Hilbert basis represented by smooth eigensections $`u_k`, with $`P u_k = \lambda_k u_k` and
$`c \le \lambda_k` for all $`k`. For every real {lean}`Λ`, only finitely many eigenvalues
$`\lambda_k` are at most {lean}`Λ`, and the truncation the projection of $`B` onto
$`\{k \mid \lambda_k \le \Lambda\}` is
$`f \mapsto \sum_{\lambda_k \le \Lambda} \langle u_k, f \rangle u_k`. -/
theorem exists_finset_projection_setOf_le_apply_eq_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (Λ : ℝ) :
    ∃ S : Finset ν, (∀ k, k ∈ S ↔ lam k ≤ Λ) ∧ ∀ f : LpSection ℂ V E 2 μ,
      B.projection {k | lam k ≤ Λ} f =
        ∑ k ∈ S, ⟪ContMDiffSection.toLp 2 μ (u k), f⟫_ℂ • ContMDiffSection.toLp 2 μ (u k) := by
  obtain ⟨S, hS, hsum⟩ := h.exists_finset_projection_setOf_le_apply_eq_sum B
    (exists_mem_domain_sectionChartSobolevRealization_eq_smul hB hP) hlam Λ
  exact ⟨S, hS, fun f ↦ (hsum f).trans (Finset.sum_congr rfl fun k _ ↦ by rw [(hB k).1])⟩

/-! ### Smooth kernels of truncated operators -/

section SmoothKernel

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : M → Type*}
  [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]

/-- *Truncated operators have smooth kernels.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of order $`m \ge 0` whose
realization in $`L^2(E, \mu)` has compact resolvent. Suppose {lean}`B` is a Hilbert basis
represented by smooth eigensections $`u_k`, with $`P u_k = \lambda_k u_k` and $`c \le \lambda_k` for
all $`k`, and the Hermitian metric of {lean}`E` is smooth. Let $`T : L^2(E, \mu) \to L^2(F, \mu)` be
a linear map sending each $`u_k` with $`\lambda_k \le \Lambda` to the class of a smooth section
$`w_k` of {lean}`F`. Then $`T \circ \Pi_{\Lambda}`, where $`\Pi_{\Lambda}`, the projection
{name}`HilbertBasis.projection` of $`B` onto $`\{k \mid \lambda_k \le \Lambda\}`, is given on smooth
sections by an operator $`Q` of order $`-\infty`: $`[Q s] = T (\Pi_{\Lambda} [s])`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (T : LpSection ℂ V E 2 μ →ₗ[ℂ] LpSection ℂ W F 2 μ) (Λ : ℝ)
    (hT : ∀ k, lam k ≤ Λ → ∃ w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      T (ContMDiffSection.toLp 2 μ (u k)) = ContMDiffSection.toLp 2 μ w) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ s,
        ContMDiffSection.toLp 2 μ (Q s) =
          T (B.projection {k | lam k ≤ Λ} (ContMDiffSection.toLp 2 μ s)) := by
  obtain ⟨S, hS, -⟩ := exists_finset_projection_setOf_le_apply_eq_sum h hB hlam hP Λ
  choose! w hw using hT
  -- `Π_Λ` is the coordinate projection onto the finite set `S` of indices with `λₖ ≤ Λ`.
  have hSΛ : {k | lam k ≤ Λ} = (S : Set ν) := Set.ext fun k ↦ (hS k).symm
  rw [hSΛ]
  obtain ⟨Q, hQ, hQs⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection_finset
      (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) hE B S (.id ℂ _)
      (fun k _ ↦ by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, (hB k).1]) T
      fun k hk ↦ by rw [(hB k).1, hw k ((hS k).1 hk)]
  exact ⟨Q, hQ, fun s ↦ by rw [hQs, ContinuousLinearMap.id_apply]⟩

/-- *The spectral truncation has a smooth kernel.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of order $`m \ge 0` whose
realization in $`L^2(E, \mu)` has compact resolvent. Suppose {lean}`B` is a Hilbert basis
represented by smooth eigensections $`u_k`, with $`P u_k = \lambda_k u_k` and $`c \le \lambda_k` for
all $`k`, and the Hermitian metric of {lean}`E` is smooth. Then the truncation $`\Pi_{\Lambda}`, the
projection {name}`HilbertBasis.projection` of $`B` onto $`\{k \mid \lambda_k \le \Lambda\}` is given
on smooth sections by an operator $`Q` of order $`-\infty`: $`[Q s] = \Pi_{\Lambda} [s]`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_projection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E) (Λ : ℝ) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      Q ∈ sectionSmoothingPseudodifferentialOperators ∧ ∀ s,
        ContMDiffSection.toLp 2 μ (Q s) =
          B.projection {k | lam k ≤ Λ} (ContMDiffSection.toLp 2 μ s) :=
  exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_comp_projection h hB hlam hP hE
    LinearMap.id Λ fun k _ ↦ ⟨u k, rfl⟩

end SmoothKernel

end TauCeti

namespace IsSelfAdjoint

variable
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    P hm).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
  (hB : ∀ k, ∃ hk : B k ∈
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm).domain,
    sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      ⟨B k, hk⟩ = (lam k : ℂ) • B k)
  (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
    hm).ker = ⊥)
include hA h hpos hker hB

/-- *The tail estimate for the spectral truncation.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of order $`m \ge 0` whose
realization $`A` in $`L^2(E, \mu)` is self-adjoint with compact resolvent and strictly positive, and
let {lean}`B` be any Hilbert basis of eigenvectors of $`A`, with $`A(B(k)) = \lambda_k B(k)`. For
every real $`s \ge 0` there is a constant $`C` such that for all $`\Lambda > 0` and
$`x \in H^{s m}(M; E)`,

$`\|x - \Pi_{\Lambda} x\| \le C \Lambda^{-s} \|x\|_{H^{s m}}`,

the left side computed in $`L^2(E, \mu)`, where $`\Pi_{\Lambda}`, the projection
{name}`HilbertBasis.projection` of $`B` onto $`\{k \mid \lambda_k \le \Lambda\}`. -/
theorem exists_norm_sub_projection_apply_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : ℝ≥0) :
    ∃ C, 0 ≤ C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ x : sectionChartSobolevSpace he ψ t ρ hρ b (s * m),
      ‖sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) x -
          B.projection {k | lam k ≤ Λ}
            (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
              (mul_nonneg s.coe_nonneg hm) x)‖ ≤
        C * Λ ^ (-(s : ℝ)) * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := hA.exists_norm_posPow_sectionChartSobolevToLpSection_le h hpos hP hker s
  refine ⟨C, hC0, fun Λ hΛ x ↦ ?_⟩
  have hx := hA.sectionChartSobolevToLpSection_mem_domain_posPow h hpos hP hker x
  have hΛs : 0 ≤ Λ ^ (-(s : ℝ)) := (Real.rpow_pos_of_pos hΛ _).le
  calc _ ≤ Λ ^ (-(s : ℝ)) * ‖(sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ
          b hψ hρψ P hm).posPow hA h s ⟨_, hx⟩‖ :=
        LinearPMap.norm_sub_projection_apply_le hpos hker B hB hΛ s ⟨_, hx⟩
    _ ≤ Λ ^ (-(s : ℝ)) * (C * ‖x‖) := mul_le_mul_of_nonneg_left (hC x) hΛs
    _ = C * Λ ^ (-(s : ℝ)) * ‖x‖ := by ring

/-- *Approximation of bounded operators by finite-rank operators.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(E)` be a classical pseudodifferential operator of order $`m \ge 0` whose
realization $`A` in $`L^2(E, \mu)` is self-adjoint with compact resolvent and strictly positive, and
let {lean}`B` be any Hilbert basis of eigenvectors of $`A`, with $`A(B(k)) = \lambda_k B(k)`. For
every real $`s \ge 0` there is a constant $`C` such that every bounded linear map
$`T : L^2(E, \mu) \to F` into a seminormed complex vector space satisfies, for all $`\Lambda > 0`,

$`\|T \circ \iota - T \circ \Pi_{\Lambda} \circ \iota\| \le C \|T\| \Lambda^{-s}`,

where $`\iota : H^{s m}(M; E) \to L^2(E, \mu)` is the inclusion and $`\Pi_{\Lambda}`, the projection
{name}`HilbertBasis.projection` of $`B` onto $`\{k \mid \lambda_k \le \Lambda\}`. For $`s > 0`, the
finite-rank maps $`T \circ \Pi_{\Lambda} \circ \iota` therefore converge to $`T \circ \iota` in
operator norm as $`\Lambda \to \infty`. At $`s = 0`, the estimate gives only a uniform bound. -/
theorem exists_norm_comp_sub_comp_projection_comp_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : ℝ≥0) {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℂ F] :
    ∃ C, ∀ (T : LpSection ℂ V E 2 μ →L[ℂ] F) (Λ : ℝ), 0 < Λ →
      ‖T ∘L sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ (mul_nonneg s.coe_nonneg hm) -
          T ∘L B.projection {k | lam k ≤ Λ} ∘L
            sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
              (mul_nonneg s.coe_nonneg hm)‖ ≤
        C * ‖T‖ * Λ ^ (-(s : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hA.exists_norm_sub_projection_apply_le h hpos hB hker hP s
  refine ⟨C, fun T Λ hΛ ↦ ContinuousLinearMap.opNorm_le_bound _
    (by have := (Real.rpow_pos_of_pos hΛ (-(s : ℝ))).le; positivity) fun x ↦ ?_⟩
  rw [_root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← map_sub]
  calc _ ≤ ‖T‖ * (C * Λ ^ (-(s : ℝ)) * ‖x‖) :=
        (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC Λ hΛ x) (norm_nonneg T))
    _ = C * ‖T‖ * Λ ^ (-(s : ℝ)) * ‖x‖ := by ring

end IsSelfAdjoint
