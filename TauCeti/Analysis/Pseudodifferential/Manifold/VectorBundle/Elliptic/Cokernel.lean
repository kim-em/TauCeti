/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Solvability
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The cokernel of an elliptic operator between bundles as the kernel of its formal adjoint

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and
$`E`, $`F` smooth complex vector bundles with finite-dimensional model fibres and smooth Hermitian
metrics. Let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of
order $`m` ({name}`TauCeti.IsSectionClassicalElliptic`) and $`Q : \Gamma(F) \to \Gamma(E)` a formal
adjoint of $`P` for $`\mu` and these metrics. The equation $`P u = f` is solvable in smooth sections
exactly when $`f` is $`L^2`-orthogonal to the finite-dimensional space $`\ker Q`
({name}`TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_inner_eq_zero`). This file
turns that criterion into a decomposition.

On smooth sections, $`\Gamma(F) = P \Gamma(E) \oplus \ker Q`
({forward}`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`): every smooth section $`f` of $`F`
is $`P u + v` with $`Q v = 0`, where $`v` is unique, the $`L^2`-orthogonal projection of $`f` onto
$`\ker Q`. So the quotient map restricted to $`\ker Q` is an isomorphism onto the cokernel
$`\Gamma(F) / P \Gamma(E)` of $`P` acting on smooth sections, the inverse of
{name}`Submodule.quotientEquivOfIsCompl`. This cokernel involves neither the density, nor the fibre
metrics, nor a Sobolev order, nor chart and frame data. In particular the kernel of every formal
adjoint of $`P`, for any smooth positive density and smooth Hermitian metrics, has the dimension of
$`\Gamma(F) / P \Gamma(E)`
({forward}`TauCeti.IsSectionClassicalElliptic.finrank_ker_eq_finrank_quotient_range`).

The same holds for bundles whose fibres carry real inner products forming smooth Riemannian metrics,
preserved by multiplication by $`i`, with $`Q` a formal adjoint in the sense of
{name}`LinearMap.IsFormalAdjoint`
({forward (full := TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint)}`isCompl_range_ker_of_isFormalAdjoint`
and
{forward (full := TauCeti.IsSectionClassicalElliptic.finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint)}`finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`). For these the decomposition also holds
on the Sobolev scale. Let $`P_s : H^s(M; E) \to H^{s - m}(M; F)` be the extension of $`P` to the
Sobolev spaces of chart and frame data ({name}`TauCeti.sectionChartSobolevExtension`). Its range
consists of the $`f` with $`\langle v, f\rangle = 0` for every smooth solution $`v` of $`Q v = 0`
({name (full := TauCeti.IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff_of_isFormalAdjoint)}`mem_range_sectionChartSobolevExtension_iff_of_isFormalAdjoint`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`), so the range of $`P_s` and the image
of $`\ker Q` are *topological complements* in $`H^{s - m}(M; F)`, for every real $`s`
({forward (full := TauCeti.IsSectionClassicalElliptic.isTopCompl_range_sectionChartSobolevExtension_of_isFormalAdjoint)}`isTopCompl_range_sectionChartSobolevExtension_of_isFormalAdjoint`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`), as are any finite-dimensional space of
smooth sections and the elements orthogonal to it
({name}`TauCeti.isTopCompl_map_toSectionChartSobolevSpace`). This is the cokernel counterpart of the
complement of the kernel of $`P_s`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection")}`TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension`):
the cokernel of $`P_s` is represented by $`\ker Q` itself, and there is a continuous projection of
$`H^{s - m}(M; F)` onto $`\ker Q` along the range of $`P_s` ({name}`Submodule.projectionL`).

## Main results

* {forward}`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`:
  $`\Gamma(F) = P \Gamma(E) \oplus \ker Q` on smooth sections.
* {forward}`TauCeti.IsSectionClassicalElliptic.finrank_ker_eq_finrank_quotient_range`: the dimension
  of the kernel of the formal adjoint is that of the cokernel of $`P` on smooth sections,
  independent of the density and the metrics.
* {forward (full := TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint)}`isCompl_range_ker_of_isFormalAdjoint`
  and
  {forward (full := TauCeti.IsSectionClassicalElliptic.finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint)}`finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: the same for fibre inner products
  invariant under $`i`.
* {forward (full := TauCeti.IsSectionClassicalElliptic.isTopCompl_range_sectionChartSobolevExtension_of_isFormalAdjoint)}`isTopCompl_range_sectionChartSobolevExtension_of_isFormalAdjoint`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: the range of $`P_s` and the smooth
  kernel of the formal adjoint are topological complements in $`H^{s - m}(M; F)`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the cokernel of an elliptic operator as the kernel of its adjoint).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§9 and 11
  (the range of an elliptic operator on a compact manifold and its orthogonal complement).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {m : ℝ}

/-! ### Hermitian metrics -/

section Hermitian

variable [SecondCountableTopology M]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)

include hμ hE hF

namespace IsSectionClassicalElliptic

/-- *The smooth sections are the range of an elliptic operator plus the kernel of its formal
adjoint.* On a compact manifold with a finite measure {lean}`μ` having a smooth positive density,
let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` between bundles with smooth Hermitian metrics, and {lean}`Q` a formal adjoint of {lean}`P`
for {lean}`μ` and these metrics,
$`\int \langle P u, v\rangle \, d\mu = \int \langle u, Q v\rangle \, d\mu`. Then
$`\Gamma(F) = P \Gamma(E) \oplus \ker Q`: the range of {lean}`P` and the smooth solutions of
$`Q v = 0` are complementary subspaces of the smooth sections of {lean}`F`. In particular the
restriction of the quotient map to $`\ker Q` is an isomorphism onto the cokernel
$`\Gamma(F) / P \Gamma(E)`, whose inverse is {name}`Submodule.quotientEquivOfIsCompl`. -/
theorem isCompl_range_ker (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    IsCompl (LinearMap.range P) (LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine ⟨ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq hPQ,
    codisjoint_iff.2 (eq_top_iff.2 fun f _ ↦ ?_)⟩
  -- The `L²`-orthogonal projection of `f` onto the image `K` in `L²(F, μ)` of the
  -- finite-dimensional space `ker Q` is the class of some `v ∈ ker Q`. Then `f - v` is orthogonal
  -- to `ker Q`, so it lies in the range of `P` by solvability in smooth sections.
  have := hPe.finiteDimensional_ker_of_forall_integral_inner_eq hμ hE hF hP hPQ
  set K := (LinearMap.ker Q).map (ContMDiffSection.toLp 2 μ)
  obtain ⟨v, hv, hvK⟩ := K.starProjection_apply_mem (ContMDiffSection.toLp 2 μ f)
  obtain ⟨u, hu⟩ := (hPe.exists_eq_iff_forall_integral_inner_eq_zero hμ hE hF hP hPQ (f - v)).2
    fun w hw ↦ by
      rw [← ContMDiffSection.inner_toLp, map_sub, hvK]
      exact K.sub_starProjection_mem_orthogonal _ _ ⟨w, hw, rfl⟩
  rw [← sub_add_cancel f v, ← hu]
  exact Submodule.add_mem_sup ⟨u, rfl⟩ hv

/-- *The kernel of the formal adjoint has the dimension of the cokernel.* Under the hypotheses of
{name}`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker`, the space of smooth solutions of
$`Q v = 0` has the dimension of the cokernel $`\Gamma(F) / P \Gamma(E)` of {lean}`P` acting on
smooth sections. The cokernel involves neither {lean}`μ` nor the metrics, so the kernels of the
formal adjoints of {lean}`P` for any two choices of smooth positive density and smooth Hermitian
metrics have the same dimension. -/
theorem finrank_ker_eq_finrank_quotient_range
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    Module.finrank ℂ (LinearMap.ker Q) =
      Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) :=
  (Submodule.quotientEquivOfIsCompl _ _ (hPe.isCompl_range_ker hμ hE hF hP hPQ)).finrank_eq.symm

end IsSectionClassicalElliptic

end Hermitian

/-! ### Fibres with real inner products invariant under $`i` -/

section IsFormalAdjoint

open scoped RealInnerProductSpace

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)

namespace IsSectionClassicalElliptic

/-! ### The complement of the range on the Sobolev scale -/

section Sobolev

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

include hμ hE hF hψ hρψ hφ hχφ

/-- The range of $`P_s` is cut out by the pairings with the smooth solutions of $`Q v = 0`. -/
private theorem range_sectionChartSobolevExtension_eq_iInf_ker
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (s : ℝ) :
    LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap =
      ⨅ v : LinearMap.ker Q, (sectionChartSobolevPairing μ he' φ t' χ hχ b' v (s - m)).ker := by
  ext f
  rw [hPe.mem_range_sectionChartSobolevExtension_iff_of_isFormalAdjoint hμ hE hF hP hPQ hψ hρψ hφ
    hχφ s f]
  simp [Submodule.mem_iInf]

/-- *The range of an elliptic operator between bundles and the kernel of its formal adjoint.* On a
compact manifold with a finite measure {lean}`μ` having a smooth positive density, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` between bundles with Hermitian metrics whose real parts are smooth, {lean}`Q` a formal
adjoint of {lean}`P` for {lean}`μ` and these metrics, and $`P_s : H^s(M; E) \to H^{s - m}(M; F)` the
extension of {lean}`P`. For every real {lean}`s`, the range of $`P_s` and the image of the space of
smooth solutions of $`Q v = 0` are topological complements in $`H^{s - m}(M; F)`. So the cokernel of
$`P_s` is represented by $`\ker Q`, and there is a continuous projection of $`H^{s - m}(M; F)` onto
$`\ker Q` along the range of $`P_s` ({name}`Submodule.projectionL`). -/
theorem isTopCompl_range_sectionChartSobolevExtension_of_isFormalAdjoint
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (s : ℝ) :
    (LinearMap.range
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).toLinearMap
      ).IsTopCompl
      ((LinearMap.ker Q).map (toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m))) := by
  have := hPe.finiteDimensional_ker_of_isFormalAdjoint hμ hE hF hP hPQ
  rw [range_sectionChartSobolevExtension_eq_iInf_ker hμ hE hF hψ hρψ hφ hχφ hP hPe hPQ s]
  exact (isTopCompl_map_toSectionChartSobolevSpace hμ hF hφ hχφ (LinearMap.ker Q) (s - m)).symm

end Sobolev

/-! ### The decomposition of the smooth sections -/

include hμ hE hF

/-- *The smooth sections are the range of an elliptic operator plus the kernel of its formal
adjoint.* On a compact manifold with a finite measure {lean}`μ` having a smooth positive density,
let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` between bundles with Hermitian metrics whose real parts are smooth, and {lean}`Q` a formal
adjoint of {lean}`P` for {lean}`μ` and these metrics. Then $`\Gamma(F) = P \Gamma(E) \oplus \ker Q`:
the range of {lean}`P` and the smooth solutions of $`Q v = 0` are complementary subspaces of the
smooth sections of {lean}`F`. In particular the restriction of the quotient map to $`\ker Q` is an
isomorphism onto the cokernel $`\Gamma(F) / P \Gamma(E)`, whose inverse is
{name}`Submodule.quotientEquivOfIsCompl`. -/
theorem isCompl_range_ker_of_isFormalAdjoint
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    IsCompl (LinearMap.range P) (LinearMap.ker Q) := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  refine ⟨Submodule.disjoint_def.2 fun f hf hQf ↦ ?_, codisjoint_iff.2 (eq_top_iff.2 fun f _ ↦ ?_)⟩
  · -- `f` is orthogonal to `ker Q`, in particular to itself.
    have h := (hPe.exists_eq_iff_forall_integral_complexInnerSection_eq_zero hμ hE hF hP hPQ f).1
      hf f hQf
    exact ContMDiffSection.eq_zero_of_integral_complexInnerSection_self_eq_zero
      (ContMDiffSection.isClosed_tsupport f).isCompact h
  -- The `L²`-orthogonal projection `v` of `f` onto the finite-dimensional space `ker Q`, read in
  -- `H⁰(M; F)` for chart and frame data of `F`. Then `f - v` is orthogonal to `ker Q`, so it lies
  -- in the range of `P` by solvability in smooth sections.
  have := hPe.finiteDimensional_ker_of_isFormalAdjoint hμ hE hF hP hPQ
  obtain ⟨N, c, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  obtain ⟨v, hv, hfv, -⟩ := exists_projectionL_toSectionChartSobolevSpace_eq_of_le
    (t := fun i ↦ trivializationAt W F (c i)) (hρ := hχ) (b := Module.finBasis ℂ W) hμ hφ hχφ
    (LinearMap.ker Q) le_rfl
    (isTopCompl_map_toSectionChartSobolevSpace hμ hF hφ hχφ (LinearMap.ker Q) 0) f
  obtain ⟨u, hu⟩ :=
    (hPe.exists_eq_iff_forall_integral_complexInnerSection_eq_zero hμ hE hF hP hPQ (f - v)).2 hfv
  rw [← sub_add_cancel f v, ← hu]
  exact Submodule.add_mem_sup ⟨u, rfl⟩ hv

/-- *The kernel of the formal adjoint has the dimension of the cokernel.* Under the hypotheses of
{name}`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`, the space of smooth
solutions of $`Q v = 0` has the dimension of the cokernel $`\Gamma(F) / P \Gamma(E)` of {lean}`P`
acting on smooth sections. The cokernel involves neither {lean}`μ` nor the metrics, so the kernels
of the formal adjoints of {lean}`P` for any two choices of smooth positive density and Hermitian
metrics have the same dimension. -/
theorem finrank_ker_eq_finrank_quotient_range_of_isFormalAdjoint
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    Module.finrank ℂ (LinearMap.ker Q) =
      Module.finrank ℂ (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ ⧸ LinearMap.range P) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (hPe.isCompl_range_ker_of_isFormalAdjoint hμ hE hF hP hPQ)).finrank_eq.symm

end IsSectionClassicalElliptic

end IsFormalAdjoint

end TauCeti
