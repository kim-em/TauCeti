/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Solvability
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Projection
import TauCeti.LinearAlgebra.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel projection of an elliptic operator between bundles on the Sobolev scale

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density ({name}`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume, and
$`E` a smooth complex vector bundle with finite-dimensional model fibre whose fibres carry real
inner products forming a smooth Riemannian metric, preserved by multiplication by $`i`, so that
$`\langle\!\langle v, u\rangle\!\rangle_{\mathbb{C}} = \langle\!\langle v, u\rangle\!\rangle - i \langle\!\langle v, i u\rangle\!\rangle`
({name}`ContMDiffSection.complexInnerSection`) is a Hermitian metric. Let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order $`m`
({name}`TauCeti.IsSectionClassicalElliptic`) into the sections of a second smooth complex bundle
$`F`, and $`P_s : H^s(M; E) \to H^{s - m}(M; F)` its extension to the Sobolev spaces of chart and
frame data ({name}`TauCeti.sectionChartSobolevExtension`). The kernel of $`P_s` is the
finite-dimensional space $`\ker P` of smooth solutions of $`P u = 0`, for every real $`s`
({name}`TauCeti.IsSectionClassicalElliptic.ker_sectionChartSobolevExtension`).

Every smooth section $`v` pairs with $`H^s(M; E)` through the continuous extension
$`\langle v, x\rangle` of the $`L^2` pairing
$`\int \langle\!\langle v, u\rangle\!\rangle_{\mathbb{C}} \, d\mu`
({name}`TauCeti.sectionChartSobolevPairing`), also when $`s` is negative and the elements of
$`H^s(M; E)` are not sections. This file shows that the elements $`L^2`-orthogonal to the kernel,

$`\ker P^{\perp} = \{x \in H^s(M; E) \mid \langle v, x\rangle = 0 \text{ for every smooth } v \text{ with } P v = 0\}`,

form a *topological complement of the kernel* of $`P_s` in $`H^s(M; E)`, for every real $`s`
({forward}`TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension`). Indeed,
for a basis $`b_j` of $`\ker P`, the pairings $`x \mapsto \langle b_j, x\rangle` restrict to an
isomorphism of $`\ker P_s` onto $`\mathbb{C}^d`, since a smooth section $`u` with
$`\int \langle\!\langle u, u\rangle\!\rangle_{\mathbb{C}} \, d\mu = 0` vanishes
({name}`TauCeti.sectionChartSobolevPairing_toSectionChartSobolevSpace_self_eq_zero_iff`); so the
image of $`\ker P` and the common kernel of these pairings are topological complements, as for any
finite-dimensional space of smooth sections
({name}`TauCeti.isTopCompl_map_toSectionChartSobolevSpace`). The Hermitian condition on the fibres
makes the pairing conjugate-linear in $`v` ({name}`TauCeti.sectionChartSobolevPairing_smul`), so
that the pairings with a basis of $`\ker P` cut out the same subspace as the pairings with all of
$`\ker P`.

So the $`L^2`-orthogonal projection onto the kernel extends to a continuous projection of every
$`H^s(M; E)` onto $`\ker P_s` along $`\ker P^{\perp}` ({name}`Submodule.projectionL` of that
complement): on a smooth section $`u` it is the smooth $`w` with $`P w = 0` and
$`\int \langle\!\langle v, u - w\rangle\!\rangle_{\mathbb{C}} \, d\mu = 0` for every smooth $`v`
with $`P v = 0`
({forward}`TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`).
These projections agree along the inclusions $`H^s(M; E) \subseteq H^r(M; E)`
({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevInclusion_projectionL`). On the
complement the elliptic estimate holds without lower-order term:

$`\|x\|_{H^s} \le C \|P_s x\|_{H^{s - m}}` whenever $`\langle v, x\rangle = 0` for every smooth $`v`
with $`P v = 0`

({forward (full := TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero)}`exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`), because $`P_s` has closed range
({name}`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`) and is
therefore bounded below on every topological complement of its kernel
({name}`ContinuousLinearMap.exists_norm_le_mul_norm_of_mem`). For smooth sections the condition
reads $`\int \langle\!\langle v, u\rangle\!\rangle_{\mathbb{C}} \, d\mu = 0`
({forward (full := TauCeti.IsSectionClassicalElliptic.exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero)}`exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`,
in the namespace {name}`TauCeti.IsSectionClassicalElliptic`). Without the orthogonality the estimate
fails as soon as the kernel is nonzero: on the circle the Laplacian kills the constant function
$`1`.

The orthogonality is read through the pairing with the smooth kernel rather than through an
injection of $`H^s(M; E)` into a Hilbert space; for $`s < 0` there is no injection into
$`L^2(E, \mu)` to read the $`L^2` orthogonality through. This is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.KernelProjection")}`TauCeti.IsClassicalElliptic.isTopCompl_ker_chartSobolevExtension`
and the estimates that follow it, for operators on functions.

## Main results

* {forward}`TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension`: the
  kernel of $`P_s` and the elements of $`H^s(M; E)` orthogonal to the smooth kernel are topological
  complements.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`: on
  smooth sections the resulting kernel projection is the $`L^2`-orthogonal projection onto the
  smooth kernel.
* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevInclusion_projectionL`: the kernel
  projections commute with the inclusions $`H^s(M; E) \subseteq H^r(M; E)`.
* {forward (full := TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero)}`exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: the elliptic estimate without
  lower-order term on the orthogonal complement of the kernel.
* {forward (full := TauCeti.IsSectionClassicalElliptic.exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero)}`exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: the same estimate for smooth
  sections.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate and the orthogonal complement of the kernel on a compact manifold).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519.
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph ComplexConjugate
open ContMDiffSection (complexInnerSection complexInnerSection_apply integrable_complexInnerSection)
open scoped ContDiff Manifold Distributions RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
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
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)

include hμ hE hψ hρψ hφ hχφ

namespace IsSectionClassicalElliptic

/-- *The kernel of an elliptic operator between bundles and its orthogonal complement.* On a compact
manifold with a finite measure {lean}`μ` having a smooth positive density, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth, and
$`P_s : H^s(M; E) \to H^{s - m}(M; F)` its extension. For every real {lean}`s`, the kernel of $`P_s`
and the elements $`x` of $`H^s(M; E)` with $`\langle v, x\rangle = 0` for every smooth solution $`v`
of $`P v = 0` are topological complements in $`H^s(M; E)`. So there is a continuous projection of
$`H^s(M; E)` onto the kernel of $`P_s` ({name}`Submodule.projectionL`) vanishing exactly on the
elements orthogonal to the smooth kernel; on smooth sections it is the $`L^2`-orthogonal projection
onto the smooth kernel
({forward}`TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`). -/
theorem isTopCompl_ker_sectionChartSobolevExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).ker.IsTopCompl
      (⨅ v : LinearMap.ker P, (sectionChartSobolevPairing μ he ψ t ρ hρ b v s).ker) := by
  -- The kernel of `P_s` is the image of the finite-dimensional smooth kernel, on which the pairing
  -- of a section with itself vanishes only at zero.
  obtain ⟨Q, -, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have := finiteDimensional_ker_of_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators
    (hN 1).2 (by norm_num)
  rw [hPe.ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s]
  exact isTopCompl_map_toSectionChartSobolevSpace hμ hE hψ hρψ _ s

/-- *The kernel projection on smooth sections is the $`L^2`-orthogonal projection.* On a compact
manifold with a finite measure {lean}`μ` having a smooth positive density, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth. For every real
{lean}`s` and smooth section {lean}`u`, the projection of $`u \in H^s(M; E)` onto the kernel of
$`P_s` along the elements orthogonal to the smooth kernel is a smooth $`w` with $`P w = 0` and
$`\int \langle\!\langle v, u - w\rangle\!\rangle_{\mathbb{C}} \, d\mu = 0` for every smooth solution
$`v` of $`P v = 0`. -/
theorem exists_projectionL_toSectionChartSobolevSpace_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w, P w = 0 ∧ (∀ v, P v = 0 → ∫ x, complexInnerSection v (u - w) x ∂μ = 0) ∧
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP s)
          (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
        toSectionChartSobolevSpace he ψ t ρ hρ b s w := by
  obtain ⟨w, hw, huw, hkw⟩ := exists_projectionL_toSectionChartSobolevSpace_eq_of_le hμ hψ hρψ
    (LinearMap.ker P) (hPe.ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b) (t' := t')
      (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ s).le
    (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP s) u
  exact ⟨w, hw, huw, hkw⟩

/-- *The kernel projections agree along the Sobolev scale.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth, and $`r \le s`. The
projection of $`H^s(M; E)` onto the kernel of $`P_s` along the elements orthogonal to the smooth
kernel, followed by the inclusion $`H^s(M; E) \subseteq H^r(M; E)`, is the inclusion followed by the
corresponding projection of $`H^r(M; E)`. -/
theorem sectionChartSobolevInclusion_projectionL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {r s : ℝ} (hrs : r ≤ s) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b hrs
        ((sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).ker.projectionL _
          (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP s) x) =
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P r (r - m)).ker.projectionL _
        (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP r)
        (sectionChartSobolevInclusion he ψ t ρ hρ b hrs x) := by
  set hs := hPe.isTopCompl_ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b)
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ hχφ hP s
  set hr := hPe.isTopCompl_ker_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b)
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ hχφ hP r
  -- The inclusion maps the kernel into the kernel, and the orthogonal elements to orthogonal ones.
  refine (Submodule.projection_map_apply_of_mem hs.isCompl hr.isCompl
    (sectionChartSobolevInclusion he ψ t ρ hρ b hrs).toLinearMap.toAddMonoidHom (fun k hk ↦ ?_)
    (fun y hy ↦ ?_) x).symm
  · rw [hPe.ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s] at hk
    obtain ⟨u, hu, hku⟩ := hk
    rw [← hku, LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
      hPe.ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ r,
      LinearMap.rangeClosureMap_toRangeClosure]
    exact ⟨u, hu, rfl⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      LinearMap.toAddMonoidHom_coe] at hy ⊢
    intro v
    rw [← ContinuousLinearMap.comp_apply,
      sectionChartSobolevPairing_comp_sectionChartSobolevInclusion hμ hψ hρψ, hy v]

/-- *The elliptic estimate between bundles on the orthogonal complement of the kernel, in every
Sobolev order.* On a compact manifold with a finite measure {lean}`μ` having a smooth positive
density, let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of
order {lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth, and {lean}`s`
real. There is $`C > 0` with $`\|x\|_{H^s} \le C \|P_s x\|_{H^{s - m}}` for every $`x \in H^s(M; E)`
such that $`\langle v, x\rangle = 0` for every smooth solution $`v` of $`P v = 0`. -/
theorem exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) :
    ∃ C > 0, ∀ x, (∀ v, P v = 0 → sectionChartSobolevPairing μ he ψ t ρ hρ b v s x = 0) →
      ‖x‖ ≤ C * ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x‖ := by
  obtain ⟨C, hC, h⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_mem
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m))
      (hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s).isClosed_range
      (hPe.isTopCompl_ker_sectionChartSobolevExtension hμ hE hψ hρψ hφ hχφ hP s)
  exact ⟨C, hC, fun x hx ↦ h x (Submodule.mem_iInf _ |>.2 fun v ↦ hx v v.property)⟩

/-- *The elliptic estimate between bundles on the orthogonal complement of the kernel, for smooth
sections.* On a compact manifold with a finite measure {lean}`μ` having a smooth positive density,
let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth, and {lean}`s` real.
There is $`C > 0` with $`\|u\|_{H^s} \le C \|P u\|_{H^{s - m}}`, in the norms of the chart and frame
readings, for every smooth section $`u` with
$`\int \langle\!\langle v, u\rangle\!\rangle_{\mathbb{C}} \, d\mu = 0` for every smooth solution
$`v` of $`P v = 0`. -/
theorem exists_norm_toSectionChartSobolevSpace_le_mul_norm_of_integral_inner_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (s : ℝ) :
    ∃ C > 0, ∀ u, (∀ v, P v = 0 → ∫ x, complexInnerSection v u x ∂μ = 0) →
      ‖toSectionChartSobolevSpace he ψ t ρ hρ b s u‖ ≤
        C * ‖toSectionChartSobolevSpace he' φ t' χ hχ b' (s - m) (P u)‖ := by
  obtain ⟨C, hC, h⟩ :=
    hPe.exists_norm_le_mul_norm_sectionChartSobolevExtension_of_pairing_eq_zero (t := t)
      (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hμ hE hψ hρψ hφ
      hχφ hP s
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ le_rfl u]
  exact h _ fun v hv ↦ by rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hψ hρψ,
    hu v hv]

end IsSectionClassicalElliptic

end TauCeti
