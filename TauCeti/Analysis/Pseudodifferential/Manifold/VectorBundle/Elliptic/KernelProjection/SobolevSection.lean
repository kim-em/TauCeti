/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing.Complement
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel projection of an elliptic operator between bundles on $`W^{k,p}`

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\nu` a positive continuous density
measure on $`M` ({name}`TauCeti.IsPositiveDensityMeasure`), such as a Riemannian volume, and $`E` a
smooth complex vector bundle with finite-dimensional model fibre whose fibres carry real inner
products forming a smooth Riemannian metric. Let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic
classical pseudodifferential operator of order $`m` ({name}`TauCeti.IsSectionClassicalElliptic`);
its smooth kernel $`\ker P` is finite-dimensional
({name}`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker`).

Read through a finite bundle atlas $`A` of $`E`, the Sobolev space $`W^{k,p}(E)` of sections
({name}`TauCeti.SobolevSection`, applied to $`A`, a measure $`\mu` on the model space, $`p` and
$`k`), for every order $`k` and $`1 \le p \le \infty`, contains the smooth sections,
and its elements pair with smooth sections $`v` through the $`L^2` pairing
$`\langle v, w \rangle = \int \langle\!\langle v(x), s(x) \rangle\!\rangle \, d\nu`, $`s` a section
representing $`w` ({name}`TauCeti.SobolevSection.integralInnerL`). This file shows that the image of
$`\ker P` in $`W^{k,p}(E)` and the elements $`L^2`-orthogonal to $`\ker P` are topological
complements
({forward}`TauCeti.IsSectionClassicalElliptic.isTopCompl_map_ker_ofContMDiffSection_comp_ofLE`). So
the $`L^2`-orthogonal projection onto the smooth kernel extends to a continuous projection of
$`W^{k,p}(E)` onto $`\ker P` ({name}`Submodule.projectionL` of this complement), vanishing exactly
on the elements orthogonal to the kernel. When multiplication by $`i` preserves the inner products,
so that
$`\langle\!\langle v, u \rangle\!\rangle_{\mathbb{C}} = \langle\!\langle v, u \rangle\!\rangle - i \langle\!\langle v, i u \rangle\!\rangle`
({name}`ContMDiffSection.complexInnerSection`) is a Hermitian metric, its value on a smooth section
$`u` is the Hermitian-orthogonal projection: the smooth $`w \in \ker P` with
$`\int \langle\!\langle v, u - w \rangle\!\rangle_{\mathbb{C}} \, d\nu = 0` for every
$`v \in \ker P`
({forward}`TauCeti.IsSectionClassicalElliptic.exists_projectionL_ofContMDiffSection_ofLE_eq`).

This is the $`W^{k,p}` form, for every $`1 \le p \le \infty`, of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection")}`TauCeti.IsSectionClassicalElliptic.isTopCompl_ker_sectionChartSobolevExtension`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection")}`TauCeti.IsSectionClassicalElliptic.exists_projectionL_toSectionChartSobolevSpace_eq`,
which treat the $`L^2` Sobolev scale. It is the case $`K = \ker P` of the complement of any
finite-dimensional space $`K` of sections
({name}`TauCeti.SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE`).

## Main results

* {forward}`TauCeti.IsSectionClassicalElliptic.isTopCompl_map_ker_ofContMDiffSection_comp_ofLE`: the
  smooth kernel and its $`L^2`-orthogonal complement are topological complements in $`W^{k,p}(E)`.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_projectionL_ofContMDiffSection_ofLE_eq`: on
  smooth sections the resulting kernel projection is the Hermitian-orthogonal projection onto the
  kernel.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the orthogonal complement of the kernel of an elliptic operator on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory
open ContMDiffSection (complexInnerSection)
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

namespace TauCeti.IsSectionClassicalElliptic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [IsContinuousRiemannianBundle V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {A : FiniteBundleAtlas (CoordinateSpace n) M V E} {μ : Measure (CoordinateSpace n)}
  [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {ν : Measure M}
  (hν : IsPositiveDensityMeasure 𝓘(ℝ, CoordinateSpace n) ν)

/-- *The kernel of an elliptic operator between bundles and its orthogonal complement in
$`W^{k,p}`.* On a compact manifold with a positive continuous density measure {lean}`ν`, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`. For every order {lean}`k` and $`1 \le p \le \infty`, the image of the smooth kernel
$`\ker P` in $`W^{k,p}(E)` and the elements $`w` with
$`\int \langle\!\langle v(x), s(x) \rangle\!\rangle \, d\nu = 0` for every $`v \in \ker P`, where
$`s` represents $`w`, are topological complements in $`W^{k,p}(E)`. -/
theorem isTopCompl_map_ker_ofContMDiffSection_comp_ofLE
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    (((LinearMap.ker P).restrictScalars ℝ).map ((SobolevSection.ofContMDiffSection A μ p k).comp
        (ContMDiffSection.ofLE ENat.LEInfty.out))).IsTopCompl
      (⨅ v : (LinearMap.ker P).restrictScalars ℝ,
        (SobolevSection.integralInnerL A μ p k hν
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)).ker) := by
  have := A.compactSpace
  have := hPe.finiteDimensional_ker_restrictScalars hP
  exact SobolevSection.isTopCompl_map_ofContMDiffSection_comp_ofLE hν _ _

/-- *The kernel projection on $`W^{k,p}` is the orthogonal projection onto the smooth kernel.* On a
compact manifold with a positive continuous density measure {lean}`ν`, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, with {lean}`E` carrying a Hermitian metric whose real part is smooth. For every order
{lean}`k` and $`1 \le p \le \infty`, the projection of $`W^{k,p}(E)` onto the smooth kernel
$`\ker P` along its $`L^2`-orthogonal complement sends every smooth section {lean}`u` to the smooth
$`w \in \ker P` with $`\int \langle\!\langle v, u - w \rangle\!\rangle_{\mathbb{C}} \, d\nu = 0` for
every $`v \in \ker P`. -/
theorem exists_projectionL_ofContMDiffSection_ofLE_eq
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∃ w ∈ LinearMap.ker P, (∀ v ∈ LinearMap.ker P, ∫ x, complexInnerSection v (u - w) x ∂ν = 0) ∧
      (((LinearMap.ker P).restrictScalars ℝ).map ((SobolevSection.ofContMDiffSection A μ p k).comp
          (ContMDiffSection.ofLE ENat.LEInfty.out))).projectionL _
          (isTopCompl_map_ker_ofContMDiffSection_comp_ofLE hν hP hPe)
          (SobolevSection.ofContMDiffSection A μ p k (ContMDiffSection.ofLE ENat.LEInfty.out u)) =
        SobolevSection.ofContMDiffSection A μ p k (ContMDiffSection.ofLE ENat.LEInfty.out w) := by
  have := A.compactSpace
  have := hPe.finiteDimensional_ker_restrictScalars hP
  have := hν.isLocallyFiniteMeasure
  obtain ⟨w, hw, horth, hproj⟩ := SobolevSection.exists_projectionL_ofContMDiffSection_ofLE_eq hν
    ENat.LEInfty.out ((LinearMap.ker P).restrictScalars ℝ) u (A := A) (μ := μ) (p := p) (k := k)
  refine ⟨w, hw, ?_, hproj⟩
  -- Real orthogonality to the complex space `ker P` is Hermitian orthogonality.
  refine (ContMDiffSection.forall_integral_complexInnerSection_eq_zero_iff hE _
    (u - w).isClosed_tsupport.isCompact).2 fun v hv ↦ ?_
  simpa using horth v hv

end TauCeti.IsSectionClassicalElliptic
