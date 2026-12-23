/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Green
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
public import TauCeti.LinearAlgebra.End.GroupInverse
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Complex
import TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# The Green operator of an elliptic complex on smooth sections

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`\mu` a finite measure on $`M` with a
smooth positive density, and $`E`, $`F`, $`G` smooth complex vector bundles over $`M` with Hermitian
fibres, that of $`F` smooth. Let $`\Gamma(E) --P-\to \Gamma(F) --Q-\to \Gamma(G)` be classical
pseudodifferential operators of a common order $`m`, with formal adjoints $`P'` and $`Q'`, whose
Laplacian $`\Delta = P P' + Q' Q` is elliptic of order $`2m`. Then the smooth sections of $`F` split
as $`\Gamma(F) = \Delta \Gamma(F) \oplus \ker \Delta`
({forward}`TauCeti.IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker`), where
$`\ker \Delta` consists of the smooth harmonic sections, killed by $`P'` and $`Q`. Write $`\Pi` for
the projection onto $`\ker \Delta` along $`\Delta \Gamma(F)`, the *harmonic projection*.

The *Green operator* of the complex is the group inverse $`G = \Delta^\#` of $`\Delta` for this
splitting ({name}`LinearMap.groupInverse`): it vanishes on the harmonic sections, takes values in
$`\Delta \Gamma(F)` and

$`\Delta G = G \Delta = 1 - \Pi`,

so $`f = \Pi f + P(P'(G(f))) + Q'(Q(G(f)))` for every smooth section $`f` of $`F`: this is the
smooth Hodge decomposition, with explicit components. If the kernel of $`\Delta` is everything, then
$`G = 0` ({name}`LinearMap.groupInverse_eq_zero_iff`). This file proves three properties of $`G`.

* *$`G` is pseudodifferential.* On a manifold of positive dimension, $`G` is a classical
  pseudodifferential operator of order $`-2m`
  ({forward (full := TauCeti.IsSectionClassicalElliptic.groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators)}`groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`), the case of the Laplacian of
  {name}`TauCeti.IsSectionClassicalElliptic.groupInverse_mem_sectionClassicalPseudodifferentialOperators`,
  which also gives its principal symbol $`\sigma_{2m}(\Delta)^{-1}` and shows that $`\Pi` has order
  $`-\infty`. So every term of $`f = \Pi f + P(P'(G(f))) + Q'(Q(G(f)))` is given by a classical
  pseudodifferential operator applied to $`f`.

* *$`P' G` chooses primitives.* If $`Q \circ P = 0` and $`Q(f) = 0`, then $`P(P'(G(f))) = f - \Pi f`
  ({forward}`TauCeti.apply_apply_groupInverse_comp_add_comp_of_apply_eq_zero`), and if $`f` lies in
  the range of $`P` then $`P(P'(G(f))) = f`
  ({forward}`TauCeti.apply_apply_groupInverse_comp_add_comp_of_mem_range`): $`P'(G(f))` is a
  primitive of $`f`, in the range of $`P'`, and it is the only primitive there
  ({forward}`TauCeti.apply_groupInverse_comp_add_comp_apply_of_mem_range`). For the de Rham complex
  this is the coexact primitive $`d^* G f` of an exact form $`f`. These three results only use
  formal adjointness, so they hold on any compact manifold and for any finite measure positive on
  nonempty open sets; they specialize the linear algebra of
  {module}`TauCeti.LinearAlgebra.LinearMap.HodgeDecomposition`.
* *$`G` is the Green operator of the $`L^2` Hilbert complex.* Let
  $`L = d_0 d_0^\dagger + d_1^\dagger d_1` be the Laplacian of the weak realizations
  $`d_0 = (P')^\dagger` of $`P` and $`d_1 = (Q')^\dagger` of $`Q` in $`L^2`
  ({module}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.HilbertComplex`),
  which is self-adjoint with compact resolvent, so has a Green operator $`G_L`
  ({name}`LinearPMap.greenOperator`) inverting it on the orthogonal complement of its kernel. On the
  class of a smooth section $`f`, the orthogonal projection onto $`\ker L` is the class of $`\Pi f`
  ({forward}`TauCeti.starProjection_ker_hodgeLaplacian_toLp`): the class of a smooth harmonic
  section is killed by $`L` ({forward}`TauCeti.toLp_mem_ker_hodgeLaplacian`), and the class of
  $`\Delta w` is orthogonal to $`\ker L`
  ({forward}`TauCeti.toLp_apply_mem_orthogonal_ker_hodgeLaplacian`). Moreover

  $`G_L f = G f`

  ({forward}`TauCeti.greenOperator_hodgeLaplacian_toLp`). So the $`L^2` Green operator preserves
  smooth sections, and acts on them by $`G`; the algebraic projection $`\Pi` is the
  $`L^2`-orthogonal projection onto the harmonic sections.

## Main results

* {forward}`TauCeti.IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker`: the smooth sections
  are the direct sum of the range and the kernel of the Laplacian of an elliptic complex.
* {forward (full := TauCeti.IsSectionClassicalElliptic.groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators)}`groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators`,
  in the namespace {name}`TauCeti.IsSectionClassicalElliptic`: the Green operator of an elliptic
  complex is classical of order $`-2m`.
* {forward}`TauCeti.apply_apply_groupInverse_comp_add_comp_of_apply_eq_zero`,
  {forward}`TauCeti.apply_apply_groupInverse_comp_add_comp_of_mem_range`,
  {forward}`TauCeti.apply_groupInverse_comp_add_comp_apply_of_mem_range`: $`P' G` chooses the unique
  primitive in the range of $`P'`.
* {forward}`TauCeti.toLp_mem_ker_hodgeLaplacian`,
  {forward}`TauCeti.toLp_apply_mem_orthogonal_ker_hodgeLaplacian`: smooth harmonic sections are
  $`L^2`-harmonic, and values of $`\Delta` are $`L^2`-orthogonal to them.
* {forward}`TauCeti.starProjection_ker_hodgeLaplacian_toLp`,
  {forward}`TauCeti.greenOperator_hodgeLaplacian_toLp`: the harmonic projection and the Green
  operator of the $`L^2` Hilbert complex act on smooth sections by $`\Pi` and $`G`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, their Laplacians and Green operators).
* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Springer GTM 94,
  §§6.8–6.10 (the Green operator and the Hodge decomposition).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap

namespace TauCeti

section Primitives

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} {M : Type*} [TopologicalSpace M] [ChartedSpace HB M] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContinuousFiberNorm W F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContinuousFiberNorm X G]
  {P : Cₛ^∞⟮I; V, E⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯} {P' : Cₛ^∞⟮I; W, F⟯ →ₗ[ℂ] Cₛ^∞⟮I; V, E⟯}
  {Q : Cₛ^∞⟮I; W, F⟯ →ₗ[ℂ] Cₛ^∞⟮I; X, G⟯} {Q' : Cₛ^∞⟮I; X, G⟯ →ₗ[ℂ] Cₛ^∞⟮I; W, F⟯}

/-- *The Green operator chooses primitives of closed sections up to their harmonic part.* On a
compact manifold with a finite measure {lean}`μ` positive on nonempty open sets, let
$`P : \Gamma(E) \to \Gamma(F)` and $`Q : \Gamma(F) \to \Gamma(G)`, with $`Q \circ P = 0`, have
formal adjoints {lean}`P'` and {lean}`Q'` for {lean}`μ` and Hermitian fibre metrics, and let the
range and kernel of the Laplacian $`\Delta = P P' + Q' Q` be complementary
({forward}`TauCeti.IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker`). If {lean}`Q f = 0`,
then $`P(P'(G(f))) = f - \Pi f`, for the Green operator $`G = \Delta^\#` and the projection $`\Pi`
onto the harmonic sections $`\ker \Delta` along $`\Delta \Gamma(F)`. -/
theorem apply_apply_groupInverse_comp_add_comp_of_apply_eq_zero
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (h : IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)))
    {f : Cₛ^∞⟮I; W, F⟯} (hf : Q f = 0) :
    P (P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h f)) =
      f - (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)).projection
        (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) h.symm f :=
  LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_ker h hQP
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ'))
    ((ContMDiffSection.ker_comp_add_comp_eq_inf_ker hPP' hQQ').trans_le inf_le_right)
    (LinearMap.mem_ker.2 hf)

/-- *The Green operator chooses primitives of exact sections.* Under the hypotheses of
{name}`TauCeti.apply_apply_groupInverse_comp_add_comp_of_apply_eq_zero`, every smooth section
{lean}`f` in the range of {lean}`P` satisfies $`P(P'(G(f))) = f`: $`P'(G(f))` is a primitive of
{lean}`f`. -/
theorem apply_apply_groupInverse_comp_add_comp_of_mem_range
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (h : IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)))
    {f : Cₛ^∞⟮I; W, F⟯} (hf : f ∈ LinearMap.range P) :
    P (P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h f)) = f :=
  LinearMap.apply_apply_groupInverse_comp_add_comp_of_mem_range h hQP
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq hPP')
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ'))
    (ContMDiffSection.ker_comp_add_comp_eq_inf_ker hPP' hQQ').le hf

/-- *Uniqueness of the primitive.* Under the hypotheses of
{name}`TauCeti.apply_apply_groupInverse_comp_add_comp_of_apply_eq_zero`, $`P'(G(f))` is the only
primitive of $`f` in the range of {lean}`P'`: every {lean}`u` in the range of {lean}`P'` satisfies
$`P'(G(P(u))) = u`. For the de Rham complex this is the coexact primitive of an exact form. -/
theorem apply_groupInverse_comp_add_comp_apply_of_mem_range
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hQP : Q ∘ₗ P = 0)
    (h : IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)))
    {u : Cₛ^∞⟮I; V, E⟯} (hu : u ∈ LinearMap.range P') :
    P' ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h (P u)) = u :=
  LinearMap.apply_groupInverse_comp_add_comp_apply_of_mem_range h hQP
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq hPP')
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP'))
    (ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
      (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hQQ'))
    (ContMDiffSection.ker_comp_add_comp_eq_inf_ker hPP' hQQ').le hu

end Primitives

section Green

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContinuousFiberNorm W F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {G : M → Type*} [TopologicalSpace (TotalSpace X G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
  [ContinuousFiberNorm X G]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

variable [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ X] [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)]

/-! ### The smooth Hodge splitting of the Laplacian -/

omit [ContinuousFiberNorm V E] [ContinuousFiberNorm X G] in
include hμ in
/-- *The smooth sections are the range plus the kernel of the Laplacian.* On a compact manifold
modelled on $`\mathbb{R}^n`, with a finite measure {lean}`μ` that has a smooth positive density, let
{lean}`E`, {lean}`F`, {lean}`G` be bundles with Hermitian fibres, that of {lean}`F` smooth, and
$`P : \Gamma(E) \to \Gamma(F)`, $`Q : \Gamma(F) \to \Gamma(G)` classical pseudodifferential
operators of order {lean}`m` with formal adjoints {lean}`P'` and {lean}`Q'` of order {lean}`m`, such
that $`\Delta = P P' + Q' Q` is elliptic of order $`2m`. Then the range and the kernel of $`\Delta`
are complementary subspaces of the smooth sections of {lean}`F`. This is the splitting for which
$`\Delta` has a group inverse, the Green operator {name}`LinearMap.groupInverse`. -/
theorem IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker
    (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) :
    IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)) :=
  isCompl_range_ker hμ hF hF
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ') hΔ
    (forall_integral_inner_comp_add_comp_eq hPP' hQQ')

namespace IsSectionClassicalElliptic

omit [ContinuousFiberNorm V E] [ContinuousFiberNorm X G] in
include hμ in
/-- *The Green operator of an elliptic complex is pseudodifferential.* On a compact manifold of
positive dimension, under the hypotheses of
{name}`TauCeti.IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker`, the Green operator
$`G = \Delta^\#` of the Laplacian $`\Delta = P P' + Q' Q` of order $`2m` is a classical
pseudodifferential operator of order $`-2m`. Its principal symbol is $`\sigma_{2m}(\Delta)^{-1}`
({name}`sectionClassicalPrincipalSymbol_groupInverse_comp_eq_id_and_comp_eq_id` in the namespace
{name}`TauCeti.IsSectionClassicalElliptic`), and the harmonic projection $`\Pi` has order $`-\infty`
({name}`TauCeti.IsSectionClassicalElliptic.projection_mem_sectionSmoothingPseudodifferentialOperators`).
So in the smooth Hodge decomposition $`f = \Pi f + P(P'(G(f))) + Q'(Q(G(f)))`, composing with
{lean}`G` ({name}`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`) makes $`P P' G` and
$`Q' Q G` classical of order $`0`, and $`P' G`, which chooses the primitives of the sections in the
range of {lean}`P`, classical of order $`-m`. -/
theorem groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators
    [NeZero n] (hΔ : IsSectionClassicalElliptic (2 * m) (P ∘ₗ P' + Q' ∘ₗ Q))
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ)
    (h : IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q))) :
    (P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h ∈ sectionClassicalPseudodifferentialOperators (-(2 * m)) :=
  hΔ.groupInverse_mem_sectionClassicalPseudodifferentialOperators hμ hF
    (comp_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' hQ hQ')
    (forall_integral_inner_comp_add_comp_eq hPP' hQQ') h

end IsSectionClassicalElliptic

/-! ### Comparison with the Green operator of the $`L^2` Hilbert complex -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ι → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis κ ℂ V}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W}
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {ι'' κ'' : Type*} [Fintype ι''] [Fintype κ'']
  {e'' : ι'' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ι'' → Trivialization X (π X G)}
  [∀ l, MemTrivializationAtlas (t'' l)] {σ : ι'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis κ'' ℂ X}
  (hϑ : ∀ x, ∑ l, (e'' l).cutoffPullback (he'' l) (ϑ l) 1 x = 1)
  (hσϑ : ∀ l, ∀ y ∈ tsupport (ϑ l), σ l ((e'' l).symm y) = 1)

/-- *Smooth harmonic sections are $`L^2`-harmonic.* Under the hypotheses of
{name}`TauCeti.toLp_mem_domain_hodgeLaplacian`, the class of a smooth section {lean}`v` of {lean}`F`
killed by the Laplacian $`\Delta = P P' + Q' Q` lies in the kernel of the Laplacian
$`L = d_0 d_0^\dagger + d_1^\dagger d_1` of the weak realizations $`d_0 = (P')^\dagger` of {lean}`P`
and $`d_1 = (Q')^\dagger` of {lean}`Q`. -/
theorem toLp_mem_ker_hodgeLaplacian
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hv : v ∈ LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)) :
    ContMDiffSection.toLp 2 μ v ∈ (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).ker := by
  refine LinearPMap.coe_mem_ker_iff
    (x := ⟨_, toLp_mem_domain_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm v⟩)
    |>.2 ?_
  rw [hodgeLaplacian_toLp hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm,
    LinearMap.mem_ker.1 hv, map_zero]

/-- *Values of the Laplacian are $`L^2`-orthogonal to the harmonic classes.* Under the hypotheses of
{name}`TauCeti.toLp_mem_domain_hodgeLaplacian`, if the Laplacian
$`L = d_0 d_0^\dagger + d_1^\dagger d_1` of the weak realizations $`d_0 = (P')^\dagger` of {lean}`P`
and $`d_1 = (Q')^\dagger` of {lean}`Q` is self-adjoint, the class of $`(P P' + Q' Q) w` is
orthogonal to the kernel of $`L`, for every smooth section {lean}`w` of {lean}`F`. -/
theorem toLp_apply_mem_orthogonal_ker_hodgeLaplacian
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (hL : IsSelfAdjoint (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†))
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q) w) ∈ (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).kerᗮ := by
  have hmem := hL.isFormalAdjoint.apply_mem_orthogonal_ker
    ⟨_, toLp_mem_domain_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm w⟩
  rwa [hodgeLaplacian_toLp] at hmem

/-- *The $`L^2` harmonic projection of a smooth section is its smooth harmonic projection.* Let
$`P : \Gamma(E) \to \Gamma(F)` and $`Q : \Gamma(F) \to \Gamma(G)` be classical pseudodifferential
operators of order $`m \ge 0` with formal adjoints {lean}`P'` and {lean}`Q'` of order {lean}`m`, and
let the range and kernel of the Laplacian $`\Delta = P P' + Q' Q` on smooth sections be
complementary ({name}`TauCeti.IsSectionClassicalElliptic.isCompl_range_comp_add_comp_ker`). If the
Laplacian $`L = d_0 d_0^\dagger + d_1^\dagger d_1` of the weak realizations $`d_0 = (P')^\dagger` of
{lean}`P` and $`d_1 = (Q')^\dagger` of {lean}`Q` is self-adjoint
({name}`LinearPMap.isSelfAdjoint_hodgeLaplacian`), the orthogonal projection onto $`\ker L` sends
the class of a smooth section {lean}`f` of {lean}`F` to the class of $`\Pi f`, its projection onto
$`\ker \Delta` along $`\Delta \Gamma(F)`. -/
theorem starProjection_ker_hodgeLaplacian_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (h : IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)))
    (hL : IsSelfAdjoint (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†))
    [(LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).ker.HasOrthogonalProjection]
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).ker.starProjection (ContMDiffSection.toLp 2 μ f) =
      ContMDiffSection.toLp 2 μ ((LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)).projection
        (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) h.symm f) := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (toLp_mem_ker_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm
      (Submodule.projection_apply_mem h.symm f)) ?_
  -- `f - Π f = Δ (G f)`, whose class is orthogonal to the kernel of `L`.
  rw [← map_sub, ← LinearMap.apply_groupInverse_apply h f]
  exact toLp_apply_mem_orthogonal_ker_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ'
    hm hL _

/-- *The $`L^2` Green operator of an elliptic complex on smooth sections.* Under the hypotheses of
{name}`TauCeti.starProjection_ker_hodgeLaplacian_toLp`, if the Laplacian
$`L = d_0 d_0^\dagger + d_1^\dagger d_1` of the weak realizations also has compact resolvent
({name}`TauCeti.IsSectionClassicalElliptic.hasCompactResolvent_hodgeLaplacian`), its Green operator
$`G_L` ({name}`LinearPMap.greenOperator`) sends the class of a smooth section {lean}`f` of {lean}`F`
to the class of $`G f`, for the Green operator $`G = \Delta^\#` of the Laplacian
$`\Delta = P P' + Q' Q` on smooth sections ({name}`LinearMap.groupInverse`). In particular $`G_L`
preserves smooth sections. -/
theorem greenOperator_hodgeLaplacian_toLp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂μ) (hm : 0 ≤ m)
    (h : IsCompl (LinearMap.range (P ∘ₗ P' + Q' ∘ₗ Q)) (LinearMap.ker (P ∘ₗ P' + Q' ∘ₗ Q)))
    (hL : IsSelfAdjoint (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†))
    (hc : (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†).HasCompactResolvent)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    LinearPMap.greenOperator (LinearPMap.hodgeLaplacian
      (sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ hρ b hψ hρψ P' hm)†
      (sectionChartSobolevRealization hμ he'' ϑ t'' σ hσ b'' hϑ hσϑ he' φ t' χ hχ b' hφ hχφ Q'
        hm)†) hL hc (ContMDiffSection.toLp 2 μ f) =
      ContMDiffSection.toLp 2 μ ((P ∘ₗ P' + Q' ∘ₗ Q).groupInverse h f) := by
  have := hc.hasOrthogonalProjection_ker
  refine LinearPMap.greenOperator_eq_of_apply_eq hL hc
    (u := ⟨_, toLp_mem_domain_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm _⟩)
    ?_ ?_
  · -- `G f = Δ w` lies in the range of `Δ`, so its class is orthogonal to the kernel of `L`.
    obtain ⟨w, hw⟩ := LinearMap.groupInverse_apply_mem_range h f
    rw [← hw]
    exact toLp_apply_mem_orthogonal_ker_hodgeLaplacian hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP'
      hQQ' hm hL w
  · rw [hodgeLaplacian_toLp hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm,
      LinearMap.apply_groupInverse_apply, map_sub,
      starProjection_ker_hodgeLaplacian_toLp hμ hψ hρψ hφ hχφ hϑ hσϑ hP hP' hQ hQ' hPP' hQQ' hm h
        hL]

end Green

end TauCeti
