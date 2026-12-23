/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.L2
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The harmonic projection and the Green operator of the complexified Hodge Laplacian

Let $`M` be a compact oriented manifold of dimension $`m`, modelled on $`\mathbb{R}^n`, with a
smooth Riemannian metric and its Riemannian volume, and let $`0 < k + 1 \le m`. The complexified
Hodge Laplacian $`\Delta_{\mathbb{C}}` of $`(k + 1)`-forms is a formally self-adjoint elliptic
classical pseudodifferential operator of order $`2`, so its realization $`A` in
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` with domain
$`H^2(M; \mathbb{C} \otimes \Lambda^{k+1} T^*M)`
({name}`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`) is self-adjoint with compact
resolvent. It therefore has an orthogonal projection $`\Pi_A` onto its kernel and a Green operator
$`G_A` ({name}`LinearPMap.greenOperator`), which vanishes on $`\ker A` and inverts $`A` on
$`(\ker A)^\perp`.

For $`0 < k + 1 < m`, the Hodge theory of real forms has the same two objects, built without
pseudodifferential operators: the orthogonal projection onto the $`L^2` harmonic space
$`\mathcal{H}^{k+1}` of weakly closed and weakly coclosed forms
({name}`TauCeti.L2Form.harmonicSpace`), and, on smooth forms, the harmonic projection $`H`
({name}`TauCeti.harmonicProjection`) and the Green operator $`G` ({name}`TauCeti.greenOperator`),
for which $`G \varphi` is the smooth form with $`H(G \varphi) = 0` and
$`\Delta(G \varphi) = \varphi - H \varphi`. This file shows that $`\Pi_A` and $`G_A` restrict to
these on real forms, a real form $`u` being the complex form $`1 \otimes u`
({name}`Bundle.ContMDiffRiemannianMetric.oneTmulLp`):

* $`\Pi_A (1 \otimes u) = 1 \otimes \Pi u` for every real $`L^2` form $`u`, where $`\Pi` is the
  orthogonal projection onto $`\mathcal{H}^{k+1}`
  ({forward}`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp`), and so
  $`\Pi_A (1 \otimes \varphi) = 1 \otimes H \varphi` for every smooth form $`\varphi`
  ({forward}`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form`);
* $`G_A (1 \otimes f) = 1 \otimes w` whenever the real form $`w` lies in the domain of the $`L^2`
  Hodge Laplacian $`\Delta` ({name}`TauCeti.L2Form.hodgeLaplacian`), is orthogonal to
  $`\mathcal{H}^{k+1}`, and solves $`\Delta w = f` up to an element of $`\mathcal{H}^{k+1}`
  ({forward}`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp`), and so
  $`G_A (1 \otimes \varphi) = 1 \otimes G \varphi` for every smooth form $`\varphi`
  ({forward}`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form`).

In these degrees, the kernel of $`A` contains $`1 \otimes \varphi`, for a smooth form $`\varphi`,
exactly when $`\varphi` is harmonic
({forward}`TauCeti.L2Form.oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff`). So the elliptic
theory of $`\Delta_{\mathbb{C}}` and the Hodge theory of real forms have the same harmonic forms,
harmonic projection and Green operator.

In these degrees, the proofs apply the transfer lemmas
{name}`TauCeti.starProjection_ker_complexifiedRealization_oneTmulLp_of_mem` and
{name}`TauCeti.greenOperator_complexifiedRealization_oneTmulLp` to the $`L^2` Hodge Laplacian, which
is the restriction of $`A` to real forms
({name}`TauCeti.L2Form.mem_graph_hodgeLaplacian_iff_mem_graph_complexifiedRealization`), and whose
kernel is $`\mathcal{H}^{k+1}` ({name}`TauCeti.L2Form.ker_hodgeLaplacian`). For smooth forms, the
$`L^2` class of $`H \varphi` is the orthogonal projection of the class of $`\varphi` onto
$`\mathcal{H}^{k+1}` ({name}`TauCeti.toL2Form_harmonicProjection`), and the class of
$`w = G \varphi` satisfies the hypotheses on $`w`: it is orthogonal to $`\mathcal{H}^{k+1}`
({name}`TauCeti.toL2Form_greenOperator_mem_orthogonal_harmonicSpace`), and $`\Delta` sends it to the
class of $`\varphi - H \varphi` ({name}`TauCeti.toL2Form_greenOperator_mem_graph_hodgeLaplacian`).

*The top degree.* In the top degree $`m = k + 1` every form is closed, and the Hodge theory of real
forms consists of the harmonic projection $`H` ({name}`TauCeti.harmonicProjectionTop`) and the Green
operator $`G` ({name}`TauCeti.greenOperatorTop`) of top forms, with $`\Delta = d d^*`. The $`L^2`
realization of $`\Delta` is $`(d^*_w)^\dagger d^*_w`, for the weak codifferential $`d^*_w`, whose
kernel consists of the weakly coclosed forms
({name}`TauCeti.L2Form.ker_adjointComp_weakCodifferential`). The same transfer gives:

* $`\Pi_A (1 \otimes u) = 1 \otimes \Pi u` for every real $`L^2` top form $`u`, where $`\Pi` is the
  orthogonal projection onto the weakly coclosed forms
  ({forward}`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_top`), and
  $`\Pi_A (1 \otimes \varphi) = 1 \otimes H \varphi` for every smooth top form $`\varphi`
  ({forward}`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_top`),
  since the class of $`H \varphi` is the orthogonal projection of the class of $`\varphi`
  ({name}`TauCeti.toL2Form_harmonicProjectionTop`);
* $`G_A (1 \otimes \varphi) = 1 \otimes G \varphi` for every smooth top form $`\varphi`
  ({forward}`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form_top`);
* $`1 \otimes \varphi` lies in $`\ker A` exactly when the smooth top form $`\varphi` is harmonic
  ({forward}`TauCeti.L2Form.oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff_top`).

Degree $`0` is not treated in this file: the comparison of $`\Pi_A` and $`G_A` with the harmonic
projection and the Green operator of smooth functions
({name (scope := "TauCeti.Geometry.Manifold.DeRham.Harmonic.Function")}`TauCeti.greenOperatorZero`),
through the $`L^2` realization $`(d_w)^\dagger d_w`, is not done here.

The complexified fibres $`\mathbb{C} \otimes \Lambda^k(T)\cdot M` carry the Hermitian structure of
the complexified Gram metric through local instances of this file, the instances that the
{tactic}`letI`s of {module}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real`
provide.

## Main results

* {forward}`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp`,
  {forward}`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form`: the
  projection onto the kernel of the realization of $`\Delta_{\mathbb{C}}` restricts to the
  orthogonal projection onto the $`L^2` harmonic space, and to the harmonic projection of smooth
  forms.
* {forward}`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp`,
  {forward}`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form`: its Green
  operator sends $`1 \otimes f` to $`1 \otimes w` for the solution $`w \bot \mathcal{H}^{k+1}` of
  $`\Delta w = f - \Pi f`, and restricts to the Green operator of smooth forms.
* {forward}`TauCeti.L2Form.oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff`: its kernel
  contains a smooth real form exactly when the form is harmonic.
* {forward}`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_top`,
  {forward}`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form_top`: in the top
  degree, the kernel projection and the Green operator restrict to the harmonic projection and the
  Green operator of smooth top forms.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Springer GTM 94,
  §§6.8–6.10 (the harmonic projection and the Green operator of the Hodge Laplacian).
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in $`L^2`).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace Distributions
  TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamGreen :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

namespace L2Form

local notation "gram(" k ")" => alternatingFormRiemannianMetric (CoordinateSpace n) I₀
  (TangentSpace I₀ : M → Type _) ∞ k

/-- The real form `u` as the complex form `1 ⊗ u`, through the smooth Gram metric. -/
local notation "oneTmul(" k ", " u ")" => Bundle.ContMDiffRiemannianMetric.oneTmulLp gram(k)
  (riemannianVolume I₀ M) 2
  (WithFiberMetric.lpSectionCongr (riemannianVolume I₀ M) 2
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞)) u)

/-- The fibres of $`\mathbb{C} \otimes \Lambda^k(T)\cdot M` carry the norm of the complexified Gram
metric. -/
local instance instNormedAddCommGroupComplexifiedForm (k : ℕ) (x : M) :
    NormedAddCommGroup (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).complexificationNormedAddCommGroup x

/-- The fibres of $`\mathbb{C} \otimes \Lambda^k(T)\cdot M` carry the Hermitian inner product of the
complexified Gram metric. -/
local instance instInnerProductSpaceComplexifiedForm (k : ℕ) (x : M) :
    InnerProductSpace ℂ (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).complexificationInnerProductSpace x

/-- The norm of the complexified Gram metric is continuous on the total space of
$`\mathbb{C} \otimes \Lambda^k(T)\cdot M`. -/
local instance instContinuousFiberNormComplexifiedForm (k : ℕ) :
    ContinuousFiberNorm (Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).continuousFiberNorm_complexification

variable {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ))
    (π (Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ))
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ)))
  [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ)))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

/-! ### The harmonic forms and the harmonic projection -/

/-- *The kernel of the realization of $`\Delta_{\mathbb{C}}` on smooth real forms.* On a compact
oriented Riemannian manifold of dimension $`m = k + 2 + l`, the complex form $`1 \otimes \varphi`,
for a smooth real $`(k + 1)`-form {lean}`φ`, lies in the kernel of the realization of the
complexified Hodge Laplacian on $`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` exactly when
{lean}`φ` is harmonic. -/
theorem oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff
    (φ : SmoothForm I₀ M ℝ (k + 1)) :
    oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two).ker ↔
      φ ∈ harmonicForms o hkl' := by
  have hkl : k + 1 + 1 + l = m := by omega
  rw [oneTmulLp_mem_ker_complexifiedRealization_iff o hkl he ψ t ρ hρ b hψ hρψ,
    toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl',
    compactlySupportedForms.coe_ofCompactSpace]

omit [CompactSpace M] in
/-- The $`L^2` harmonic space lies in the kernel of the $`L^2` Hodge Laplacian. -/
private theorem mem_ker_hodgeLaplacian {u : L2Form I₀ M (k + 1)}
    (hu : u ∈ harmonicSpace o hkl) : u ∈ (hodgeLaplacian o hkl).ker :=
  (ker_hodgeLaplacian o hkl).symm ▸ hu

omit [CompactSpace M] in
/-- Forms orthogonal to the $`L^2` harmonic space are orthogonal to the kernel of the $`L^2` Hodge
Laplacian. -/
private theorem mem_orthogonal_ker_hodgeLaplacian {u : L2Form I₀ M (k + 1)}
    (hu : u ∈ (harmonicSpace o hkl)ᗮ) : u ∈ (hodgeLaplacian o hkl).kerᗮ :=
  (ker_hodgeLaplacian o hkl).symm ▸ hu

/-- *The kernel projection of the realization of $`\Delta_{\mathbb{C}}` on real forms.* On a compact
oriented Riemannian manifold of dimension $`m = k + 2 + l`, the orthogonal projection onto the
kernel of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes u`, for a real $`L^2`
$`(k + 1)`-form {lean}`u`, to $`1 \otimes \Pi u`, where $`\Pi` is the orthogonal projection onto the
$`L^2` harmonic space of weakly closed and weakly coclosed forms. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp (u : L2Form I₀ M (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two).ker.starProjection (oneTmul(k + 1, u)) =
      oneTmul(k + 1, (harmonicSpace o hkl).starProjection u) :=
  starProjection_ker_complexifiedRealization_oneTmulLp_of_mem
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl)
    (mem_ker_hodgeLaplacian o hkl ((harmonicSpace o hkl).starProjection_apply_mem u))
    (mem_orthogonal_ker_hodgeLaplacian o hkl
      ((harmonicSpace o hkl).sub_starProjection_mem_orthogonal u))

/-- *The kernel projection of the realization of $`\Delta_{\mathbb{C}}` is the harmonic projection.*
On a compact oriented Riemannian manifold of dimension $`m = k + 2 + l`, the orthogonal projection
onto the kernel of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes \varphi`, for a smooth real
$`(k + 1)`-form {lean}`φ`, to $`1 \otimes H \varphi`, where $`H` is the harmonic projection of
smooth forms ({name}`TauCeti.harmonicProjection`). -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form
    (φ : SmoothForm I₀ M ℝ (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two).ker.starProjection
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
          (harmonicProjection o hkl hkl' φ))) := by
  rw [toL2Form_harmonicProjection]
  exact starProjection_ker_complexifiedRealization_oneTmulLp o hkl hkl' he ψ t ρ hρ b hψ hρψ _

/-! ### The Green operator -/

/-- *The Green operator of the realization of $`\Delta_{\mathbb{C}}` on real forms.* On a compact
oriented Riemannian manifold of dimension $`m = k + 2 + l`, let {lean}`w` be a real $`L^2`
$`(k + 1)`-form in the domain of the $`L^2` Hodge Laplacian $`\Delta`, orthogonal to the $`L^2`
harmonic space $`\mathcal{H}^{k+1}`, with $`f - \Delta w \in \mathcal{H}^{k+1}`; equivalently
$`\Delta w = f - \Pi f` for the orthogonal projection $`\Pi` onto $`\mathcal{H}^{k+1}`. Then the
Green operator of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes f` to $`1 \otimes w`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp {f : L2Form I₀ M (k + 1)}
    (w : (hodgeLaplacian o hkl).domain) (hw : (w : L2Form I₀ M (k + 1)) ∈ (harmonicSpace o hkl)ᗮ)
    (hf : f - hodgeLaplacian o hkl w ∈ harmonicSpace o hkl)
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two)) :
    LinearPMap.greenOperator _ hA hc (oneTmul(k + 1, f)) =
      oneTmul(k + 1, (w : L2Form I₀ M (k + 1))) :=
  TauCeti.greenOperator_complexifiedRealization_oneTmulLp
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl) w
    (mem_orthogonal_ker_hodgeLaplacian o hkl hw) (mem_ker_hodgeLaplacian o hkl hf) hA hc

/-- *The Green operator of the realization of $`\Delta_{\mathbb{C}}` is the Green operator of smooth
forms.* On a compact oriented Riemannian manifold of dimension $`m = k + 2 + l`, the Green operator
of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes \varphi`, for a smooth real
$`(k + 1)`-form {lean}`φ`, to $`1 \otimes G \varphi`, where $`G` is the Green operator of smooth
forms ({name}`TauCeti.greenOperator`): $`G \varphi` is the smooth form with zero harmonic projection
and $`\Delta(G \varphi) = \varphi - H \varphi`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_toL2Form
    (φ : SmoothForm I₀ M ℝ (k + 1))
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two)) :
    LinearPMap.greenOperator _ hA hc
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) (greenOperator o hkl hkl' φ))) := by
  have hG := toL2Form_greenOperator_mem_graph_hodgeLaplacian o hkl hkl' φ
  refine greenOperator_complexifiedRealization_oneTmulLp o hkl hkl' he ψ t ρ hρ b hψ hρψ
    ⟨_, LinearPMap.mem_domain_of_mem_graph hG⟩
    (toL2Form_greenOperator_mem_orthogonal_harmonicSpace o hkl hkl' φ) ?_ hA hc
  -- `φ - Δ (G φ)` is the class of the harmonic form `H φ`.
  rw [← (LinearPMap.image_iff _).2 hG, sub_sub_cancel,
    toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl',
    compactlySupportedForms.coe_ofCompactSpace]
  exact (harmonicProjection o hkl hkl' φ).property

/-! ### The top degree -/

section Top

variable (hk : k + 1 + 0 = m)

/-- *The kernel of the realization of $`\Delta_{\mathbb{C}}` on smooth real top forms.* On a compact
oriented Riemannian manifold of dimension $`m = k + 1`, the complex form $`1 \otimes \varphi`, for a
smooth real top form {lean}`φ`, lies in the kernel of the realization of the complexified Hodge
Laplacian on $`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` exactly when {lean}`φ` is harmonic.
-/
theorem oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff_top
    (φ : SmoothForm I₀ M ℝ (k + 1)) :
    oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).ker ↔
      φ ∈ harmonicForms o hk := by
  rw [oneTmulLp_mem_ker_complexifiedRealization_iff_mem_ker_weakCodifferential o he ψ t ρ hρ b hψ
    hρψ hk, toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms o hk]

/-- *The kernel projection of the realization of $`\Delta_{\mathbb{C}}` on real top forms.* On a
compact oriented Riemannian manifold of dimension $`m = k + 1`, the orthogonal projection onto the
kernel of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes u`, for a real $`L^2` top form
{lean}`u`, to $`1 \otimes \Pi u`, where $`\Pi` is the orthogonal projection onto the weakly coclosed
top forms, the $`L^2` harmonic top forms. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_top (u : L2Form I₀ M (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).ker.starProjection (oneTmul(k + 1, u)) =
      oneTmul(k + 1, (weakCodifferential I₀ M k).ker.starProjection u) := by
  refine starProjection_ker_complexifiedRealization_oneTmulLp_of_mem
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    (toLp_mem_graph_adjointComp_weakCodifferential o hk) ?_ ?_ <;>
  rw [ker_adjointComp_weakCodifferential o hk]
  exacts [(weakCodifferential I₀ M k).ker.starProjection_apply_mem u,
    (weakCodifferential I₀ M k).ker.sub_starProjection_mem_orthogonal u]

/-- *The kernel projection of the realization of $`\Delta_{\mathbb{C}}` is the harmonic projection
of top forms.* On a compact oriented Riemannian manifold of dimension $`m = k + 1`, the orthogonal
projection onto the kernel of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes \varphi`, for a smooth real top
form {lean}`φ`, to $`1 \otimes H \varphi`, where $`H` is the harmonic projection of smooth top forms
({name}`TauCeti.harmonicProjectionTop`). -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_top
    (φ : SmoothForm I₀ M ℝ (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).ker.starProjection
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
          (harmonicProjectionTop o hk φ))) := by
  rw [toL2Form_harmonicProjectionTop]
  exact starProjection_ker_complexifiedRealization_oneTmulLp_top o he ψ t ρ hρ b hψ hρψ hk _

/-- *The Green operator of the realization of $`\Delta_{\mathbb{C}}` on real top forms.* On a
compact oriented Riemannian manifold of dimension $`m = k + 1`, let {lean}`w` be a real $`L^2` top
form in the domain of the $`L^2` Hodge Laplacian $`(d^*_w)^\dagger d^*_w`, orthogonal to the weakly
coclosed forms, such that $`f - (d^*_w)^\dagger d^*_w w` is weakly coclosed. Then the Green operator
of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes f` to $`1 \otimes w`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_top {f : L2Form I₀ M (k + 1)}
    (w : (weakCodifferential I₀ M k).adjointComp.domain)
    (hw : (w : L2Form I₀ M (k + 1)) ∈ (weakCodifferential I₀ M k).kerᗮ)
    (hf : f - (weakCodifferential I₀ M k).adjointComp w ∈ (weakCodifferential I₀ M k).ker)
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two)) :
    LinearPMap.greenOperator _ hA hc (oneTmul(k + 1, f)) =
      oneTmul(k + 1, (w : L2Form I₀ M (k + 1))) := by
  rw [← ker_adjointComp_weakCodifferential o hk] at hw hf
  exact TauCeti.greenOperator_complexifiedRealization_oneTmulLp
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    (toLp_mem_graph_adjointComp_weakCodifferential o hk) w hw hf hA hc

/-- *The Green operator of the realization of $`\Delta_{\mathbb{C}}` is the Green operator of smooth
top forms.* On a compact oriented Riemannian manifold of dimension $`m = k + 1`, the Green operator
of the realization of the complexified Hodge Laplacian on
$`L^2(\mathbb{C} \otimes \Lambda^{k+1}(T)\cdot M)` sends $`1 \otimes \varphi`, for a smooth real top
form {lean}`φ`, to $`1 \otimes G \varphi`, where $`G` is the Green operator of smooth top forms
({name}`TauCeti.greenOperatorTop`): $`G \varphi` is the smooth top form with zero harmonic
projection and $`\Delta(G \varphi) = \varphi - H \varphi`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_toL2Form_top
    (φ : SmoothForm I₀ M ℝ (k + 1))
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two)) :
    LinearPMap.greenOperator _ hA hc
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) (greenOperatorTop o hk φ))) := by
  have hG := toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential o hk φ
  refine greenOperator_complexifiedRealization_oneTmulLp_top o he ψ t ρ hρ b hψ hρψ hk
    ⟨_, LinearPMap.mem_domain_of_mem_graph hG⟩
    (toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential o hk φ) ?_ hA hc
  -- `φ - Δ (G φ)` is the class of the harmonic form `H φ`.
  rw [← (LinearPMap.image_iff _).2 hG, sub_sub_cancel,
    toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms o hk]
  exact (harmonicProjectionTop o hk φ).property

end Top

end L2Form

end TauCeti
