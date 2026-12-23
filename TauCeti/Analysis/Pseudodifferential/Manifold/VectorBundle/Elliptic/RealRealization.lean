/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Regularity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel, cokernel and determinant line of the real realization of a real elliptic operator

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, $`E` and $`E'` smooth real vector
bundles over $`M`, and $`D : \Gamma(E) \to \Gamma(E')` a real operator whose complexification
$`D_{\mathbb{C}}` is an elliptic classical pseudodifferential operator of order $`m`. Its real
realization $`H^s(M; E) \to H^{s - m}(M; E')` ({name}`TauCeti.sectionChartRealSobolevExtension`) is
the restriction of the extension of $`D_{\mathbb{C}}` to the real Sobolev spaces, the fixed points
of conjugation; it is a real Fredholm operator, on whose determinant line orientations are defined
and transported. This file identifies its kernel, its cokernel and its determinant line with those
of $`D` acting on smooth sections, a purely algebraic object with no choice of Sobolev order or
chart data.

The smooth real sections $`1 \otimes u` form a dense subspace of the real Sobolev space $`H^s(M; E)`
({name}`TauCeti.toSectionChartRealSobolevSpace`,
{name}`TauCeti.denseRange_toSectionChartRealSobolevSpace`), and a smooth section of
$`\mathbb{C} \otimes E` lying in $`H^s(M; E)` is real
({name}`TauCeti.exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq`).

* *Regularity.* The real realization agrees with $`D` on smooth sections
  ({name}`TauCeti.sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace`), and if it maps
  $`x \in H^s(M; E)` to a smooth section $`f`, then $`x` is a smooth solution of $`D u = f`
  ({forward}`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq`): elliptic
  regularity for $`D_{\mathbb{C}}`
  ({name}`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartSobolevSpace_eq`) makes $`x` a
  smooth section of $`\mathbb{C} \otimes E`, which is then real.
* *Kernel, cokernel and determinant line.* Consequently the inclusion of smooth sections identifies
  the kernel of $`D` with that of the realization
  ({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv`) and the cokernel
  $`\Gamma(E') / D \Gamma(E)` with that of the realization
  ({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv`), the latter
  because the range of the Fredholm realization is closed of finite codimension and the smooth
  sections are dense. Together they identify the determinant line
  $`\det(\ker D) \otimes (\det(\Gamma(E') / D \Gamma(E)))^*` of $`D` with the determinant line of
  the realization
  ({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`, an instance of
  {name}`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`), and the index of the realization
  with the index of $`D` on smooth sections
  ({forward}`TauCeti.IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index`).
* *The Sobolev scale.* For $`s \le u`, if the realization at the order $`s` maps $`x` into
  $`H^{u - m}(M; E') \subseteq H^{s - m}(M; E')`, then $`x` lies in $`H^u(M; E) \subseteq H^s(M; E)`
  ({forward}`TauCeti.IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq`), by
  elliptic regularity for $`D_{\mathbb{C}}` and because a fixed point of conjugation stays one under
  the injective inclusion. So the realizations at the orders $`u` and $`s` and the inclusions form a
  regularity square, and the identification of the determinant line of $`D` on smooth sections with
  that of the realization at the order $`s` factors through the order $`u`
  ({forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_trans`). An
  orientation read on smooth sections therefore does not depend on the Sobolev order as soon as the
  orientations of the realizations correspond under the inclusions.

These are the real counterparts of
{name}`TauCeti.IsSectionClassicalElliptic.map_ker_sectionChartSobolevExtension`,
{name}`TauCeti.IsSectionClassicalElliptic.sectionChartSobolevCokerEquiv` and
{name}`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_index` for complex
operators. Through them an orientation of the determinant line of the real realization, such as the
canonical orientation of a compact perturbation of a complex-linear elliptic operator
({name}`TauCeti.IsComplexLinearMap.canonicalDetLineOrientation`), is read on the smooth kernel and
on a complement of the smooth range, for instance on harmonic forms.

## Main definitions

* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv`:
  $`\ker D \simeq \ker` of the realization.
* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv`:
  $`\Gamma(E') / D \Gamma(E) \simeq \operatorname{coker}` of the realization.
* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`:
  $`\det D \simeq \det` of the realization.

## Main results

* {forward}`TauCeti.IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq`: elliptic
  regularity for the real realization.
* {forward}`TauCeti.IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index`: the
  index of the real realization is the index of $`D` on smooth sections.
* {forward}`TauCeti.IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq`: elliptic
  regularity for the real realization on the Sobolev scale.
* {forward}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_trans`: the
  identifications of the determinant line on smooth sections at two Sobolev orders are related by
  the inclusions.
-/

public section

noncomputable section

open Bundle TauCeti OpenPartialHomeomorph ContMDiffSection Module
open scoped ContDiff Manifold Distributions TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E x)] [∀ x, IsComplexificationTopology (E x)]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).complexification.baseSet)
  (b : Module.Basis κ ℂ (Complexification F))
  (hb : ∀ k, Complexification.conj F (b k) = b k)

/-! ### The real realization of a real elliptic operator -/

section Realization

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {E' : M → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [TopologicalSpace (TotalSpace G E')] [∀ x, TopologicalSpace (E' x)] [FiberBundle G E']
  [VectorBundle ℝ G E'] [ContMDiffVectorBundle ∞ G E' 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] E' x)] [∀ x, IsComplexificationTopology (E' x)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization G (π G E')) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).complexification.baseSet)
  (b' : Module.Basis κ' ℂ (Complexification G))
  (hb' : ∀ k, Complexification.conj G (b' k) = b' k)
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, E⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
  {m : ℝ}

variable [CompactSpace M]

/-- *Elliptic regularity for the real realization.* On a compact manifold, let {lean}`D` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order
{lean}`m`. If the real realization of {lean}`D` maps $`x \in H^s(M; E)` to a smooth section
{lean}`f` of {lean}`E'`, then {lean}`x` is a smooth section $`u` of {lean}`E` with $`D u = f`. -/
theorem IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s : ℝ}
    {x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯}
    (hx : (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))) x = toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) f) :
    ∃ u, toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u = x ∧ D u = f := by
  -- Elliptic regularity for the complexification makes `x` a smooth section `σ` of `ℂ ⊗ E`.
  obtain ⟨σ, hσx, hσ⟩ := hDe.exists_toSectionChartSobolevSpace_eq hD hψ hρψ hφ hχφ
    (by simpa using congrArg Subtype.val hx)
  -- It is real, `σ = 1 ⊗ u`, and then `1 ⊗ D u = D_ℂ σ = 1 ⊗ f`.
  obtain ⟨u, rfl, hu⟩ :=
    exists_oneTmulLinearMap_eq_and_toSectionChartRealSobolevSpace_eq he ψ t ρ hρ b hb hψ hρψ hσx
  refine ⟨u, hu, ?_⟩
  rw [complexifyLinearMap_oneTmulLinearMap] at hσ
  simpa using congrArg (realPartLinearMap 𝓘(ℝ, CoordinateSpace n) G ∞ E') hσ

/-- *The regularity hypothesis of the real realization.* On a compact manifold, let {lean}`D` be a
real operator whose complexification is an elliptic classical pseudodifferential operator of order
{lean}`m`. Every $`x \in H^s(M; E)` that the real realization of {lean}`D` maps to a smooth section
of {lean}`E'` is a smooth section of {lean}`E`; this is the hypothesis hreg of
{name}`LinearMap.kerEquivOfRegularity` and {name}`LinearMap.cokerEquivOfRegularity` for the
regularity square formed by {lean}`D`, its realization and the inclusions of smooth real sections.
-/
theorem IsSectionClassicalElliptic.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯)
    (hx : (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))) x = toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) f) :
    ∃ u, toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u = x :=
  (hDe.exists_toSectionChartRealSobolevSpace_eq he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ
    hφ hχφ hx).imp fun _ h ↦ h.1

/-- *The range of the real realization and the smooth sections span.* On a compact manifold, let
{lean}`D` be a real operator whose complexification is an elliptic classical pseudodifferential
operator of order {lean}`m`. The range of the real realization $`H^s(M; E) \to H^{s - m}(M; E')`,
which is closed of finite codimension, and the dense subspace of smooth real sections of {lean}`E'`
together span $`H^{s - m}(M; E')`. -/
theorem IsSectionClassicalElliptic.range_sectionChartRealSobolevExtension_sup_range_eq_top
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    LinearMap.range (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap ⊔
      LinearMap.range (toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m)) = ⊤ :=
  (isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb' _ _
    (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ s)).range_sup_range_eq_top
      (denseRange_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m))

/-- *The kernel of the real realization.* On a compact manifold, let {lean}`D` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order {lean}`m`. The
inclusion of smooth real sections identifies the kernel of {lean}`D` on smooth sections with the
kernel of its real realization $`H^s(M; E) \to H^{s - m}(M; E')`, for every real {lean}`s`. -/
def IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    LinearMap.ker D ≃ₗ[ℝ]
      LinearMap.ker (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap :=
  LinearMap.kerEquivOfRegularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)

/-- {name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv` is the inclusion of
smooth real sections. -/
@[simp]
theorem IsSectionClassicalElliptic.coe_sectionChartRealSobolevKerEquiv_apply
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) (u : LinearMap.ker D) :
    (hDe.sectionChartRealSobolevKerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s
        u : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s) =
      toSectionChartRealSobolevSpace he ψ t ρ hρ b hb s u :=
  LinearMap.coe_kerEquivOfRegularity_apply _ _ _ _ u

/-- *The cokernel of the real realization.* On a compact manifold, let {lean}`D` be a real operator
whose complexification is an elliptic classical pseudodifferential operator of order {lean}`m`. The
inclusion of smooth real sections of {lean}`E'` induces a linear equivalence from the cokernel
$`\Gamma(E') / D \Gamma(E)` of {lean}`D` on smooth sections onto the cokernel of its real
realization $`H^s(M; E) \to H^{s - m}(M; E')`, for every real {lean}`s`. -/
def IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯ ⧸ LinearMap.range D) ≃ₗ[ℝ]
      sectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) ⧸
        LinearMap.range (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap :=
  LinearMap.cokerEquivOfRegularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)
    (hDe.range_sectionChartRealSobolevExtension_sup_range_eq_top he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)

/-- {name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv` sends the class of
a smooth section {lean}`f` of {lean}`E'` to the class of $`1 \otimes f` in $`H^{s - m}(M; E')`. -/
@[simp]
theorem IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv_mk
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, E'⟯) :
    hDe.sectionChartRealSobolevCokerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ s
        (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m) f) := by
  simp only [sectionChartRealSobolevCokerEquiv, LinearMap.cokerEquivOfRegularity_mk]

/-- *The determinant line of the real realization.* On a compact manifold, let {lean}`D` be a real
operator whose complexification is an elliptic classical pseudodifferential operator of order
{lean}`m`. The inclusions of smooth real sections identify the determinant line
$`\det(\ker D) \otimes (\det(\Gamma(E') / D \Gamma(E)))^*` of {lean}`D` on smooth sections with the
determinant line of its real realization $`H^s(M; E) \to H^{s - m}(M; E')`, through
{name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevKerEquiv` on kernels and
{name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevCokerEquiv` on cokernels. It is the
identification of the regularity square formed by {lean}`D`, its realization and the inclusions
({name}`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). -/
def IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    D.detLine ≃ₗ[ℝ] (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap.detLine :=
  (isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
    (complexifyLinearMap_conjEquiv D)
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ (le_refl (s - m)))
    (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ s)).detLineEquivOfRegularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (denseRange_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)

/-- {name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv` is the
identification of determinant lines of the regularity square formed by {lean}`D`, its real
realization and the inclusions of smooth real sections
({name}`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`). -/
theorem IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_def
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ
        s =
      (isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))
        (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ s)).detLineEquivOfRegularity
        (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t'
          χ hχ b' hb' hD hψ hρψ s)
        (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
        (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
        (denseRange_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m))
        (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
          hb' hD hψ hρψ hφ hχφ s) :=
  (rfl)

/-- {name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv` is the
isomorphism of determinant lines induced by the isomorphisms of kernels and cokernels. -/
theorem IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_detLineCongrKerCoker
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ
        s =
      LinearMap.detLineCongrKerCoker
        (hDe.sectionChartRealSobolevKerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
          hχφ s)
        (hDe.sectionChartRealSobolevCokerEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
          hχφ s) :=
  (hDe.sectionChartRealSobolevDetLineEquiv_def he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
    hχφ s).trans (ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_def _ _ _ _ _ _)

/-- *The index of the real realization is the index on smooth sections.* On a compact manifold, the
real realization $`H^s(M; E) \to H^{s - m}(M; E')` of a real operator {lean}`D` whose
complexification is an elliptic classical pseudodifferential operator of order {lean}`m` has the
index $`\dim \ker D - \dim (\Gamma(E') / D \Gamma(E))` of {lean}`D` acting on smooth sections, for
every real {lean}`s`. -/
theorem IsSectionClassicalElliptic.index_sectionChartRealSobolevExtension_eq_index
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m)))).toLinearMap.index = D.index :=
  (LinearMap.index_eq_of_regularity
    (sectionChartRealSobolevExtension_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb he' φ t' χ hχ
      b' hb' hD hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he ψ t ρ hρ b hb hψ hρψ s)
    (toSectionChartRealSobolevSpace_injective he' φ t' χ hχ b' hb' hφ hχφ (s - m))
    (hDe.exists_toSectionChartRealSobolevSpace_eq_of_apply_eq he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)
    (hDe.range_sectionChartRealSobolevExtension_sup_range_eq_top he ψ t ρ hρ b hb he' φ t' χ hχ b'
      hb' hD hψ hρψ hφ hχφ s)).symm

/-! ### Independence of the Sobolev order -/

/-- *Elliptic regularity for the real realization on the Sobolev scale.* On a compact manifold, let
{lean}`D` be a real operator whose complexification is an elliptic classical pseudodifferential
operator of order {lean}`m`, and let $`s \le u`. If the real realization
$`H^s(M; E) \to H^{s - m}(M; E')` of {lean}`D` maps {lean}`x` into
$`H^{u - m}(M; E') \subseteq H^{s - m}(M; E')`, then {lean}`x` lies in
$`H^u(M; E) \subseteq H^s(M; E)`. -/
theorem IsSectionClassicalElliptic.exists_sectionChartRealSobolevInclusion_eq
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u)
    (x : sectionChartRealSobolevSpace he ψ t ρ hρ b hb s)
    (y : sectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (u - m))
    (hxy : sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
        (complexifyLinearMap_conjEquiv D)
        (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
          (le_refl (s - m))) x =
      sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb' (by linarith : s - m ≤ u - m) y) :
    ∃ x', sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu x' = x := by
  -- Elliptic regularity for the complexification places `x` in `H^u(M; ℂ ⊗ E)`.
  obtain ⟨z, hz⟩ := hDe.exists_sectionChartSobolevInclusion_eq hD hψ hρψ hφ hχφ hsu
    (x := x.val) (y := y.val) (by simpa using congrArg Subtype.val hxy)
  -- Conjugation commutes with the injective inclusion and fixes `x`, so it fixes `z`.
  have hzr : z ∈ sectionChartRealSobolevSpace he ψ t ρ hρ b hb u := by
    rw [mem_sectionChartRealSobolevSpace_iff]
    refine sectionChartSobolevInclusion_injective he ψ (fun i ↦ (t i).complexification) ρ hρ b hsu
      ?_
    have h := DFunLike.congr_fun
      (sectionChartSobolevInclusion_comp_sectionChartSobolevConj he ψ t ρ hρ b hb hsu) z
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars'] at h
    rw [h, hz]
    exact (mem_sectionChartRealSobolevSpace_iff he ψ t ρ hρ b hb).1 x.property
  exact ⟨⟨z, hzr⟩, Subtype.ext (by rw [coe_sectionChartRealSobolevInclusion_apply]; exact hz)⟩

/-- *The determinant line on smooth sections across Sobolev orders.* On a compact manifold, let
{lean}`D` be a real operator whose complexification is an elliptic classical pseudodifferential
operator of order {lean}`m`, and let $`s \le u`. The identification of the determinant line of
{lean}`D` on smooth sections with that of its real realization at the order {lean}`s`
({name}`TauCeti.IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv`) is the
identification at the order {lean}`u`, followed by the identification of the regularity square
formed by the real realizations at the orders {lean}`u` and {lean}`s` and the inclusions
$`H^u \subseteq H^s`, $`H^{u - m} \subseteq H^{s - m}`
({name}`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity`): the composite square is the
regularity square of the order {lean}`s`
({name}`ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_trans`). -/
theorem IsSectionClassicalElliptic.sectionChartRealSobolevDetLineEquiv_eq_trans
    (hD : complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators m)
    (hDe : IsSectionClassicalElliptic m (complexifyLinearMap D))
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {s u : ℝ} (hsu : s ≤ u) :
    hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ hχφ
        s =
      (hDe.sectionChartRealSobolevDetLineEquiv he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ hφ
          hχφ u).trans
        ((isFredholm_sectionChartRealSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' hb hb'
          (complexifyLinearMap_conjEquiv D)
          (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hD hψ hρψ
            (le_refl (s - m)))
          (hDe.isFredholm_sectionChartSobolevExtension hD hψ hρψ hφ hχφ
            s)).detLineEquivOfRegularity
          (i := (sectionChartRealSobolevInclusion he ψ t ρ hρ b hb hsu).toLinearMap)
          (j := (sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb'
            (by linarith : s - m ≤ u - m)).toLinearMap)
          (sectionChartRealSobolevExtension_sectionChartRealSobolevInclusion he ψ t ρ hρ b hb he' φ
            t' χ hχ b' hb' hD hψ hρψ hsu (by linarith) le_rfl le_rfl)
          (sectionChartRealSobolevInclusion_injective he ψ t ρ hρ b hb hsu)
          (sectionChartRealSobolevInclusion_injective he' φ t' χ hχ b' hb' _)
          (denseRange_sectionChartRealSobolevInclusion he' φ t' χ hχ b' hb' _)
          (hDe.exists_sectionChartRealSobolevInclusion_eq he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD
            hψ hρψ hφ hχφ hsu)) := by
  rw [hDe.sectionChartRealSobolevDetLineEquiv_def he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ
      hφ hχφ s,
    hDe.sectionChartRealSobolevDetLineEquiv_def he ψ t ρ hρ b hb he' φ t' χ hχ b' hb' hD hψ hρψ
      hφ hχφ u]
  exact Eq.symm <| ContinuousLinearMap.IsFredholm.detLineEquivOfRegularity_trans
    (hii := sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he ψ t ρ hρ b hb hsu)
    (hjj := sectionChartRealSobolevInclusion_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' _)
    (hjd'' := denseRange_toSectionChartRealSobolevSpace he' φ t' χ hχ b' hb' (s - m)) ..

end Realization

end TauCeti
