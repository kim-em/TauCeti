/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalRegularity.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SobolevWaveFrontSet
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth bundle maps do not enlarge wave front sets

Let $`\phi x : V_1 x \to V_2 x` be a smooth family of fibrewise linear maps between smooth real
vector bundles over a manifold without boundary modelled on a finite-dimensional real inner product
space, acting on bundle tests ({name}`TauCeti.BundleTest.mapCLM`) as the local operator
{name}`ContMDiffSection.mapLinearMap`. For a real functional $`T` on the bundle tests of $`V_2`, its
transpose $`T \circ \phi` ({name}`TauCeti.BundleTest.localOperatorDualCLM`) on the tests of $`V_1`
satisfies every invariant notion of microlocal regularity wherever $`T` does
({forward}`TauCeti.BundleTest.IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap`), so its wave
front set lies in that of $`T`
({forward}`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap_subset`). In particular
the contraction $`\varphi \mapsto T(\varphi(s))` of $`T` with a smooth section $`s` of $`V_2`
({name}`TauCeti.BundleTest.smulSectionDualCLM`) has wave front set in that of $`T`
({forward}`TauCeti.BundleTest.waveFrontSet_smulSectionDualCLM_subset`). This extends
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.WaveFrontSet")}`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_subset`,
for differential operators on manifolds modelled by $`\mathcal{I}(\mathbb{R}, E)`, to bundle maps on
any boundaryless model. In particular a smooth section $`A` of the hom bundle
$`\operatorname{Hom}(V, W)` acting on distributional sections
({name}`TauCeti.BundleDistribution.mapCLM`) does not enlarge wave front sets:
$`\operatorname{WF}(A T) \subseteq \operatorname{WF}(T)`
({forward}`TauCeti.BundleDistribution.waveFrontSet_mapCLM_subset`). This is the smooth
multiplication of Hörmander I, §8.1, for bundle maps; multiplication by smooth functions is
{name}`TauCeti.BundleTest.waveFrontSet_smulLeftDualCLM_subset`. The same holds for the $`H^s` wave
front set and the singular support
({forward}`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap_subset`,
{forward}`TauCeti.BundleTest.singularSupport_localOperatorDualCLM_mapLinearMap_subset`).

If $`\phi` has a smooth fibrewise right inverse $`\psi`, for instance if $`\phi` is a smooth bundle
isomorphism, then $`T = (T \circ \phi) \circ \psi`, so the transpose changes no invariant notion of
microlocal regularity
({forward}`TauCeti.BundleTest.isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff`), and
$`T \circ \phi` has the same wave front set, $`H^s` wave front set and singular support as $`T`
({forward}`TauCeti.BundleTest.waveFrontSet_localOperatorDualCLM_mapLinearMap`,
{forward}`TauCeti.BundleTest.sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap`,
{forward}`TauCeti.BundleTest.singularSupport_localOperatorDualCLM_mapLinearMap`).

## The argument

In a chart $`c` with smooth inverse and frames $`t_1` of $`V_1`, $`t_2` of $`V_2` over its source,
the bundle map reads as the smooth family of linear maps
$`G(z) = t_2 \circ \phi(c^{-1}(z)) \circ t_1^{-1}` of the model fibres on the chart target. So
$`\phi` sends the chart extension of $`\varphi \cdot v` to the chart extension of
$`\sum_k g_k(\varphi) \cdot b_k`, for a basis $`(b_k)` of the model fibre of $`V_2` and the
coordinates $`g_k` of $`z \mapsto G z v` ({name}`Bundle.Trivialization.mapCLM_chartTestCLM`). Near a
point of the chart target, with the $`g_k` extended smoothly, the component of $`T \circ \phi` along
$`v` is therefore $`\sum_k g_k S_k` for the components $`S_k` of $`T` along the $`b_k`
({name}`TauCeti.BundleTest.exists_chart_restrictCLM_chartComponent_localOperatorDualCLM_mapLinearMap`,
shared with the local regularity version
{name}`TauCeti.BundleTest.IsLocallyAt.localOperatorDualCLM_mapLinearMap`), and invariant notions of
microlocal regularity are preserved by smooth multiples and finite sums.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §8.1 (smooth multiplication does not enlarge wave front sets) and §8.2 (wave
  front sets of distributional sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace Distribution
open scoped ContDiff Manifold Topology CompactConvergenceCLM Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {ϕ : ∀ x, V₁ x →ₗ[ℝ] V₂ x}
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
    (fun p : TotalSpace F₁ V₁ ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F₂ V₂)))

namespace TauCeti.BundleTest

open Bundle.Trivialization

variable {P : (Ω : Opens E) → 𝓓'(Ω, ℂ) → E → E → Prop} {T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ}
  {x : M} {ξ : TangentSpace I x →L[ℝ] ℝ}

include hϕ in
/-- For an invariant notion of microlocal regularity {lean}`P`, if a functional {lean}`T` on the
bundle tests of {lean}`V₂` satisfies {lean}`P` at a covector, so does its transpose $`T \circ \phi`
by a smooth bundle map {lean}`ϕ`. -/
theorem IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap
    (hP : IsInvariantMicrolocalRegularity P) (h : IsMicrolocallyAt P T x ξ) :
    IsMicrolocallyAt P (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ := by
  obtain ⟨c, hc, hcs, hct₁, hct₂, hx, hcomp⟩ :=
    exists_chart_restrictCLM_chartComponent_localOperatorDualCLM_mapLinearMap hϕ x
  have hT := (isMicrolocallyAt_iff hP T hc hcs hct₂ hx ξ).1 h
  refine (isMicrolocallyAt_iff hP _ hc hcs hct₁ hx ξ).2 fun v ↦ ?_
  obtain ⟨B, g, hg, hyB, hBt, hB⟩ := hcomp v
  rw [← hP.restrictCLM_iff hBt hyB, hB T]
  exact hP.sum hyB fun k _ ↦ hP.smulLeftCLM (hg k) ((hP.restrictCLM_iff hBt hyB _).2 (hT _))

include hϕ in
/-- If a functional {lean}`T` on the bundle tests of {lean}`V₂` is microlocally smooth at a
covector, so is its transpose $`T \circ \phi` by a smooth bundle map {lean}`ϕ`. -/
theorem IsMicrolocallySmoothAt.localOperatorDualCLM_mapLinearMap
    (h : IsMicrolocallySmoothAt T x ξ) :
    IsMicrolocallySmoothAt (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ :=
  isMicrolocallySmoothAt_def.2 <| IsMicrolocallyAt.localOperatorDualCLM_mapLinearMap hϕ
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt (isMicrolocallySmoothAt_def.1 h)

include hϕ in
/-- *Smooth bundle maps do not enlarge wave front sets.* The wave front set of the transpose
$`T \circ \phi` lies in that of {lean}`T`, for a functional {lean}`T` on the bundle tests of
{lean}`V₂` and a smooth bundle map {lean}`ϕ`. -/
theorem waveFrontSet_localOperatorDualCLM_mapLinearMap_subset (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    waveFrontSet I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ⊆ waveFrontSet I T :=
  fun _ hp ↦ mem_waveFrontSet_iff.2 ⟨(mem_waveFrontSet_iff.1 hp).1, fun h ↦
    (mem_waveFrontSet_iff.1 hp).2 (h.localOperatorDualCLM_mapLinearMap hϕ)⟩

/-- *Contractions do not enlarge wave front sets.* The wave front set of the contraction
$`\varphi \mapsto T(\varphi(s))` of a functional {lean}`T` on the bundle tests of {lean}`V₂` with a
smooth section {lean}`s` lies in that of {lean}`T`. -/
theorem waveFrontSet_smulSectionDualCLM_subset (s : Cₛ^∞⟮I; F₂, V₂⟯)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    waveFrontSet I (smulSectionDualCLM s T) ⊆ waveFrontSet I T := by
  rw [smulSectionDualCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_localOperatorDualCLM_mapLinearMap_subset _ T

section

variable [MeasurableSpace E] [BorelSpace E]

include hϕ in
/-- *Smooth bundle maps do not enlarge $`H^s` wave front sets.* The $`H^s` wave front set of the
transpose $`T \circ \phi` lies in that of {lean}`T`, for a functional {lean}`T` on the bundle tests
of {lean}`V₂` and a smooth bundle map {lean}`ϕ`. -/
theorem sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap_subset (s : ℝ)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    sobolevWaveFrontSet I s (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ⊆
        sobolevWaveFrontSet I s T :=
  fun _ hp ↦ mem_sobolevWaveFrontSet_iff.2 ⟨(mem_sobolevWaveFrontSet_iff.1 hp).1, fun h ↦
    (mem_sobolevWaveFrontSet_iff.1 hp).2 (isMicrolocallySobolevAt_def.2 <|
      (isMicrolocallySobolevAt_def.1 h).localOperatorDualCLM_mapLinearMap hϕ
        (isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s))⟩

include hϕ in
/-- *Smooth bundle maps do not enlarge singular supports.* The singular support of the transpose
$`T \circ \phi` lies in that of {lean}`T`, for a functional {lean}`T` on the bundle tests of
{lean}`V₂` and a smooth bundle map {lean}`ϕ`. -/
theorem singularSupport_localOperatorDualCLM_mapLinearMap_subset
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    singularSupport I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ⊆
        singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet]
  exact image_mono (waveFrontSet_localOperatorDualCLM_mapLinearMap_subset hϕ T)

end

/-! ### Bundle maps with a smooth right inverse -/

section RightInverse

variable {ψ : ∀ x, V₂ x →ₗ[ℝ] V₁ x}
  (hψ : ContMDiff (I.prod 𝓘(ℝ, F₂)) (I.prod 𝓘(ℝ, F₁)) ∞
    (fun p : TotalSpace F₂ V₂ ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₁ V₁)))
  (hϕψ : ∀ x v, ϕ x (ψ x v) = v)

include hψ hϕψ in
/-- *Bundle maps with a smooth right inverse preserve microlocal regularity.* If the smooth bundle
map {lean}`ϕ` has a smooth fibrewise right inverse {lean}`ψ`, for instance if {lean}`ϕ` is a smooth
bundle isomorphism, then for every invariant notion of microlocal regularity {lean}`P` the transpose
$`T \circ \phi` satisfies {lean}`P` at a covector exactly when {lean}`T` does. -/
theorem isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff
    (hP : IsInvariantMicrolocalRegularity P) :
    IsMicrolocallyAt P (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ ↔
      IsMicrolocallyAt P T x ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.localOperatorDualCLM_mapLinearMap hϕ hP⟩
  simpa [localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ] using
    h.localOperatorDualCLM_mapLinearMap hψ hP

include hψ hϕψ in
/-- If the smooth bundle map {lean}`ϕ` has a smooth fibrewise right inverse, the transpose
$`T \circ \phi` is microlocally smooth at a covector exactly when {lean}`T` is. -/
theorem isMicrolocallySmoothAt_localOperatorDualCLM_mapLinearMap_iff :
    IsMicrolocallySmoothAt (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) x ξ ↔
      IsMicrolocallySmoothAt T x ξ := by
  simp only [isMicrolocallySmoothAt_def]
  exact isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ
    isInvariantMicrolocalRegularity_isMicrolocallySmoothAt

include hψ hϕψ in
/-- *Bundle maps with a smooth right inverse preserve wave front sets.* If the smooth bundle map
{lean}`ϕ` has a smooth fibrewise right inverse, for instance if {lean}`ϕ` is a smooth bundle
isomorphism, the transpose $`T \circ \phi` of a functional {lean}`T` on the bundle tests of
{lean}`V₂` has the same wave front set as {lean}`T`. -/
theorem waveFrontSet_localOperatorDualCLM_mapLinearMap (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    waveFrontSet I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) = waveFrontSet I T := by
  ext p
  simp only [mem_waveFrontSet_iff,
    isMicrolocallySmoothAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ]

section

variable [MeasurableSpace E] [BorelSpace E]

include hψ hϕψ in
/-- If the smooth bundle map {lean}`ϕ` has a smooth fibrewise right inverse, the transpose
$`T \circ \phi` of a functional {lean}`T` on the bundle tests of {lean}`V₂` has the same $`H^s` wave
front set as {lean}`T`. -/
theorem sobolevWaveFrontSet_localOperatorDualCLM_mapLinearMap (s : ℝ)
    (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    sobolevWaveFrontSet I s (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) =
        sobolevWaveFrontSet I s T := by
  ext p
  simp only [mem_sobolevWaveFrontSet_iff, isMicrolocallySobolevAt_def,
    isMicrolocallyAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ
      (isInvariantMicrolocalRegularity_isMicrolocallySobolevAt s)]

include hψ hϕψ in
/-- If the smooth bundle map {lean}`ϕ` has a smooth fibrewise right inverse, the transpose
$`T \circ \phi` of a functional {lean}`T` on the bundle tests of {lean}`V₂` has the same singular
support as {lean}`T`. -/
theorem singularSupport_localOperatorDualCLM_mapLinearMap (T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ) :
    singularSupport I (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
      ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) =
        singularSupport I T := by
  rw [← proj_image_waveFrontSet, ← proj_image_waveFrontSet,
    waveFrontSet_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ]

end

end RightInverse

end TauCeti.BundleTest

namespace TauCeti.BundleDistribution

open BundleTest

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {A : ∀ x, V₁ x →L[ℝ] W x}
  (hA : ContMDiff I (I.prod 𝓘(ℝ, F₁ →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F₁ →L[ℝ] G) (E := fun x ↦ V₁ x →L[ℝ] W x) x (A x)))

/-- *Smooth bundle maps do not enlarge wave front sets* of distributional sections: for a smooth
section {lean}`A` of the hom bundle $`\operatorname{Hom}(V_1, W)` and a distributional section
{lean}`T` of {lean}`V₁`, $`\operatorname{WF}(A T) \subseteq \operatorname{WF}(T)`. -/
theorem waveFrontSet_mapCLM_subset (T : BundleDistribution I M F₁ V₁) :
    waveFrontSet I (mapCLM hA T) ⊆ waveFrontSet I T := by
  rw [mapCLM_eq_localOperatorDualCLM]
  exact waveFrontSet_localOperatorDualCLM_mapLinearMap_subset _ T

end TauCeti.BundleDistribution
