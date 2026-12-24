/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.LinearAlgebra.Complex.Complexification.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of a complexified vector bundle in the complexified frames

The sections of the complexification $`\mathbb{C} \otimes V` of a real vector bundle $`V` are read
in a chart $`e` in two ways: through a real frame $`t` along a basis $`b` of the model fibre $`F`,
with real and imaginary parts
({name}`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`,
{name}`OpenPartialHomeomorph.sectionComplexCutoffPullback`), and through the complexified frame
$`t_{\mathbb{C}}` along the complexified basis $`b_{\mathbb{C}}` of $`F_{\mathbb{C}}`
({name}`Module.Basis.complexification`), as for any complex bundle. The coordinates of $`x + i y`
along $`b_{\mathbb{C}}` are $`b\cdot(x) + i(b)\cdot(y)`, so the two readings agree.

## Main results

* {forward}`OpenPartialHomeomorph.cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification`: the
  reading through $`\psi_0` of the cut-off coefficient $`\rho(b_k)\cdot(t_{\mathbb{C}}(u))` is the
  $`k`-th component of the reading of $`u` in $`\mathbb{C}^{\iota}` when $`\rho = 1` where it is
  read.
* {forward}`OpenPartialHomeomorph.sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection`:
  the pullback of $`h : \mathbb{R}^n \to \mathbb{C}^{\iota}` through $`\theta` is the combination of
  the cut-off frame sections $`\rho t_{\mathbb{C}}^{-1} b_l` with the coefficients $`\theta h_l`
  when $`\rho = 1` on $`e^{-1}(\operatorname{supp}(\theta))`.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.complexification.baseSet)

omit [T2Space M] in
/-- *Readings of frame coefficients.* If $`\rho = 1` on $`e^{-1}(\operatorname{supp}(\psi_0))`, the
reading through {lean}`ψ₀` of the cut-off coefficient $`\rho(b_k)\cdot(t_{\mathbb{C}}(u))` of a
section {lean}`u` of $`\mathbb{C} \otimes V` along the complexified basis is the {lean}`k`-th
component of the reading $`\psi_0 \cdot t(u \circ e^{-1})` of {lean}`u` in $`\mathbb{C}^{\iota}`. -/
theorem cutoffPushforwardSchwartz_cutoffFrameCoeff_complexification
    (ψ₀ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hρψ₀ : ∀ y ∈ tsupport ψ₀, ρ (e.symm y) = 1)
    (u : Γℂ) (k : ι) :
    e.cutoffPushforwardSchwartz he ψ₀ (t.complexification.cutoffFrameCoeff ρ hρ
        (b.complexification.coord k).toContinuousLinearMap u) =
      (e.sectionComplexCutoffPushforwardSchwartz he t ht b ψ₀ u).postcompCLM
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) k) := by
  ext y
  simp only [cutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameCoeff_apply,
    SchwartzMap.postcompCLM_apply, ContinuousLinearMap.proj_apply,
    sectionComplexCutoffPushforwardSchwartz_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.complexification_coord_apply]
  by_cases hψ : ψ₀ y = 0
  · simp [hψ]
  have hy : e.symm y ∈ t.baseSet := ht (e.map_target (ψ₀.tsupport_subset (subset_tsupport _ hψ)))
  rw [hρψ₀ y (subset_tsupport _ hψ), t.re_continuousLinearMapAt_complexification hy,
    t.im_continuousLinearMapAt_complexification hy]
  simp only [Complex.real_smul, Complex.ofReal_one, one_mul, Complex.ofReal_mul]
  ring

omit [FiniteDimensional ℝ F] in
/-- *Frame sections of $`\mathbb{C} \otimes V`.* If $`\rho = 1` on
$`e^{-1}(\operatorname{supp}(\theta))`, the pullback through {lean}`θ` of a smooth function
$`h : \mathbb{R}^n \to \mathbb{C}^{\iota}` is, at a point {lean}`x` of the chart source, the
combination $`\sum_l \theta(e(x))\, h_l(e(x))\, \rho(x)\, t_{\mathbb{C}}^{-1} b_l` of the cut-off
frame sections along the complexified basis. -/
theorem sectionComplexCutoffPullback_apply_eq_sum_smul_cutoffFrameSection
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hρθ : ∀ y ∈ tsupport θ, ρ (e.symm y) = 1)
    (h : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ι → ℂ), ι → ℂ⟯) {x : M}
    (hx : x ∈ e.source) :
    e.sectionComplexCutoffPullback he t ht b θ h x =
      ∑ l, ((θ (e x) : ℂ) * h (e x) l) •
        t.complexification.cutoffFrameSection ρ hρ (b.complexification l) x := by
  have hxt : x ∈ t.baseSet := ht hx
  have hxt' : x ∈ t.complexification.baseSet := by simpa using hxt
  by_cases hθ : θ (e x) = 0
  · have h0 : e.sectionComplexCutoffPullback he t ht b θ h x = 0 := by
      refine complexification_ext ?_ ?_
      · rw [realPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx]
        rw [hθ]
        simp
      · rw [imaginaryPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx, hθ]
        simp
    simp [h0, hθ]
  have hρx : ρ x = 1 := by simpa [e.left_inv hx] using hρθ (e x) (subset_tsupport _ hθ)
  refine (t.complexification.continuousLinearEquivAt ℂ x hxt').injective ?_
  simp only [Trivialization.coe_continuousLinearEquivAt_eq, map_sum, map_smul,
    Trivialization.cutoffFrameSection_apply_eq_symmL _ _ _ _ hxt',
    Trivialization.continuousLinearMapAt_symmL _ hxt', hρx, Complex.ofReal_one, one_smul,
    Module.Basis.complexification_apply]
  ext
  · rw [t.re_continuousLinearMapAt_complexification hxt,
      realPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx,
      Trivialization.continuousLinearMapAt_symmL t hxt]
    rw [← Complexification.reLm_apply, map_sum]
    simp [Complexification.smul_re]
  · rw [t.im_continuousLinearMapAt_complexification hxt,
      imaginaryPart_sectionComplexCutoffPullback_apply_of_mem he t ht b θ h hx,
      Trivialization.continuousLinearMapAt_symmL t hxt]
    rw [← Complexification.imLm_apply, map_sum]
    simp [Complexification.smul_im]

end OpenPartialHomeomorph
