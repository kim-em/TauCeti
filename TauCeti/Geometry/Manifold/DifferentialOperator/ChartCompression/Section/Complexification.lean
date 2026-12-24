/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.CompLeftLinearMap
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of a complexified vector bundle, read in a chart and a frame

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, $`e` a chart of its maximal smooth atlas, $`V` a
smooth real vector bundle over $`M` with a frame (trivialization) $`t` over the chart source, and
$`b` a basis of the model fibre. This file reads the smooth sections of the complexification
$`\mathbb{C} \otimes V` in the chart and the frame as functions on $`\mathbb{R}^n` with values in
$`\mathbb{C}^{\iota}`, and pulls such functions back to sections of $`\mathbb{C} \otimes V`: the
bundle forms of
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz")}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`
and {name}`OpenPartialHomeomorph.complexCutoffPullback`, built from the real
{name}`OpenPartialHomeomorph.sectionCutoffPullback` and
{name}`OpenPartialHomeomorph.sectionCutoffPushforward`.

* A smooth function $`h : \mathbb{R}^n \to \mathbb{C}^{\iota}` and a real-linear functional
  $`\mathcal{l}` on $`\mathbb{C}`, such as the real or the imaginary part, give the real section of
  $`V` with frame coefficients $`\theta(e x) \mathcal{l}(h(e x))` along $`b` on the chart source,
  extended by zero ({forward}`OpenPartialHomeomorph.sectionFrameCutoffPullback`). A real section
  vanishing off $`e^{-1}(\operatorname{supp}(\psi))` and with these coefficients on
  $`e^{-1}(\operatorname{supp}(\psi))`, where $`\theta = 1`, is this section
  ({forward}`OpenPartialHomeomorph.eq_sectionFrameCutoffPullback`).
* The pullback of $`h` through $`\theta` is the section of $`\mathbb{C} \otimes V` whose real and
  imaginary parts have the frame coefficients $`\theta \operatorname{Re} h` and
  $`\theta \operatorname{Im} h` ({forward}`OpenPartialHomeomorph.sectionComplexCutoffPullback`).
* The reading of a section $`u` of $`\mathbb{C} \otimes V` through a cutoff $`\varphi` is the
  Schwartz function $`\varphi \cdot t(u \circ e^{-1})` with values in $`\mathbb{C}^{\iota}` whose
  components are the frame coefficients of the real and imaginary parts of $`u`
  ({forward}`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`). Pulling it back
  through $`\theta`, with $`\theta = 1` on the support of $`\varphi`, gives $`(\varphi \circ e) u`
  by
  {forward}`OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply`,
  so over a finite atlas whose cutoffs $`\varphi_i \circ e_i` add up to $`1` the readings of $`u`,
  pulled back and summed, give back $`u`
  ({forward}`TauCeti.sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz`).

## Main definitions

* {forward}`OpenPartialHomeomorph.sectionFrameCutoffPullback`: a function with values in
  $`\mathbb{C}^{\iota}` on a chart, composed with a real functional on $`\mathbb{C}`, pulled back to
  a real section of $`V`.
* {forward}`OpenPartialHomeomorph.sectionComplexCutoffPullback`: a function with values in
  $`\mathbb{C}^{\iota}` on a chart pulled back to a section of $`\mathbb{C} \otimes V`.
* {forward}`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`: a section of
  $`\mathbb{C} \otimes V` read in a chart and a frame, as a Schwartz function with values in
  $`\mathbb{C}^{\iota}`.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)

/-- The smooth functions on `ℝⁿ` with values in `ℂ^ι`. -/
local notation "𝒞ℂ" =>
  C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; 𝓘(ℝ, ι → ℂ), ι → ℂ⟯

namespace OpenPartialHomeomorph

/-! ### Real sections with given frame coefficients in a chart -/

omit [FiniteDimensional ℝ F] in
/-- At a point of the chart source, the real section with frame coefficients $`\theta g_j` along
{lean}`b` reads in the frame as $`\theta(e(x)) \cdot \sum_j g_j(e(x)) \cdot b_j`. -/
private theorem continuousLinearMapAt_sum_sectionCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    {x : M} (hx : x ∈ e.source) :
    t.continuousLinearMapAt ℝ x ((∑ j, e.sectionCutoffPullback he t ht θ (b j) (g j)) x) =
      ∑ j, (θ (e x) * g j (e x)) • b j := by
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply, map_sum,
    e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx,
    t.continuousLinearMapAt_symmL (ht hx)]

omit [FiniteDimensional ℝ F] in
/-- At a point of the chart source, the coefficient along {lean}`b i` of the real section with frame
coefficients $`\theta g_j` along {lean}`b` is $`\theta(e x) g_i(e x)`. -/
private theorem repr_continuousLinearMapAt_sum_sectionCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    {x : M} (hx : x ∈ e.source) (i : ι) :
    b.repr (t.continuousLinearMapAt ℝ x ((∑ j, e.sectionCutoffPullback he t ht θ (b j) (g j)) x))
      i =
      θ (e x) * g i (e x) := by
  rw [continuousLinearMapAt_sum_sectionCutoffPullback he t ht b θ g hx, b.repr_sum_self]

omit [FiniteDimensional ℝ F] in
/-- Off the compact set $`e^{-1}(\operatorname{supp}(\psi))`, the real section with frame
coefficients $`\theta g_j` vanishes near every point, if every $`g_j` vanishes off the support of
{lean}`ψ`. -/
private theorem eventually_sum_sectionCutoffPullback_eq_zero
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {g : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯}
    (hg : ∀ j, ∀ y ∉ tsupport ψ, g j y = 0) {x : M} (hx : x ∉ e.symm '' tsupport ψ) :
    ∀ᶠ x' in 𝓝 x, (∑ j, e.sectionCutoffPullback he t ht θ (b j) (g j)) x' = 0 := by
  have hK : IsClosed (e.symm '' tsupport ψ) :=
    (ψ.hasCompactSupport.isCompact.image_of_continuousOn
      (e.continuousOn_symm.mono ψ.tsupport_subset)).isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with x' hx'
  by_cases hx's : x' ∈ e.source
  · have hy : e x' ∉ tsupport ψ := fun hy ↦ hx' ⟨e x', hy, e.left_inv hx's⟩
    simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx's,
      hg _ _ hy]
  · simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_notMem he t ht _ _ _ hx's]

include he ht in
/-- *Real sections with frame coefficients given on a chart.* For a cutoff {lean}`θ` with compact
support in the target of the chart {lean}`e`, a frame {lean}`t` of {lean}`V` over the chart source,
a basis {lean}`b` of the model fibre and a real-linear functional {lean}`ℓ` on $`\mathbb{C}` such as
the real or the imaginary part, the real section of {lean}`V` with frame coefficients
$`\theta(e x) \mathcal{l}(h(e x))` along {lean}`b` on the chart source, vanishing elsewhere, as a
real-linear map in the smooth function $`h : \mathbb{R}^n \to \mathbb{C}^{\iota}`. -/
def sectionFrameCutoffPullback (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (ℓ : ℂ →L[ℝ] ℝ) : 𝒞ℂ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ :=
  ∑ j, e.sectionCutoffPullback he t ht θ (b j) ∘ₗ
    ContMDiffMap.compLeftLinearMap 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
      (ℓ ∘L ContinuousLinearMap.proj j)

omit [FiniteDimensional ℝ F] in
/-- {lean}`e.sectionFrameCutoffPullback he t ht b θ ℓ h` is the sum over $`j` of the real sections
with frame coefficients $`\theta \mathcal{l}(h_j)` along $`b_j`. -/
theorem sectionFrameCutoffPullback_apply
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (h : 𝒞ℂ) :
    e.sectionFrameCutoffPullback he t ht b θ ℓ h =
      ∑ j, e.sectionCutoffPullback he t ht θ (b j)
        (ContMDiffMap.compLeftLinearMap 𝓘(ℝ, CoordinateSpace n) (CoordinateSpace n)
          (ℓ ∘L ContinuousLinearMap.proj j) h) := by
  simp [OpenPartialHomeomorph.sectionFrameCutoffPullback]

omit [FiniteDimensional ℝ F] in
/-- At a point of the chart source, the coefficient along {lean}`b i` of
{lean}`e.sectionFrameCutoffPullback he t ht b θ ℓ h` is $`\theta(e x) \mathcal{l}(h(e x)_i)`. -/
theorem repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (h : 𝒞ℂ) {x : M} (hx : x ∈ e.source)
    (i : ι) :
    b.repr (t.continuousLinearMapAt ℝ x (e.sectionFrameCutoffPullback he t ht b θ ℓ h x)) i =
      θ (e x) * ℓ (h (e x) i) := by
  rw [OpenPartialHomeomorph.sectionFrameCutoffPullback_apply,
    repr_continuousLinearMapAt_sum_sectionCutoffPullback he t ht b θ _ hx,
    ContMDiffMap.compLeftLinearMap_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]

omit [FiniteDimensional ℝ F] in
/-- Off the chart source, {lean}`e.sectionFrameCutoffPullback he t ht b θ ℓ h` vanishes. -/
theorem sectionFrameCutoffPullback_apply_of_notMem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ) (h : 𝒞ℂ) {x : M} (hx : x ∉ e.source) :
    e.sectionFrameCutoffPullback he t ht b θ ℓ h x = 0 := by
  simp [OpenPartialHomeomorph.sectionFrameCutoffPullback_apply, ContMDiffSection.coe_sum,
    e.sectionCutoffPullback_apply_of_notMem he t ht _ _ _ hx]

omit [FiniteDimensional ℝ F] in
/-- Off the compact set $`e^{-1}(\operatorname{supp}(\psi))`,
{lean}`e.sectionFrameCutoffPullback he t ht b θ ℓ h` vanishes near every point, if {lean}`h`
vanishes off the support of {lean}`ψ`. -/
theorem eventually_sectionFrameCutoffPullback_apply_eq_zero
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ℓ : ℂ →L[ℝ] ℝ)
    {h : 𝒞ℂ} (hh : ∀ y ∉ tsupport ψ, h y = 0) {x : M} (hx : x ∉ e.symm '' tsupport ψ) :
    ∀ᶠ x' in 𝓝 x, e.sectionFrameCutoffPullback he t ht b θ ℓ h x' = 0 := by
  rw [OpenPartialHomeomorph.sectionFrameCutoffPullback_apply]
  exact eventually_sum_sectionCutoffPullback_eq_zero he t ht b θ
    (fun j y hy ↦ by simp [hh y hy]) hx

omit [FiniteDimensional ℝ F] in
/-- *Real sections determined by their coefficients on $`e^{-1}(\operatorname{supp}(\psi))`.* If
$`\theta = 1` on the support of {lean}`ψ` and {lean}`h` vanishes at the points of the chart source
off $`e^{-1}(\operatorname{supp}(\psi))`, then a real section of {lean}`V` vanishing off
$`e^{-1}(\operatorname{supp}(\psi))`, with coefficients $`\mathcal{l}(h(y)_i)` along $`b_i` at
$`e^{-1} y` for $`y \in \operatorname{supp}(\psi)`, is
{lean}`e.sectionFrameCutoffPullback he t ht b θ ℓ h`. -/
theorem eq_sectionFrameCutoffPullback
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ x ∈ tsupport ψ, θ x = 1) (ℓ : ℂ →L[ℝ] ℝ)
    {h : 𝒞ℂ} {S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    (hS : ∀ y ∈ tsupport ψ, ∀ i,
      b.repr (t.continuousLinearMapAt ℝ (e.symm y) (S (e.symm y))) i = ℓ (h y i))
    (hS0 : ∀ x ∉ e.symm '' tsupport ψ, S x = 0)
    (hh : ∀ x ∈ e.source, x ∉ e.symm '' tsupport ψ → h (e x) = 0) :
    S = e.sectionFrameCutoffPullback he t ht b θ ℓ h := by
  ext x
  by_cases hxK : x ∈ e.symm '' tsupport ψ
  · obtain ⟨y, hy, rfl⟩ := hxK
    have hx : e.symm y ∈ e.source := e.map_target (ψ.tsupport_subset hy)
    refine (t.continuousLinearEquivAt ℝ _ (ht hx)).injective (b.ext_elem fun i ↦ ?_)
    rw [t.coe_continuousLinearEquivAt_eq, hS y hy i,
      OpenPartialHomeomorph.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b
        θ ℓ h hx,
      e.right_inv (ψ.tsupport_subset hy), hθψ y hy, one_mul]
  · rw [hS0 x hxK]
    by_cases hx : x ∈ e.source
    · refine (t.continuousLinearEquivAt ℝ _ (ht hx)).injective (b.ext_elem fun i ↦ ?_)
      rw [t.coe_continuousLinearEquivAt_eq,
        OpenPartialHomeomorph.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b
          θ ℓ h hx, hh x hx hxK]
      simp
    · exact (OpenPartialHomeomorph.sectionFrameCutoffPullback_apply_of_notMem he t ht b θ ℓ h
        hx).symm

end OpenPartialHomeomorph

/-! ### Pulling functions on a chart back to sections of $`\mathbb{C} \otimes V` -/

section Complexification

open scoped TensorProduct

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)]
  [∀ x, IsComplexificationTopology (V x)]

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

namespace OpenPartialHomeomorph

include he ht in
/-- *Pulling a function on a chart back to a section of $`\mathbb{C} \otimes V`.* For a cutoff
{lean}`θ` with compact support in the target of the chart {lean}`e`, a frame {lean}`t` of {lean}`V`
over the chart source and a basis {lean}`b` of the model fibre, the smooth section of the
complexification $`\mathbb{C} \otimes V` whose real and imaginary parts have the coefficients
$`\theta(e x) \operatorname{Re} h(e x)` and $`\theta(e x) \operatorname{Im} h(e x)` in the frame
along {lean}`b`, on the chart source, and which vanishes elsewhere, as a real-linear map in the
smooth function $`h : \mathbb{R}^n \to \mathbb{C}^{\iota}`. It is the bundle form of
{name}`OpenPartialHomeomorph.complexCutoffPullback`. -/
def sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : 𝒞ℂ →ₗ[ℝ] Γℂ :=
  ContMDiffSection.oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V ∘ₗ
      e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM +
    ContMDiffSection.ITmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V ∘ₗ
      e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM

omit [FiniteDimensional ℝ F] in
/-- The pullback of {lean}`h` is $`1 \otimes S_{\mathrm{re}} + i \otimes S_{\mathrm{im}}`, with
$`S_{\mathrm{re}}` and $`S_{\mathrm{im}}` the real sections with frame coefficients
$`\theta \operatorname{Re} h` and $`\theta \operatorname{Im} h`. -/
theorem sectionComplexCutoffPullback_apply
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) :
    e.sectionComplexCutoffPullback he t ht b θ h =
      ContMDiffSection.oneTmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h) +
        ContMDiffSection.ITmulLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
          (e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h) :=
  (rfl)

omit [FiniteDimensional ℝ F] in
/-- The real part of the pullback of {lean}`h` is the real section with frame coefficients
$`\theta \operatorname{Re} h`. -/
@[simp]
theorem realPartLinearMap_sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) :
    ContMDiffSection.realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
        (e.sectionComplexCutoffPullback he t ht b θ h) =
      e.sectionFrameCutoffPullback he t ht b θ Complex.reCLM h := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply]

omit [FiniteDimensional ℝ F] in
/-- The imaginary part of the pullback of {lean}`h` is the real section with frame coefficients
$`\theta \operatorname{Im} h`. -/
@[simp]
theorem imaginaryPartLinearMap_sectionComplexCutoffPullback
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) :
    ContMDiffSection.imaginaryPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V
        (e.sectionComplexCutoffPullback he t ht b θ h) =
      e.sectionFrameCutoffPullback he t ht b θ Complex.imCLM h := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply]

omit [FiniteDimensional ℝ F] in
/-- On the chart source, the real part of the pullback of {lean}`h` through {lean}`θ` has the frame
coefficients $`\theta(e x) \operatorname{Re} h(e x)` along {lean}`b`. -/
theorem realPart_sectionComplexCutoffPullback_apply_of_mem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) {x : M} (hx : x ∈ e.source) :
    realPart (V x) (e.sectionComplexCutoffPullback he t ht b θ h x) =
      t.symmL ℝ x (∑ j, (θ (e x) * (h (e x) j).re) • b j) := by
  rw [← ContMDiffSection.realPartLinearMap_apply, realPartLinearMap_sectionComplexCutoffPullback,
    OpenPartialHomeomorph.sectionFrameCutoffPullback_apply]
  simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx]

omit [FiniteDimensional ℝ F] in
/-- On the chart source, the imaginary part of the pullback of {lean}`h` through {lean}`θ` has the
frame coefficients $`\theta(e x) \operatorname{Im} h(e x)` along {lean}`b`. -/
theorem imaginaryPart_sectionComplexCutoffPullback_apply_of_mem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) {x : M} (hx : x ∈ e.source) :
    imaginaryPart (V x) (e.sectionComplexCutoffPullback he t ht b θ h x) =
      t.symmL ℝ x (∑ j, (θ (e x) * (h (e x) j).im) • b j) := by
  rw [← ContMDiffSection.imaginaryPartLinearMap_apply,
    imaginaryPartLinearMap_sectionComplexCutoffPullback,
    OpenPartialHomeomorph.sectionFrameCutoffPullback_apply]
  simp [ContMDiffSection.coe_sum, e.sectionCutoffPullback_apply_of_mem he t ht _ _ _ hx]

omit [FiniteDimensional ℝ F] in
/-- Off the chart source, the pullback of {lean}`h` through {lean}`θ` vanishes. -/
theorem sectionComplexCutoffPullback_apply_of_notMem
    (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (h : 𝒞ℂ) {x : M} (hx : x ∉ e.source) :
    e.sectionComplexCutoffPullback he t ht b θ h x = 0 := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply,
    OpenPartialHomeomorph.sectionFrameCutoffPullback_apply_of_notMem he t ht b θ _ h hx]

include he ht in
/-- *Reading a section of $`\mathbb{C} \otimes V` in a chart and a frame.* For a cutoff {lean}`φ`
with compact support in the target of the chart {lean}`e`, a frame {lean}`t` of {lean}`V` over the
chart source and a basis {lean}`b` of the model fibre, the Schwartz function on $`\mathbb{R}^n` with
values in $`\mathbb{C}^{\iota}` whose $`j`-th component at $`y` is
$`\varphi(y) \left(b_j^*(t(\operatorname{Re}(u(e^{-1}(y))))) + i\, b_j^*(t(\operatorname{Im}(u(e^{-1}(y)))))\right)`,
as a real-linear map in the section $`u` of $`\mathbb{C} \otimes V`. It is the bundle form of
{name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz")}`OpenPartialHomeomorph.cutoffPushforwardSchwartz`.
-/
def sectionComplexCutoffPushforwardSchwartz
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : Γℂ →ₗ[ℝ] 𝓢(CoordinateSpace n, ι → ℂ) where
  toFun u := HasCompactSupport.toSchwartzMap
    (f := fun y j ↦
      (e.sectionCutoffPushforward he t ht φ (LinearMap.toContinuousLinearMap (b.coord j))
        (ContMDiffSection.realPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V u) y : ℂ) +
      Complex.I *
        (e.sectionCutoffPushforward he t ht φ (LinearMap.toContinuousLinearMap (b.coord j))
          (ContMDiffSection.imaginaryPartLinearMap 𝓘(ℝ, CoordinateSpace n) F ∞ V u) y : ℂ))
    (φ.hasCompactSupport.mono' fun y hy ↦ subset_tsupport _ fun hφ ↦
      hy (funext fun j ↦ by simp [hφ]))
    (contDiff_pi.2 fun j ↦
      (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 (ContMDiffMap.contMDiff _))).add
        (contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 (ContMDiffMap.contMDiff _)))))
  map_add' u v := by
    ext y j
    simp only [HasCompactSupport.toSchwartzMap_toFun, map_add, ContMDiffMap.coe_add, Pi.add_apply,
      Complex.ofReal_add, add_apply]
    ring
  map_smul' c u := by
    ext y j
    simp only [HasCompactSupport.toSchwartzMap_toFun, map_smul, ContMDiffMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_apply, RingHom.id_apply,
      Complex.real_smul]
    ring

omit [T2Space M] in
@[simp]
theorem sectionComplexCutoffPushforwardSchwartz_apply
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (u : Γℂ) (y : CoordinateSpace n) (j : ι) :
    e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u y j =
      ((φ y * b.coord j (t.continuousLinearMapAt ℝ (e.symm y)
          (realPart (V (e.symm y)) (u (e.symm y)))) : ℝ) : ℂ) +
        Complex.I * ((φ y * b.coord j (t.continuousLinearMapAt ℝ (e.symm y)
          (imaginaryPart (V (e.symm y)) (u (e.symm y)))) : ℝ) : ℂ) := by
  simp [OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz]

/-- *Pulling back the reading of a section.* If $`\theta = 1` on the support of {lean}`φ`, pulling
back through {lean}`θ` the reading $`\varphi \cdot t(u \circ e^{-1})` of a section {lean}`u` of
$`\mathbb{C} \otimes V` in the chart and the frame gives $`(\varphi \circ e) u`, where
$`\varphi \circ e` is extended by $`0` off the chart source. -/
theorem sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply
    {φ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθφ : ∀ x ∈ tsupport φ, θ x = 1) (u : Γℂ) (x : M) :
    e.sectionComplexCutoffPullback he t ht b θ
        (ContMDiffMap.ofContDiff (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u)
          ((e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u).smooth ⊤)) x =
      e.cutoffPullback he φ 1 x • u x := by
  by_cases hx : x ∉ e.source
  · simp [OpenPartialHomeomorph.sectionComplexCutoffPullback_apply_of_notMem he t ht b θ _ hx,
      e.cutoffPullback_apply_of_notMem he _ _ hx]
  rw [not_not] at hx
  have hθ : θ (e x) * φ (e x) = φ (e x) := by
    by_cases hφ : φ (e x) = 0
    · simp [hφ]
    · rw [hθφ _ (subset_tsupport _ hφ), one_mul]
  -- The real and the imaginary parts have the same frame coefficients.
  refine complexification_ext ?_ ?_ <;>
    [rw [← ContMDiffSection.realPartLinearMap_apply,
      realPartLinearMap_sectionComplexCutoffPullback, map_smul];
    rw [← ContMDiffSection.imaginaryPartLinearMap_apply,
      imaginaryPartLinearMap_sectionComplexCutoffPullback, map_smul]] <;>
  · refine (t.continuousLinearEquivAt ℝ _ (ht hx)).injective (b.ext_elem fun i ↦ ?_)
    rw [t.coe_continuousLinearEquivAt_eq,
      OpenPartialHomeomorph.repr_continuousLinearMapAt_sectionFrameCutoffPullback_apply he t ht b
        θ _ _ hx]
    simp only [ContMDiffMap.coe_ofContDiff,
      OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz_apply]
    rw [e.left_inv hx]
    simp [e.cutoffPullback_apply_of_mem he _ _ hx, ← mul_assoc, hθ, Module.Basis.coord_apply]

end OpenPartialHomeomorph

namespace TauCeti

/-- *The readings of a section, pulled back and summed over a partition.* Let $`\varphi_i` be
cutoffs in charts $`e_i`, over whose sources {lean}`V` has frames $`t_i`, such that the readings
$`\varphi_i \circ e_i` on {lean}`M` add up to $`1`, and $`\theta_i = 1` on the support of
$`\varphi_i`. Then pulling back through $`\theta_i` the readings
$`\varphi_i \cdot t_i(u \circ e_i^{-1})` of a section {lean}`u` of $`\mathbb{C} \otimes V` and
summing over $`i` gives back {lean}`u`. -/
theorem sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz {κ : Type*}
    [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : κ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
    (ht : ∀ i, (e i).source ⊆ (t i).baseSet) {φ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hθφ : ∀ i, ∀ x ∈ tsupport (φ i), θ i x = 1) (u : Γℂ) :
    ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
        (ContMDiffMap.ofContDiff ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i)
          b (φ i) u) (((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i)
            u).smooth ⊤)) = u := by
  ext x
  simp [ContMDiffSection.coe_sum,
    OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply
      _ _ _ _ (hθφ _), ← Finset.sum_smul, hφ x]

end TauCeti

end Complexification
