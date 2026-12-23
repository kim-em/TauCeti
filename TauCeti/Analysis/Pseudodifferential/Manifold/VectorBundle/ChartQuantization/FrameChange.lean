/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.FrameChange
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the frames of a chart quantization between vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E` and $`F` be smooth complex vector
bundles over $`M` with finite-dimensional model fibres $`V` and $`W`, and let $`e` be a chart of the
maximal atlas of $`M`. A classical symbol $`a` with values in a continuous $`\mathbb{C}`-linear map
from $`V` to $`W` is quantized in the chart $`e` and frames $`t_1` of $`E` and $`t_1'` of $`F`,
localized by cutoffs $`\varphi` and $`\psi`
({name}`OpenPartialHomeomorph.sectionChartQuantization`), as the operator

$`s \mapsto t_1'^{-1}(\varphi \cdot \operatorname{Op}(a)(\psi \cdot t_1(s \circ e^{-1})))`

read through the chart. This file shows that reading the same operator in other frames $`t_2` of
$`E` and $`t_2'` of $`F` replaces $`a` by its frame change by the transition maps of the frames:
with cutoffs $`\varphi'` and $`\psi'` equal to $`1` on the supports of $`\varphi` and $`\psi`, the
operator above is exactly the chart quantization in the frames $`t_2` and $`t_2'` of

$`\Phi (a \# \Psi)`, where $`\Phi(y) = \varphi(y) t_2' t_1'^{-1}` and
$`\Psi(y) = \psi(y) t_1 t_2^{-1}` at $`e^{-1} y`

({forward}`OpenPartialHomeomorph.sectionChartQuantization_eq_sectionChartQuantization_frameChange`).
Here $`\Phi (a \# \Psi)` is the classical symbol {name}`TauCeti.ClassicalSymbol.frameChange`, whose
quantization is $`u \mapsto \Phi \cdot \operatorname{Op}(a) (\Psi u)`. The cut-off transition maps
are {forward}`OpenPartialHomeomorph.cutoffCoordChange`; they are smooth and compactly supported on
$`\mathbb{R}^n` when $`e^{-1}(\operatorname{supp}(\psi))` lies in the base sets of both frames
({forward}`OpenPartialHomeomorph.contDiff_cutoffCoordChange`).

This is the frame transformation law of the full symbol of a pseudodifferential operator between
vector bundles. Its principal symbol is $`\Phi(y) \sigma(a)(y, \xi) \Psi(y)`
({name}`TauCeti.ClassicalSymbol.coefficient_principal_frameChange`), the transformation law of a
function on the cotangent bundle with values in $`\operatorname{Hom}(E, F)`. The lower order terms
of the expansion of $`\Phi (a \# \Psi)` involve the derivatives of $`\Psi`
({name}`TauCeti.Symbol.exists_coefficient_frameChange_eq`), so the full symbol is not intrinsic: two
local symbols of one operator in different frames are related by this transformation, not by
equality.

## Main definitions

* {forward}`OpenPartialHomeomorph.cutoffCoordChange`: the transition
  $`y \mapsto \psi(y) t_2 t_1^{-1}` from the frame $`t_1` to the frame $`t_2` at $`e^{-1} y`, cut
  off by $`\psi`.

## Main results

* {forward}`OpenPartialHomeomorph.contDiff_cutoffCoordChange`,
  {forward}`OpenPartialHomeomorph.hasCompactSupport_cutoffCoordChange`: the cut-off transition is
  smooth and compactly supported.
* {forward}`OpenPartialHomeomorph.sectionChartQuantization_eq_sectionChartQuantization_frameChange`:
  the change of frames of a chart quantization.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1
  (pseudodifferential operators between sections of vector bundles).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace OpenPartialHomeomorph

variable (e : OpenPartialHomeomorph M (CoordinateSpace n))

/-! ### Cut-off transition maps between frames -/

section CoordChange

variable (t₁ t₂ : Trivialization V (π V E)) [MemTrivializationAtlas t₁]
  [MemTrivializationAtlas t₂]

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The *transition from the frame {lean}`t₁` to the frame {lean}`t₂`, read in the chart {lean}`e`
and cut off by {lean}`ψ`*: the family $`y \mapsto \psi(y) t_2 t_1^{-1}` of complex-linear maps of
the model fibre, given by the coordinate change {name}`Bundle.Trivialization.coordChangeL` at
$`e^{-1} y`. Where $`\psi(y) \ne 0` and $`e^{-1} y` lies in both base sets, it sends the coordinates
of a vector in the frame {lean}`t₁` to its coordinates in the frame {lean}`t₂`. -/
def cutoffCoordChange (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) : CoordinateSpace n → V →L[ℂ] V :=
  fun y ↦ ψ y • (t₁.coordChangeL ℂ t₂ (e.symm y) : V →L[ℂ] V)

variable {e t₁ t₂}

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
@[simp]
theorem cutoffCoordChange_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (y : CoordinateSpace n)
    (v : V) :
    e.cutoffCoordChange t₁ t₂ ψ y v = ψ y • t₁.coordChangeL ℂ t₂ (e.symm y) v :=
  (rfl)

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The cut-off transition is compactly supported, since {lean}`ψ` is. -/
theorem hasCompactSupport_cutoffCoordChange (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    HasCompactSupport (e.cutoffCoordChange t₁ t₂ ψ) :=
  ψ.hasCompactSupport.smul_right

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M] [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- The cut-off transition takes the reading $`\psi' t_1 w` of a vector {lean}`w` of the fibre at
$`e^{-1} y` in the frame {lean}`t₁`, for a cutoff {lean}`ψ'` equal to $`1` on the support of
{lean}`ψ`, to its reading $`\psi t_2 w` in the frame {lean}`t₂`. -/
theorem cutoffCoordChange_apply_smul_continuousLinearMapAt {ψ ψ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ₁ : e.symm '' tsupport ψ ⊆ t₁.baseSet) (hψ₂ : e.symm '' tsupport ψ ⊆ t₂.baseSet)
    (hψψ' : ∀ y ∈ tsupport ψ, ψ' y = 1) (y : CoordinateSpace n) (w : E (e.symm y)) :
    e.cutoffCoordChange t₁ t₂ ψ y (ψ' y • t₁.continuousLinearMapAt ℂ (e.symm y) w) =
      ψ y • t₂.continuousLinearMapAt ℂ (e.symm y) w := by
  by_cases hy : ψ y = 0
  · simp [hy]
  have hyψ : y ∈ tsupport ψ := subset_tsupport _ hy
  have hb₁ := hψ₁ (mem_image_of_mem _ hyψ)
  have hb₂ := hψ₂ (mem_image_of_mem _ hyψ)
  rw [cutoffCoordChange_apply, hψψ' y hyψ, one_smul, t₁.coordChangeL_apply (R := ℂ) t₂ ⟨hb₁, hb₂⟩,
    ← t₁.symmL_apply (R := ℂ) hb₁, t₁.symmL_continuousLinearMapAt hb₁,
    t₂.continuousLinearMapAt_apply_of_mem (R := ℂ) hb₂]

omit [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- Over the base sets of both frames at $`e^{-1} y`, the inverse $`t_2^{-1}` of the frame
{lean}`t₂` after the cut-off transition is the inverse $`t_1^{-1}` of the frame {lean}`t₁` after the
cutoff: $`t_2^{-1} (\psi(y) t_2 t_1^{-1} v) = t_1^{-1} (\psi(y) v)`. -/
theorem symmL_cutoffCoordChange_apply (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {y : CoordinateSpace n}
    (hy₁ : e.symm y ∈ t₁.baseSet) (hy₂ : e.symm y ∈ t₂.baseSet) (v : V) :
    t₂.symmL ℂ (e.symm y) (e.cutoffCoordChange t₁ t₂ ψ y v) = t₁.symmL ℂ (e.symm y) (ψ y • v) := by
  rw [cutoffCoordChange_apply, t₂.symmL_apply_smul hy₂, t₁.symmL_apply_smul hy₁,
    t₂.symmL_coordChangeL ℂ t₁ ⟨hy₁, hy₂⟩]

variable [FiniteDimensional ℂ V] (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
include he

/-- *The cut-off transition is smooth* when $`e^{-1}(\operatorname{supp}(\psi))` lies in the base
sets of both frames. -/
theorem contDiff_cutoffCoordChange {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hψ₁ : e.symm '' tsupport ψ ⊆ t₁.baseSet) (hψ₂ : e.symm '' tsupport ψ ⊆ t₂.baseSet) :
    ContDiff ℝ ∞ (e.cutoffCoordChange t₁ t₂ ψ) := by
  obtain ⟨ρ, hρ, hρψ⟩ := e.exists_tsupport_subset_eq_one he ψ
    (t₁.open_baseSet.mem_nhdsSet.2 hψ₁)
  set b := Module.finBasis ℂ V
  -- The values on the basis vectors are readings of cut-off frame sections of `t₁`.
  have hval (i : Fin (Module.finrank ℂ V)) (y : CoordinateSpace n) :
      e.cutoffCoordChange t₁ t₂ ψ y (b i) =
        e.sectionCutoffPushforwardSchwartz he t₂ ψ hψ₂ (t₁.cutoffFrameSection ρ hρ (b i)) y := by
    rw [sectionCutoffPushforwardSchwartz_apply, Trivialization.cutoffFrameSection_apply,
      cutoffCoordChange_apply]
    by_cases hy : ψ y = 0
    · simp [hy]
    have hyψ : y ∈ tsupport ψ := subset_tsupport _ hy
    have hb₁ := hψ₁ (mem_image_of_mem _ hyψ)
    have hb₂ := hψ₂ (mem_image_of_mem _ hyψ)
    rw [hρψ y hyψ, one_smul, t₁.coordChangeL_apply (R := ℂ) t₂ ⟨hb₁, hb₂⟩,
      t₂.continuousLinearMapAt_apply_of_mem (R := ℂ) hb₂]
  -- A family of linear maps of `V` is smooth when its values on a basis are.
  have h : e.cutoffCoordChange t₁ t₂ ψ = fun y ↦ ∑ i, (b.coord i).toContinuousLinearMap.smulRight
      (e.sectionCutoffPushforwardSchwartz he t₂ ψ hψ₂ (t₁.cutoffFrameSection ρ hρ (b i)) y) := by
    funext y
    ext v
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp only [map_smul, ← hval, sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  rw [h]
  exact ContDiff.sum fun i _ ↦ ((ContinuousLinearMap.smulRightL (𝕜 := ℂ) (𝕜₂ := ℂ) (S := ℂ)
    (E := V) (F := V) (b.coord i).toContinuousLinearMap).restrictScalars ℝ).contDiff.comp
      (SchwartzMap.smooth _ ⊤)

end CoordChange

/-! ### Changing the frames of a chart quantization -/

section FrameChange

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {e}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t₁ t₂ : Trivialization V (π V E)} [MemTrivializationAtlas t₁] [MemTrivializationAtlas t₂]
  {t₁' t₂' : Trivialization W (π W F)} [MemTrivializationAtlas t₁'] [MemTrivializationAtlas t₂']
  {φ ψ φ' ψ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
include he

/-- *Changing the frames of a chart quantization.* Let {lean}`t₁`, {lean}`t₂` be frames of {lean}`E`
and {lean}`t₁'`, {lean}`t₂'` frames of {lean}`F` in their atlases, with
$`e^{-1}(\operatorname{supp}(\psi))` in the base set of {lean}`t₁` and
$`e^{-1}(\operatorname{supp}(\varphi))` in that of {lean}`t₁'`, and let {lean}`φ'`, {lean}`ψ'` be
cutoffs in the chart target equal to $`1` on the supports of {lean}`φ` and {lean}`ψ`, with
$`e^{-1}(\operatorname{supp}(\varphi'))` in the base set of {lean}`t₂'` and
$`e^{-1}(\operatorname{supp}(\psi'))` in that of {lean}`t₂`. Then the chart quantization of a
classical symbol {lean}`a` in the frames {lean}`t₁`, {lean}`t₁'` with the cutoffs {lean}`φ`,
{lean}`ψ` is the chart quantization in the frames {lean}`t₂`, {lean}`t₂'` with the cutoffs
{lean}`φ'`, {lean}`ψ'` of the frame change $`\Phi (a \# \Psi)` of {lean}`a` by the cut-off
transitions $`\Phi(y) = \varphi(y) t_2' t_1'^{-1}` and $`\Psi(y) = \psi(y) t_1 t_2^{-1}`
({name}`OpenPartialHomeomorph.cutoffCoordChange`). -/
theorem sectionChartQuantization_eq_sectionChartQuantization_frameChange
    (hφ₁ : e.symm '' tsupport φ ⊆ t₁'.baseSet) (hψ₁ : e.symm '' tsupport ψ ⊆ t₁.baseSet)
    (hφ' : e.symm '' tsupport φ' ⊆ t₂'.baseSet) (hψ' : e.symm '' tsupport ψ' ⊆ t₂.baseSet)
    (hφφ' : ∀ y ∈ tsupport φ, φ' y = 1) (hψψ' : ∀ y ∈ tsupport ψ, ψ' y = 1)
    (a : ClassicalSymbol n V W m) :
    e.sectionChartQuantization he t₁ t₁' φ ψ hφ₁ hψ₁ a =
      e.sectionChartQuantization he t₂ t₂' φ' ψ' hφ' hψ'
        (a.frameChange (e.cutoffCoordChange t₁' t₂' φ) (e.cutoffCoordChange t₂ t₁ ψ)
          (e.contDiff_cutoffCoordChange he hφ₁ (image_tsupport_subset_of_forall_eq_one hφφ' hφ'))
          (e.contDiff_cutoffCoordChange he (image_tsupport_subset_of_forall_eq_one hψψ' hψ') hψ₁)
          (e.hasCompactSupport_cutoffCoordChange ψ)) := by
  have hφ₂ := image_tsupport_subset_of_forall_eq_one hφφ' hφ'
  have hψ₂ := image_tsupport_subset_of_forall_eq_one hψψ' hψ'
  ext s x
  by_cases hx : x ∈ e.source
  swap
  · rw [sectionChartQuantization_apply_of_notMem he _ _ _ _ _ _ _ _ hx,
      sectionChartQuantization_apply_of_notMem he _ _ _ _ _ _ _ _ hx]
  -- The transition `Ψ` takes the reading of `s` in the frame `t₂` to its reading in `t₁`.
  rw [sectionChartQuantization_apply_of_mem he _ _ _ _ _ _ _ _ hx,
    sectionChartQuantization_apply_of_mem he _ _ _ _ _ _ _ _ hx,
    ClassicalSymbol.quantizeSchwartzValue_frameChange _ _ _ _ _ _ _
      (e.sectionCutoffPushforwardSchwartz he t₁ ψ hψ₁ s) fun y ↦ by
        rw [sectionCutoffPushforwardSchwartz_apply, sectionCutoffPushforwardSchwartz_apply,
          cutoffCoordChange_apply_smul_continuousLinearMapAt hψ₂ hψ₁ hψψ']]
  -- The transition `Φ` takes the output from the frame `t₁'` to the frame `t₂'`.
  by_cases hφx : φ (e x) = 0
  · simp [hφx]
  have hxφ : e x ∈ tsupport φ := subset_tsupport _ hφx
  have hΦ := symmL_cutoffCoordChange_apply φ (hφ₁ (mem_image_of_mem _ hxφ))
    (hφ₂ (mem_image_of_mem _ hxφ))
  rw [e.left_inv hx] at hΦ
  rw [hφφ' _ hxφ, one_smul, hΦ]

end FrameChange

end OpenPartialHomeomorph
