/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.FrameChange
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Topology.Algebra.Support.EqOne
import scripts.DocRoles

set_option doc.verso true

/-!
# A chart quantization between vector bundles read in another chart and other frames

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E` and $`F` be smooth complex vector
bundles over $`M` with finite-dimensional model fibres $`V` and $`W`, and let $`e`, $`e'` be charts
of the maximal atlas of $`M` whose sources lie in the base sets of trivializations $`t`, $`t_2` of
$`E` and $`t'`, $`t_2'` of $`F` respectively. A classical symbol $`a` of order $`m` with values in
continuous $`\mathbb{C}`-linear maps from $`V` to $`W` quantizes in the chart $`e` and the frames
$`t`, $`t'`, localized by cutoffs $`\varphi` and $`\psi`, to an operator
$`\operatorname{Op}_e(a) : \Gamma(E) \to \Gamma(F)`
({name}`OpenPartialHomeomorph.sectionChartQuantization`). This file computes its compression to the
chart $`e'` and the frames $`t_2`, $`t_2'`, by cutoffs $`\rho` and $`\tau`,

$`u \mapsto \rho \cdot t_2' (\operatorname{Op}_e(a) (t_2^{-1} ((\tau u) \circ e'))) \circ e'^{-1}`,

with its complete symbol expansion
({forward}`OpenPartialHomeomorph.exists_isAsymptoticSum_quantizeSchwartzValue_eq_sectionChartQuantization`).
It is $`\operatorname{Op}(b)` for a symbol $`b` of order $`m` with

$`b \sim \sum_k H((\Phi T_k(a)) \# G)`,

where $`\kappa = e \circ e'^{-1}` is the transition map of the charts,
$`\Phi = \rho \cdot (\varphi \circ \kappa)` and $`\Psi = \tau \cdot (\psi \circ \kappa)` are the
overlap cutoffs ({name}`OpenPartialHomeomorph.overlapCutoff`),
$`T_k(a) = \operatorname{kuranishiTerm}(\kappa, \Psi, a, k)` ({name}`TauCeti.kuranishiTerm`) is the
term of order $`m - k` of the change of coordinates, and $`H(y) = \chi(y) t_2' t'^{-1}`,
$`G(y) = \chi'(y) t t_2^{-1}` at $`e'^{-1} y` are the transitions between the frames
({name}`OpenPartialHomeomorph.cutoffCoordChange`), cut off by cutoffs $`\chi`, $`\chi'` in $`e'`
equal to $`1` on the supports of $`\Phi` and $`\Psi` and supported over the chart overlap. The term
$`H((\Phi T_k(a)) \# G)` is the frame change {name}`TauCeti.Symbol.frameChange` of $`\Phi T_k(a)`,
itself an expansion in the derivatives of $`G`
({name}`TauCeti.Symbol.exists_coefficient_frameChange_eq_sum`). So the full symbol of
$`\operatorname{Op}_e(a)` in the second chart and frames is given by the complete coordinate
expansion followed by the complete frame expansion. This is the bundle version of
{name}`OpenPartialHomeomorph.exists_isAsymptoticSum_complexChartCompression_chartQuantization_eq`.

The proof reads the input $`\psi \cdot t(s \circ e^{-1})` of $`\operatorname{Op}(a)`, for
$`s = t_2^{-1} ((\tau u) \circ e')`, through $`\kappa` as $`\Psi G u`, applies the change of
coordinates of symbols between open sets
({name}`TauCeti.Symbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq`)
and then changes the frames of the output by $`H`.

The same expansion holds when the frames $`t`, $`t'` are only defined over
$`e^{-1}(\operatorname{supp}(\psi))` and $`e^{-1}(\operatorname{supp}(\varphi))`, rather than over
the whole source of $`e`
({forward}`OpenPartialHomeomorph.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq`).
There $`b \sim \sum_k G'(T_k(a) \# G)` with
$`T_k(a) = \chi \cdot \operatorname{kuranishiTerm}(\kappa, \chi, a, k)`
({name}`TauCeti.kuranishiTerm`), for a single smooth function $`\chi` with compact support in the
chart overlap equal to $`1` on the supports of $`\Phi` and $`\Psi`, and the transitions
$`G' = \Phi t_2' t'^{-1}`, $`G = \Psi t t_2^{-1}` are cut off by the overlap cutoffs themselves
({name}`OpenPartialHomeomorph.cutoffCoordChange` of
{name}`OpenPartialHomeomorph.overlapTestFunction`), so that they are smooth
({forward}`OpenPartialHomeomorph.contDiff_cutoffCoordChange_overlapTestFunction_left`,
{forward}`OpenPartialHomeomorph.contDiff_cutoffCoordChange_overlapTestFunction_right`).

## Main results

* {forward}`OpenPartialHomeomorph.exists_isAsymptoticSum_quantizeSchwartzValue_eq_sectionChartQuantization`:
  the compression of a chart quantization between bundles to another chart and other frames, with
  its complete expansion.
* {forward}`OpenPartialHomeomorph.exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq`:
  the same, for frames $`t`, $`t'` defined only over the supports of the cutoffs read on $`M`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1, Theorem
  18.1.17 (pseudodifferential operators between sections of vector bundles).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ}

namespace OpenPartialHomeomorph

variable {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t t₂ : Trivialization V (π V E)} [MemTrivializationAtlas t] [MemTrivializationAtlas t₂]
  {t' t₂' : Trivialization W (π W F)} [MemTrivializationAtlas t'] [MemTrivializationAtlas t₂']

include he he'

/-- On the chart overlap, reading in the chart {lean}`e` and the frame {lean}`t`, with the cutoff
{lean}`ψ`, the section $`t_2^{-1} ((\tau u) \circ e')` of {lean}`E` gives $`G u` read through the
transition map $`\kappa = e \circ e'^{-1}`, for the transition $`G = \Psi t t_2^{-1}` cut off by the
overlap cutoff $`\Psi = \tau \cdot (\psi \circ \kappa)`. -/
private theorem sectionCutoffPushforwardSchwartz_chartCutoffSection_apply
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, V)) {y : CoordinateSpace n} (hy : y ∈ (e'.symm.trans e).source) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ (t₂.chartCutoffSection he' hE₂ τ u)
        ((e'.symm.trans e) y) =
      e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ) y (u y) := by
  rw [trans_source, symm_source] at hy
  have hx := e'.map_target hy.1
  rw [sectionCutoffPushforwardSchwartz_apply, coe_trans, Function.comp_apply, e.left_inv hy.2,
    t₂.chartCutoffSection_apply_of_mem he' hE₂ _ _ hx, e'.right_inv hy.1, cutoffCoordChange_apply,
    coe_overlapTestFunction, overlapCutoff_apply_of_mem he he' τ ψ hy.2]
  by_cases hψy : ψ (e (e'.symm y)) = 0
  · simp [hψy]
  have hxt : e'.symm y ∈ t.baseSet :=
    hψ ⟨_, subset_tsupport _ hψy, e.left_inv hy.2⟩
  rw [t₂.coordChangeL_apply (R := ℂ) t ⟨hE₂ hx, hxt⟩, ← t.continuousLinearMapAt_apply_of_mem
      (R := ℂ) hxt, ← Complex.coe_smul (τ y), t₂.symm_apply_smul (R := ℂ) (hE₂ hx), map_smul,
    Complex.coe_smul, smul_smul, mul_comm]

/-- Off the target of the transition map $`e \circ e'^{-1}`, the reading in {lean}`e` and {lean}`t`
of the section $`t_2^{-1} ((\tau u) \circ e')` vanishes: either {lean}`ψ` or the section does. -/
private theorem sectionCutoffPushforwardSchwartz_chartCutoffSection_eq_zero_of_baseSet
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (u : 𝓢(CoordinateSpace n, V)) {z : CoordinateSpace n} (hz : z ∉ (e'.symm.trans e).target) :
    e.sectionCutoffPushforwardSchwartz he t ψ hψ (t₂.chartCutoffSection he' hE₂ τ u) z = 0 := by
  rw [sectionCutoffPushforwardSchwartz_apply]
  by_cases hz' : z ∈ e.target
  · rw [t₂.chartCutoffSection_apply_of_notMem he' hE₂ _ _ fun h ↦ hz ⟨hz', h⟩, map_zero,
      smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz' (ψ.tsupport_subset h), zero_smul]

/-- The compression to the chart {lean}`e'` and frames $`t_2`, {lean}`t₂'` of a chart quantization
$`\operatorname{Op}_e(a)` in frames {lean}`t`, {lean}`t'` is
$`G' \cdot (\operatorname{Op}(a) v) \circ \kappa`, where $`\kappa = e \circ e'^{-1}`,
$`G' = \Phi t_2' t'^{-1}` is the transition cut off by the overlap cutoff
$`\Phi = \rho \cdot (\varphi \circ \kappa)`, and $`v` is the reading of the input section in
{lean}`e` and {lean}`t`. -/
private theorem apply_sectionChartQuantization_eq_cutoffCoordChange
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (hF₂ : e'.source ⊆ t₂'.baseSet) (ρ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        (e.sectionChartQuantization he t t' φ ψ hφ hψ a s (e'.symm y)) =
      e'.cutoffCoordChange t' t₂' (overlapTestFunction he he' ρ φ) y
        (quantizeSchwartzValue a.toSymbol.coefficient
          (e.sectionCutoffPushforwardSchwartz he t ψ hψ s) ((e'.symm.trans e) y)) := by
  rw [cutoffCoordChange_apply, coe_overlapTestFunction]
  by_cases hy : y ∈ (e'.symm.trans e).source
  swap
  · rw [overlapCutoff_apply_of_notMem he he' ρ φ hy, zero_smul]
    rw [trans_source, symm_source] at hy
    by_cases hy' : y ∈ e'.target
    · rw [sectionChartQuantization_apply_of_notMem he t t' _ _ _ _ a s fun h ↦ hy ⟨hy', h⟩,
        map_zero, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy' (ρ.tsupport_subset h), zero_smul]
  rw [trans_source, symm_source] at hy
  have hx := e'.map_target hy.1
  rw [overlapCutoff_apply_of_mem he he' ρ φ hy.2,
    sectionChartQuantization_apply_of_mem he t t' _ _ _ _ a s hy.2, coe_trans, Function.comp_apply]
  by_cases hφy : φ (e (e'.symm y)) = 0
  · simp [hφy]
  have hxt : e'.symm y ∈ t'.baseSet := hφ ⟨_, subset_tsupport _ hφy, e.left_inv hy.2⟩
  rw [t'.coordChangeL_apply (R := ℂ) t₂' ⟨hxt, hF₂ hx⟩, ← t₂'.continuousLinearMapAt_apply_of_mem
      (R := ℂ) (hF₂ hx), ← t'.symmL_apply (R := ℂ) hxt, ← Complex.coe_smul (φ _), map_smul,
    map_smul, Complex.coe_smul, smul_smul]

/-- The transition $`\Phi t_2 t^{-1}` from a frame {lean}`t` over
$`e^{-1}(\operatorname{supp}(\varphi))` to a frame {lean}`t₂` over the source of {lean}`e'`, read in
{lean}`e'` and cut off by the overlap cutoff $`\Phi = \rho \cdot (\varphi \circ e \circ e'^{-1})`,
is smooth. -/
theorem contDiff_cutoffCoordChange_overlapTestFunction_left
    {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (ρ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ContDiff ℝ ∞ (e'.cutoffCoordChange t t₂ (overlapTestFunction he he' ρ φ)) :=
  e'.contDiff_cutoffCoordChange he'
    ((symm_image_tsupport_overlapTestFunction_subset he he' ρ φ).trans hφ)
    ((e'.symm_image_tsupport_subset_source _).trans hE₂)

/-- The transition $`\Psi t t_2^{-1}` from a frame {lean}`t₂` over the source of {lean}`e'` to a
frame {lean}`t` over $`e^{-1}(\operatorname{supp}(\psi))`, read in {lean}`e'` and cut off by the
overlap cutoff $`\Psi = \tau \cdot (\psi \circ e \circ e'^{-1})`, is smooth. -/
theorem contDiff_cutoffCoordChange_overlapTestFunction_right
    {ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
    (hE₂ : e'.source ⊆ t₂.baseSet) (τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) :
    ContDiff ℝ ∞ (e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ)) :=
  e'.contDiff_cutoffCoordChange he' ((e'.symm_image_tsupport_subset_source _).trans hE₂)
    ((symm_image_tsupport_overlapTestFunction_subset he he' τ ψ).trans hψ)

/-- *The complete expansion of a chart quantization between bundles in another chart and other
frames.* Let $`\operatorname{Op}_e(a)` be the quantization of a classical symbol {lean}`a` of order
{lean}`m` in the chart {lean}`e` and frames {lean}`t` of {lean}`E` and {lean}`t'` of {lean}`F`,
localized by {lean}`φ` and {lean}`ψ`, and let {lean}`e'` be a chart whose source lies in the base
sets of frames {lean}`t₂` of {lean}`E` and {lean}`t₂'` of {lean}`F`. For cutoffs {lean}`ρ`,
{lean}`τ` in {lean}`e'`, the compression
$`u \mapsto \rho \cdot t_2' (\operatorname{Op}_e(a) (t_2^{-1} ((\tau u) \circ e'))) \circ e'^{-1}`
of $`\operatorname{Op}_e(a)` is $`\operatorname{Op}(b)` for a symbol $`b` of order {lean}`m` with

$`b \sim \sum_k G'(T_k(a) \# G)` ({name}`TauCeti.Symbol.IsAsymptoticSum`,
{name}`TauCeti.Symbol.frameChange`).

Here $`\kappa = e \circ e'^{-1}` is the transition map, {lean}`χ` is any smooth function with
compact support in the chart overlap equal to $`1` on the supports of the overlap cutoffs
$`\Phi = \rho \cdot (\varphi \circ \kappa)` and $`\Psi = \tau \cdot (\psi \circ \kappa)`
({name}`OpenPartialHomeomorph.overlapCutoff`),
$`T_k(a) = \chi \cdot \operatorname{kuranishiTerm}(\kappa, \chi, a, k)`
({name}`TauCeti.kuranishiTerm`) is the term of order $`m - k` of the change of coordinates of
{lean}`a`, and $`G' = \Phi t_2' t'^{-1}` and $`G = \Psi t t_2^{-1}` are the transitions between the
frames, read in {lean}`e'` and cut off by $`\Phi` and $`\Psi`
({name}`OpenPartialHomeomorph.cutoffCoordChange` of
{name}`OpenPartialHomeomorph.overlapTestFunction`). This determines $`b` modulo smoothing symbols.
-/
theorem exists_isAsymptoticSum_sectionChartQuantization_chartCutoffSection_eq
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) (a : ClassicalSymbol n V W m)
    (hE₂ : e'.source ⊆ t₂.baseSet) (hF₂ : e'.source ⊆ t₂'.baseSet)
    (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) {χ : CoordinateSpace n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ (e'.symm.trans e).source)
    (hχΦ : ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1)
    (hχΨ : ∀ y ∈ tsupport (overlapCutoff he he' τ ψ), χ y = 1) :
    ∃ (b : Symbol n V W m) (s : ∀ k : ℕ, Symbol n V W (m - k)),
      (∀ k x ξ, (s k).coefficient (x, ξ) =
        χ x • kuranishiTerm (e'.symm.trans e) χ a.toSymbol.coefficient k (x, ξ)) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b)
        (fun k ↦ (s k).frameChange (e'.cutoffCoordChange t' t₂' (overlapTestFunction he he' ρ φ))
          (e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ))
          (contDiff_cutoffCoordChange_overlapTestFunction_left he he' hφ hF₂ ρ)
          (contDiff_cutoffCoordChange_overlapTestFunction_right he he' hψ hE₂ τ)
          (e'.hasCompactSupport_cutoffCoordChange _)) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient u y =
          ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
            (e.sectionChartQuantization he t t' φ ψ hφ hψ a (t₂.chartCutoffSection he' hE₂ τ u)
              (e'.symm y)) := by
  set G' := e'.cutoffCoordChange t' t₂' (overlapTestFunction he he' ρ φ)
  set G := e'.cutoffCoordChange t₂ t (overlapTestFunction he he' τ ψ)
  have hG' : ContDiff ℝ ∞ G' :=
    contDiff_cutoffCoordChange_overlapTestFunction_left he he' hφ hF₂ ρ
  have hG : ContDiff ℝ ∞ G := contDiff_cutoffCoordChange_overlapTestFunction_right he he' hψ hE₂ τ
  have hGc : HasCompactSupport G := e'.hasCompactSupport_cutoffCoordChange _
  -- The cut-off transitions vanish where `χ ≠ 1`.
  have hχG' (y : CoordinateSpace n) (w : W) : G' y (χ y • w) = G' y w := by
    by_cases hy : overlapCutoff he he' ρ φ y = 0
    · simp [G', hy]
    · rw [hχΦ y (subset_tsupport _ hy), one_smul]
  have hχG (y : CoordinateSpace n) (v : V) : χ y • G y v = G y v := by
    by_cases hy : overlapCutoff he he' τ ψ y = 0
    · simp [G, hy]
    · rw [hχΨ y (subset_tsupport _ hy), one_smul]
  -- The Euclidean expansion of the change of coordinates by `κ`, with the cutoff `χ`.
  obtain ⟨b, s, hs, hbs, hop⟩ :=
    a.toSymbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq _
      (contDiffOn_symm_trans_of_mem_maximalAtlas he' he)
      (fun _ hz ↦ (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt)
      hχ hχc hχs hχ hχc hχs
  refine ⟨b.frameChange G' G hG' hG hGc, s, hs, ?_, fun u y ↦ ?_⟩
  · rw [← Symbol.inclusion_frameChange]
    exact hbs.frameChange hG' hG hGc
  -- The input of the change of coordinates is the Schwartz function `G u`.
  set w : 𝓢(CoordinateSpace n, V) := HasCompactSupport.toSchwartzMap
    (f := fun y ↦ G y (u y)) (hGc.mono fun y hy h ↦ hy (by simp [h]))
    (((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hG).clm_apply (u.smooth ⊤))
  have hw := hop w
    (e.sectionCutoffPushforwardSchwartz he t ψ hψ (t₂.chartCutoffSection he' hE₂ τ u))
    (fun y hy ↦ by
      rw [sectionCutoffPushforwardSchwartz_chartCutoffSection_apply he he' hψ hE₂ τ u hy]
      exact (hχG y (u y)).symm)
    (fun z hz ↦ sectionCutoffPushforwardSchwartz_chartCutoffSection_eq_zero_of_baseSet he he' hψ hE₂
      τ u hz) y
  rw [Symbol.quantizeSchwartzValue_frameChange hG' hG hGc u w fun _ ↦ rfl,
    apply_sectionChartQuantization_eq_cutoffCoordChange he he' hφ hψ a hF₂ ρ, ← hw, hχG']

variable (hE : e.source ⊆ t.baseSet) (hF : e.source ⊆ t'.baseSet)
  (hE₂ : e'.source ⊆ t₂.baseSet) (hF₂ : e'.source ⊆ t₂'.baseSet)

include hE hE₂

/-- The reading $`\psi \cdot t(s \circ e^{-1})` in the chart {lean}`e` and the frame {lean}`t` of
the section $`s = t_2^{-1} ((\tau u) \circ e')` is, through the transition map
$`\kappa = e \circ e'^{-1}`, the function $`\Psi G u`, where
$`\Psi = \tau \cdot (\psi \circ \kappa)` is the overlap cutoff and $`G(y) = \chi'(y) t t_2^{-1}` the
cut-off transition between the frames, for a cutoff {lean}`χ'` equal to $`1` on the support of
$`\Psi`. -/
private theorem sectionCutoffPushforwardSchwartz_chartCutoffSection_apply_trans
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {τ χ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hχ'τ : ∀ y ∈ tsupport (overlapCutoff he he' τ ψ), χ' y = 1) (u : 𝓢(CoordinateSpace n, V))
    {y : CoordinateSpace n} (hy : y ∈ (e'.symm.trans e).source) :
    e.sectionCutoffPushforwardSchwartz he t ψ ((e.symm_image_tsupport_subset_source ψ).trans hE)
        (t₂.chartCutoffSection he' hE₂ τ u) ((e'.symm.trans e) y) =
      overlapCutoff he he' τ ψ y • e'.cutoffCoordChange t₂ t χ' y (u y) := by
  obtain ⟨hy', hys⟩ : y ∈ e'.target ∧ e'.symm y ∈ e.source := hy
  have hxE : e'.symm y ∈ t.baseSet := hE hys
  have hxE₂ : e'.symm y ∈ t₂.baseSet := hE₂ (e'.map_target hy')
  rw [sectionCutoffPushforwardSchwartz_apply, coe_trans, Function.comp_apply, e.left_inv hys,
    t₂.chartCutoffSection_apply_of_mem he' hE₂ _ _ (e'.map_target hy'), e'.right_inv hy',
    overlapCutoff_apply_of_mem he he' τ ψ hys, ← t₂.symmL_apply (R := ℂ) hxE₂,
    ← t.continuousLinearMapAt_symmL (R := ℂ) hxE (e'.cutoffCoordChange t₂ t χ' y (u y)),
    symmL_cutoffCoordChange_apply χ' hxE₂ hxE]
  -- Either `Ψ = 0`, or `χ' = 1`.
  rcases (eq_zero_or_eq_one_of_forall_eq_one hχ'τ y).imp_left
      (overlapCutoff_apply_of_mem he he' τ ψ hys).symm.trans with hΨ | hχ'
  · rcases mul_eq_zero.1 hΨ with h | h <;> simp [h]
  rw [hχ', one_smul]
  simp only [mul_smul, ← Complex.coe_smul, map_smul, smul_comm (τ y : ℂ)]

omit hE₂ in
include hF hF₂ in
/-- The cut-off transition $`H(y) = \chi(y) t_2' t'^{-1}` changes the frame of the output of the
chart quantization in {lean}`e`, read through $`\kappa = e \circ e'^{-1}` and cut off by the overlap
cutoff $`\Phi = \rho \cdot (\varphi \circ \kappa)`, from {lean}`t'` to {lean}`t₂'`. -/
private theorem cutoffCoordChange_smul_quantizeSchwartzValue_eq
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n V W m)
    {ρ χ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hχρ : ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (y : CoordinateSpace n) :
    e'.cutoffCoordChange t' t₂' χ y (overlapCutoff he he' ρ φ y • quantizeSchwartzValue
        a.toSymbol.coefficient (e.sectionCutoffPushforwardSchwartz he t ψ
          ((e.symm_image_tsupport_subset_source ψ).trans hE) s) ((e'.symm.trans e) y)) =
      ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
        (e.sectionChartQuantization he t t' φ ψ ((e.symm_image_tsupport_subset_source φ).trans hF)
          ((e.symm_image_tsupport_subset_source ψ).trans hE) a s (e'.symm y)) := by
  by_cases hy : y ∈ (e'.symm.trans e).source
  swap
  -- Off the chart overlap, `Φ = 0`, and either `ρ = 0` or the chart quantization vanishes.
  · rw [overlapCutoff_apply_of_notMem he he' ρ φ hy, zero_smul, map_zero]
    by_cases hy' : y ∈ e'.target
    · rw [sectionChartQuantization_apply_of_notMem he t t' _ _ _ _ a _
        (show e'.symm y ∉ e.source from fun h ↦ hy ⟨hy', h⟩), map_zero, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy' (ρ.tsupport_subset h), zero_smul]
  obtain ⟨hy', hys⟩ : y ∈ e'.target ∧ e'.symm y ∈ e.source := hy
  have hxF : e'.symm y ∈ t'.baseSet := hF hys
  have hxF₂ : e'.symm y ∈ t₂'.baseSet := hF₂ (e'.map_target hy')
  rw [sectionChartQuantization_apply_of_mem he t t' _ _ _ _ a _ hys,
    overlapCutoff_apply_of_mem he he' ρ φ hys,
    ← t₂'.continuousLinearMapAt_symmL (R := ℂ) hxF₂ (e'.cutoffCoordChange t' t₂' χ y _),
    symmL_cutoffCoordChange_apply χ hxF hxF₂, coe_trans, Function.comp_apply]
  rcases (eq_zero_or_eq_one_of_forall_eq_one hχρ y).imp_left
      (overlapCutoff_apply_of_mem he he' ρ φ hys).symm.trans with hΦy | hχ
  · rcases mul_eq_zero.1 hΦy with h | h <;> simp [h]
  rw [hχ, one_smul]
  simp only [mul_smul, ← Complex.coe_smul, map_smul]

/-- *A chart quantization between bundles read in another chart and other frames.* Let
$`\operatorname{Op}_e(a)` be the quantization of a classical symbol {lean}`a` of order {lean}`m` in
the chart {lean}`e` and the frames {lean}`t`, {lean}`t'`, localized by {lean}`φ` and {lean}`ψ`. Its
compression

$`u \mapsto \rho \cdot t_2' (\operatorname{Op}_e(a) (t_2^{-1} ((\tau u) \circ e'))) \circ e'^{-1}`

to the chart {lean}`e'` and the frames {lean}`t₂`, {lean}`t₂'`, by cutoffs {lean}`ρ` and {lean}`τ`,
is $`\operatorname{Op}(b)` for a symbol $`b` of order {lean}`m` with

$`b \sim \sum_k H((\Phi T_k(a)) \# G)` ({name}`TauCeti.Symbol.IsAsymptoticSum`),

where $`\kappa = e \circ e'^{-1}` is the transition map, $`\Phi = \rho \cdot (\varphi \circ \kappa)`
and $`\Psi = \tau \cdot (\psi \circ \kappa)` are the overlap cutoffs
({name}`OpenPartialHomeomorph.overlapCutoff`),
$`T_k(a) = \operatorname{kuranishiTerm}(\kappa, \Psi, a, k)` ({name}`TauCeti.kuranishiTerm`) is the
term of order $`m - k` of the change of coordinates, and $`H((\Phi T_k(a)) \# G)` is its frame
change ({name}`TauCeti.Symbol.frameChange`) by the cut-off transitions
$`H(y) = \chi(y) t_2' t'^{-1}` and $`G(y) = \chi'(y) t t_2^{-1}` at $`e'^{-1} y`
({name}`OpenPartialHomeomorph.cutoffCoordChange`). The cutoffs {lean}`χ`, {lean}`χ'` in {lean}`e'`
are any with $`e'^{-1}(\operatorname{supp}(\chi))`, $`e'^{-1}(\operatorname{supp}(\chi'))` in the
source of {lean}`e` and equal to $`1` on the supports of $`\Phi` and $`\Psi`. This determines $`b`
modulo smoothing symbols. -/
theorem exists_isAsymptoticSum_quantizeSchwartzValue_eq_sectionChartQuantization
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (a : ClassicalSymbol n V W m)
    (ρ τ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) {χ χ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hχ : e'.symm '' tsupport χ ⊆ e.source) (hχ' : e'.symm '' tsupport χ' ⊆ e.source)
    (hχρ : ∀ y ∈ tsupport (overlapCutoff he he' ρ φ), χ y = 1)
    (hχ'τ : ∀ y ∈ tsupport (overlapCutoff he he' τ ψ), χ' y = 1) :
    ∃ (b : Symbol n V W m) (T : ∀ k : ℕ, Symbol n V W (m - k)),
      (∀ k x ξ, (T k).coefficient (x, ξ) = overlapCutoff he he' ρ φ x •
        kuranishiTerm (e'.symm.trans e) (overlapCutoff he he' τ ψ) a.toSymbol.coefficient k
          (x, ξ)) ∧
      Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m - k) (Symbol.inclusion (by simp) b)
        (fun k ↦ (T k).frameChange (e'.cutoffCoordChange t' t₂' χ) (e'.cutoffCoordChange t₂ t χ')
          (e'.contDiff_cutoffCoordChange he' (hχ.trans hF)
            ((e'.symm_image_tsupport_subset_source χ).trans hF₂))
          (e'.contDiff_cutoffCoordChange he' ((e'.symm_image_tsupport_subset_source χ').trans hE₂)
            (hχ'.trans hE))
          (e'.hasCompactSupport_cutoffCoordChange χ')) ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue b.coefficient u y =
          ρ y • t₂'.continuousLinearMapAt ℂ (e'.symm y)
            (e.sectionChartQuantization he t t' φ ψ
              ((e.symm_image_tsupport_subset_source φ).trans hF)
              ((e.symm_image_tsupport_subset_source ψ).trans hE) a
              (t₂.chartCutoffSection he' hE₂ τ u) (e'.symm y)) := by
  have hH : ContDiff ℝ ∞ (e'.cutoffCoordChange t' t₂' χ) := e'.contDiff_cutoffCoordChange he'
    (hχ.trans hF) ((e'.symm_image_tsupport_subset_source χ).trans hF₂)
  have hG : ContDiff ℝ ∞ (e'.cutoffCoordChange t₂ t χ') := e'.contDiff_cutoffCoordChange he'
    ((e'.symm_image_tsupport_subset_source χ').trans hE₂) (hχ'.trans hE)
  have hGc : HasCompactSupport (e'.cutoffCoordChange t₂ t χ') :=
    e'.hasCompactSupport_cutoffCoordChange χ'
  obtain ⟨hΦ, hΦc, hΦs⟩ := overlapCutoff_spec he he' ρ φ
  obtain ⟨hΨ, hΨc, hΨs⟩ := overlapCutoff_spec he he' τ ψ
  -- The change of coordinates by `κ`, with the output cutoff `Φ` and the input cutoff `Ψ`.
  obtain ⟨b, T, hT, hbT, hop⟩ :=
    a.toSymbol.exists_isAsymptoticSum_kuranishiTerm_and_smul_quantizeSchwartzValue_comp_eq _
      (contDiffOn_symm_trans_of_mem_maximalAtlas he' he)
      (fun _ hz ↦ (contDiffAt_symm_trans_symm_of_mem_maximalAtlas he' he hz).contDiffWithinAt)
      hΦ hΦc hΦs hΨ hΨc hΨs
  refine ⟨b.frameChange _ _ hH hG hGc, T, hT, ?_, fun u y ↦ ?_⟩
  · rw [← Symbol.inclusion_frameChange hH hG hGc]
    exact hbT.frameChange hH hG hGc
  -- The input `G u` of `Op(b)`; the input of `Op(a)` is `v = ψ · t(s ∘ e⁻¹)`, with
  -- `s = t₂⁻¹ ((τ u) ∘ e')`, and `v ∘ κ = Ψ G u`.
  set v₀ : 𝓢(CoordinateSpace n, V) := HasCompactSupport.toSchwartzMap
    (f := fun y ↦ e'.cutoffCoordChange t₂ t χ' y (u y))
    (hGc.mono fun y hy h ↦ hy (by simp [h]))
    (((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hG).clm_apply (u.smooth ⊤))
  have hv₀ (y : CoordinateSpace n) : v₀ y = e'.cutoffCoordChange t₂ t χ' y (u y) :=
    HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hvκ : ∀ y ∈ (e'.symm.trans e).source,
      e.sectionCutoffPushforwardSchwartz he t ψ ((e.symm_image_tsupport_subset_source ψ).trans hE)
          (t₂.chartCutoffSection he' hE₂ τ u) ((e'.symm.trans e) y) =
        overlapCutoff he he' τ ψ y • v₀ y := fun y hy ↦ by
    rw [hv₀]
    exact sectionCutoffPushforwardSchwartz_chartCutoffSection_apply_trans he he' hE hE₂ ψ hχ'τ u hy
  rw [Symbol.quantizeSchwartzValue_frameChange hH hG hGc u v₀ hv₀, ← hop v₀ _ hvκ (fun z hz ↦
    sectionCutoffPushforwardSchwartz_chartCutoffSection_eq_zero_of_baseSet he he' _ hE₂ τ u hz) y]
  exact cutoffCoordChange_smul_quantizeSchwartzValue_eq he he' hE hF hF₂ φ ψ a hχρ _ y

end OpenPartialHomeomorph
