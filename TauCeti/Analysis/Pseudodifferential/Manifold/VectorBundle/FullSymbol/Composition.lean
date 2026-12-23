/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FullSymbol.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import scripts.DocRoles

set_option doc.verso true

/-!
# The full symbol of a composition of operators between bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E`, $`F`, $`G` smooth complex vector
bundles over $`M` with finite-dimensional model fibres $`V`, $`W` and $`U`. Let $`e` be a chart
whose source lies in the base sets of trivializations $`tE`, $`tF` and $`tG` of the three bundles. A
classical symbol is a full symbol of an operator in the chart $`e` and a pair of frames
({name}`TauCeti.HasSectionChartFullSymbol`) when every compression $`\varphi P \psi` by cutoffs in
the chart agrees with the chart quantization of the symbol modulo order $`-\infty`.

This file shows that if $`b` is a full symbol of $`P : \Gamma(E) \to \Gamma(F)` in $`e`, $`tE`,
$`tF` and $`a` is a full symbol of $`R : \Gamma(F) \to \Gamma(G)` in $`e`, $`tF`, $`tG`, then every
classical symbol $`c \sim \sum_k \operatorname{sharpTerm}(a, b, k)`, an asymptotic sum of the terms
of the composition expansion of $`a` and $`b`, is a full symbol of $`R \circ P` in $`e`, $`tE`,
$`tG` ({forward}`TauCeti.HasSectionChartFullSymbol.comp`). The symbols take values in continuous
$`\mathbb{C}`-linear maps from $`W` to $`U` and continuous $`\mathbb{C}`-linear maps from $`V` to
$`W`, which do not commute, so $`a` stands on the left. In a chart and frames, composition of
operators between bundles thus becomes the composition $`\#` of their full symbols, modulo order
$`-\infty` on both sides, keeping all the lower order terms of the expansion. This is the bundle
form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Composition")}`TauCeti.HasChartFullSymbol.comp`,
and the proofs follow those of
{module -checked}`TauCeti.Analysis.Pseudodifferential.Manifold.FullSymbol.Composition`.

Applied to the two bracketings of a composition $`R \circ Q \circ P` of three operators between
bundles, this shows that the composition of full symbols is associative modulo order $`-\infty`: the
two bracketings $`(a \# b) \# c` and $`a \# (b \# c)` of their full symbols are full symbols of the
same operator, so they are compatible
({forward}`TauCeti.HasSectionChartFullSymbol.isSectionChartSymbolCompatible_sharpTerm_assoc`).

## Proof outline

Fix cutoffs $`\varphi`, $`\psi` in the chart target, a cutoff $`\chi` equal to $`1` near the support
of $`\varphi` and a cutoff $`\chi_2` equal to $`1` on the support of $`\chi`, all read on $`M`
through the chart. Since $`\chi_2 \chi = \chi`,
$`\varphi R P \psi = (\varphi R \chi_2) (\chi P \psi) + \varphi R (1 - \chi) P \psi`, and the second
term has order $`-\infty` by pseudolocality
({forward}`TauCeti.smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators`).
Up to order $`-\infty` the factors of the first term are the chart quantizations of $`a` by
$`\varphi`, $`\chi_2` and of $`b` by $`\chi`, $`\psi`, the frame $`tF` of the middle bundle being
read off and put back in between. Their composition is the chart quantization of $`a \# (\chi b)` by
$`\varphi`, $`\psi`
({forward}`OpenPartialHomeomorph.sectionChartQuantization_comp_sectionChartQuantization`). Where
$`\varphi \ne 0`, the factor $`\chi` is invisible to the terms of the composition expansion, so this
chart quantization agrees with that of $`c` modulo order $`-\infty`
({forward (full := OpenPartialHomeomorph.sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators)}`sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators`
in {name}`OpenPartialHomeomorph`), by
{name}`TauCeti.Symbol.isSmoothing_smulLeft_sharp_sub_of_isAsymptoticSum`.

## Main results

* {forward}`OpenPartialHomeomorph.sectionChartQuantization_comp_sectionChartQuantization`: the
  composition of the chart quantizations of $`a` by $`\varphi`, $`\chi_2` and of $`b` by $`\chi`,
  $`\psi` is the chart quantization of $`a \# (\chi b)` by $`\varphi`, $`\psi`, when $`\chi_2 = 1`
  on the support of $`\chi`.
* {forward (full := OpenPartialHomeomorph.sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators)}`sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators`,
  in the namespace {name}`OpenPartialHomeomorph`: for $`\chi = 1` near the support of $`\varphi` and
  $`c \sim \sum_k \operatorname{sharpTerm}(a, b, k)`, the chart quantizations of $`a \# (\chi b)`
  and of $`c` by $`\varphi`, $`\psi` differ by an operator of order $`-\infty`.
* {forward}`TauCeti.smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators`:
  localizing a composition $`\varphi R P \psi` to $`(\varphi R \chi_2) (\chi P \psi)` costs an
  operator of order $`-\infty`.
* {forward}`TauCeti.HasSectionChartFullSymbol.smul_comp_comp_smul_sub_sectionChartQuantization_sharp_mem`:
  for $`\chi = 1` near the support of $`\varphi`, the compression $`\varphi R P \psi` is the chart
  quantization of $`a \# (\chi b)` by $`\varphi`, $`\psi` up to order $`-\infty`.
* {forward}`TauCeti.HasSectionChartFullSymbol.comp`: the full symbol of a composition in a chart and
  frames is an asymptotic sum of the terms of the composition expansion of the full symbols of the
  factors.
* {forward}`TauCeti.HasSectionChartFullSymbol.isSectionChartSymbolCompatible_sharpTerm_assoc`:
  *associativity* of the composition of full symbols in a chart and frames, modulo order $`-\infty`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1, Theorem 18.1.8
  and Definition 18.1.20 (with the bundle version in §18.1).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §2 and §8.
-/

public section

noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}

namespace OpenPartialHomeomorph

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (tE : Trivialization V (π V E)) [MemTrivializationAtlas tE]
  (tF : Trivialization W (π W F)) [MemTrivializationAtlas tF]
  (tG : Trivialization U (π U G)) [MemTrivializationAtlas tG]

include he

/-- *The composition of two chart quantizations between bundles.* Let {lean}`χ₂` be equal to $`1` on
the support of {lean}`χ`. The composition of the chart quantization of {lean}`a` by {lean}`φ` and
{lean}`χ₂` in the frames {lean}`tF`, {lean}`tG` with that of {lean}`b` by {lean}`χ` and {lean}`ψ` in
the frames {lean}`tE`, {lean}`tF` is the chart quantization by {lean}`φ` and {lean}`ψ` in the frames
{lean}`tE`, {lean}`tG` of the composition symbol $`a \# (\chi b)`, the symbol of
$`\operatorname{Op}(a) \chi \operatorname{Op}(b)`: the frame {lean}`tF` read off by the left factor
undoes the one put back by the right factor. -/
theorem sectionChartQuantization_comp_sectionChartQuantization
    {φ ψ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ tG.baseSet)
    (hχ₂ : e.symm '' tsupport χ₂ ⊆ tF.baseSet) (hχ : e.symm '' tsupport χ ⊆ tF.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ tE.baseSet) (hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1)
    (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m) :
    e.sectionChartQuantization he tF tG φ χ₂ hφ hχ₂ a ∘ₗ
        e.sectionChartQuantization he tE tF χ ψ hχ hψ b =
      e.sectionChartQuantization he tE tG φ ψ hφ hψ (a.sharp (ClassicalSymbol.smulLeft
          (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
          (χ.hasCompactSupport.comp_left Complex.ofReal_zero))) := by
  have hcs : (Symbol.smulLeft (Complex.ofRealCLM.contDiff.comp χ.contDiff)
      b.toSymbol).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_smulLeft _
      (χ.hasCompactSupport.comp_left Complex.ofReal_zero) _
  ext s x
  by_cases hx : x ∈ e.source
  · -- Read in the chart and the frame `tF`, the input of `Op(a)` is `χ₂ · χ Op(b) w = Op(χ b) w`,
    -- for the reading `w = ψ · tE(s ∘ e⁻¹)` of `s`.
    set w := e.sectionCutoffPushforwardSchwartz he tE ψ hψ s
    have hv : e.sectionCutoffPushforwardSchwartz he tF χ₂ hχ₂
        (e.sectionChartQuantization he tE tF χ ψ hχ hψ b s) =
        (hcs.hasCompactSupport_quantizeSchwartzValue w).toSchwartzMap
          ((Symbol.smulLeft _ b.toSymbol).contDiff_quantizeSchwartzValue w) := by
      ext y
      rw [sectionCutoffPushforwardSchwartz_apply, HasCompactSupport.toSchwartzMap_toFun,
        Symbol.quantizeSchwartzValue_smulLeft]
      by_cases hy : y ∈ e.target
      · rw [sectionChartQuantization_apply_of_mem he tE tF χ ψ hχ hψ b s (e.map_target hy),
          e.right_inv hy]
        by_cases hχy : χ y = 0
        · simp [hχy]
        · rw [hχ₂χ y (subset_tsupport _ hχy), one_smul,
            tF.continuousLinearMapAt_symmL (hχ (mem_image_of_mem _ (subset_tsupport _ hχy)))]
          simp [w]
      · have hχy : χ y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (χ.tsupport_subset h)
        have hχ₂y : χ₂ y = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hy (χ₂.tsupport_subset h)
        simp [hχy, hχ₂y]
    rw [LinearMap.comp_apply, sectionChartQuantization_apply_of_mem he tF tG φ χ₂ hφ hχ₂ a _ hx, hv,
      sectionChartQuantization_apply_of_mem he tE tG φ ψ hφ hψ _ s hx,
      ClassicalSymbol.toSymbol_sharp, Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue]
    simp only [ClassicalSymbol.toSymbol_smulLeft, w]
  · rw [LinearMap.comp_apply, sectionChartQuantization_apply_of_notMem he tF tG φ χ₂ hφ hχ₂ a _ hx,
      sectionChartQuantization_apply_of_notMem he tE tG φ ψ hφ hψ _ s hx]

/-- *Localized chart quantizations of a composition symbol between bundles.* Let {lean}`χ` be equal
to $`1` near the support of {lean}`φ`, and let $`c \sim \sum_k \operatorname{sharpTerm}(a, b, k)` be
a classical symbol with the composition expansion of {lean}`a` and {lean}`b`. Then the chart
quantizations of $`a \# (\chi b)` and of {lean}`c` by {lean}`φ` and {lean}`ψ` differ by an operator
of order $`-\infty`: where $`\varphi \ne 0`, the factor {lean}`χ` is invisible to the terms of the
expansion. -/
theorem sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators
    {φ ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ tG.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ tE.baseSet) (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1)
    (a : ClassicalSymbol n W U m') (b : ClassicalSymbol n V W m)
    {c : ClassicalSymbol n V U (m' + m)}
    (hc : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) c.toSymbol) (a.toSymbol.sharpTerm b.toSymbol)) :
    e.sectionChartQuantization he tE tG φ ψ hφ hψ (a.sharp (ClassicalSymbol.smulLeft
        (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
        (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
          (χ.hasCompactSupport.comp_left Complex.ofReal_zero))) -
        e.sectionChartQuantization he tE tG φ ψ hφ hψ c ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- A smooth `θ` equal to `1` near the support of `φ`, with `χ = 1` near the support of `θ`.
  obtain ⟨N, hN, hφN, hNχ⟩ := mem_nhdsSet_iff_exists.1 hχφ
  obtain ⟨θ, hθ, -, hθφ, -, hθN⟩ :=
    IsCompact.exists_contDiff_cutoff_eventuallyEq_one φ.hasCompactSupport.isCompact hN hφN
  have hθc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ θ) := Complex.ofRealCLM.contDiff.comp hθ
  have hχc : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ⇑χ) := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hcs := ClassicalSymbol.hasCompactSpatialSupport_smulLeft hχc b
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero)
  set d := a.sharp (ClassicalSymbol.smulLeft hχc b) hcs
  -- Since `θ = 1` on the support of `φ`, the difference is the chart quantization of `θ (d - c)`.
  rw [show e.sectionChartQuantization he tE tG φ ψ hφ hψ d -
        e.sectionChartQuantization he tE tG φ ψ hφ hψ c =
      e.sectionChartQuantization he tE tG φ ψ hφ hψ (ClassicalSymbol.smulLeft hθc (d - c)) by
    rw [e.sectionChartQuantization_smulLeft he tE tG φ ψ hφ hψ (d - c) hθc
        fun y hy ↦ by simp [(hθφ y hy).self_of_nhds],
      e.sectionChartQuantization_eq_add he tE tG φ ψ hφ hψ d (b := c) (c := d - c)
        (by rw [ClassicalSymbol.toSymbol_sub, Symbol.coefficient_sub, add_sub_cancel]),
      add_sub_cancel_left]]
  refine e.sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators he tE tG φ ψ hφ
    hψ ?_
  -- `θ (a # (χ b) - c)` is a smoothing symbol, since `χ = 1` near the support of `θ`.
  have hχθ : ∀ᶠ y in 𝓝ˢ (tsupport (Complex.ofRealCLM ∘ θ)), (Complex.ofRealCLM ∘ χ) y = 1 :=
    mem_nhdsSet_iff_exists.2 ⟨N, hN, (tsupport_comp_subset Complex.ofReal_zero _).trans hθN,
      fun y hy ↦ by simp [hNχ hy]⟩
  rw [ClassicalSymbol.toSymbol_smulLeft, ClassicalSymbol.toSymbol_sub,
    ClassicalSymbol.toSymbol_sharp]
  exact Symbol.isSmoothing_smulLeft_sharp_sub_of_isAsymptoticSum hc hθc hχθ hcs fun x ξ ↦ by
    rw [ClassicalSymbol.toSymbol_smulLeft, Symbol.coefficient_smulLeft]

end OpenPartialHomeomorph

namespace TauCeti

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {μ μ' : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
/-- *Localizing a composition between bundles.* Let {lean}`χ` be equal to $`1` near the support of
{lean}`φ` and {lean}`χ₂` equal to $`1` on the support of {lean}`χ`, all read on {lean}`M` through
the chart. Then $`\varphi R P \psi` and $`(\varphi R \chi_2) (\chi P \psi)` differ by an operator of
order $`-\infty`: their difference is $`\varphi R (1 - \chi) P \psi`, and $`\varphi R (1 - \chi)`
has order $`-\infty` by pseudolocality. -/
theorem smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators
    (hR : R ∈ sectionClassicalPseudodifferentialOperators μ')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators μ)
    {φ ψ χ χ₂ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1)
    (hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1) :
    e.complexCutoffPullback he φ 1 •
        ((R ∘ₗ P) ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
      (e.complexCutoffPullback he φ 1 •
          (R ∘ₗ (e.complexCutoffPullback he χ₂ 1 • LinearMap.id))) ∘ₗ
        (e.complexCutoffPullback he χ 1 •
          (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id))) ∈
      sectionSmoothingPseudodifferentialOperators := by
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set X := e.complexCutoffPullback he χ 1
  set X₂ := e.complexCutoffPullback he χ₂ 1
  -- Since `χ₂ χ = χ`, the difference is `φ R (1 - χ) P ψ`.
  have hX₂X : X₂ * X = X := by
    rw [mul_comm]
    exact e.complexCutoffPullback_one_mul_complexCutoffPullback_one_of_tsupport_subset he
      fun y hy ↦ hχ₂χ y hy
  have hsplit : Φ • ((R ∘ₗ P) ∘ₗ (Ψ • LinearMap.id)) =
      (Φ • (R ∘ₗ (X₂ • LinearMap.id))) ∘ₗ (X • (P ∘ₗ (Ψ • LinearMap.id))) +
        (Φ • (R ∘ₗ ((1 - X) • LinearMap.id))) ∘ₗ (P ∘ₗ (Ψ • LinearMap.id)) := by
    have hv (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) : X₂ • X • v + (1 - X) • v = v := by
      rw [smul_smul, hX₂X, ← add_smul, add_sub_cancel, one_smul]
    ext s : 1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    rw [← smul_add, ← map_add, hv]
  rw [hsplit, add_sub_cancel_left]
  exact comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
    (smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hR
      (e.disjoint_tsupport_complexCutoffPullback_one_sub he hχφ))
    (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP _)

variable {tE : Trivialization V (π V E)} [MemTrivializationAtlas tE]
  {tF : Trivialization W (π W F)} [MemTrivializationAtlas tF]
  {tG : Trivialization U (π U G)} [MemTrivializationAtlas tG]
  {hE : e.source ⊆ tE.baseSet} {hF : e.source ⊆ tF.baseSet} {hG : e.source ⊆ tG.baseSet}

/-- *A localized composition between bundles.* Let $`P : \Gamma(E) \to \Gamma(F)` and
$`R : \Gamma(F) \to \Gamma(G)` be classical pseudodifferential operators with full symbols {lean}`b`
in the chart {lean}`e` and the frames {lean}`tE`, {lean}`tF`, and {lean}`a` in {lean}`e` and the
frames {lean}`tF`, {lean}`tG`, and let {lean}`χ` be equal to $`1` near the support of {lean}`φ`.
Then the compression $`\varphi R P \psi` and the chart quantization of $`a \# (\chi b)` by {lean}`φ`
and {lean}`ψ` in the frames {lean}`tE`, {lean}`tG` differ by an operator of order $`-\infty`. -/
theorem HasSectionChartFullSymbol.smul_comp_comp_smul_sub_sectionChartQuantization_sharp_mem
    (hR : R ∈ sectionClassicalPseudodifferentialOperators μ')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators μ) {a : ClassicalSymbol n W U m'}
    {b : ClassicalSymbol n V W m} (ha : HasSectionChartFullSymbol R he tF hF tG hG a)
    (hb : HasSectionChartFullSymbol P he tE hE tF hF b) {φ ψ χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hχφ : ∀ᶠ y in 𝓝ˢ (tsupport φ), χ y = 1) :
    e.complexCutoffPullback he φ 1 •
        ((R ∘ₗ P) ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) -
      e.sectionChartQuantization he tE tG φ ψ ((e.symm_image_tsupport_subset_source φ).trans hG)
        ((e.symm_image_tsupport_subset_source ψ).trans hE)
        (a.sharp (ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
          (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
            (χ.hasCompactSupport.comp_left Complex.ofReal_zero))) ∈
      sectionSmoothingPseudodifferentialOperators := by
  -- A cutoff `χ₂` equal to `1` on the support of `χ`.
  obtain ⟨χ₂, hχ₂, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) χ.hasCompactSupport.isCompact χ.tsupport_subset
  have hχ₂χ : ∀ y ∈ tsupport χ, χ₂ y = 1 := fun y hy ↦ hχ₂.self_of_nhdsSet y hy
  set Φ := e.complexCutoffPullback he φ 1
  set Ψ := e.complexCutoffPullback he ψ 1
  set X := e.complexCutoffPullback he χ 1
  set X₂ := e.complexCutoffPullback he χ₂ 1
  set A := e.sectionChartQuantization he tF tG φ χ₂
    ((e.symm_image_tsupport_subset_source φ).trans hG)
    ((e.symm_image_tsupport_subset_source χ₂).trans hF) a
  set B := e.sectionChartQuantization he tE tF χ ψ
    ((e.symm_image_tsupport_subset_source χ).trans hF)
    ((e.symm_image_tsupport_subset_source ψ).trans hE) b
  -- Up to order `-∞`, `φ R P ψ` is `(φ R χ₂) (χ P ψ)`, whose factors are `A` and `B` up to order
  -- `-∞`, and `A B` is the chart quantization of `a # (χ b)`.
  rw [← e.sectionChartQuantization_comp_sectionChartQuantization he tE tF tG _
      ((e.symm_image_tsupport_subset_source χ₂).trans hF)
      ((e.symm_image_tsupport_subset_source χ).trans hF) _ hχ₂χ a b,
    show Φ • ((R ∘ₗ P) ∘ₗ (Ψ • LinearMap.id)) - A ∘ₗ B =
      (Φ • ((R ∘ₗ P) ∘ₗ (Ψ • LinearMap.id)) -
          (Φ • (R ∘ₗ (X₂ • LinearMap.id))) ∘ₗ (X • (P ∘ₗ (Ψ • LinearMap.id)))) +
        (Φ • (R ∘ₗ (X₂ • LinearMap.id)) - A) ∘ₗ (X • (P ∘ₗ (Ψ • LinearMap.id))) +
        A ∘ₗ (X • (P ∘ₗ (Ψ • LinearMap.id)) - B) by
    rw [LinearMap.sub_comp, LinearMap.comp_sub]
    abel]
  exact add_mem (add_mem
    (smul_comp_comp_smul_sub_comp_mem_sectionSmoothingPseudodifferentialOperators hR hP hχφ hχ₂χ)
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_left
      (hasSectionChartFullSymbol_iff.1 ha φ χ₂)
      (smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP Ψ) X)))
    (comp_mem_sectionSmoothingPseudodifferentialOperators_of_right
      (e.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators he _ _ _ _ _ _ a)
      (hasSectionChartFullSymbol_iff.1 hb χ ψ))

/-- *The full symbol of a composition between bundles.* Let $`P : \Gamma(E) \to \Gamma(F)` and
$`R : \Gamma(F) \to \Gamma(G)` be classical pseudodifferential operators with full symbols {lean}`b`
in the chart {lean}`e` and the frames {lean}`tE`, {lean}`tF`, and {lean}`a` in {lean}`e` and the
frames {lean}`tF`, {lean}`tG`. Then every classical symbol {lean}`c` with
$`c \sim \sum_k \operatorname{sharpTerm}(a, b, k)`, an asymptotic sum of the terms
$`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w b` of the composition
expansion of {lean}`a` and {lean}`b`, is a full symbol of $`R \circ P` in {lean}`e` and the frames
{lean}`tE`, {lean}`tG`. -/
theorem HasSectionChartFullSymbol.comp (hR : R ∈ sectionClassicalPseudodifferentialOperators μ')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators μ) {a : ClassicalSymbol n W U m'}
    {b : ClassicalSymbol n V W m} {c : ClassicalSymbol n V U (m' + m)}
    (ha : HasSectionChartFullSymbol R he tF hF tG hG a)
    (hb : HasSectionChartFullSymbol P he tE hE tF hF b)
    (hc : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) c.toSymbol) (a.toSymbol.sharpTerm b.toSymbol)) :
    HasSectionChartFullSymbol (R ∘ₗ P) he tE hE tG hG c := by
  refine hasSectionChartFullSymbol_iff.2 fun φ ψ ↦ ?_
  -- A cutoff `χ` equal to `1` near the support of `φ`; where `φ ≠ 0`, the chart quantizations of
  -- `a # (χ b)` and of `c` agree up to order `-∞`.
  obtain ⟨χ, hχ, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨e.target, e.open_target⟩)
    (n := ⊤) φ.hasCompactSupport.isCompact φ.tsupport_subset
  rw [← sub_add_sub_cancel _ (e.sectionChartQuantization he tE tG φ ψ
    ((e.symm_image_tsupport_subset_source φ).trans hG)
    ((e.symm_image_tsupport_subset_source ψ).trans hE)
    (a.sharp (ClassicalSymbol.smulLeft (Complex.ofRealCLM.contDiff.comp χ.contDiff) b)
      (ClassicalSymbol.hasCompactSpatialSupport_smulLeft _ b
        (χ.hasCompactSupport.comp_left Complex.ofReal_zero))))]
  exact add_mem (ha.smul_comp_comp_smul_sub_sectionChartQuantization_sharp_mem hR hP hb hχ)
    (e.sectionChartQuantization_sharp_smulLeft_sub_mem_sectionSmoothingPseudodifferentialOperators
      he tE tG _ _ hχ a b hc)

/-- *Associativity of the composition of full symbols between bundles.* Let
$`P : \Gamma(E) \to \Gamma(F)`, $`Q : \Gamma(F) \to \Gamma(G)` and $`R : \Gamma(G) \to \Gamma(H)` be
classical pseudodifferential operators with full symbols {lean}`c`, {lean}`b` and {lean}`a` in the
chart {lean}`e` and the frames {lean}`tE`, {lean}`tF`, {lean}`tG`, {lean}`tH`, and let
$`d \sim \sum_k \operatorname{sharpTerm}(a, b, k)` and
$`d' \sim \sum_k \operatorname{sharpTerm}(b, c, k)` be asymptotic sums of the composition expansions
of {lean}`a` with {lean}`b` and of {lean}`b` with {lean}`c`. Then every asymptotic sum
$`f \sim \sum_k \operatorname{sharpTerm}(d, c, k)`, a bracketing $`(a \# b) \# c`, is compatible in
{lean}`e`, {lean}`tE`, {lean}`tH` with every asymptotic sum
$`f' \sim \sum_k \operatorname{sharpTerm}(a, d', k)`, a bracketing $`a \# (b \# c)`: their chart
quantizations agree modulo order $`-\infty`. Both are full symbols of $`R \circ Q \circ P`. -/
theorem HasSectionChartFullSymbol.isSectionChartSymbolCompatible_sharpTerm_assoc
    {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U'] [FiniteDimensional ℂ U']
    {H : M → Type*} [TopologicalSpace (TotalSpace U' H)] [∀ x, AddCommGroup (H x)]
    [∀ x, Module ℝ (H x)] [∀ x, Module ℂ (H x)] [∀ x, TopologicalSpace (H x)] [FiberBundle U' H]
    [VectorBundle ℝ U' H] [VectorBundle ℂ U' H]
    [ContMDiffVectorBundle ∞ U' H 𝓘(ℝ, CoordinateSpace n)]
    {tH : Trivialization U' (π U' H)} [MemTrivializationAtlas tH] {hH : e.source ⊆ tH.baseSet}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U', H⟯}
    {μ'' m'' : ℝ} (hR : R ∈ sectionClassicalPseudodifferentialOperators μ'')
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators μ')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators μ) {a : ClassicalSymbol n U U' m''}
    {b : ClassicalSymbol n W U m'} {c : ClassicalSymbol n V W m}
    {d : ClassicalSymbol n W U' (m'' + m')} {d' : ClassicalSymbol n V U (m' + m)}
    {f : ClassicalSymbol n V U' (m'' + m' + m)} {f' : ClassicalSymbol n V U' (m'' + (m' + m))}
    (ha : HasSectionChartFullSymbol R he tG hG tH hH a)
    (hb : HasSectionChartFullSymbol Q he tF hF tG hG b)
    (hc : HasSectionChartFullSymbol P he tE hE tF hF c)
    (hd : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m'' + m' - k)
      (Symbol.inclusion (by simp) d.toSymbol) (a.toSymbol.sharpTerm b.toSymbol))
    (hd' : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m' + m - k)
      (Symbol.inclusion (by simp) d'.toSymbol) (b.toSymbol.sharpTerm c.toSymbol))
    (hf : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m'' + m' + m - k)
      (Symbol.inclusion (by simp) f.toSymbol) (d.toSymbol.sharpTerm c.toSymbol))
    (hf' : Symbol.IsAsymptoticSum (m := fun k : ℕ ↦ m'' + (m' + m) - k)
      (Symbol.inclusion (by simp) f'.toSymbol) (a.toSymbol.sharpTerm d'.toSymbol)) :
    IsSectionChartSymbolCompatible he tE hE tH hH f he tE hE tH hH f' := by
  have hf₁ := (ha.comp hR hQ hb hd).comp
    (comp_mem_sectionClassicalPseudodifferentialOperators hR hQ) hP hc hf
  have hf₂ := ha.comp hR (comp_mem_sectionClassicalPseudodifferentialOperators hQ hP)
    (hb.comp hQ hP hc hd') hf'
  rw [LinearMap.comp_assoc] at hf₁
  exact hf₁.isSectionChartSymbolCompatible hf₂

end TauCeti
