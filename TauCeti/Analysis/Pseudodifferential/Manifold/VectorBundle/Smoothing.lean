/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
import TauCeti.Topology.Algebra.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Operators of order $`-\infty` between vector bundles and pseudolocality

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and let $`E`, $`F` be smooth complex vector
bundles over $`M` with model fibres $`V` and $`W`. The *operators of order $`-\infty`* from the
smooth sections of $`E` to those of $`F` are the classical pseudodifferential operators between the
bundles of every real order ({forward}`TauCeti.sectionSmoothingPseudodifferentialOperators`). This
is the bundle version of {name}`TauCeti.smoothingPseudodifferentialOperators`, and the class modulo
which parametrices of elliptic operators $`\Gamma(E) \to \Gamma(F)` invert them.

An operator has order $`-\infty` exactly when it is properly supported and all its matrix entries
$`f \mapsto \chi \, \ell(t'(P(f \psi t^{-1} v)))` in cut-off frames ({name}`TauCeti.sectionEntry`)
have order $`-\infty`
({forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`). In a chart
over which both bundles are trivial, the compression of an operator of order $`-\infty` is the
quantization of a smoothing symbol with values in continuous $`\mathbb{C}`-linear maps from $`V` to
$`W` ({forward}`TauCeti.exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection`), so
every symbol quantizing to such a compression is smoothing
({forward}`TauCeti.isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`). Conversely,
an operator equal to its localization in such a chart, with a smoothing chart symbol, has order
$`-\infty`
({forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_quantizeSchwartzValue_eq`).
The operators of order $`-\infty` form a two-sided ideal: composing one with a classical
pseudodifferential operator on either side, through a bundle of finite rank, gives an operator of
order $`-\infty` ({forward}`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_left`,
{forward}`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_right`), since the orders
of a composition add ({name}`TauCeti.comp_mem_sectionClassicalPseudodifferentialOperators`).

The patching of pseudodifferential operators between bundles from local data rests on
*pseudolocality* (Hörmander III, §18.1; Melrose, §5.3): if $`P` is a classical pseudodifferential
operator between the bundles and $`f`, $`g` are smooth functions with disjoint supports, then
$`s \mapsto f \, P(g s)` has order $`-\infty`
({forward}`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`). Its entries are
$`f` times the entries of $`P` times $`g`, so this is the scalar pseudolocality
{name}`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators` entry by entry.

## Main definitions

* {forward}`TauCeti.sectionSmoothingPseudodifferentialOperators`: the operators of order $`-\infty`
  from $`\Gamma(E)` to $`\Gamma(F)`.

## Main results

* {forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`: an operator
  has order $`-\infty` exactly when it is properly supported and its entries have order $`-\infty`.
* {forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_forall_mem`: an operator has
  order $`-\infty` exactly when it has every order $`m - N`, $`N \in \mathbb{N}`.
* {forward}`TauCeti.exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection`,
  {forward}`TauCeti.isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`: the chart
  compressions of an operator of order $`-\infty` are quantizations of smoothing symbols.
* {forward (full := OpenPartialHomeomorph.sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators)}`sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`,
  in the namespace {name}`OpenPartialHomeomorph`: chart quantizations of smoothing symbols have
  order $`-\infty`.
* {forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_quantizeSchwartzValue_eq`: an
  operator localized in a chart with a smoothing chart symbol has order $`-\infty`.
* {forward}`TauCeti.smul_mem_sectionSmoothingPseudodifferentialOperators`,
  {forward}`TauCeti.comp_smul_mem_sectionSmoothingPseudodifferentialOperators`: multiplying by
  smooth functions on either side keeps the order $`-\infty`.
* {forward (full := TauCeti.toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators)}`toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators`:
  a scalar operator of order $`-\infty` read through a cut-off frame coefficient and tensored with a
  smooth section is an operator of order $`-\infty` between the bundles.
* {forward}`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_left`,
  {forward}`TauCeti.comp_mem_sectionSmoothingPseudodifferentialOperators_of_right`: the operators of
  order $`-\infty` form a two-sided ideal under composition with classical pseudodifferential
  operators.
* {forward}`TauCeti.smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`: pseudolocality.
* {forward}`TauCeti.smul_sub_smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators`:
  localization, $`\rho P` and $`\rho P \chi` differ by an operator of order $`-\infty` when
  $`\chi = 1` near the support of $`\rho`.
* {forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_smul_comp_smul_mem`:
  order $`-\infty` is local, decided by the compressions $`\varphi P \psi` by cutoffs in the charts
  of a covering family.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1
  (pseudodifferential operators on manifolds and between sections of vector bundles).
* R. Melrose, _Introduction to Microlocal Analysis_, §5.3.
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Distributions Manifold SchwartzMap Topology

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

namespace TauCeti

/-! ### Operators of order $`-\infty` -/

/-- The *operators of order $`-\infty`* from the smooth sections of {lean}`E` to those of {lean}`F`:
the classical pseudodifferential operators between the bundles of every real order. Their entries in
cut-off frames are the operators of order $`-\infty` on {lean}`M`
({forward}`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry`). -/
def sectionSmoothingPseudodifferentialOperators :
    Submodule ℂ
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  ⨅ m : ℝ, sectionClassicalPseudodifferentialOperators m

theorem mem_sectionSmoothingPseudodifferentialOperators_iff :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔
      ∀ m : ℝ, P ∈ sectionClassicalPseudodifferentialOperators m :=
  Submodule.mem_iInf _

/-- An operator of order $`-\infty` between bundles is a classical pseudodifferential operator of
every order {lean}`m`. -/
theorem sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    (m : ℝ) :
    sectionSmoothingPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) ≤ sectionClassicalPseudodifferentialOperators m :=
  iInf_le _ m

/-- *Operators of order $`-\infty` in frames.* An operator between bundles has order $`-\infty`
exactly when it is properly supported and, for all trivializations $`t` of {lean}`E` and $`t'` of
{lean}`F` in their atlases, real smooth functions $`\psi` and $`\chi` supported in their base sets,
vectors $`v` of the model fibre of {lean}`E` and complex-linear functionals $`\mathcal{l}` on the
model fibre of {lean}`F`, its entry $`f \mapsto \chi \, \ell(t'(P(f \psi t^{-1} v)))` is an operator
of order $`-\infty` on {lean}`M`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔ IsSectionProperlySupported P ∧
      ∀ (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
        (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
        (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ),
        sectionEntry t ψ hψ v t' χ hχ ℓ P ∈ smoothingPseudodifferentialOperators := by
  simp only [mem_sectionSmoothingPseudodifferentialOperators_iff,
    mem_sectionClassicalPseudodifferentialOperators_iff,
    mem_smoothingPseudodifferentialOperators_iff]
  exact ⟨fun hP ↦ ⟨(hP 0).1, fun t _ ψ hψ v t' _ χ hχ ℓ m ↦ (hP m).2 t ψ hψ v t' χ hχ ℓ⟩,
    fun hP m ↦ ⟨hP.1, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ hP.2 t ψ hψ v t' χ hχ ℓ m⟩⟩

/-- *Operators of order $`-\infty` through the orders $`m - N`.* For any real {lean}`m`, an operator
between bundles has order $`-\infty` exactly when it is a classical pseudodifferential operator of
order $`m - N` for every natural number $`N`. Classical orders only embed in integer steps, so this
is not the definition: its entries have order $`m - N` for every $`N`, hence order $`-\infty`
({name}`TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_mem`). -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_forall_mem (m : ℝ) :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔
      ∀ N : ℕ, P ∈ sectionClassicalPseudodifferentialOperators (m - N) := by
  refine ⟨fun hP N ↦
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators _ hP,
    fun h ↦ mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
      ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1 (h 0)).1,
        fun t _ ψ hψ v t' _ χ hχ ℓ ↦ (mem_smoothingPseudodifferentialOperators_iff_forall_mem m).2
          fun N ↦ (mem_sectionClassicalPseudodifferentialOperators_iff.1 (h N)).2 t ψ hψ v t' χ hχ
            ℓ⟩⟩

/-- *Multiplication on the left.* If {lean}`P` has order $`-\infty` between bundles, then so does
$`s \mapsto g P s` for every complex-valued smooth function {lean}`g`. -/
theorem smul_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    g • P ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    smul_mem_sectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) g

/-- *Multiplication on the right.* If {lean}`P` has order $`-\infty` between bundles, then so does
$`s \mapsto P(g s)` for every complex-valued smooth function {lean}`g`. -/
theorem comp_smul_mem_sectionSmoothingPseudodifferentialOperators
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    P ∘ₗ (g • LinearMap.id) ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    comp_smul_mem_sectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) g

/-- *Scalar operators of order $`-\infty` tensored with cut-off frames.* For an operator {lean}`A`
of order $`-\infty` on the complex-valued smooth functions on {lean}`M`, a cut-off frame coefficient
$`\rho \mathcal{l}(t s)` of the sections $`s` of {lean}`E` and a smooth section {lean}`σ` of
{lean}`F`, the operator $`s \mapsto A (\rho \mathcal{l}(t s)) \sigma` has order $`-\infty` between
the bundles. -/
theorem toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionSmoothingPseudodifferentialOperators
    {A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ smoothingPseudodifferentialOperators)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ t.cutoffFrameCoeff ρ hρ ℓ ∈
      sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      (mem_smoothingPseudodifferentialOperators_iff.1 hA m) t ρ hρ ℓ σ

/-- *Operators of order $`-\infty` in charts.* Let {lean}`P` have order $`-\infty` between bundles,
{lean}`e` a chart of the maximal atlas whose source lies in the base sets of trivializations
{lean}`t` of {lean}`E` and {lean}`t'` of {lean}`F`, and {lean}`φ`, {lean}`ψ` cutoffs with compact
supports in the chart target. Then for every real {lean}`m` the compression

$`u \mapsto \varphi \cdot t' (P (t^{-1} ((\psi u) \circ e))) \circ e^{-1}`

of {lean}`P` agrees on Schwartz functions $`u : \mathbb{R}^n \to V` with the quantization
$`\operatorname{Op}(r)` of a smoothing symbol $`r` of order {lean}`m` with values in
{lean}`V →L[ℂ] W`. -/
theorem exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (m : ℝ) :
    ∃ r : Symbol n V W m, r.IsSmoothing ∧
      ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
        quantizeSchwartzValue r.coefficient u y =
          φ y • t'.continuousLinearMapAt ℂ (e.symm y)
            (P (t.chartCutoffSection he hE ψ u) (e.symm y)) := by
  -- The chart symbols of order `m` and of every order `m'` have the same quantization, hence the
  -- same coefficient.
  obtain ⟨a, ha⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m) t' hF φ ψ
  refine ⟨a.toSymbol,
    Symbol.isSmoothing_iff_forall_exists_quantizeSchwartzValue_eq.2 fun m' ↦ ?_, ha⟩
  obtain ⟨b, hb⟩ := exists_quantizeSchwartzValue_eq_apply_chartCutoffSection he t hE
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP m') t' hF φ ψ
  exact ⟨b.toSymbol, fun u _ ↦ funext fun y ↦ (hb u y).trans (ha u y).symm⟩

/-- *The chart symbols of an operator of order $`-\infty` are smoothing.* If {lean}`P` has order
$`-\infty` between bundles, then every symbol whose quantization is the compression
$`u \mapsto \varphi \cdot t' (P (t^{-1} ((\psi u) \circ e))) \circ e^{-1}` of {lean}`P` in a chart
over which both bundles are trivial is smoothing: it has the coefficient of the smoothing symbol
given by {name}`TauCeti.exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection`. -/
theorem isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {m : ℝ} {a : Symbol n V W m}
    (ha : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y))) :
    a.IsSmoothing := by
  obtain ⟨r, hr, hrq⟩ :=
    exists_isSmoothing_quantizeSchwartzValue_eq_apply_chartCutoffSection hP he t hE t' hF φ ψ m
  have hcoeff : r.coefficient = a.coefficient :=
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun y ↦ (hrq u y).trans (ha u y).symm
  exact hr.of_coefficient_eq hcoeff.symm

end TauCeti

namespace OpenPartialHomeomorph

/-- *Chart quantizations of smoothing symbols have order $`-\infty`.* If the full symbol of the
classical symbol {lean}`a` is smoothing, then its chart quantization by cutoffs {lean}`φ`, {lean}`ψ`
in a chart and frames of {lean}`E` and {lean}`F` has order $`-\infty` between the bundles. -/
theorem sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t.baseSet) {m : ℝ} {a : ClassicalSymbol n V W m}
    (ha : a.toSymbol.IsSmoothing) :
    e.sectionChartQuantization he t t' φ ψ hφ hψ a ∈
      sectionSmoothingPseudodifferentialOperators := by
  refine mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun μ ↦ ?_
  -- In order `μ`, `a` has the full symbol of a classical symbol `b` of order `μ`.
  obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1 ha μ
  rw [e.sectionChartQuantization_congr he t t' φ ψ hφ hψ a
    (b := ClassicalSymbol.ofIsSmoothing b (ha.of_coefficient_eq hb))
    (by rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hb])]
  exact e.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators he _ _ _ _ _ _ _

end OpenPartialHomeomorph

namespace TauCeti

/-- *An operator localized in a chart with a smoothing chart symbol has order $`-\infty`.* Let
{lean}`e` be a chart whose source lies in the base sets of trivializations {lean}`t` of {lean}`E`
and {lean}`t'` of {lean}`F`, and let {lean}`P` be an operator between the bundles equal to its
localization $`s \mapsto \varphi \cdot P(\psi s)` by cutoffs {lean}`φ` and {lean}`ψ` in {lean}`e`,
read on {lean}`M`. If the compression
$`u \mapsto \varphi \cdot t' (P (t^{-1} ((\psi u) \circ e))) \circ e^{-1}` of {lean}`P` is the
quantization of a smoothing symbol, then {lean}`P` has order $`-\infty`. This is a converse of
{name}`TauCeti.isSmoothing_of_quantizeSchwartzValue_eq_apply_chartCutoffSection`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_quantizeSchwartzValue_eq
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : Trivialization V (π V E)} [MemTrivializationAtlas t] (hE : e.source ⊆ t.baseSet)
    {t' : Trivialization W (π W F)} [MemTrivializationAtlas t'] (hF : e.source ⊆ t'.baseSet)
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hP : e.complexCutoffPullback he φ 1 • (P ∘ₗ (e.complexCutoffPullback he ψ 1 • LinearMap.id)) =
      P)
    {m : ℝ} {a : Symbol n V W m} (ha : a.IsSmoothing)
    (hop : ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
      quantizeSchwartzValue a.coefficient u y =
        φ y • t'.continuousLinearMapAt ℂ (e.symm y)
          (P (t.chartCutoffSection he hE ψ u) (e.symm y))) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  -- `P` is the chart quantization, localized by cutoffs equal to `1` near the supports of `φ` and
  -- `ψ`, of the symbol `a` seen as a classical symbol of any order.
  obtain ⟨φ₁, hφ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨ψ₁, hψ₁, -⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  rw [← hP, ← e.sectionChartQuantization_eq_smul_comp_comp_smul he t t' hE hF
    (a := ClassicalSymbol.ofIsSmoothing a ha)
    (fun u y ↦ by rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hop])
    (fun y hy ↦ hφ₁.self_of_nhdsSet y hy) (fun y hy ↦ hψ₁.self_of_nhdsSet y hy)]
  exact e.sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators he t t' _ _ _ _
    (by rwa [ClassicalSymbol.toSymbol_ofIsSmoothing])

/-! ### Pseudolocality -/

omit [T2Space M] in
/-- The entries of $`s \mapsto f \, P(g s)` are the entries of {lean}`P`, multiplied by {lean}`f` on
the left and by {lean}`g` on the right. -/
theorem sectionEntry_smul_comp_smul (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ : tsupport ψ ⊆ t.baseSet) (v : V)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ)
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    sectionEntry t ψ hψ v t' χ hχ ℓ (f • (P ∘ₗ (g • LinearMap.id))) =
      LinearMap.mulLeft ℂ f ∘ₗ sectionEntry t ψ hψ v t' χ hχ ℓ P ∘ₗ LinearMap.mulLeft ℂ g := by
  ext u x
  simp [mul_smul, mul_left_comm]

/-- *Pseudolocality.* If {lean}`P` is a classical pseudodifferential operator between bundles and
{lean}`f`, {lean}`g` are smooth functions with disjoint supports, then $`s \mapsto f \, P(g s)` has
order $`-\infty`. -/
theorem smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    f • (P ∘ₗ (g • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators := by
  refine mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1
      (smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators hP g) f)).1,
      fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  rw [sectionEntry_smul_comp_smul]
  exact mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ) hfg

/-- *Localization modulo order $`-\infty`.* If {lean}`P` is a classical pseudodifferential operator
between bundles and the smooth function {lean}`χ` equals $`1` near the support of the smooth
function {lean}`ρ`, then $`s \mapsto \rho P s` and $`s \mapsto \rho P(\chi s)` differ by an operator
of order $`-\infty`. -/
theorem smul_sub_smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {ρ χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hχ : ∀ᶠ x in 𝓝ˢ (tsupport ρ), χ x = 1) :
    ρ • P - ρ • (P ∘ₗ (χ • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators := by
  -- The difference is `ρ P (1 - χ)`, and `1 - χ` vanishes near the support of `ρ`.
  have hdiff : ρ • P - ρ • (P ∘ₗ (χ • LinearMap.id)) = ρ • (P ∘ₗ ((1 - χ) • LinearMap.id)) := by
    ext s x
    simp [sub_smul, smul_sub]
  rw [hdiff]
  exact smul_comp_smul_mem_sectionSmoothingPseudodifferentialOperators hP
    (disjoint_tsupport_iff_eventuallyEq.2 (hχ.mono fun x hx ↦ by simp [hx]))

/-! ### Order $`-\infty` is a local property -/

/-- *Order $`-\infty` is local.* Let {lean}`e` be a family of charts of the maximal atlas whose
sources cover {lean}`M`. A classical pseudodifferential operator {lean}`P` between bundles has order
$`-\infty` as soon as, for every chart of the family and all cutoffs $`\varphi`, $`\psi` in it, the
compression $`s \mapsto \varphi \cdot P(\psi s)` has order $`-\infty`, with $`\varphi` and $`\psi`
read on {lean}`M` through the chart. Each matrix entry of {lean}`P` then satisfies the scalar
criterion
{name}`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_smul_comp_smul_mem
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (h : ∀ i (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      (e i).complexCutoffPullback (he i) φ 1 •
          (P ∘ₗ ((e i).complexCutoffPullback (he i) ψ 1 • LinearMap.id)) ∈
        sectionSmoothingPseudodifferentialOperators) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  refine mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨(mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1,
      fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  refine mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem
    ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ψ hψ v t' χ hχ ℓ) he hcover
    fun i φ₁ ψ₁ ↦ ?_
  rw [← sectionEntry_smul_comp_smul]
  exact (mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 (h i φ₁ ψ₁)).2
    t ψ hψ v t' χ hχ ℓ

/-! ### Operators of order $`-\infty` form a two-sided ideal -/

section Ideal

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℂ W]
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}

/-- *Operators of order $`-\infty` absorb composition on the right.* If the middle bundle {lean}`F`
has finite-dimensional fibre, $`R : \Gamma(F) \to \Gamma(G)` has order $`-\infty` and
$`P : \Gamma(E) \to \Gamma(F)` is a classical pseudodifferential operator of some order {lean}`m`,
then $`R \circ P` has order $`-\infty`. -/
theorem comp_mem_sectionSmoothingPseudodifferentialOperators_of_left {m : ℝ}
    (hR : R ∈ sectionSmoothingPseudodifferentialOperators)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    R ∘ₗ P ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦ sub_add_cancel m' m ▸
    comp_mem_sectionClassicalPseudodifferentialOperators
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hR (m' - m)) hP

/-- *Operators of order $`-\infty` absorb composition on the left.* If the middle bundle {lean}`F`
has finite-dimensional fibre, $`R : \Gamma(F) \to \Gamma(G)` is a classical pseudodifferential
operator of some order {lean}`m` and $`P : \Gamma(E) \to \Gamma(F)` has order $`-\infty`, then
$`R \circ P` has order $`-\infty`. -/
theorem comp_mem_sectionSmoothingPseudodifferentialOperators_of_right {m : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    R ∘ₗ P ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m' ↦ add_sub_cancel m m' ▸
    comp_mem_sectionClassicalPseudodifferentialOperators hR
      (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hP (m' - m))

end Ideal

end TauCeti
