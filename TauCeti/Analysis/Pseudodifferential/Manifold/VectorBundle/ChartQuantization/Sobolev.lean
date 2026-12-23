/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Evaluation
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Chart quantizations between vector bundles on the Sobolev scale

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E`, $`F` smooth complex vector bundles over
$`M` with finite-dimensional model fibres $`V` and $`W`, with Sobolev spaces $`H^r(M; E)` and
$`H^q(M; F)` defined through chart and frame data with bases $`(b_k)` of $`V` and $`(b'_l)` of $`W`
({name}`TauCeti.sectionChartSobolevSpace`). Take finitely many charts $`c_i`, cutoffs $`\theta_i`,
$`\psi_{0i}` in their targets, trivializations $`s_i` of $`E` and $`s'_i` of $`F` with cutoffs
$`\rho_{0i}` and $`\chi_{0i}` supported in their base sets, and symbols $`T_i` of order $`m` with
values in the continuous $`\mathbb{C}`-linear maps from $`V` to $`W` and compact spatial support.
This file assembles from them a continuous linear map $`H^r(M; E) \to H^{r - m}(M; F)` for every
real $`r` ({forward}`TauCeti.sectionChartSobolevQuantization`), entry by entry: in the chart $`c_i`,
the cut-off frame coefficient $`\rho_{0i}(b_k)\cdot(s_i(u))` of a section is read through
$`\psi_{0i}` ({name}`TauCeti.sectionChartSobolevReading`), the scalar entry
$`{b'_l}^* \circ T_i \circ b_k` of the symbol acts by
$`\operatorname{Op} : H^r(\mathbb{R}^n) \to H^{r - m}(\mathbb{R}^n)`
({name}`TauCeti.Symbol.quantizeSobolev`), and the result is pulled back through $`\theta_i` along
the cut-off frame section $`\chi_{0i} {s'_i}^{-1} b'_l`
({name}`TauCeti.sectionChartSobolevPullback`). For classical symbols, when the data defining
$`H^r(M; E)` form a chart partition, $`c_i^{-1}(\operatorname{supp}(\psi_{0i}))` lies in the base
set of $`s_i` and $`c_i^{-1}(\operatorname{supp}(\theta_i))` in that of $`s'_i`, and $`\rho_{0i}`,
$`\chi_{0i}` equal $`1` there, it extends the operator

$`u \mapsto \sum_i {s'_i}^{-1}((\theta_i \cdot \operatorname{Op}(T_i)(\psi_{0i} \cdot s_i(u \circ c_i^{-1}))) \circ c_i)`

on smooth sections. This is the bundle form of the chart quantization
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic")}`TauCeti.chartSobolevQuantization`
of functions.

* For classical symbols, under these conditions, on smooth sections it is the sum of the chart
  quantizations {name}`OpenPartialHomeomorph.sectionChartQuantization`
  ({forward}`TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol`), so it is
  the extension to the Sobolev scale of that classical pseudodifferential operator
  ({forward}`TauCeti.sectionChartSobolevQuantization_toSymbol_eq_sectionChartSobolevExtension`).
* For symbols that need not be classical, when moreover the sources of the $`c_i` lie in the base
  sets of the $`s'_i`, on smooth sections it is
  $`u \mapsto \sum_i {s'_i}^{-1}((\theta_i w_i) \circ c_i)` for the Schwartz functions
  $`w_i = \operatorname{Op}(T_i) (\psi_{0i} \cdot s_i(u \circ c_i^{-1}))`, the form of the patched
  quantizations of symbols (in the namespace TauCeti:
  {forward (full := TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace_eq_sum_chartCutoffSection)}`sectionChartSobolevQuantization_toSectionChartSobolevSpace_eq_sum_chartCutoffSection`).
* Its norm is controlled by the operators $`\operatorname{Op}(T_i)` on the entries, so it is bounded
  uniformly for symbols with uniformly bounded seminorms
  ({forward}`TauCeti.exists_forall_norm_sectionChartSobolevQuantization_le`), and it depends
  continuously on the symbols ({forward}`TauCeti.continuousOn_sectionChartSobolevQuantization`), in
  particular on the spectral parameter of parameter-dependent symbols viewed as symbols of any
  larger order, in the namespace TauCeti:
  {forward (full := TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_toSymbol)}`continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_toSymbol`.

## Main definitions

* {forward}`TauCeti.sectionChartSobolevQuantization`: the chart quantization
  $`H^r(M; E) \to H^{r - m}(M; F)` of symbols localized in charts and frames.

## Main results

* {forward}`TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace`: its value on a
  smooth section, entry by entry.
* {forward}`TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace_eq_sum_chartCutoffSection`:
  its value on a smooth section as a sum of chart cut-off sections, for any symbols.
* {forward}`TauCeti.sectionChartSobolevQuantization_toSymbol_eq_sectionChartSobolevExtension`: for
  classical symbols, when the data defining $`H^r(M; E)` form a chart partition and $`\rho_{0i}`,
  $`\chi_{0i}` equal $`1` on the cutoff supports read in the base sets of $`s_i`, $`s'_i`, it is the
  extension of the sum of the chart quantizations.
* {forward}`TauCeti.comp_sectionChartSobolevQuantization_comp_eq_smul_integral`: an integral formula
  for the scalar entries of symbols passes to their chart quantizations between vector bundles.
* {forward}`TauCeti.sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization`: raising the
  order of the symbols is following the quantization by an inclusion of Sobolev spaces.
* {forward}`TauCeti.exists_forall_norm_sectionChartSobolevQuantization_le`,
  {forward}`TauCeti.continuousOn_sectionChartSobolevQuantization`: uniform bounds and continuity in
  the symbols.
* {forward}`TauCeti.exists_forall_norm_sectionChartSobolevQuantization_map_le` and, in the namespace
  TauCeti,
  {forward (full := TauCeti.continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_map_toSymbol)}`continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_map_toSymbol`:
  the same for symbols transported by a map of the coefficients, such as matrices acting through a
  basis of the model fibre.

## References

* M. E. Taylor, _Partial Differential Equations II_, 2nd ed., Springer, 2011, Chapter 7, §2
  (pseudodifferential operators on vector bundles over compact manifolds, through charts, local
  frames and a partition of unity).
-/

public section

noncomputable section

open Bundle Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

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
  {ι κ ν μ γ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] [Fintype γ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : κ → Trivialization V (π V E))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis ι ℂ V)
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
  [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis μ ℂ W)
  {c : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ ψ₀ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (s : γ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (s i)]
  (ρ₀ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (s i).baseSet)
  (s' : γ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (s' i)]
  (χ₀ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : ∀ i, tsupport (χ₀ i) ⊆ (s' i).baseSet)
  {m : ℝ}

/-- The *chart quantization on the Sobolev scale* of symbols $`T_i` of order {lean}`m` with values
in {lean}`V →L[ℂ] W` and compact spatial support, localized in the charts $`c_i`: the continuous
linear map $`H^r(M; E) \to H^{r - m}(M; F)` that, for every chart $`c_i` and all basis vectors
$`b_k` of {lean}`V` and $`b'_l` of {lean}`W`, reads the cut-off frame coefficient
$`\rho_{0i}(b_k)\cdot(s_i(u))` in $`c_i` through the cutoff $`\psi_{0i}`
({name}`TauCeti.sectionChartSobolevReading`), applies the scalar entry
$`{b'_l}^* \circ T_i \circ b_k` as an operator $`H^r(\mathbb{R}^n) \to H^{r - m}(\mathbb{R}^n)`
({name}`TauCeti.Symbol.quantizeSobolev`), pulls back through the cutoff $`\theta_i` along the
cut-off frame section $`\chi_{0i} {s'_i}^{-1} b'_l` of {lean}`F`
({name}`TauCeti.sectionChartSobolevPullback`) and adds up. For classical symbols, on smooth sections
it is
$`u \mapsto \sum_i {s'_i}^{-1}((\theta_i \cdot \operatorname{Op}(T_i)(\psi_{0i} \cdot s_i(u \circ c_i^{-1}))) \circ c_i)`
when $`\rho_{0i}` and $`\chi_{0i}` equal $`1` where the cutoffs are read
({forward}`TauCeti.sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol`). -/
def sectionChartSobolevQuantization (T : γ → Symbol n V W m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (r - m) :=
  ∑ i, ∑ l, ∑ k, sectionChartSobolevPullback he' φ t' χ hχ b' (hc i) (θ i)
      ((s' i).cutoffFrameSection (χ₀ i) (hχ₀ i) (b' l)) (r - m) ∘L
    ((T i).map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
      ((hT i).map _) r ∘L
    sectionChartSobolevReading he ψ t ρ hρ b (hc i) (ψ₀ i) (s i) (ρ₀ i) (hρ₀ i)
      (b.coord k).toContinuousLinearMap r

/-- The chart quantization on the Sobolev scale is the sum over the charts and the entries of the
reading of a frame coefficient through $`\psi_{0i}`, the operator of the entry of $`T_i` and the
pullback through $`\theta_i` along a frame section. -/
theorem sectionChartSobolevQuantization_def (T : γ → Symbol n V W m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ T hT
        r =
      ∑ i, ∑ l, ∑ k, sectionChartSobolevPullback he' φ t' χ hχ b' (hc i) (θ i)
          ((s' i).cutoffFrameSection (χ₀ i) (hχ₀ i) (b' l)) (r - m) ∘L
        ((T i).map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
          ((hT i).map _) r ∘L
        sectionChartSobolevReading he ψ t ρ hρ b (hc i) (ψ₀ i) (s i) (ρ₀ i) (hρ₀ i)
          (b.coord k).toContinuousLinearMap r :=
  (rfl)

/-! ### Integrals of symbols -/

/-- *Integrals pass through the chart quantization between bundles entry by entry.* Let $`A_i` and
$`T_i(\tau)`, for $`\tau` in a measure space, be symbols of order {lean}`m` with values in
{lean}`V →L[ℂ] W` and compact spatial support, {lean}`w` a real weight and {lean}`a` a real
constant. Suppose that for every chart $`i` and every scalar entry
$`\mathcal{l} \circ \cdot \circ v` the operators
$`w(\tau) \operatorname{Op}(\mathcal{l} \circ T_i(\tau) \circ v)` are integrable and
$`\operatorname{Op}(\ell \circ A_i \circ v) = a \int w(\tau) \operatorname{Op}(\ell \circ T_i(\tau) \circ v) \, d\tau`.
Then for bounded operators $`P : H^{r - m}(M; F) \to G` and $`Q : G' \to H^r(M; E)` the chart
quantizations between the bundles satisfy

$`P \operatorname{Op}(A) Q = a \int w(\tau) P \operatorname{Op}(T(\tau)) Q \, d\tau`,

a Bochner integral of operators $`G' \to G`. This is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic")}`TauCeti.comp_chartSobolevQuantization_comp_eq_smul_integral`,
for operators on functions. -/
theorem comp_sectionChartSobolevQuantization_comp_eq_smul_integral {α : Type*}
    [MeasurableSpace α] {η : Measure α} {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] [NormedAddCommGroup G'] [NormedSpace ℂ G']
    {A : γ → Symbol n V W m} {hA : ∀ i, (A i).HasCompactSpatialSupport}
    {T : α → γ → Symbol n V W m} {hT : ∀ τ i, (T τ i).HasCompactSpatialSupport} {a : ℝ}
    {w : α → ℝ} (r : ℝ)
    (hint : ∀ i (ℓ : W →L[ℂ] ℂ) (v : V), Integrable (fun τ ↦ w τ •
      ((T τ i).map (Symbol.entryMap ℓ v)).quantizeSobolev ((hT τ i).map _) r) η)
    (heq : ∀ i (ℓ : W →L[ℂ] ℂ) (v : V),
      ((A i).map (Symbol.entryMap ℓ v)).quantizeSobolev ((hA i).map _) r =
        a • ∫ τ, w τ • ((T τ i).map (Symbol.entryMap ℓ v)).quantizeSobolev ((hT τ i).map _) r ∂η)
    (P : sectionChartSobolevSpace he' φ t' χ hχ b' (r - m) →L[ℂ] G)
    (Q : G' →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b r) :
    P ∘L sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
        A hA r ∘L Q =
      a • ∫ τ, w τ • (P ∘L sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀
        s ρ₀ hρ₀ s' χ₀ hχ₀ (T τ) (hT τ) r ∘L Q) ∂η := by
  -- Both sides are sums over the charts and the entries of the pullbacks through `θᵢ`, the
  -- operators of the scalar entries and the readings through `ψ₀ᵢ`.
  simp only [sectionChartSobolevQuantization_def, ContinuousLinearMap.finsetSum_comp,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_assoc, Finset.smul_sum]
  -- The pullbacks, the readings, `P` and `Q` are fixed, so they commute with the integrals.
  have hint' (i : γ) (l : μ) (k : ι) := (hint i (b'.coord l).toContinuousLinearMap (b k)
    ).clm_comp_comp (P ∘L sectionChartSobolevPullback he' φ t' χ hχ b' (hc i) (θ i)
      ((s' i).cutoffFrameSection (χ₀ i) (hχ₀ i) (b' l)) (r - m))
    (sectionChartSobolevReading he ψ t ρ hρ b (hc i) (ψ₀ i) (s i) (ρ₀ i) (hρ₀ i)
      (b.coord k).toContinuousLinearMap r ∘L Q)
  have hcomp (i : γ) (l : μ) (k : ι) := ContinuousLinearMap.integral_comp_comp
    (P ∘L sectionChartSobolevPullback he' φ t' χ hχ b' (hc i) (θ i)
      ((s' i).cutoffFrameSection (χ₀ i) (hχ₀ i) (b' l)) (r - m))
    (sectionChartSobolevReading he ψ t ρ hρ b (hc i) (ψ₀ i) (s i) (ρ₀ i) (hρ₀ i)
      (b.coord k).toContinuousLinearMap r ∘L Q) (hint i (b'.coord l).toContinuousLinearMap (b k))
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc] at hint' hcomp
  -- Integrate summand by summand.
  rw [integral_finsetSum univ fun i _ ↦ integrable_finsetSum univ fun l _ ↦
      integrable_finsetSum univ fun k _ ↦ hint' i l k, Finset.smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum univ fun l _ ↦ integrable_finsetSum univ fun k _ ↦ hint' i l k,
    Finset.smul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum univ fun k _ ↦ hint' i l k, Finset.smul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hcomp, heq]
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]

/-! ### Smooth sections -/

section Smooth

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {ψ ρ}

/-- On smooth sections, entry by entry: when the data defining $`H^r(M; E)` form a chart partition,
the chart quantization on the Sobolev scale sends a smooth section {lean}`u` to the smooth section
$`\sum_i \sum_l \sum_k ((\theta_i \cdot \operatorname{Op}({b'_l}^* \circ T_i \circ b_k)(\psi_{0i} \cdot (\rho_{0i} b_k^*(s_i u) \circ c_i^{-1}))) \circ c_i) \chi_{0i} {s'_i}^{-1} b'_l`.
-/
@[simp]
theorem sectionChartSobolevQuantization_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (T : γ → Symbol n V W m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ T hT r
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' (r - m) (∑ i, ∑ l, ∑ k,
        (c i).complexCutoffPullback (hc i) (θ i) (ContMDiffMap.ofContDiff
          (quantizeSchwartzValue
            ((T i).map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).coefficient
            ((c i).cutoffPushforwardSchwartz (hc i) (ψ₀ i)
              ((s i).cutoffFrameCoeff (ρ₀ i) (hρ₀ i) (b.coord k).toContinuousLinearMap u)))
          (Symbol.contDiff_quantizeSchwartzValue _ _)) •
          (s' i).cutoffFrameSection (χ₀ i) (hχ₀ i) (b' l)) := by
  simp only [sectionChartSobolevQuantization_def, sum_apply,
    ContinuousLinearMap.comp_apply,
    sectionChartSobolevReading_toSectionChartSobolevSpace he ψ t ρ hρ b _ _ _ _ _ _ hψ hρψ,
    Symbol.HasCompactSpatialSupport.quantizeSobolev_toBesselPotentialSpaceCLM,
    sectionChartSobolevPullback_toBesselPotentialSpaceCLM, map_sum]
  -- Each summand: `Op` of the entry, applied to a Schwartz function, as a Schwartz function.
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun k _ ↦ congrArg _ (congrArg (· • _) (congrArg _
      (ContMDiffMap.ext fun x ↦ ?_)))
  simp only [ContMDiffMap.coe_ofContDiff, HasCompactSupport.toSchwartzMap_toFun]

/-- *On smooth sections, for classical symbols.* When the data defining $`H^r(M; E)` form a chart
partition, $`c_i^{-1}(\operatorname{supp}(\psi_{0i}))` lies in the base set of $`s_i` and
$`c_i^{-1}(\operatorname{supp}(\theta_i))` in that of $`s'_i`, and $`\rho_{0i}`, $`\chi_{0i}` equal
$`1` there, the chart quantization on the Sobolev scale of classical symbols $`a_i` sends a smooth
section {lean}`u` to the sum of its chart quantizations
$`{s'_i}^{-1}((\theta_i \cdot \operatorname{Op}(a_i)(\psi_{0i} \cdot s_i(u \circ c_i^{-1}))) \circ c_i)`
({name}`OpenPartialHomeomorph.sectionChartQuantization`). -/
theorem sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hθ : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (s' i).baseSet)
    (hψ₀ : ∀ i, (c i).symm '' tsupport (ψ₀ i) ⊆ (s i).baseSet)
    (hρ₀ψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ₀ i ((c i).symm y) = 1)
    (hχ₀θ : ∀ i, ∀ y ∈ tsupport (θ i), χ₀ i ((c i).symm y) = 1) (a : γ → ClassicalSymbol n V W m)
    (ha : ∀ i, (a i).toSymbol.HasCompactSpatialSupport) (r : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
        (fun i ↦ (a i).toSymbol) ha r (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' (r - m)
        (∑ i, (c i).sectionChartQuantization (hc i) (s i) (s' i) (θ i) (ψ₀ i) (hθ i) (hψ₀ i) (a i)
          u) := by
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace he t hρ b he' φ t' χ hχ b' hc θ ψ₀
    s ρ₀ hρ₀ s' χ₀ hχ₀ hψ hρψ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(c i).sectionChartQuantization_eq_sum (hc i) (s i) (s' i) (θ i) (ψ₀ i) (hθ i) (hψ₀ i) (a i) b
    b' (hρ₀ i) (hρ₀ψ₀ i) (hχ₀ i) (hχ₀θ i), Finset.sum_comm]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, chartQuantization_eq_complexCutoffPullback,
    ClassicalSymbol.toSymbol_map]

/-- *On smooth sections, as a sum of chart cut-off sections.* When the data defining $`H^r(M; E)`
form a chart partition, the sources of the charts $`c_i` lie in the base sets of $`s'_i`,
$`c_i^{-1}(\operatorname{supp}(\psi_{0i}))` lies in the base set of $`s_i`, and $`\rho_{0i}`,
$`\chi_{0i}` equal $`1` on $`c_i^{-1}(\operatorname{supp}(\psi_{0i}))` and
$`c_i^{-1}(\operatorname{supp}(\theta_i))`, the chart quantization on the Sobolev scale of symbols
$`T_i`, not necessarily classical, sends a smooth section {lean}`u` to the sum of the sections
$`{s'_i}^{-1}((\theta_i w_i) \circ c_i)` of the Schwartz functions
$`w_i = \operatorname{Op}(T_i) (\psi_{0i} \cdot s_i(u \circ c_i^{-1}))`. These are the patched
quantizations of symbols over finitely many charts
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization")}`TauCeti.sectionPatchedSymbolQuantization`),
such as the weakly parametric resolvent parametrices on a bundle. -/
theorem sectionChartSobolevQuantization_toSectionChartSobolevSpace_eq_sum_chartCutoffSection
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hF : ∀ i, (c i).source ⊆ (s' i).baseSet)
    (hψ₀ : ∀ i, (c i).symm '' tsupport (ψ₀ i) ⊆ (s i).baseSet)
    (hρ₀ψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ₀ i ((c i).symm y) = 1)
    (hχ₀θ : ∀ i, ∀ y ∈ tsupport (θ i), χ₀ i ((c i).symm y) = 1) (T : γ → Symbol n V W m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (w : γ → 𝓢(CoordinateSpace n, W))
    (hw : ∀ i, ⇑(w i) = quantizeSchwartzValue (T i).coefficient
      ((c i).sectionCutoffPushforwardSchwartz (hc i) (s i) (ψ₀ i) (hψ₀ i) u)) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ T hT r
        (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' (r - m)
        (∑ i, (s' i).chartCutoffSection (hc i) (hF i) (θ i) (w i)) := by
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace he t hρ b he' φ t' χ hχ b' hc θ ψ₀
    s ρ₀ hρ₀ s' χ₀ hχ₀ hψ hρψ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- Expand `wᵢ` in the cut-off frame `χ₀ᵢ s'ᵢ⁻¹ b'_l`, and each coordinate `b'_l*(wᵢ)` in the
  -- entries of `Tᵢ` applied to the cut-off frame coefficients `ρ₀ᵢ b_k*(sᵢ u)`.
  rw [(s' i).chartCutoffSection_eq_sum (hc i) (hF i) (θ i) (w i) (χ₀ i) (hχ₀ i) (hχ₀θ i) b']
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul, ← map_sum]
  congr 2
  ext y
  simp only [ContMDiffMap.coe_sum, ContMDiffMap.coe_ofContDiff, Finset.sum_apply,
    SchwartzMap.coe_postcompCLM, Function.comp_apply, hw i]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Symbol.apply_quantizeSchwartzValue_eq_sum (T i)
    b (b'.coord l).toContinuousLinearMap _ y).symm
  rw [postcompCLM_sectionCutoffPushforwardSchwartz (hc i) (s i) (ψ₀ i) (hψ₀ i) (hρ₀ i) (hρ₀ψ₀ i)]

/-- *Classical symbols quantize to extensions of pseudodifferential operators.* When the data
defining $`H^r(M; E)` form a chart partition, $`c_i^{-1}(\operatorname{supp}(\psi_{0i}))` lies in
the base set of $`s_i` and $`c_i^{-1}(\operatorname{supp}(\theta_i))` in that of $`s'_i`, and
$`\rho_{0i}`, $`\chi_{0i}` equal $`1` there, the chart quantization on the Sobolev scale of
classical symbols $`a_i` of order {lean}`m` is the extension $`H^r(M; E) \to H^{r - m}(M; F)`
({name}`TauCeti.sectionChartSobolevExtension`) of the classical pseudodifferential operator
$`\sum_i {s'_i}^{-1}((\theta_i \cdot \operatorname{Op}(a_i)(\psi_{0i} \cdot s_i(\cdot \circ c_i^{-1}))) \circ c_i)`
between bundles. -/
theorem sectionChartSobolevQuantization_toSymbol_eq_sectionChartSobolevExtension
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hθ : ∀ i, (c i).symm '' tsupport (θ i) ⊆ (s' i).baseSet)
    (hψ₀ : ∀ i, (c i).symm '' tsupport (ψ₀ i) ⊆ (s i).baseSet)
    (hρ₀ψ₀ : ∀ i, ∀ y ∈ tsupport (ψ₀ i), ρ₀ i ((c i).symm y) = 1)
    (hχ₀θ : ∀ i, ∀ y ∈ tsupport (θ i), χ₀ i ((c i).symm y) = 1) (a : γ → ClassicalSymbol n V W m)
    (ha : ∀ i, (a i).toSymbol.HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
        (fun i ↦ (a i).toSymbol) ha r =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        (∑ i, (c i).sectionChartQuantization (hc i) (s i) (s' i) (θ i) (ψ₀ i) (hθ i) (hψ₀ i)
          (a i)) r (r - m) := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [sectionChartSobolevQuantization_toSectionChartSobolevSpace_toSymbol he t hρ b he' φ t' χ hχ
      b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hψ hρψ hθ hψ₀ hρ₀ψ₀ hχ₀θ a ha r u,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (Submodule.sum_mem _ fun i _ ↦
      (c i).sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators (hc i) (s i)
        (s' i) (θ i) (ψ₀ i) (hθ i) (hψ₀ i) (a i)) hψ hρψ le_rfl u, LinearMap.sum_apply]

/-- *Changing the Sobolev order.* When the data defining $`H^r(M; E)` form a chart partition, the
chart quantization on the Sobolev scale commutes with the inclusions of Sobolev spaces: for
$`r \le r'`, quantizing the inclusion in $`H^r(M; E)` of an element of $`H^{r'}(M; E)` gives the
inclusion in $`H^{r - m}(M; F)` of its quantization in $`H^{r' - m}(M; F)`. -/
theorem sectionChartSobolevQuantization_comp_sectionChartSobolevInclusion
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (T : γ → Symbol n V W m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) {r r' : ℝ} (h : r ≤ r') :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ T hT
        r ∘L sectionChartSobolevInclusion he ψ t ρ hρ b h =
      sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_sub_right h m) ∘L
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          T hT r' := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  simp [sectionChartSobolevQuantization_toSectionChartSobolevSpace he t hρ b he' φ t' χ hχ b' hc θ
    ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ hψ hρψ]

end Smooth

/-! ### Linearity, bounds and continuity in the symbols -/

/-- The chart quantization on the Sobolev scale is additive in the symbols, so it takes
differences of symbols to differences of operators. -/
theorem sectionChartSobolevQuantization_sub (T T' : γ → Symbol n V W m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (hT' : ∀ i, (T' i).HasCompactSpatialSupport)
    (hTT' : ∀ i, (T i - T' i).HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
        (fun i ↦ T i - T' i) hTT' r =
      sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ T
          hT r -
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          T' hT' r := by
  simp only [sectionChartSobolevQuantization_def, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ ?_
  set Φ := Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k)
  rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp,
    ← Symbol.quantizeSobolev_sub ((hT i).map Φ) ((hT' i).map Φ)
      (((hT i).map Φ).sub ((hT' i).map Φ))]
  simp only [Symbol.map_sub]

/-- The operator norm of the chart quantization on the Sobolev scale is at most the sum over the
charts and the entries of the norms of the readings, of the operators of the entries of the $`T_i`
and of the pullbacks. -/
theorem norm_sectionChartSobolevQuantization_le (T : γ → Symbol n V W m)
    (hT : ∀ i, (T i).HasCompactSpatialSupport) (r : ℝ) :
    ‖sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ T hT
        r‖ ≤
      ∑ i, ∑ l, ∑ k, ‖sectionChartSobolevPullback he' φ t' χ hχ b' (hc i) (θ i)
          ((s' i).cutoffFrameSection (χ₀ i) (hχ₀ i) (b' l)) (r - m)‖ *
        ‖((T i).map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
          ((hT i).map _) r‖ *
        ‖sectionChartSobolevReading he ψ t ρ hρ b (hc i) (ψ₀ i) (s i) (ρ₀ i) (hρ₀ i)
          (b.coord k).toContinuousLinearMap r‖ := by
  rw [sectionChartSobolevQuantization_def]
  -- The operators `H^r(M; E) → H^{r - m}(M; F)` of the summands, named to guide elaboration.
  let X := sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
    sectionChartSobolevSpace he' φ t' χ hχ b' (r - m)
  refine norm_sum_le_of_le (E := X) _ fun i _ ↦ norm_sum_le_of_le (E := X) _ fun l _ ↦
    norm_sum_le_of_le (E := X) _ fun k _ ↦ ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)

/-- *Continuity in the symbols.* If symbols $`T_i(a)` vanish at the positions outside a compact set
$`K_i` and depend continuously on a parameter $`a \in S` in the topology of the symbol class, the
chart quantization on the Sobolev scale depends continuously on $`a \in S` in operator norm. -/
theorem continuousOn_sectionChartSobolevQuantization {X : Type*} [TopologicalSpace X]
    {T : X → γ → Symbol n V W m} (hT : ∀ a i, (T a i).HasCompactSpatialSupport)
    (K : γ → Compacts (CoordinateSpace n))
    {S : Set X} (hTK : ∀ a ∈ S, ∀ i, ∀ x ∉ K i, ∀ ξ, (T a i).coefficient (x, ξ) = 0)
    (hcont : ∀ i, ContinuousOn (fun a ↦ T a i) S) (r : ℝ) :
    ContinuousOn (fun a ↦ sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s
      ρ₀ hρ₀ s' χ₀ hχ₀ (T a) (hT a) r) S := by
  simp only [sectionChartSobolevQuantization_def]
  refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun l _ ↦
    continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.clm_comp (ContinuousOn.clm_comp ?_
      continuousOn_const)
  -- The entries `b'_l* ∘ Tᵢ(a) ∘ b_k` vanish outside `Kᵢ` and depend continuously on `a ∈ S`.
  set Φ := Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k)
  rw [continuousOn_iff_continuous_domRestrict]
  exact Symbol.continuous_quantizeSobolev (a := fun a : S ↦ (T a i).map Φ)
    ((Symbol.continuous_map Φ).comp (continuousOn_iff_continuous_domRestrict.1 (hcont i)))
    (fun a x hx ξ ↦ Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero Φ
      (hTK a a.property i x hx ξ)) r

/-- *Raising the order of the symbols.* Viewing the symbols $`T_i` of order {lean}`m` as symbols of
a larger order {lean}`m'` gives the chart quantization $`H^r(M; E) \to H^{r - m'}(M; F)`, which is
the one of order {lean}`m` followed by the inclusion $`H^{r - m}(M; F) \subseteq H^{r - m'}(M; F)`.
-/
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization {m' : ℝ} (h : m ≤ m')
    (T : γ → Symbol n V W m) (hT : ∀ i, (T i).HasCompactSpatialSupport)
    (hT' : ∀ i, (Symbol.inclusion h (T i)).HasCompactSpatialSupport) (r : ℝ) :
    sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_sub_left h r) ∘L
        sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
          T hT r =
      sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
        (fun i ↦ Symbol.inclusion h (T i)) hT' r := by
  simp only [sectionChartSobolevQuantization_def, ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  ext1 v
  simp only [ContinuousLinearMap.comp_apply,
    sectionChartSobolevInclusion_sectionChartSobolevPullback]
  congr 1
  simp only [Symbol.map_inclusion]
  rw [Symbol.quantizeSobolev_inclusion h ((hT i).map _), ContinuousLinearMap.comp_apply]

/-- *Uniform bounds.* If symbols $`T_i(a)` all vanish at the positions outside a compact set $`K_i`
and each of their seminorms on $`K_i` is bounded uniformly in $`a \in S`, then their chart
quantizations on the Sobolev scale are bounded uniformly in $`a \in S`. -/
theorem exists_forall_norm_sectionChartSobolevQuantization_le {α : Type*}
    {T : α → γ → Symbol n V W m} (hT : ∀ a i, (T a i).HasCompactSpatialSupport) {S : Set α}
    (K : γ → Compacts (CoordinateSpace n))
    (hTK : ∀ a ∈ S, ∀ i, ∀ x ∉ K i, ∀ ξ, (T a i).coefficient (x, ξ) = 0)
    (hTb : ∀ i β, BddAbove ((fun a ↦ Symbol.seminorm (K i) β [] (T a i)) '' S)) (r : ℝ) :
    ∃ C, ∀ a ∈ S, ‖sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀
      s' χ₀ hχ₀ (T a) (hT a) r‖ ≤ C := by
  have hop (i : γ) (l : μ) (k : ι) : ∃ C, ∀ a ∈ S,
      ‖((T a i).map (Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k))).quantizeSobolev
        ((hT a i).map _) r‖ ≤ C := by
    set Φ := Symbol.entryMap (b'.coord l).toContinuousLinearMap (b k)
    obtain ⟨u, C, hC, hop⟩ :=
      Symbol.exists_norm_quantizeSobolev_le_sum_seminorm (V := ℂ) (W := ℂ) (m := m) (K i) r
    choose B hB using hTb i
    exact ⟨C * ∑ β ∈ u, ‖Φ‖ * B β, fun a ha ↦ (hop _ _ fun x hx ξ ↦
      Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero Φ (hTK a ha i x hx ξ)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦
        (Symbol.seminorm_map_le Φ.opNorm_nonneg Φ.le_opNorm (K i) β [] (T a i)).trans
          (mul_le_mul_of_nonneg_left (hB β ⟨a, ha, rfl⟩) Φ.opNorm_nonneg)) hC)⟩
  choose C hC using hop
  refine ⟨∑ i, ∑ l, ∑ k, ‖sectionChartSobolevPullback he' φ t' χ hχ b' (hc i) (θ i)
      ((s' i).cutoffFrameSection (χ₀ i) (hχ₀ i) (b' l)) (r - m)‖ * C i l k *
    ‖sectionChartSobolevReading he ψ t ρ hρ b (hc i) (ψ₀ i) (s i) (ρ₀ i) (hρ₀ i)
      (b.coord k).toContinuousLinearMap r‖, fun a ha ↦
    (norm_sectionChartSobolevQuantization_le he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀
      hχ₀ _ _ r).trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦
        Finset.sum_le_sum fun k _ ↦ ?_)⟩
  gcongr
  exact hC i l k a ha

/-- *Continuity in the spectral parameter.* Let $`B_i` be parameter-dependent symbols of order
{lean}`m` with values in {lean}`V →L[ℂ] W` on the spectral parameters {lean}`Λ`, vanishing at the
positions outside a compact set $`K_i`. For $`m < m'`, the chart quantizations
$`H^r(M; E) \to H^{r - m}(M; F)` on the Sobolev scale of their symbols $`B_i(z)`, followed by the
inclusion $`H^{r - m}(M; F) \subseteq H^{r - m'}(M; F)`, depend continuously on $`z \in \Lambda` in
operator norm. -/
theorem continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_toSymbol
    {Λ : Opens ℂ} (B : γ → ParameterSymbol n Λ V W m) {m' : ℝ} (h : m < m')
    (hB : ∀ z i, ((B i).toSymbol z).HasCompactSpatialSupport) (K : γ → Compacts (CoordinateSpace n))
    (hBK : ∀ i z, ∀ x ∉ K i, ∀ ξ, ((B i).toSymbol z).coefficient (x, ξ) = 0) (r : ℝ) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_sub_left h.le r) ∘L
      sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
        (fun i ↦ (B i).toSymbol z) (hB z) r) Λ := by
  have hBK' (z : ℂ) (i : γ) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) :
      (Symbol.inclusion h.le ((B i).toSymbol z)).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion]
    exact hBK i z x hx ξ
  have hB' (z : ℂ) (i : γ) : (Symbol.inclusion h.le ((B i).toSymbol z)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (K i).isCompact, hBK' z i⟩
  -- Viewed as symbols of order `m'`, the `Bᵢ(z)` depend continuously on `z ∈ Λ`.
  exact (continuousOn_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀
    hρ₀ s' χ₀ hχ₀ hB' K (fun z _ ↦ hBK' z) (fun i ↦ (B i).continuousOn_inclusion_toSymbol h)
      r).congr
      fun z _ ↦ sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he ψ t ρ hρ b he'
        φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ h.le _ (hB z) (hB' z) r

/-- *Uniform bounds for transported symbols.* If symbols $`T_i(a)` with values in
{lean}`V' →L[ℂ] W'` all vanish at the positions outside a compact set $`K_i` and each of their
seminorms on $`K_i` is bounded uniformly in $`a \in S`, then the chart quantizations on the Sobolev
scale of their images $`\Phi \circ T_i(a)` under a continuous real-linear map {lean}`Φ` of the
coefficients are bounded uniformly in $`a \in S`. -/
theorem exists_forall_norm_sectionChartSobolevQuantization_map_le {V' W' : Type*}
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
    (Φ : (V' →L[ℂ] W') →L[ℝ] (V →L[ℂ] W)) {α : Type*} {T : α → γ → Symbol n V' W' m}
    (hT : ∀ a i, (T a i).HasCompactSpatialSupport) {S : Set α}
    (K : γ → Compacts (CoordinateSpace n))
    (hTK : ∀ a ∈ S, ∀ i, ∀ x ∉ K i, ∀ ξ, (T a i).coefficient (x, ξ) = 0)
    (hTb : ∀ i β, BddAbove ((fun a ↦ Symbol.seminorm (K i) β [] (T a i)) '' S)) (r : ℝ) :
    ∃ C, ∀ a ∈ S, ‖sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀
      s' χ₀ hχ₀ (fun i ↦ (T a i).map Φ) (fun i ↦ (hT a i).map Φ) r‖ ≤ C := by
  refine exists_forall_norm_sectionChartSobolevQuantization_le he ψ t ρ hρ b he' φ t' χ hχ b' hc θ
    ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ (fun a i ↦ (hT a i).map Φ) K
    (fun a ha i x hx ξ ↦ Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero Φ
      (hTK a ha i x hx ξ)) (fun i β ↦ ?_) r
  obtain ⟨C, hC⟩ := hTb i β
  exact ⟨‖Φ‖ * C, by
    rintro _ ⟨a, ha, rfl⟩
    exact (Symbol.seminorm_map_le (norm_nonneg Φ) Φ.le_opNorm _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (hC ⟨a, ha, rfl⟩) (norm_nonneg Φ))⟩

/-- *Continuity in the spectral parameter of transported symbols.* Let $`B_i` be parameter-dependent
symbols of order {lean}`m` with values in {lean}`V' →L[ℂ] W'` on the spectral parameters {lean}`Λ`,
vanishing at the positions outside a compact set $`K_i`, and {lean}`Φ` a continuous real-linear map
of the coefficients into {lean}`V →L[ℂ] W`. For $`m < m'`, the chart quantizations
$`H^r(M; E) \to H^{r - m}(M; F)` on the Sobolev scale of the images $`\Phi \circ B_i(z)`, followed
by the inclusion $`H^{r - m}(M; F) \subseteq H^{r - m'}(M; F)`, depend continuously on
$`z \in \Lambda` in operator norm. -/
theorem continuousOn_sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization_map_toSymbol
    {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
    [NormedSpace ℂ W'] (Φ : (V' →L[ℂ] W') →L[ℝ] (V →L[ℂ] W)) {Λ : Opens ℂ}
    (B : γ → ParameterSymbol n Λ V' W' m) {m' : ℝ} (h : m < m')
    (hB : ∀ z i, ((B i).toSymbol z).HasCompactSpatialSupport) (K : γ → Compacts (CoordinateSpace n))
    (hBK : ∀ i z, ∀ x ∉ K i, ∀ ξ, ((B i).toSymbol z).coefficient (x, ξ) = 0) (r : ℝ) :
    ContinuousOn (fun z ↦ sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_sub_left h.le r) ∘L
      sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀
        (fun i ↦ ((B i).toSymbol z).map Φ) (fun i ↦ (hB z i).map Φ) r) Λ := by
  have hBK' (z : ℂ) (i : γ) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) :
      (Symbol.inclusion h.le (((B i).toSymbol z).map Φ)).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion]
    exact Symbol.coefficient_map_eq_zero_of_coefficient_eq_zero Φ (hBK i z x hx ξ)
  have hB' (z : ℂ) (i : γ) :
      (Symbol.inclusion h.le (((B i).toSymbol z).map Φ)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (K i).isCompact, hBK' z i⟩
  -- Viewed as symbols of order `m'`, the `Φ ∘ Bᵢ(z)` depend continuously on `z ∈ Λ`.
  refine (continuousOn_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ b' hc θ ψ₀ s ρ₀
    hρ₀ s' χ₀ hχ₀ hB' K (fun z _ ↦ hBK' z) (fun i ↦ ?_) r).congr fun z _ ↦
      sectionChartSobolevInclusion_comp_sectionChartSobolevQuantization he ψ t ρ hρ b he' φ t' χ hχ
        b' hc θ ψ₀ s ρ₀ hρ₀ s' χ₀ hχ₀ h.le _ (fun i ↦ (hB z i).map Φ) (hB' z) r
  simp_rw [← Symbol.map_inclusion]
  exact (Symbol.continuous_map Φ).comp_continuousOn ((B i).continuousOn_inclusion_toSymbol h)

end TauCeti
