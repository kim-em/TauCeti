/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Differential
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.DifferentialOperator
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.Sobolev.Complexification
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
import TauCeti.Analysis.Pseudodifferential.Composition.Quantization
import scripts.DocRoles

set_option doc.verso true

/-!
# A differential operator after a chart quantization on a vector bundle

Let $`V` be a real vector bundle over a manifold $`M` modelled on $`\mathbb{R}^n`, $`b` a basis of
its model fibre, and $`P : \Gamma(V) \to \Gamma(V)` a real differential operator of order at most
$`m`, acting on the sections of the complexification $`\mathbb{C} \otimes V` by complexification.
Let $`e` be a chart, $`t` a frame of $`V` over its source, $`\psi`, $`\theta` cutoffs in the chart
with $`\theta = 1` on the support of $`\psi`, and $`p'` the symbol of a differential operator on
$`\mathbb{R}^n` with values in the matrices on $`\mathbb{C}^{\iota}` that agrees near the support of
$`\psi` with the matrix of compressions of $`P` in the frame along $`b`. For a matrix symbol $`c`
vanishing outside the support of $`\psi`, the function $`\operatorname{Op}(c) f` is supported there,
so applying $`P` to its pullback to the sections of $`\mathbb{C} \otimes V` is exactly the pullback
of $`\operatorname{Op}(p' \# c) f`, with the composition symbol $`p' \# c`
({name}`TauCeti.Symbol.sharp`) and no remainder, since
$`\operatorname{Op}(p' \# c) = \operatorname{Op}(p') \operatorname{Op}(c)` and $`P` is local. By
density of the smooth sections the same holds on the Sobolev scale of $`\mathbb{C} \otimes V`. This
is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.DifferentialOperator")}`TauCeti.chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization`
for functions; it lets the symbols of $`P` act on chart quantizations, as in the passage from one
negative power of an operator of Laplace type to the next. Its first step pulls the local identity
$`\operatorname{Op}(p) w = \operatorname{Op}(p' \# c) f` in a chart back to $`M`
({name}`TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq`).

## Main results

* {forward}`TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp`:
  in one chart, $`P` applied to the pullback of $`\operatorname{Op}(c) f` is the pullback of
  $`\operatorname{Op}(p' \# c) f`.
* {forward}`TauCeti.sectionChartSobolevExtension_comp_sectionChartSobolevQuantization`: on the
  Sobolev scale of $`\mathbb{C} \otimes V`,
  $`P \circ \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i = \sum_i \theta_i \operatorname{Op}(p'_i \# c_i) \varphi_i`,
  up to inclusions of Sobolev spaces.
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace OpenPartialHomeomorph TauCeti
open scoped ContDiff Manifold Topology Distributions SchwartzMap TensorProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]

namespace TauCeti

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F) {m : ℕ}
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ m}

/-- Matrices in `ℂ^ι` transported to operators on `F_ℂ` by the coordinates along `b`. -/
local notation "Φ" =>
  ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearEquiv.arrowCongr
    b.complexification.equivFunL.symm b.complexification.equivFunL.symm :
    ((ι → ℂ) →L[ℂ] (ι → ℂ)) →L[ℂ] (Complexification F →L[ℂ] Complexification F))

/-! ### $`P` after a chart quantization -/

/-- *{lean}`P` after a chart quantization, in one chart.* Let {lean}`e` be a chart, {lean}`t` a
trivialization of {lean}`V` over its source, {lean}`b` a basis of the model fibre, {lean}`ψ`,
{lean}`θ` cutoffs in the chart target with $`\theta = 1` on the support of {lean}`ψ`, and $`p'` the
classical symbol of a differential operator of order at most {lean}`m` on $`\mathbb{R}^n` with
values in the matrices on $`\mathbb{C}^{\iota}` whose symbol equals, near the support of {lean}`ψ`,
that of the matrix of compressions of {lean}`P` by {lean}`θ` in the frame {lean}`t` along {lean}`b`.
For a matrix symbol {lean}`c` vanishing at the positions outside the support of {lean}`ψ` and a
Schwartz function {lean}`f` with values in $`\mathbb{C}^{\iota}`, the pullback $`g` through
{lean}`θ` of $`\operatorname{Op}(c) f` to the sections of $`\mathbb{C} \otimes V` satisfies $`P g`
equals the pullback through $`\theta` of $`\operatorname{Op}(p' \# c) f`, with the composition
symbol $`p' \# c` and no remainder. -/
theorem complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
    {ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    {κ : Type*} {k' : κ → ℕ} {s' : Finset κ} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
    {b' : κ → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
    (hk' : ∀ α ∈ s', k' α ≤ m)
    (heq : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ, differentialSymbol s' v' b' (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
        e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
          (LinearMap.toContinuousLinearMap (b.coord j)) (b l) m P).toSymbol.coefficient (x, ξ))
    {a : ℝ} {c : Symbol n (ι → ℂ) (ι → ℂ) a} (hc : c.HasCompactSpatialSupport)
    (hcψ : ∀ x ∉ tsupport ψ, ∀ ξ, c.coefficient (x, ξ) = 0) (f : 𝓢(CoordinateSpace n, ι → ℂ)) :
    ContMDiffSection.complexifyLinearMap P.val (e.sectionComplexCutoffPullback he t ht b θ
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue c.coefficient f)
          (Symbol.contDiff_quantizeSchwartzValue _ _))) =
      e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff (quantizeSchwartzValue
        ((ClassicalSymbol.ofDifferentialSymbol m s' v' b' hb' hk').toSymbol.sharp c
          hc).coefficient f) (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  -- `w = Op(c) f`, as a Schwartz function supported in the support of `ψ`.
  set w := (hc.hasCompactSupport_quantizeSchwartzValue f).toSchwartzMap
    (c.contDiff_quantizeSchwartzValue f) with hw_def
  have hw : ⇑w = quantizeSchwartzValue c.coefficient f :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hwψ : tsupport w ⊆ tsupport ψ := by
    refine closure_minimal (Function.support_subset_iff'.2 fun x hx ↦ ?_) (isClosed_tsupport _)
    rw [hw, quantizeSchwartzValue_congr_left (b := 0) (hcψ x hx), quantizeSchwartzValue_zero_left]
  have hgw : ContMDiffMap.ofContDiff (quantizeSchwartzValue c.coefficient f)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext y
    simp [hw]
  rw [hgw]
  -- In the chart, `Op(p) w = Op(p' # c) f` for the matrix symbol `p` of the compressions of `P`.
  have h := complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq he t ht b (P := P) hθψ hwψ
    (z := 0) (h := ContMDiffMap.ofContDiff (quantizeSchwartzValue
      ((ClassicalSymbol.ofDifferentialSymbol m s' v' b' hb' hk').toSymbol.sharp c hc).coefficient
        f) (Symbol.contDiff_quantizeSchwartzValue _ _)) fun y ↦ ?_
  · simpa using h
  rw [zero_smul, sub_zero, ContMDiffMap.coe_ofContDiff,
    Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hc, ← hw_def]
  -- Near the support of `ψ` the two symbols agree; away from it both operators vanish on `w`.
  obtain ⟨U, -, hψU, hUeq⟩ := mem_nhdsSet_iff_exists.1 heq
  by_cases hy : y ∈ U
  · refine quantizeSchwartzValue_congr_left (fun ξ ↦ ?_) w
    rw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol, hUeq hy ξ]
  · have h0 (g : CoordinateSpace n → ι → ℂ) (hg : Function.support g ⊆ tsupport w) : g y = 0 :=
      Function.notMem_support.1 fun h ↦ hy (hψU (hwψ (hg h)))
    rw [ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol,
      ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol,
      h0 _ (support_quantizeSchwartzValue_differentialSymbol_subset _ _ _ w),
      h0 _ (support_quantizeSchwartzValue_differentialSymbol_subset _ _ _ w)]
variable {κ γ : Type*} [Fintype κ] [Fintype γ]
  {e₀ : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : κ → Trivialization (Complexification F) (π (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)}
  [∀ i, MemTrivializationAtlas (t₀ i)] {ρ₀ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  (hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet)
  {e : γ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {t : γ → Trivialization F (π F V)} [∀ i, MemTrivializationAtlas (t i)]
  (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
  {ρ : γ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {κ' : Type*} {k' : γ → κ' → ℕ} {s' : γ → Finset κ'}
  {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
  {b' : γ → κ' → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ)}

/-- *{lean}`P` after a chart quantization, on the Sobolev scale of $`\mathbb{C} \otimes V`.* Read
the Sobolev spaces $`H^r(M; \mathbb{C} \otimes V)` through chart and frame data whose cutoffs add up
to $`1`, with the complexified basis $`b_{\mathbb{C}}`. Let $`e_i` be charts over whose sources
{lean}`V` has frames $`t_i`, $`\varphi_i`, $`\psi_i`, $`\theta_i` cutoffs with $`\theta_i = 1` on
the support of $`\psi_i`, $`\rho_i` supported in the base set of $`t_i` and equal to $`1` on
$`e_i^{-1}(\operatorname{supp}(\theta_i))` and $`e_i^{-1}(\operatorname{supp}(\varphi_i))`, and
$`p'_i` as in
{name}`TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp` in
each chart. For matrix symbols $`c_i` of order {lean}`a` vanishing outside the supports of the
$`\psi_i`, the extension $`H^s(M; \mathbb{C} \otimes V) \to H^q(M; \mathbb{C} \otimes V)` of
{lean}`P`, composed with the chart quantization
$`H^r(M; \mathbb{C} \otimes V) \to H^{r - a}(M; \mathbb{C} \otimes V)` of the $`c_i` through the
$`\theta_i`, the $`\varphi_i` and the complexified frames, is the chart quantization
$`H^r(M; \mathbb{C} \otimes V) \to H^{r - (m + a)}(M; \mathbb{C} \otimes V)` of the compositions
$`p'_i \# c_i`, up to the inclusions of Sobolev spaces:
$`P \circ \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i = \sum_i \theta_i \operatorname{Op}(p'_i \# c_i) \varphi_i`.
-/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevQuantization
    (hφ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (φ₀ i) 1 x = 1)
    (hρ₀φ₀ : ∀ i, ∀ y ∈ tsupport (φ₀ i), ρ₀ i ((e₀ i).symm y) = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hρθ : ∀ i, ∀ y ∈ tsupport (θ i), ρ i ((e i).symm y) = 1)
    (hρφ : ∀ i, ∀ y ∈ tsupport (φ i), ρ i ((e i).symm y) = 1)
    (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ m)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
      differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) m
            P).toSymbol.coefficient (x, ξ))
    {a : ℝ} {c : γ → Symbol n (ι → ℂ) (ι → ℂ) a} (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0) {r s q : ℝ}
    (hs : s ≤ r - a) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification (ContMDiffSection.complexifyLinearMap P.val) s q ∘L
      sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification hs ∘L
      sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (c i).map Φ)
        (fun i ↦ (hc i).map Φ) r =
      sectionChartSobolevInclusion he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification
        (by linarith : q ≤ r - (m + a)) ∘L
      sectionChartSobolevQuantization he₀ φ₀ t₀ ρ₀ hρ₀ b.complexification he₀ φ₀ t₀ ρ₀ hρ₀
        b.complexification he θ φ (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ) (fun i ↦ (t i).complexification) ρ
        (Trivialization.subset_baseSet_complexification t hρ)
        (fun i ↦ ((ClassicalSymbol.ofDifferentialSymbol m (s' i) (v' i) (b' i) (hb' i)
          (hk' i)).toSymbol.sharp (c i) (hc i)).map Φ)
        (fun i ↦ (ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp (hb' i)
          (hk' i) (hc i) (ψ i).hasCompactSupport.isCompact (hcψ i)).map Φ) r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators P.property
  simp only [ContinuousLinearMap.comp_apply]
  rw [sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ φ hρθ hρφ c hc,
    sectionChartSobolevQuantization_map_toSectionChartSobolevSpace b he₀ hρ₀ he t ht ρ hρ hφ₀
      hρ₀φ₀ θ φ hρθ hρφ _ fun i ↦
        ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp (hb' i) (hk' i) (hc i)
          (ψ i).hasCompactSupport.isCompact (hcψ i),
    LinearMap.rangeClosureMap_toRangeClosure, LinearMap.rangeClosureMap_toRangeClosure,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hφ₀ hρ₀φ₀ hq, map_sum]
  congr 1
  exact sum_congr rfl fun i _ ↦
    complexifyLinearMap_sectionComplexCutoffPullback_quantizeSchwartzValue_eq_sharp b (he i) (t i)
      (ht i) (hθψ i) (hb' i) (hk' i) (heq i) (hc i) (hcψ i) _

end TauCeti
