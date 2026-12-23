/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Subtype
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Test functions in $`L^p` spaces

Let $`\Omega` be an open set of a real normed space $`E` and let $`\mu` be a measure on $`\Omega`,
finite on compact sets; it need not be finite near the frontier of $`\Omega`. The restriction to
$`\Omega` of a test function on $`\Omega` is a continuous compactly supported function on $`\Omega`,
hence lies in $`L^p(\mu)`. This file packages the resulting map
$`\mathcal{D}^{n}(\Omega, F) \to L^p(\mu; F)` as a continuous linear map for the test-function
topology, and shows that its range is dense when $`1 \le p < \infty`, $`E` is finite-dimensional,
$`F` is complete and $`\mu` is regular. For a measure on the ambient space $`E` itself,
{forward}`TestFunction.ambientToLp` is the corresponding map
$`\mathcal{D}^{n}(\Omega, F) \to L^p(\nu; F)`.

Density is what allows a functional on test functions dominated by an $`L^p(\mu)` norm to be
extended to all of $`L^p(\mu)`; for the mass measure of a current of locally finite mass this gives
its evaluation on integrable forms
({name (scope := "TauCeti.Analysis.Distribution.Mass.Extension")}`Distribution.extendL1`).

## Main declarations

* {forward}`TestFunction.toLp`: the class in $`L^p(\mu)` of the restriction of a test function to
  $`\Omega`.
* {forward}`TestFunction.ambientToLp`: the class in $`L^p(\nu)` of a test function, for a measure
  $`\nu` on the ambient space, as a $`\mathbb{k}`-linear map.
* {forward}`TestFunction.inner_ambientToLp` and {forward}`TestFunction.inner_ambientToLp_left`: the
  $`L^2(\nu)` inner product with the class of a test function is the integral of the pointwise inner
  product.
* {forward}`TestFunction.integral_inner_fderiv_apply_eq_inner_holderL`: the pairing
  $`\int \langle v, (v\cdot\nabla)\varphi\rangle` of $`v \in L^2(\nu)` with a test field $`\varphi`
  is $`\langle v, M v\rangle` for the pointwise application $`M` of the class of $`D\varphi` in
  $`L^{\infty}(\nu)`.
* {forward}`TestFunction.hasWeakFDerivOn_ambientToLp`: the class of a test function has as weak
  derivative the class of its derivative.
* {forward}`TestFunction.compLpL_ambientToLp_fderivCLM`: the column of that class in the direction
  $`v` is the class of $`\partial_v \varphi`.
* {forward}`TestFunction.ambientToLp_restrict_injective`: a test function on $`\Omega` is determined
  by its class in $`L^p(\mu|_{\Omega})` when $`\mu` charges every nonempty open set.
* {forward}`TestFunction.indicatorToLp`: the class in $`L^p(\mu)` of $`1_A \varphi`, for a
  measurable set $`A \subseteq \Omega`. It is zero for $`A = \emptyset`, is
  {forward (full := TestFunction.toLp)}`toLp` for $`A = \Omega` and is additive on disjoint sets
  ({forward}`TestFunction.indicatorToLp_empty`, {forward}`TestFunction.indicatorToLp_univ` and
  {forward}`TestFunction.indicatorToLp_union`).
* {forward}`HasCompactSupport.exists_testFunction_eLpNorm_sub_le`: a continuous compactly supported
  function on $`\Omega` is an $`L^p(\mu)` limit of test functions for $`p < \infty`.
* {forward}`TestFunction.denseRange_toLp`: test functions are dense in $`L^p(\mu)` for
  $`p < \infty`.
* {forward}`TestFunction.denseRange_ambientToLp_restrict`: test functions on $`\Omega` are dense in
  $`L^p(\mu|_{\Omega})` for a regular measure $`\mu` on the ambient space and $`p < \infty`;
  {forward}`TestFunction.exists_seq_tendsto_eLpNorm_sub` is its sequential form for functions in
  $`L^p(\mu|_{\Omega})`.
* {forward}`TestFunction.integrable_bilin_of_memLp`: a continuous bilinear map applied to a test
  function and an $`L^p` function is integrable.
* {forward}`TestFunction.lpPairingCLM`: the integral of a continuous bilinear map applied to a test
  function and an $`L^p` function, as a continuous bilinear map.
* {forward}`TestFunction.integrable_smul_of_memLp`: a test function times an $`L^p` function is
  integrable.
* {forward}`TestFunction.integrable_laplacian_smul_of_memLp`: the Laplacian of a $`C^n` test
  function, $`2 \le n`, times an $`L^p` function, $`1 \le p`, is integrable.
* {forward}`MeasureTheory.Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero`: an $`L^p`
  function on a finite-dimensional space whose pairings with all test functions vanish is zero.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, Theorem 1.3.2
  (density of test functions in $`L^p`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Set Metric
open scoped BoundedContinuousFunction ENNReal Distributions InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
  {p : ℝ≥0∞} {μ : Measure Ω}

/-- A continuous function with compact support in {lean}`Ω` is the $`L^p(\mu)` limit of test
functions, for $`p < \infty` and a measure {lean}`μ` on {lean}`Ω` that is finite on compact sets. -/
theorem HasCompactSupport.exists_testFunction_eLpNorm_sub_le [IsFiniteMeasureOnCompacts μ]
    [FiniteDimensional ℝ E] [CompleteSpace F] {g : Ω → F} (hgc : HasCompactSupport g)
    (hg : Continuous g) (hp : p ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ φ : 𝓓^{n}(Ω, F), eLpNorm (g - fun x : Ω => φ x) p μ ≤ ε := by
  -- Mollify the extension of `g` by zero, inside a closed thickening `K'` of its support.
  set K : Set E := (↑) '' tsupport g
  have hK : IsCompact K := hgc.isCompact.image continuous_subtypeVal
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen
    (image_subset_iff.2 fun x _ => x.property)
  set K' := cthickening δ K
  set M := μ ((↑) ⁻¹' K') ^ (1 / p.toReal)
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK.cthickening
      (by simpa using hδΩ)).measure_ne_top
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hM hε
  obtain ⟨φ, hφK', hφ⟩ := (hgc.continuous_extend_zero Ω.isOpen hg).exists_testFunction_dist_le hK
    (hgc.tsupport_extend_zero_subset continuous_subtypeVal) hδ hδΩ (NNReal.coe_pos.2 hη)
  refine ⟨⟨φ, φ.contDiff.of_le (WithTop.coe_le_coe.2 le_top), φ.hasCompactSupport,
    φ.tsupport_subset⟩, ?_⟩
  -- The error is supported in `K'` and bounded by `η` there.
  simp only [TestFunction.coe_mk]
  refine (eLpNorm_sub_le_of_dist_bdd μ hp
    (measurable_subtypeVal isClosed_cthickening.measurableSet).nullMeasurableSet η.coe_nonneg
    (hg.sub (φ.continuous.comp continuous_subtypeVal)).aestronglyMeasurable (fun x => ?_)
    (fun x hx => self_subset_cthickening K (mem_image_of_mem _ (subset_tsupport _ hx)))
    fun x hx => hφK' (subset_tsupport _ hx)).trans ?_
  · rw [dist_comm]
    simpa [Subtype.val_injective.extend_apply] using hφ x
  · rw [ENNReal.ofReal_coe_nnreal]
    exact hηε.le

namespace TestFunction

/-- The restriction of a test function on {lean}`Ω` to {lean}`Ω` lies in $`L^p(\mu)` for every
measure {lean}`μ` on {lean}`Ω` that is finite on compact sets. -/
theorem memLp_subtype [IsFiniteMeasureOnCompacts μ] (φ : 𝓓^{n}(Ω, F)) :
    MemLp (fun x : Ω => φ x) p μ := by
  rw [← funext (toCompactlySupportedContinuousMap_apply φ)]
  exact (map_continuous _).memLp_of_hasCompactSupport
    φ.toCompactlySupportedContinuousMap.hasCompactSupport

variable {A : Set Ω}

variable (p μ) in
/-- The class in $`L^p(\mu)` of $`1_A \varphi`, the restriction to {lean}`Ω` of a test function
$`\varphi` on {lean}`Ω` cut off by the indicator of a measurable set $`A \subseteq \Omega`, as a
linear map. -/
def indicatorToLp [IsFiniteMeasureOnCompacts μ] (hA : MeasurableSet A) :
    𝓓^{n}(Ω, F) →ₗ[ℝ] Lp F p μ where
  toFun φ := ((memLp_subtype φ).indicator hA.nullMeasurableSet).toLp
    (A.indicator fun x : Ω => φ x)
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext x; by_cases hx : x ∈ A <;> simp [hx]))
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext x; by_cases hx : x ∈ A <;> simp [hx]))

/-- {lean}`indicatorToLp p μ hA φ` is the $`L^p(\mu)` class of $`1_A \varphi`. -/
theorem indicatorToLp_apply [IsFiniteMeasureOnCompacts μ] (hA : MeasurableSet A)
    (φ : 𝓓^{n}(Ω, F)) :
    indicatorToLp p μ hA φ =
      ((memLp_subtype φ).indicator hA.nullMeasurableSet).toLp (A.indicator fun x : Ω => φ x) :=
  (rfl)

variable (p μ) in
/-- Cutting a test function off by the empty set gives zero. -/
@[simp]
theorem indicatorToLp_empty [IsFiniteMeasureOnCompacts μ] :
    (indicatorToLp p μ MeasurableSet.empty : 𝓓^{n}(Ω, F) →ₗ[ℝ] Lp F p μ) = 0 :=
  LinearMap.ext fun φ => by
    simp only [indicatorToLp_apply, indicator_empty, LinearMap.zero_apply]
    exact MemLp.toLp_zero _

variable (p μ) in
/-- {name}`indicatorToLp` is additive on disjoint measurable sets. -/
theorem indicatorToLp_union [IsFiniteMeasureOnCompacts μ] {B : Set Ω} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : Disjoint A B) :
    (indicatorToLp p μ (hA.union hB) : 𝓓^{n}(Ω, F) →ₗ[ℝ] Lp F p μ) =
      indicatorToLp p μ hA + indicatorToLp p μ hB :=
  LinearMap.ext fun φ => by
    rw [LinearMap.add_apply, indicatorToLp_apply, indicatorToLp_apply, indicatorToLp_apply,
      ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (indicator_union_of_disjoint hAB _))

variable [Fact (1 ≤ p)]

section FiniteOnCompacts

variable [IsFiniteMeasureOnCompacts μ]

/-- The order-zero bound for the class of a test function in $`L^p(\mu)`. -/
private theorem hasLocallyFiniteMass_memLp_toLp :
    Distribution.HasLocallyFiniteMass fun φ : 𝓓^{n}(Ω, F) =>
      (memLp_subtype (p := p) (μ := μ) φ).toLp fun x : Ω => φ x := by
  refine Distribution.hasLocallyFiniteMass_def.2 fun K hK hKΩ =>
    ⟨(μ ((↑) ⁻¹' K) ^ p.toReal⁻¹).toReal, ENNReal.toReal_nonneg, fun φ hφK => ?_⟩
  exact MemLp.norm_toLp_le_of_ae_compl_eq_zero _
    (Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa using hKΩ)).measure_ne_top
    (.of_forall <| Function.support_subset_iff'.1 fun x hx => hφK (subset_tsupport _ hx))
    (norm_nonneg φ.toBoundedContinuousFunction)
    (ae_of_all _ fun x => BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction
        x)

variable (p μ) in
/-- The class in $`L^p(\mu)` of the restriction to {lean}`Ω` of a test function on {lean}`Ω`, for a
measure {lean}`μ` on {lean}`Ω` that is finite on compact sets, as a continuous linear map for the
test-function topology. -/
def toLp : 𝓓^{n}(Ω, F) →L[ℝ] Lp F p μ :=
  let L : 𝓓^{n}(Ω, F) →ₗ[ℝ] Lp F p μ :=
    { toFun φ := (memLp_subtype φ).toLp _
      map_add' φ ψ := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (by ext; simp))
      map_smul' c φ := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (by ext; simp)) }
  ⟨L, Distribution.HasLocallyFiniteMass.continuous hasLocallyFiniteMass_memLp_toLp⟩

/-- {lean}`toLp p μ φ` is the $`L^p(\mu)` class of the restriction of {lean}`φ` to {lean}`Ω`. -/
theorem toLp_apply (φ : 𝓓^{n}(Ω, F)) :
    toLp p μ φ = (memLp_subtype φ).toLp fun x : Ω => φ x :=
  (rfl)

variable (p μ) in
/-- Cutting a test function off by all of {lean}`Ω` gives its class in $`L^p(\mu)`. -/
@[simp]
theorem indicatorToLp_univ (φ : 𝓓^{n}(Ω, F)) :
    indicatorToLp p μ MeasurableSet.univ φ = toLp p μ φ := by
  rw [indicatorToLp_apply, toLp_apply]
  exact MemLp.toLp_congr _ _ (.of_eq (indicator_univ _))

variable (p μ) in
/-- The class of a test function in $`L^p(\mu)` satisfies an order-zero bound on each compact subset
of {lean}`Ω`: on the tests supported in a compact $`K \subseteq \Omega`, its norm is at most a
constant depending on {lean}`K` times the sup norm. -/
theorem hasLocallyFiniteMass_toLp :
    Distribution.HasLocallyFiniteMass (toLp p μ : 𝓓^{n}(Ω, F) → Lp F p μ) := by
  rw [funext toLp_apply]
  exact hasLocallyFiniteMass_memLp_toLp

/-- A representative of {lean}`toLp p μ φ` agrees almost everywhere with the restriction of
{lean}`φ`. -/
theorem coeFn_toLp (φ : 𝓓^{n}(Ω, F)) : toLp p μ φ =ᵐ[μ] fun x : Ω => φ x := by
  rw [toLp_apply]
  exact MemLp.coeFn_toLp _

variable (μ) in
/-- The $`L^1(\mu)` norm of a test function is the integral of its norm. -/
theorem enorm_toLp_one (φ : 𝓓^{n}(Ω, F)) :
    ‖toLp 1 μ φ‖ₑ = ∫⁻ x, ‖φ x‖ₑ ∂μ := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (coeFn_toLp φ), eLpNorm_one_eq_lintegral_eNorm]
  exact (memLp_subtype (p := 1) φ).aestronglyMeasurable

variable (μ) in
/-- The $`L^1(\mu)` norm of $`1_A \varphi` is the integral of $`\|\varphi\|` over {lean}`A`. -/
theorem enorm_indicatorToLp_one (hA : MeasurableSet A) (φ : 𝓓^{n}(Ω, F)) :
    ‖indicatorToLp 1 μ hA φ‖ₑ = ∫⁻ x in A, ‖φ x‖ₑ ∂μ := by
  rw [indicatorToLp_apply, Lp.eNorm_toLp, eLpNorm_one_eq_lintegral_eNorm,
    ← lintegral_indicator hA]
  · simp_rw [eNorm_indicator_eq_indicator_eNorm]
  · exact ((memLp_subtype (p := 1) φ).indicator hA.nullMeasurableSet).aestronglyMeasurable

/-- Cutting a test function off by an indicator does not increase its $`L^p(\mu)` norm. -/
theorem norm_indicatorToLp_le (hA : MeasurableSet A) (φ : 𝓓^{n}(Ω, F)) :
    ‖indicatorToLp p μ hA φ‖ ≤ ‖toLp p μ φ‖ := by
  rw [indicatorToLp_apply, toLp_apply, Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono (memLp_subtype φ).eLpNorm_ne_top
    (eLpNorm_indicator_le _ hA.nullMeasurableSet)

end FiniteOnCompacts

section Ambient

variable {ν : Measure E} [IsFiniteMeasureOnCompacts ν]

/-- The order-zero bound for the class of a test function in $`L^p(\nu)`, for a measure {lean}`ν` on
{lean}`E`. -/
private theorem hasLocallyFiniteMass_memLp_ambientToLp :
    Distribution.HasLocallyFiniteMass fun φ : 𝓓^{n}(Ω, F) =>
      (φ.continuous.memLp_of_hasCompactSupport (p := p) (μ := ν) φ.hasCompactSupport).toLp φ := by
  refine Distribution.hasLocallyFiniteMass_def.2 fun K hK _ =>
    ⟨(ν K ^ p.toReal⁻¹).toReal, ENNReal.toReal_nonneg, fun φ hφK => ?_⟩
  exact MemLp.norm_toLp_le_of_ae_compl_eq_zero _ hK.measure_ne_top
    (.of_forall <| Function.support_subset_iff'.1 fun x hx => hφK (subset_tsupport _ hx))
    (norm_nonneg φ.toBoundedContinuousFunction)
    (ae_of_all _ fun x => BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction
        x)

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- The class in $`L^p(\nu)` of a test function on {lean}`Ω`, as a {lean}`𝕜`-linear map. -/
private def ambientToLpLinear (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (p : ℝ≥0∞) (ν : Measure E) [IsFiniteMeasureOnCompacts ν] :
    𝓓^{n}(Ω, F) →ₗ[𝕜] Lp F p ν where
  toFun φ := (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext; simp))
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (by ext; simp))

omit [Fact (1 ≤ p)] in
/-- The underlying function of {name}`ambientToLpLinear` applied to {lean}`𝕜`, {lean}`p` and
{lean}`ν` is $`\varphi \mapsto [\varphi]`, whatever the field {lean}`𝕜`. -/
private theorem coe_ambientToLpLinear :
    ⇑(ambientToLpLinear 𝕜 p ν : 𝓓^{n}(Ω, F) →ₗ[𝕜] Lp F p ν) =
      fun φ => (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ :=
  (rfl)

/-- The class in $`L^p(\nu)` of a test function on {lean}`Ω`, for a measure {lean}`ν` on the ambient
space {lean}`E` that is finite on compact sets, as a continuous {lean}`𝕜`-linear map for the
test-function topology, for a normed field {lean}`𝕜` acting on {lean}`F` compatibly with the real
scalars. Unlike {name}`TestFunction.toLp`, the measure lives on {lean}`E`: a test function vanishes
off {lean}`Ω`, so it needs no restriction. -/
def ambientToLp (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (ν : Measure E) [IsFiniteMeasureOnCompacts ν] :
    𝓓^{n}(Ω, F) →L[𝕜] Lp F p ν :=
  ⟨ambientToLpLinear 𝕜 p ν, by
    -- Continuity only depends on the underlying function, which is that of the `ℝ`-linear map.
    have h := hasLocallyFiniteMass_memLp_ambientToLp (n := n) (Ω := Ω) (F := F) (p := p) (ν := ν)
    rw [← coe_ambientToLpLinear (𝕜 := ℝ)] at h
    have hc := h.continuous
    rw [coe_ambientToLpLinear, ← coe_ambientToLpLinear (𝕜 := 𝕜)] at hc
    exact hc⟩

/-- {lean}`ambientToLp 𝕜 p ν φ` is the $`L^p(\nu)` class of {lean}`φ`. -/
theorem ambientToLp_apply (φ : 𝓓^{n}(Ω, F)) :
    ambientToLp 𝕜 p ν φ = (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ :=
  (rfl)

/-- A representative of {lean}`ambientToLp 𝕜 p ν φ` agrees almost everywhere with {lean}`φ`. -/
theorem coeFn_ambientToLp (φ : 𝓓^{n}(Ω, F)) : ambientToLp 𝕜 p ν φ =ᵐ[ν] φ := by
  rw [ambientToLp_apply]
  exact MemLp.coeFn_toLp _

/-- The $`L^p(\nu)` distance from the class of a test function {lean}`φ` to {lean}`g` is the
$`L^p(\nu)` norm of $`\varphi - g`. -/
theorem norm_ambientToLp_sub (φ : 𝓓^{n}(Ω, F)) (g : Lp F p ν) :
    ‖ambientToLp 𝕜 p ν φ - g‖ = (eLpNorm (⇑φ - ⇑g) p ν).toReal := by
  rw [← dist_eq_norm, Lp.dist_def, eLpNorm_congr_ae ((coeFn_ambientToLp φ).sub .rfl)]

/-- The $`L^p(\nu)` norm of the class of a test function is the $`L^p(\nu)` norm of the function. -/
theorem norm_ambientToLp (φ : 𝓓^{n}(Ω, F)) :
    ‖ambientToLp 𝕜 p ν φ‖ = (eLpNorm φ p ν).toReal := by
  rw [ambientToLp_apply, Lp.norm_toLp]

/-- A pointwise bound $`\|\varphi x\| \le c \|\psi x\|` between test functions, possibly with
different values and orders, bounds the $`L^p(\nu)` norms of their classes in the same way. -/
theorem norm_ambientToLp_le_mul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedSpace 𝕜 G] [SMulCommClass ℝ 𝕜 G] {m : ℕ∞} {φ : 𝓓^{n}(Ω, F)} {ψ : 𝓓^{m}(Ω, G)} {c : ℝ}
    (h : ∀ x, ‖φ x‖ ≤ c * ‖ψ x‖) :
    ‖ambientToLp 𝕜 p ν φ‖ ≤ c * ‖ambientToLp 𝕜 p ν ψ‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul <| (coeFn_ambientToLp φ).mp <|
    (coeFn_ambientToLp ψ).mono fun x hψ hφ ↦ by rw [hφ, hψ]; exact h x

/-- A representative of the class in $`L^p(\nu)` of the derivative {lean}`fderivCLM ℝ n k φ` of a
test function, for $`k + 1 \le n`, agrees almost everywhere with {lean}`fderiv ℝ φ`. -/
theorem coeFn_ambientToLp_fderivCLM {k : ℕ∞} (hk : k + 1 ≤ n) (φ : 𝓓^{n}(Ω, F)) :
    ambientToLp ℝ p ν (fderivCLM ℝ n k φ) =ᵐ[ν] fun x ↦ fderiv ℝ (φ : E → F) x := by
  filter_upwards [coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := ν) (fderivCLM ℝ n k φ)] with x hx
  rw [hx, fderivCLM_apply_of_le φ hk]

open scoped LineDeriv in
/-- The class in $`L^p(\nu)` of the directional derivative $`\partial_v \varphi` of a test function
is the column in the direction {lean}`v` of the class of its derivative. -/
theorem compLpL_ambientToLp_fderivCLM (φ : 𝓓(Ω, F)) (v : E) :
    (ContinuousLinearMap.apply ℝ F v).compLpL p ν (ambientToLp ℝ p ν (fderivCLM ℝ ⊤ ⊤ φ)) =
      ambientToLp ℝ p ν (∂_{v} φ) := by
  refine Lp.ext ?_
  filter_upwards [(ContinuousLinearMap.apply ℝ F v).coeFn_compLpL (p := p)
      (ambientToLp ℝ p ν (fderivCLM ℝ ⊤ ⊤ φ)),
    coeFn_ambientToLp_fderivCLM (p := p) (ν := ν) le_top φ,
    coeFn_ambientToLp (𝕜 := ℝ) (p := p) (ν := ν) (∂_{v} φ)] with x h₁ h₂ h₃
  rw [h₁, h₃, ContinuousLinearMap.apply_apply, h₂, lineDerivOp_apply_eq_fderiv]

/-- *A test function is determined by its class in $`L^p(\mu|_{\Omega})`*, for a measure {lean}`μ`
charging every nonempty open set. -/
theorem ambientToLp_restrict_injective {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] :
    Function.Injective (ambientToLp 𝕜 p (μ.restrict Ω) : 𝓓^{n}(Ω, F) → Lp F p (μ.restrict Ω)) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ ↦ TestFunction.ext fun x ↦ ?_
  have hae : (φ : E → F) =ᵐ[μ.restrict Ω] 0 :=
    (coeFn_ambientToLp φ).symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hφ)
  by_cases hx : x ∈ (Ω : Set E)
  · simpa using
      Measure.eqOn_open_of_ae_eq hae Ω.isOpen φ.continuous.continuousOn continuousOn_const hx
  · simpa using image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)

/-- The squared $`L^2(\nu)` norm of the class of a test function is the integral of its squared
pointwise norm. -/
theorem norm_ambientToLp_sq (φ : 𝓓^{n}(Ω, F)) :
    ‖ambientToLp 𝕜 2 ν φ‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 ∂ν := by
  rw [ambientToLp_apply]
  exact MemLp.norm_toLp_sq _

end Ambient

/-- *The class of a test function has a weak derivative*: on {lean}`Ω`, the class in $`L^p(\nu)` of
a test function {lean}`φ` has as weak derivative the class of its derivative
{lean}`fderivCLM ℝ n k φ`, for $`k + 1 \le n` and an additive Haar measure {lean}`ν` on a
finite-dimensional space. -/
theorem hasWeakFDerivOn_ambientToLp [FiniteDimensional ℝ E] [CompleteSpace F]
    {ν : Measure E} [ν.IsAddHaarMeasure] {k : ℕ∞} (hk : k + 1 ≤ n) (φ : 𝓓^{n}(Ω, F)) :
    TauCeti.HasWeakFDerivOn ν Ω (ambientToLp ℝ p ν φ) (ambientToLp ℝ p ν (fderivCLM ℝ n k φ)) :=
  ((φ.contDiff.of_le (by exact_mod_cast le_add_self.trans hk)).contDiffOn.hasWeakFDerivOn_fderiv
    |>.congr_ae (ae_restrict_of_ae (coeFn_ambientToLp φ).symm)).congr_ae_deriv
    (ae_restrict_of_ae (coeFn_ambientToLp_fderivCLM hk φ).symm)

/-- The $`L^2(\nu)` inner product with the class of a test function is the integral of the pointwise
inner product, over an {name}`RCLike` field {lean}`𝕜`. -/
theorem inner_ambientToLp {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G] {ν : Measure E}
    [IsFiniteMeasureOnCompacts ν] (u : Lp G 2 ν) (φ : 𝓓^{n}(Ω, G)) :
    ⟪u, ambientToLp 𝕜 2 ν φ⟫_𝕜 = ∫ x, ⟪u x, φ x⟫_𝕜 ∂ν := by
  rw [ambientToLp_apply]
  exact L2.inner_toLp u _

/-- The $`L^2(\nu)` inner product of the class of a test function with an $`L^2(\nu)` function is
the integral of the pointwise inner product, over an {name}`RCLike` field {lean}`𝕜`. -/
theorem inner_ambientToLp_left {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [InnerProductSpace 𝕜 G] [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G] {ν : Measure E}
    [IsFiniteMeasureOnCompacts ν] (φ : 𝓓^{n}(Ω, G)) (u : Lp G 2 ν) :
    ⟪ambientToLp 𝕜 2 ν φ, u⟫_𝕜 = ∫ x, ⟪φ x, u x⟫_𝕜 ∂ν := by
  rw [← inner_conj_symm, inner_ambientToLp, ← integral_conj]
  simp_rw [inner_conj_symm]

/-- For a test field {lean}`φ` on an inner product space, the pairing
$`\int \langle v, (v\cdot\nabla)\varphi\rangle` is the quadratic form $`\langle v, M v\rangle` of
the bounded operator $`M v = (v\cdot\nabla)\varphi` on $`L^2(\nu)`, the pointwise application of the
class of $`D\varphi` in $`L^{\infty}(\nu)`. -/
theorem integral_inner_fderiv_apply_eq_inner_holderL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    [IsFiniteMeasureOnCompacts ν] {U : Opens H} (φ : 𝓓(U, H)) (v : Lp H 2 ν) :
    ∫ x, ⟪v x, fderiv ℝ (φ : H → H) x (v x)⟫_ℝ ∂ν =
      ⟪v, (ContinuousLinearMap.id ℝ (H →L[ℝ] H)).holderL ν ∞ 2 2
        (ambientToLp ℝ ∞ ν (fderivCLM ℝ ⊤ ⊤ φ)) v⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.id ℝ (H →L[ℝ] H)).coeFn_holder (r := 2)
    (ambientToLp ℝ ∞ ν (fderivCLM ℝ ⊤ ⊤ φ)) v,
    coeFn_ambientToLp_fderivCLM (p := ∞) (k := ⊤) le_top φ] with x h₁ h₂
  rw [ContinuousLinearMap.holderL_apply_apply, h₁, ContinuousLinearMap.id_apply, h₂]

/-- *Density of test functions in $`L^p`.* For $`1 \le p < \infty` and a regular measure {lean}`μ`
on an open set {lean}`Ω` of a finite-dimensional space, the classes of test functions are dense in
$`L^p(\mu; F)`. -/
theorem denseRange_toLp [FiniteDimensional ℝ E] [CompleteSpace F] [μ.Regular] (hp : p ≠ ∞) :
    DenseRange (toLp p μ : 𝓓^{n}(Ω, F) →L[ℝ] Lp F p μ) := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  refine fun f => (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε => ?_
  -- Approximate `f` by a continuous function with compact support, and that by a test function.
  obtain ⟨g, hgc, hfg, hg, _⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le hp
    (ENNReal.half_pos hε.ne').ne'
  obtain ⟨φ, hφ⟩ := hgc.exists_testFunction_eLpNorm_sub_le (n := n) (μ := μ) hg hp
    (ENNReal.half_pos hε.ne').ne'
  refine ⟨_, mem_range_self φ, ?_⟩
  rw [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), toLp_apply, Lp.edist_toLp_toLp,
    ← ENNReal.add_halves ε, ← sub_add_sub_cancel (⇑f) g]
  exact (eLpNorm_add_le Fact.out).trans (add_le_add hfg hφ)

/-- *Density of test functions in $`L^p(\mu|_{\Omega})`.* For $`1 \le p < \infty` and a regular
measure {lean}`μ` on a finite-dimensional space, the classes of test functions on an open set
{lean}`Ω` are dense in $`L^p(\mu|_{\Omega}; F)`. -/
theorem denseRange_ambientToLp_restrict [FiniteDimensional ℝ E] [CompleteSpace F] {μ : Measure E}
    [μ.Regular] (hp : p ≠ ∞) :
    DenseRange (ambientToLp ℝ p (μ.restrict Ω) : 𝓓^{n}(Ω, F) →L[ℝ] Lp F p (μ.restrict Ω)) := by
  let ν : Measure Ω := μ.comap Subtype.val
  have : ν.Regular := Measure.Regular.comap' μ Ω.isOpen.isOpenEmbedding_subtypeVal
  let e : Lp F p (μ.restrict Ω) ≃ₗᵢ[ℝ] Lp F p ν :=
    Lp.comapSubtypeEquivₗᵢ ℝ μ Ω.isOpen.measurableSet
  have he (φ : 𝓓^{n}(Ω, F)) : e (ambientToLp ℝ p (μ.restrict Ω) φ) = toLp p ν φ := by
    apply Lp.ext
    exact (Lp.coeFn_comapSubtypeEquivₗᵢ Ω.isOpen.measurableSet _).trans
      ((MeasurePreserving.quasiMeasurePreserving (measurePreserving_subtypeVal (μa := μ)
        Ω.isOpen.measurableSet)).ae_eq_comp (coeFn_ambientToLp φ) |>.trans (coeFn_toLp φ).symm)
  have h := e.symm.surjective.denseRange.comp (denseRange_toLp (n := n) (μ := ν) hp)
    e.symm.continuous
  convert h using 1
  ext φ
  rw [Function.comp_apply, ← he, e.symm_apply_apply]

/-- *Sequential density of test functions in $`L^p(\mu|_{\Omega})`.* For $`1 \le p < \infty` and a
regular measure {lean}`μ` on a finite-dimensional space, every function in $`L^p(\mu|_{\Omega}; F)`
is the $`L^p(\mu|_{\Omega})` limit of a sequence of test functions on the open set {lean}`Ω`. -/
theorem exists_seq_tendsto_eLpNorm_sub [FiniteDimensional ℝ E] [CompleteSpace F] {μ : Measure E}
    [μ.Regular] (hp : p ≠ ∞) {f : E → F} (hf : MemLp f p (μ.restrict Ω)) :
    ∃ φ : ℕ → 𝓓^{n}(Ω, F),
      Tendsto (fun k ↦ eLpNorm (⇑(φ k) - f) p (μ.restrict Ω)) atTop (nhds 0) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
    (denseRange_ambientToLp_restrict (n := n) (F := F) (μ := μ) hp (hf.toLp f))
  choose φ hφ using hu
  refine ⟨φ, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim).congr fun k ↦ ?_⟩
  refine eLpNorm_congr_ae ?_
  rw [← hφ k]
  exact (coeFn_ambientToLp (φ k)).sub hf.coeFn_toLp

/-- A continuous bilinear map applied to a test function and an $`L^p` function, $`1 \le p`, is
integrable, for a measure that is finite on compact sets. -/
theorem integrable_bilin_of_memLp {𝕜 F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂]
    [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃] (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃)
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] (φ : 𝓓^{n}(Ω, F₁)) {f : E → F₂}
    (hf : MemLp f p ν) : Integrable (fun x ↦ B (φ x) (f x)) ν := by
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  exact memLp_one_iff_integrable.1 <|
    B.memLp_of_bilin 1 (p := ENNReal.conjExponent p)
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport) hf

section Pairing

variable {𝕜 F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace 𝕜 F₁] [SMulCommClass ℝ 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
  [NormedSpace 𝕜 F₃] [SMulCommClass ℝ 𝕜 F₃] [CompleteSpace F₃]

/-- The pairing $`(\varphi, f) \mapsto \int B(\varphi, f)\, d\nu` of test functions with
$`L^p(\nu)`, $`1 \le p \le \infty`, induced by a continuous bilinear map {lean}`B`, as a continuous
bilinear map. For {lean}`B` the scalar multiplication, it sends $`f` to its integral
$`\int \varphi \cdot f \, d\nu` against $`\varphi`. -/
def lpPairingCLM (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (p : ℝ≥0∞) [Fact (1 ≤ p)] (ν : Measure E)
    [IsFiniteMeasureOnCompacts ν] :
    𝓓^{n}(Ω, F₁) →L[𝕜] Lp F₂ p ν →L[𝕜] F₃ :=
  haveI : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  haveI : Fact (1 ≤ ENNReal.conjExponent p) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  B.lpPairing ν (ENNReal.conjExponent p) p ∘L ambientToLp 𝕜 (ENNReal.conjExponent p) ν

/-- {lean}`lpPairingCLM B p ν φ f` is the integral of $`B(\varphi, f)`. -/
@[simp]
theorem lpPairingCLM_apply (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {ν : Measure E}
    [IsFiniteMeasureOnCompacts ν] (φ : 𝓓^{n}(Ω, F₁)) (f : Lp F₂ p ν) :
    lpPairingCLM B p ν φ f = ∫ x, B (φ x) (f x) ∂ν := by
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have : Fact (1 ≤ ENNReal.conjExponent p) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  rw [lpPairingCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ambientToLp (𝕜 := 𝕜) (p := ENNReal.conjExponent p) (ν := ν) φ] with x hx
  rw [hx]

end Pairing

/-- A test function multiplied by an $`L^p` function, $`1 \le p`, is integrable. -/
theorem integrable_smul_of_memLp {ν : Measure E} [IsFiniteMeasureOnCompacts ν]
    (φ : 𝓓^{n}(Ω, ℝ)) {f : E → F} (hf : MemLp f p ν) : Integrable (fun x ↦ φ x • f x) ν :=
  φ.integrable_bilin_of_memLp (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- A test function multiplied by a component $`\langle c, f\rangle` of an $`L^p` field {lean}`f`,
$`1 \le p`, is integrable. -/
theorem integrable_mul_inner_of_memLp {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] (φ : 𝓓^{n}(Ω, ℝ)) {f : E → G}
    (hf : MemLp f p ν) (c : G) : Integrable (fun x ↦ φ x * ⟪c, f x⟫_ℝ) ν :=
  φ.integrable_smul_of_memLp (hf.const_inner c)

/-- *An $`L^p` function is determined by its pairings with test functions.* If $`1 \le p` and
$`\int \varphi \cdot g = 0` for every test function $`\varphi` on a finite-dimensional space, then
$`g = 0` in $`L^p`. -/
theorem _root_.MeasureTheory.Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero
    [FiniteDimensional ℝ E] [CompleteSpace F] {ν : Measure E} [IsLocallyFiniteMeasure ν]
    {g : Lp F p ν}
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ), ∫ x, φ x • g x ∂ν = 0) : g = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.2 <| ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((Lp.memLp g).locallyIntegrable Fact.out) fun ψ hψ hψc ↦ ?_
  exact h ⟨ψ, hψ, hψc, by simp⟩

open Laplacian in
/-- The Laplacian of a $`C^n` test function, $`2 \le n`, multiplied by an $`L^p` function,
$`1 \le p`, is integrable. -/
theorem integrable_laplacian_smul_of_memLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : Opens E} {ν : Measure E} [IsFiniteMeasureOnCompacts ν] (φ : 𝓓^{n}(Ω, ℝ)) (hn : 2 ≤ n)
    {f : E → F} (hf : MemLp f p ν) : Integrable (fun x ↦ Δ (φ : E → ℝ) x • f x) ν :=
  φ.integrable_laplacian_smul hn ((hf.locallyIntegrable Fact.out).locallyIntegrableOn Ω)

end TestFunction
