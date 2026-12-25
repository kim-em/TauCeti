/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.UrysohnsLemma
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals against $`L^1` peak functions concentrating at a point

Let $`f(i)` be a net of $`L^1` classes of unit integral, $`\int f(i) = 1`, with uniformly bounded
$`L^1` norms, which concentrate at a point $`x_0`: for every neighbourhood $`U` of $`x_0`,
eventually each $`f(i)` vanishes almost everywhere outside $`U`. Then
$`\int f(i)(x) \cdot \varphi(x) \, d\mu(x)` tends to $`a` for every $`\varphi` with limit $`a` at
$`x_0` whose products $`f i \cdot \varphi` with the weights are almost everywhere strongly
measurable. This is the approximate-identity argument in its pointwise form: since $`\int f(i) = 1`,
the difference is $`\int f(i)(x) \cdot (\varphi(x) - a) \, d\mu(x)`, and $`\varphi x` stays close to
$`a` on the set where $`f(i)` lives.

Only the integrands $`f i \cdot \varphi` are asked to be almost everywhere strongly measurable, not
$`\varphi` itself. This holds when $`\varphi` is, but also for a continuous $`\varphi` and a measure
that is inner regular for compact sets but not σ-finite, such as the Haar measure
{name (scope := "Mathlib.MeasureTheory.Measure.Haar.OfBasis")}`MeasureTheory.Measure.addHaar` of a
locally compact group that is not σ-compact
({name (scope := "TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular")}`MeasureTheory.AEFinStronglyMeasurable.aestronglyMeasurable_smul`).

On a measure that charges every open set and is finite on some neighbourhood of each point, such
peak functions exist inside every neighbourhood of every point (normalized indicators), so the
statement is never vacuous.

The weights here are $`L^1` classes with values in an {name}`RCLike` field, as consumed by
integrated forms of representations. Mathlib's peak-function results
({name (scope := "Mathlib.MeasureTheory.Integral.PeakFunction")}`tendsto_integral_peak_smul_of_integrable_of_tendsto`
in {module -checked}`Mathlib.MeasureTheory.Integral.PeakFunction`) do not apply in that situation:
they ask for nonnegative real weights, defined pointwise, and for $`\varphi` to be integrable. The
latter fails for the orbits $`g \mapsto \pi g v` of a unitary representation of a non-compact group,
which have constant norm. Similarly,
{name (scope := "Mathlib.MeasureTheory.Integral.Average")}`tendsto_integral_smul_of_tendsto_average_norm_sub`
asks for pointwise bounds $`|g i| \le K / \mu (a i)` on the weights. Here, instead, $`\varphi` only
has to be bounded near $`x_0`, which its limit at $`x_0` provides.

## Main statements

* {forward}`TauCeti.norm_integral_smul_sub_le`: the approximate-identity estimate
  $`\left\|\int f(x) \cdot \varphi(x) \, d\mu(x) - y\right\| \le \varepsilon \cdot \|f\|` when
  $`\int f = 1`, $`f` vanishes off $`U`, and $`\varphi` stays within $`\varepsilon` of $`y` almost
  everywhere on $`U`.
* {forward}`TauCeti.exists_mem_nhds_forall_norm_integral_smul_sub_lt`: quantitative neighbourhood
  form of the peak-function estimate for a function tending to $`a` at $`x_0`.
* {forward}`TauCeti.tendsto_integral_smul_of_tendsto`: a net of $`L^1` peak functions concentrating
  at $`x_0` integrates $`\varphi` to its limit at $`x_0`.
* {forward}`TauCeti.exists_nonneg_integral_eq_one_norm_eq_one`,
  {forward}`TauCeti.exists_integral_eq_one_norm_eq_one`: nonnegative real and {name}`RCLike`-valued
  peak functions of unit integral and unit $`L^1` norm exist inside every neighbourhood of a point.
* {forward}`TauCeti.exists_nonneg_tsupport_subset_integral_eq_one`: on a locally compact space, they
  can be taken continuous, compactly supported and nonnegative.
* {forward}`CompactlySupportedContinuousMap.norm_integral_smul_sub_le`: the direct continuous
  peak-function estimate
  $`\left\|\int \varphi(x) \cdot \psi(x) \, d\mu(x) - y\right\| \le \varepsilon` for a nonnegative
  $`\varphi : C_c(\alpha, \mathbb{R})` of unit integral and continuous $`\psi` within $`\varepsilon`
  of $`y` on $`\operatorname{tsupport}(\varphi)`.

## References

* G. B. Folland, _A Course in Abstract Harmonic Analysis_, 2nd ed., CRC Press (2016), §2.5.
-/

public section

open Filter MeasureTheory Metric Set
open scoped CompactlySupported Topology

namespace TauCeti

variable {α 𝕜 E : Type*} [MeasurableSpace α] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E] {μ : Measure α}

/-- *The approximate-identity estimate.* If an $`L^1` class {lean}`f` has unit integral and vanishes
almost everywhere outside {lean}`U`, and {lean}`φ` stays within {lean}`ε` of {lean}`y` almost
everywhere on {lean}`U`, then the integral of {lean}`φ` against {lean}`f` is within
$`\varepsilon \cdot \|f\|` of {lean}`y`. The integrand $`f \cdot \varphi` is assumed almost
everywhere strongly measurable. -/
theorem norm_integral_smul_sub_le {f : α →₁[μ] 𝕜} (hf : ∫ x, f x ∂μ = 1) {U : Set α}
    (hfU : ∀ᵐ x ∂μ, x ∉ U → f x = 0) {φ : α → E}
    (hφ : AEStronglyMeasurable (fun x ↦ f x • φ x) μ) {y : E}
    {ε : ℝ} (hφU : ∀ᵐ x ∂μ, x ∈ U → ‖φ x - y‖ ≤ ε) :
    ‖(∫ x, f x • φ x ∂μ) - y‖ ≤ ε * ‖f‖ := by
  have hfi : Integrable (fun x ↦ f x) μ := L1.integrable_coeFn f
  -- Pointwise, `‖f x • (φ x - y)‖ ≤ ‖f x‖ * ε`, since `f x = 0` off `U`.
  have hbound : ∀ᵐ x ∂μ, ‖f x • (φ x - y)‖ ≤ ‖f x‖ * ε := by
    filter_upwards [hfU, hφU] with x hx hxφ
    rw [norm_smul]
    by_cases hxU : x ∈ U
    · exact mul_le_mul_of_nonneg_left (hxφ hxU) (norm_nonneg _)
    · simp [hx hxU]
  have hint : Integrable (fun x ↦ f x • (φ x - y)) μ :=
    (hfi.norm.mul_const ε).mono'
      ((hφ.sub (hfi.aestronglyMeasurable.smul_const y)).congr
        (.of_forall fun x ↦ (smul_sub _ _ _).symm)) hbound
  -- Since `∫ f = 1`, subtracting `y` is integrating `f • (φ - y)`.
  have hsplit : ∫ x, f x • φ x ∂μ = (∫ x, f x • (φ x - y) ∂μ) + ∫ x, f x • y ∂μ := by
    rw [← integral_add hint (hfi.smul_const y)]
    simp_rw [smul_sub, sub_add_cancel]
  rw [hsplit, integral_smul_const, hf, one_smul, add_sub_cancel_right, L1.norm_eq_integral_norm,
    mul_comm, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hfi.norm.mul_const ε) hbound

/-- *Quantitative peak-function neighbourhood estimate.* If $`\varphi : \alpha \to E` tends to
{lean}`a` at {lean}`x₀`, then for every bound $`C : \mathbb{R}` and $`\varepsilon > 0`, there is a
neighbourhood $`U` of {lean}`x₀` such that for any $`L^1` weight $`f` of unit integral and norm at
most {lean}`C` vanishing almost everywhere outside $`U` whose product $`f \cdot \varphi` is almost
everywhere strongly measurable,
$`\left\|\int f(x) \cdot \varphi(x) \, d\mu(x) - a\right\| < \varepsilon`. -/
theorem exists_mem_nhds_forall_norm_integral_smul_sub_lt [TopologicalSpace α]
    {φ : α → E} {x₀ : α} {a : E} (hφa : Tendsto φ (𝓝 x₀) (𝓝 a)) (C : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x₀, ∀ f : α →₁[μ] 𝕜, ‖f‖ ≤ C → ∫ x, f x ∂μ = 1 →
      (∀ᵐ x ∂μ, x ∉ U → f x = 0) → AEStronglyMeasurable (fun x ↦ f x • φ x) μ →
      ‖(∫ x, f x • φ x ∂μ) - a‖ < ε := by
  -- Ask `φ` to stay within `δ` of `a`, where `C * δ < ε`.
  obtain ⟨δ, hδpos, hδC⟩ := exists_pos_mul_lt hε C
  refine ⟨_, hφa (closedBall_mem_nhds a hδpos), fun f hfC hf1 hfU hfφ ↦ ?_⟩
  calc ‖(∫ x, f x • φ x ∂μ) - a‖ ≤ δ * ‖f‖ :=
        norm_integral_smul_sub_le hf1 hfU hfφ <| .of_forall fun x hx ↦ by
          simpa [dist_eq_norm] using hx
    _ ≤ C * δ := (mul_le_mul_of_nonneg_left hfC hδpos.le).trans_eq (mul_comm _ _)
    _ < ε := hδC

/-- *$`L^1` peak functions integrate a function to its limit at the peak.* Let $`f(i)` be $`L^1`
classes which eventually have unit integral and $`L^1` norm at most {lean}`C`, and which concentrate
at {lean}`x₀`: for every neighbourhood {lean}`U` of {lean}`x₀`, eventually $`f(i)` vanishes almost
everywhere outside {lean}`U`. Then $`\int f(i)(x) \cdot \varphi(x) \, d\mu(x)` tends to {lean}`a`
for every {lean}`φ` tending to {lean}`a` at {lean}`x₀` whose products $`f i \cdot \varphi` are
eventually almost everywhere strongly measurable. -/
theorem tendsto_integral_smul_of_tendsto {ι : Type*} {l : Filter ι} {f : ι → α →₁[μ] 𝕜}
    {C : ℝ} {x₀ : α} [TopologicalSpace α] (hf : ∀ᶠ i in l, ∫ x, f i x ∂μ = 1)
    (hfC : ∀ᶠ i in l, ‖f i‖ ≤ C) (hfx₀ : ∀ U ∈ 𝓝 x₀, ∀ᶠ i in l, ∀ᵐ x ∂μ, x ∉ U → f i x = 0)
    {φ : α → E} (hφ : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ f i x • φ x) μ) {a : E}
    (hφa : Tendsto φ (𝓝 x₀) (𝓝 a)) :
    Tendsto (fun i ↦ ∫ x, f i x • φ x ∂μ) l (𝓝 a) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨U, hU, hbound⟩ :=
    exists_mem_nhds_forall_norm_integral_smul_sub_lt (μ := μ) (𝕜 := 𝕜) hφa C hε
  filter_upwards [hf, hfC, hfx₀ U hU, hφ] with i hi hiC hiU hiφ
  rw [dist_eq_norm]
  exact hbound (f i) hiC hi hiU hiφ

variable (μ) in
/-- *Nonnegative $`L^1` peak functions exist.* For a measure positive on nonempty open sets and
finite on some neighbourhood of each point, every neighbourhood {lean}`U` of a point carries a
nonnegative real $`L^1` class of unit integral and unit $`L^1` norm vanishing almost everywhere
outside {lean}`U`: the indicator of a neighbourhood of finite measure inside {lean}`U`, normalized
by that measure. -/
theorem exists_nonneg_integral_eq_one_norm_eq_one [TopologicalSpace α] [OpensMeasurableSpace α]
    [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] {x₀ : α} {U : Set α} (hU : U ∈ 𝓝 x₀) :
    ∃ f : α →₁[μ] ℝ, 0 ≤ f ∧ ∫ x, f x ∂μ = 1 ∧ ‖f‖ = 1 ∧ ∀ᵐ x ∂μ, x ∉ U → f x = 0 := by
  -- An open neighbourhood `V ⊆ U` of `x₀` of positive, finite measure.
  obtain ⟨W, hW, hWμ⟩ := μ.finiteAt_nhds x₀
  set V := interior (U ∩ W)
  have hVμ : μ V ≠ ⊤ :=
    ((measure_mono (interior_subset.trans inter_subset_right)).trans_lt hWμ).ne
  have hVpos : 0 < μ.real V :=
    ENNReal.toReal_pos (isOpen_interior.measure_ne_zero μ
      ⟨x₀, mem_interior_iff_mem_nhds.2 (inter_mem hU hW)⟩) hVμ
  refine ⟨indicatorConstLp 1 isOpen_interior.measurableSet hVμ (μ.real V)⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [← Lp.coeFn_nonneg]
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := isOpen_interior.measurableSet)
      (hμs := hVμ) (c := (μ.real V)⁻¹)] with x hx
    exact hx.symm ▸ indicator_nonneg (fun _ _ ↦ inv_nonneg.2 hVpos.le) x
  · rw [integral_indicatorConstLp, smul_eq_mul, mul_inv_cancel₀ hVpos.ne']
  · rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
      Real.rpow_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hVpos), inv_mul_cancel₀ hVpos.ne']
  · filter_upwards [indicatorConstLp_coeFn_notMem (p := 1) (hs := isOpen_interior.measurableSet)
      (hμs := hVμ) (c := (μ.real V)⁻¹)] with x hx hxU
    exact hx fun hxV ↦ hxU (interior_subset hxV).1

variable (𝕜 μ) in
/-- *$`L^1` peak functions exist.* For a measure positive on nonempty open sets and finite on some
neighbourhood of each point, every neighbourhood {lean}`U` of a point carries an $`L^1` class of
unit integral and unit $`L^1` norm vanishing almost everywhere outside {lean}`U`: the indicator of a
neighbourhood of finite measure inside {lean}`U`, normalized by that measure. -/
theorem exists_integral_eq_one_norm_eq_one [TopologicalSpace α] [OpensMeasurableSpace α]
    [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] {x₀ : α} {U : Set α} (hU : U ∈ 𝓝 x₀) :
    ∃ f : α →₁[μ] 𝕜, ∫ x, f x ∂μ = 1 ∧ ‖f‖ = 1 ∧ ∀ᵐ x ∂μ, x ∉ U → f x = 0 := by
  obtain ⟨f, _, hf1, hfn, hfU⟩ := exists_nonneg_integral_eq_one_norm_eq_one μ hU
  have hae := (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLp f
  refine ⟨(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).compLp f, ?_, ?_, ?_⟩
  · simp [integral_congr_ae hae, RCLike.ofRealCLM_apply, integral_ofReal, hf1]
  · rw [L1.norm_eq_integral_norm] at hfn ⊢
    refine (integral_congr_ae ?_).trans hfn
    filter_upwards [hae] with x hx
    simp [hx, RCLike.ofRealCLM_apply]
  · filter_upwards [hae, hfU] with x hx hxU hnotU
    simp [hx, hxU hnotU]

variable (μ) in
/-- *Continuous peak functions exist.* On a locally compact space with a measure positive on
nonempty open sets and finite on compact sets, every neighbourhood {lean}`U` of a point carries a
nonnegative compactly supported continuous function of unit integral whose support closure lies
in {lean}`U`: a Urysohn function, normalized by its integral. -/
theorem exists_nonneg_tsupport_subset_integral_eq_one [TopologicalSpace α] [R1Space α]
    [LocallyCompactSpace α] [OpensMeasurableSpace α] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] {x₀ : α} {U : Set α} (hU : U ∈ 𝓝 x₀) :
    ∃ φ : C_c(α, ℝ), 0 ≤ φ ∧ tsupport φ ⊆ U ∧ ∫ x, φ x ∂μ = 1 := by
  obtain ⟨f, hf1, hfc, hfU, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_singleton isOpen_interior (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hU))
  have hf0 : 0 ≤ (f : α → ℝ) := fun x ↦ (hf01 x).1
  have hpos : 0 < ∫ x, f x ∂μ := f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hfc hf0 (x := x₀) (by simp [hf1 (mem_singleton x₀)])
  set g : C_c(α, ℝ) := ⟨f, hfc⟩
  have hg : ⇑g = f := CompactlySupportedContinuousMap.coe_mk _ _
  refine ⟨(∫ x, f x ∂μ)⁻¹ • g, CompactlySupportedContinuousMap.le_def.2 fun x ↦ ?_, ?_, ?_⟩
  · simpa [hg] using mul_nonneg (inv_nonneg.2 hpos.le) (hf0 x)
  · rw [CompactlySupportedContinuousMap.coe_smul (R := ℝ), hg]
    exact (tsupport_smul_subset_right (fun _ ↦ (∫ x, f x ∂μ)⁻¹) f).trans
      (hfU.trans interior_subset)
  · simp [hg, integral_const_mul, inv_mul_cancel₀ hpos.ne']

end TauCeti

/-- *Continuous peak-function estimate.* If a nonnegative $`\varphi : C_c(\alpha, \mathbb{R})` has
unit integral and a continuous map $`\psi : \alpha \to E` into a Banach space stays within {lean}`ε`
of {lean}`y` on {lean}`tsupport φ`, then {lean}`‖(∫ x, φ x • ψ x ∂μ) - y‖ ≤ ε`. -/
theorem CompactlySupportedContinuousMap.norm_integral_smul_sub_le {α E : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {φ : C_c(α, ℝ)} (hφ : 0 ≤ φ) (hφ1 : ∫ x, φ x ∂μ = 1) {ψ : α → E} (hψ : Continuous ψ)
    {y : E} {ε : ℝ} (hψU : ∀ x ∈ tsupport φ, ‖ψ x - y‖ ≤ ε) :
    ‖(∫ x, φ x • ψ x ∂μ) - y‖ ≤ ε := by
  have hφi : Integrable φ μ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hψi : Integrable (fun x ↦ φ x • ψ x) μ :=
    (φ.continuous.smul hψ).integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right
  have hsub : (∫ x, φ x • ψ x ∂μ) - y = ∫ x, φ x • (ψ x - y) ∂μ := by
    calc (∫ x, φ x • ψ x ∂μ) - y
        = (∫ x, φ x • ψ x ∂μ) - ∫ x, φ x • y ∂μ := by rw [integral_smul_const, hφ1, one_smul]
      _ = ∫ x, φ x • (ψ x - y) ∂μ := by
          rw [← integral_sub hψi (hφi.smul_const y)]
          simp_rw [smul_sub]
  rw [hsub, ← one_mul ε, ← hφ1, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hφi.mul_const ε) (.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hφ x)]
  by_cases hx : x ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_left (hψU x hx) (hφ x)
  · simp [image_eq_zero_of_notMem_tsupport hx]
