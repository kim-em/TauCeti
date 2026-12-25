/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import TauCeti.Topology.UniformSpace.HeineCantor
import scripts.DocRoles

set_option doc.verso true

/-!
# Convergence to zero of $`L^p` seminorms from pointwise smallness

If a family $`f(i)` is eventually bounded almost everywhere by $`\delta \|b\|_e` for every
$`\delta > 0`, where $`b` has finite $`L^p` seminorm, then
$`\operatorname{eLpNorm}(f(i), p, \mu) \to 0`
({forward}`TauCeti.tendsto_eLpNorm_zero_of_eventually_le_mul`). Taking $`b = 1` on a finite measure
space, a family that eventually becomes uniformly small almost everywhere tends to $`0` in every
$`L^p` ({forward}`TauCeti.tendsto_eLpNorm_zero_of_eventually_ae_le`). This is how uniform
convergence on a set of finite measure, or uniform convergence of a coefficient multiplying a fixed
$`L^p` function, is turned into convergence in $`L^p`. No lower bound on $`p` is needed. Conversely,
a family tending to $`0` in $`L^{\infty}` is eventually small almost everywhere
({forward}`TauCeti.eventually_ae_norm_le_of_tendsto_eLpNorm_top`).

In particular, uniform convergence on a measurable set $`K` is convergence in $`L^{\infty}` of the
restricted measure ({forward}`TauCeti.tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn`).

The case $`p = \infty` needs no finiteness of the measure. A family of fields $`M \nu`, depending on
a parameter $`\nu` in a topological space $`X`, which is jointly continuous at every point of
$`\{\nu_0\} \times K` for a compact set $`K` and, for $`\nu` near $`\nu_0`, agrees with $`M \nu_0`
off $`K`, converges uniformly on $`K` as $`\nu \to \nu_0`
({name}`IsCompact.tendstoUniformlyOn_of_continuousAt`), so $`M \nu \to M \nu_0` in $`L^{\infty}`
({forward}`TauCeti.tendsto_eLpNorm_top_sub_of_continuousAt_of_eq`). This is how a family of
coefficient fields that is only modified on a compact part of a noncompact domain is seen to depend
continuously on its parameter in $`L^{\infty}`. More generally it suffices that $`M \nu` becomes
uniformly close to $`M \nu_0` off $`K` as $`\nu \to \nu_0` within a set of parameters
({forward}`TauCeti.tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le`), as for coefficient
fields that also move on the noncompact part of the domain, but uniformly, and the compact set may
even depend on how close $`M \nu` is required to be to $`M \nu_0`
({forward}`TauCeti.tendsto_eLpNorm_top_sub_of_forall_exists_isCompact`).

A function whose norm tends to $`+\infty` at a point of the closure of an open set $`D` is not
essentially bounded on $`D` for a measure that charges every nonempty open set
({forward}`TauCeti.not_memLp_top_of_tendsto_norm_nhdsWithin_atTop`). In particular, a function whose
norm tends to $`+\infty` at a non-isolated point is not essentially bounded on any neighbourhood of
it ({forward}`TauCeti.not_memLp_top_of_tendsto_norm_nhdsNE_atTop`).

Finally, if eventually along $`l` the $`L^p` seminorms of $`f(i)` are at most $`C g(i)` for every
$`1 \le p \le \infty`, with one constant $`C` and $`g i \ge 0`, then eventually every $`f(i)` lies
in each such $`L^p`, with real $`L^p` norm at most $`C' g(i)` for a constant $`C'`
({forward}`TauCeti.exists_eventually_memLp_and_toReal_eLpNorm_le`). This is how an error estimate in
$`L^p` that decays along a parameter, such as the pre-gluing error of Floer cylinders, is put in the
form that a Newton iteration in a Sobolev space consumes.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α ι ε ε' : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε]
  [ContinuousENorm ε] [TopologicalSpace ε'] [ContinuousENorm ε'] {p : ℝ≥0∞} {l : Filter ι}
  {f : ι → α → ε}

/-- If $`f(i)` is eventually bounded by $`\delta \|b\|_e` for every $`\delta > 0`, and {lean}`b` has
finite $`L^p` norm, then the $`L^p` norm of $`f(i)` tends to $`0`. -/
theorem tendsto_eLpNorm_zero_of_eventually_le_mul {b : α → ε'} (hb : eLpNorm b p μ ≠ ∞)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ₑ ≤ δ * ‖b x‖ₑ) :
    Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hb hε.ne'
  filter_upwards [hf, h δ hδ] with i hfi hi
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul' hfi hi p).trans hδε.le

/-- On a finite measure space, if for every $`\delta > 0` eventually $`\|f(i)\|_e \le \delta` almost
everywhere, then the $`L^p` norm of $`f(i)` tends to $`0`. -/
theorem tendsto_eLpNorm_zero_of_eventually_ae_le [IsFiniteMeasure μ]
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (h : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ₑ ≤ δ) :
    Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_eventually_le_mul (b := fun _ => (1 : ℝ))
    (memLp_const 1).eLpNorm_ne_top hf fun δ hδ => ?_
  filter_upwards [h δ hδ] with i hi
  filter_upwards [hi] with x hx
  simpa using hx

/-- *Convergence to zero in $`L^{\infty}` gives eventual smallness almost everywhere.* If
$`\operatorname{eLpNorm}(f(i), \infty, \mu) \to 0`, then for every $`\delta > 0`, eventually
$`\|f i x\| \le \delta` for almost every $`x`. This is the converse of
{name}`TauCeti.tendsto_eLpNorm_zero_of_eventually_ae_le` for $`p = \infty`, where no finiteness of
the measure is needed. -/
theorem eventually_ae_norm_le_of_tendsto_eLpNorm_top {G : Type*} [NormedAddCommGroup G]
    {f : ι → α → G} (hf : Tendsto (fun i ↦ eLpNorm (f i) ∞ μ) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ δ := by
  filter_upwards [hf.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hδ))] with i hi
  filter_upwards [ae_le_eLpNormEssSup (f := f i)] with x hx
  rw [← ENNReal.ofReal_le_ofReal_iff hδ.le, ofReal_norm]
  exact hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hi.le)

/-- Uniform convergence on a measurable set {lean}`K` gives convergence in $`L^{\infty}(\mu|_K)`. -/
theorem tendsto_eLpNorm_top_sub_of_tendstoUniformlyOn {G : Type*} [NormedAddCommGroup G]
    {f : ι → α → G} {f₀ : α → G} {K : Set α} (hK : MeasurableSet K)
    (hf : ∀ᶠ j in l, AEStronglyMeasurable (f j) (μ.restrict K))
    (hf₀ : AEStronglyMeasurable f₀ (μ.restrict K)) (h : TendstoUniformlyOn f f₀ l K) :
    Tendsto (fun j ↦ eLpNorm (f j - f₀) ∞ (μ.restrict K)) l (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_eventually_le_mul (b := fun _ => (1 : ℝ))
    (memLp_top_const 1).eLpNorm_ne_top (hf.mono fun j hj => hj.sub hf₀) fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ (NNReal.coe_pos.2 hδ)] with j hj
  filter_upwards [ae_restrict_mem hK] with x hx
  rw [eNorm_one, mul_one, Pi.sub_apply, ← eDist_eq_eNorm_sub, edist_comm]
  exact (edist_lt_coe.2 (hj x hx)).le

/-- *$`L^{\infty}` continuity of a family, uniformly close off compact sets.* Let $`M \nu` be fields
on a measurable set {lean}`S`, depending on a parameter $`\nu` in a topological space {lean}`X`, and
suppose that for $`\nu` near {lean}`ν₀` within a set {lean}`s` of parameters the field $`M \nu` is
almost everywhere strongly measurable on {lean}`S`. If for every $`\varepsilon > 0` there is a
compact set $`K` at every point of $`\{\nu_0\} \times K` of which the family is jointly continuous
in $`(\nu, z)`, and off which $`M \nu` is eventually within $`\varepsilon` of {lean}`M ν₀` at the
points of {lean}`S`, then $`M \nu \to M \nu_0` in $`L^{\infty}(S)` as $`\nu \to \nu_0` within
{lean}`s`. The compact set may grow as $`\varepsilon` shrinks, as for fields on a domain with an end
along which the family converges uniformly only far out. -/
theorem tendsto_eLpNorm_top_sub_of_forall_exists_isCompact {X α E : Type*}
    [TopologicalSpace X] [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {M : X → α → E} {S : Set α} (hS : MeasurableSet S)
    {s : Set X} {ν₀ : X} (h₀ : ν₀ ∈ s)
    (hmeas : ∀ᶠ ν in 𝓝[s] ν₀, AEStronglyMeasurable (M ν) (μ.restrict S))
    (hK : ∀ ε > (0 : ℝ), ∃ K : Set α, IsCompact K ∧
      (∀ z ∈ K, ContinuousAt (Function.uncurry M) (ν₀, z)) ∧
        ∀ᶠ ν in 𝓝[s] ν₀, ∀ z ∈ S, z ∉ K → ‖M ν z - M ν₀ z‖ ≤ ε) :
    Tendsto (fun ν => eLpNorm (M ν - M ν₀) ∞ (μ.restrict S)) (𝓝[s] ν₀) (𝓝 0) := by
  refine tendsto_eLpNorm_zero_of_eventually_le_mul (b := fun _ => (1 : ℝ))
    (memLp_top_const 1).eLpNorm_ne_top
    (hmeas.mono fun ν hν => hν.sub (hmeas.self_of_nhdsWithin h₀)) fun δ hδ => ?_
  obtain ⟨K, hKc, hM, hout⟩ := hK δ (NNReal.coe_pos.2 hδ)
  -- On the compact set `K` the family converges uniformly.
  filter_upwards [nhdsWithin_le_nhds (hKc.tendstoUniformlyOn_of_continuousAt hM _
    (Metric.dist_mem_uniformity (NNReal.coe_pos.2 hδ))), hout] with ν hν hνK
  filter_upwards [ae_restrict_mem hS] with z hz
  rw [eNorm_one, mul_one, Pi.sub_apply, ← eDist_eq_eNorm_sub]
  by_cases hzK : z ∈ K
  · exact (edist_lt_coe.2 (by simpa [nnDist_comm] using hν z hzK)).le
  · refine edist_le_coe.2 ?_
    rw [← NNReal.coe_le_coe, coe_nnDist, dist_eq_norm]
    exact hνK z hz hzK

/-- *$`L^{\infty}` continuity of a family, uniformly close off a compact set.* Let $`M \nu` be
fields on a measurable set {lean}`S`, depending on a parameter $`\nu` in a topological space
{lean}`X`, which are jointly continuous in $`(\nu, z)` at every point of $`\{\nu_0\} \times K` for a
compact set {lean}`K`. Suppose that for $`\nu` near {lean}`ν₀` within a set {lean}`s` of parameters
the field $`M \nu` is almost everywhere strongly measurable on {lean}`S`, and that for every
$`\varepsilon > 0` it is eventually within $`\varepsilon` of {lean}`M ν₀` at the points of {lean}`S`
outside {lean}`K`. Then $`M \nu \to M \nu_0` in $`L^{\infty}(S)` as $`\nu \to \nu_0` within
{lean}`s`. -/
theorem tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le {X α E : Type*}
    [TopologicalSpace X] [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {M : X → α → E} {S K : Set α} (hS : MeasurableSet S) (hK : IsCompact K)
    {s : Set X} {ν₀ : X} (h₀ : ν₀ ∈ s)
    (hmeas : ∀ᶠ ν in 𝓝[s] ν₀, AEStronglyMeasurable (M ν) (μ.restrict S))
    (hM : ∀ z ∈ K, ContinuousAt (Function.uncurry M) (ν₀, z))
    (hout : ∀ ε > (0 : ℝ), ∀ᶠ ν in 𝓝[s] ν₀, ∀ z ∈ S, z ∉ K → ‖M ν z - M ν₀ z‖ ≤ ε) :
    Tendsto (fun ν => eLpNorm (M ν - M ν₀) ∞ (μ.restrict S)) (𝓝[s] ν₀) (𝓝 0) :=
  tendsto_eLpNorm_top_sub_of_forall_exists_isCompact hS h₀ hmeas fun ε hε =>
    ⟨K, hK, hM, hout ε hε⟩

/-- *$`L^{\infty}` continuity of a family modified on a compact set.* Let $`M \nu` be fields on a
measurable set {lean}`S`, depending on a parameter $`\nu` in a topological space {lean}`X`, which
are jointly continuous in $`(\nu, z)` at every point of $`\{\nu_0\} \times K` for a compact set
{lean}`K`. Suppose that for $`\nu` near {lean}`ν₀` the field $`M \nu` is almost everywhere strongly
measurable on {lean}`S` and agrees with {lean}`M ν₀` at the points of {lean}`S` outside {lean}`K`.
Then $`M \nu \to M \nu_0` in $`L^{\infty}(S)` as $`\nu \to \nu_0`. -/
theorem tendsto_eLpNorm_top_sub_of_continuousAt_of_eq {X α E : Type*} [TopologicalSpace X]
    [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    {M : X → α → E} {S K : Set α} (hS : MeasurableSet S) (hK : IsCompact K)
    {ν₀ : X} (hmeas : ∀ᶠ ν in 𝓝 ν₀, AEStronglyMeasurable (M ν) (μ.restrict S))
    (hM : ∀ z ∈ K, ContinuousAt (Function.uncurry M) (ν₀, z))
    (heq : ∀ᶠ ν in 𝓝 ν₀, ∀ z ∈ S, z ∉ K → M ν z = M ν₀ z) :
    Tendsto (fun ν => eLpNorm (M ν - M ν₀) ∞ (μ.restrict S)) (𝓝 ν₀) (𝓝 0) := by
  rw [← nhdsWithin_univ] at hmeas heq ⊢
  exact tendsto_eLpNorm_top_sub_of_continuousAt_of_norm_sub_le hS hK (Set.mem_univ ν₀) hmeas hM
    fun ε hε =>
      heq.mono fun ν hν z hz hzK => by rw [hν z hz hzK, sub_self, norm_zero]; exact hε.le

/-- A function whose norm tends to $`+\infty` at a point of the closure of an open set {lean}`D` is
not essentially bounded on {lean}`D`, for a measure positive on nonempty open sets. -/
theorem not_memLp_top_of_tendsto_norm_nhdsWithin_atTop {X E : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [NormedAddCommGroup E] {D : Set X} (hD : IsOpen D) {b : X} (hb : b ∈ closure D) {f : X → E}
    (hf : Tendsto (fun x ↦ ‖f x‖) (𝓝[D] b) atTop) :
    ¬ MemLp f ∞ (μ.restrict D) := by
  intro h
  let M := eLpNormEssSup f (μ.restrict D)
  have hM : M < (⊤ : ℝ≥0∞) := by
    have htop := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at htop
    · exact htop
    · exact h.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂μ, z ∈ D → ‖f z‖ₑ ≤ M :=
    (ae_restrict_iff' hD.measurableSet).1 ae_le_eLpNormEssSup
  obtain ⟨U, hU, hbU, hsub⟩ := mem_nhdsWithin.1 (hf (eventually_gt_atTop M.toReal))
  have hne := mem_closure_iff.1 hb U hU hbU
  refine ((hU.inter hD).measure_pos μ hne).ne'
    (measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hbound))
  intro hle
  have hreal := ENNReal.toReal_mono hM.ne (hle hz.2)
  rw [toReal_eNorm] at hreal
  exact (not_lt_of_ge hreal) (hsub hz)

/-- A function whose norm tends to $`+\infty` at a non-isolated point {lean}`b` is not essentially
bounded on any neighbourhood of {lean}`b`, for a measure positive on nonempty open sets. -/
theorem not_memLp_top_of_tendsto_norm_nhdsNE_atTop {X E : Type*} [TopologicalSpace X]
    [T1Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [μ.IsOpenPosMeasure] [NormedAddCommGroup E] {b : X} [(𝓝[≠] b).NeBot] {s : Set X}
    (hs : s ∈ 𝓝 b) {f : X → E} (hf : Tendsto (fun x ↦ ‖f x‖) (𝓝[≠] b) atTop) :
    ¬ MemLp f ∞ (μ.restrict s) := by
  -- Apply `not_memLp_top_of_tendsto_norm_nhdsWithin_atTop` to the punctured interior of `s`,
  -- along which the filter at `b` is the punctured neighbourhood filter.
  have hD : 𝓝[interior s \ {b}] b = 𝓝[≠] b := by
    rw [sdiff_eq]
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hs))
  refine fun h ↦ not_memLp_top_of_tendsto_norm_nhdsWithin_atTop (μ := μ)
    (isOpen_interior.sdiff isClosed_singleton)
    (mem_closure_iff_nhdsWithin_neBot.2 (hD ▸ inferInstance)) (hD ▸ hf) ?_
  exact h.mono_measure (Measure.restrict_mono (Set.sdiff_subset.trans interior_subset) le_rfl)

/-- If, eventually along {lean}`l`, the $`L^p` seminorms of $`f(i)` are at most $`C g(i)` for every
$`1 \le p \le \infty`, with the same constant {lean}`C` and with $`g i \ge 0`, then eventually every
$`f(i)` lies in each such $`L^p`, with real $`L^p` norm at most $`C' g(i)` for some constant $`C'`.
-/
theorem exists_eventually_memLp_and_toReal_eLpNorm_le {g : ι → ℝ} {C : ℝ}
    (hf : ∀ᶠ i in l, ∀ p : ℝ≥0∞, 1 ≤ p → eLpNorm (f i) p μ ≤ ENNReal.ofReal (C * g i))
    (hg : ∀ᶠ i in l, 0 ≤ g i) :
    ∃ C', ∀ᶠ i in l, ∀ p : ℝ≥0∞, 1 ≤ p →
      MemLp (f i) p μ ∧ (eLpNorm (f i) p μ).toReal ≤ C' * g i := by
  refine ⟨max C 0, (hf.and hg).mono fun i ⟨hi, hgi⟩ p hp ↦ ?_⟩
  have hle := (hi p hp).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hgi))
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
    (hle.trans_lt ENNReal.ofReal_lt_top), ENNReal.toReal_le_of_le_ofReal (by positivity) hle⟩

end TauCeti
