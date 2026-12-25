/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.OuterMeasure.AE
import TauCeti.Probability.Moments.Chebyshev
import scripts.DocRoles

set_option doc.verso true

/-! # Convergence in measure: bounds, continuous transformations, and algebraic operations

A standard way to consume concentration inequalities: if for each index $`i` the deviation
$`\operatorname{edist}(f(i, x), g(x))` exceeds some deterministic $`\operatorname{rate}(i)` only on
a set of small measure, and $`\operatorname{rate}` tends to $`0`, then $`f` tends to $`g` in
measure. This is how "with high probability, the error is at most $`\operatorname{rate}(i)`"
statements are converted into {name}`MeasureTheory.TendstoInMeasure`.

No measurability is required of the exceptional sets, since the squeeze only
uses monotonicity of the (outer) measure; the index runs along an arbitrary
filter, matching the generality of {name}`MeasureTheory.TendstoInMeasure`.

Convergence in mean absolute norm implies vanishing tail measures even when the measure spaces
vary with the index. Convergence in mean square implies convergence in measure, with
integrability of the squared deviations required only eventually along the filter. Chebyshev-type
bounds with an auxiliary truncation level give measures tending to zero. Real functions tending to
zero in measure have upper tails of measure tending to zero.

This file also develops continuous and algebraic stability of
{name}`MeasureTheory.TendstoInMeasure`:
* Pairing ({forward (full := MeasureTheory.TendstoInMeasure.prodMk)}`TendstoInMeasure.prodMk`),
  uniformly continuous unary and binary maps
  ({forward (full := MeasureTheory.TendstoInMeasure.uniformContinuous_comp)}`TendstoInMeasure.uniformContinuous_comp`,
  {forward (full := MeasureTheory.TendstoInMeasure.uniformContinuous₂_comp)}`TendstoInMeasure.uniformContinuous₂_comp`),
  and uniform-group and constant-scalar operations
  ({forward (full := MeasureTheory.TendstoInMeasure.add)}`add`,
  {forward (full := MeasureTheory.TendstoInMeasure.neg)}`neg`,
  {forward (full := MeasureTheory.TendstoInMeasure.sub)}`sub`,
  {forward (full := MeasureTheory.TendstoInMeasure.const_smul)}`const_smul`) preserve convergence in
  measure along arbitrary filters on arbitrary measure spaces without measurability hypotheses.
* On finite measure spaces, continuous unary and binary transformations preserve convergence along
  arbitrary filters whenever the transformed functions are eventually almost everywhere strongly
  measurable
  ({forward (full := MeasureTheory.TendstoInMeasure.continuous_comp)}`TendstoInMeasure.continuous_comp`,
  {forward (full := MeasureTheory.TendstoInMeasure.continuous_comp₂)}`TendstoInMeasure.continuous_comp₂`).
* On finite measure spaces, almost-everywhere strongly measurable functions are tight in distance
  ({forward}`MeasureTheory.tendsto_measure_dist_ge_atTop`), so bounded scalar multiplication
  ({forward (full := MeasureTheory.TendstoInMeasure.smul)}`TendstoInMeasure.smul`,
  {forward}`Filter.Tendsto.smul_tendstoInMeasure`) and bounded multiplication
  ({forward (full := MeasureTheory.TendstoInMeasure.mul)}`TendstoInMeasure.mul`) preserve
  convergence in measure along an arbitrary filter when the limits are almost-everywhere strongly
  measurable (without measurability assumptions on the approximating families).
* Finite sums preserve convergence in measure
  ({forward (full := MeasureTheory.TendstoInMeasure.finset_sum)}`TendstoInMeasure.finset_sum`), and
  on finite measure spaces multiplication by a fixed almost-everywhere strongly measurable factor
  preserves vanishing upper tails of extended nonnegative functions
  ({forward}`MeasureTheory.tendsto_measure_le_enorm_mul`), such as square energies in probability.

Convergence in measure transfers to an absolutely continuous finite measure, and is unchanged
between equivalent finite measures. Conversely, one family converging in measure under two
measures to limits that differ almost everywhere separates them: the measures are mutually
singular ({forward}`MeasureTheory.TendstoInMeasure.mutuallySingular`). Convergence in measure can be
localized: it suffices that on sets whose complements have small measure the functions agree
with families converging in measure
({forward}`MeasureTheory.tendstoInMeasure_of_eqOn_of_tendsto_measure_compl`).

## Main results

* {forward}`MeasureTheory.TendstoInMeasure.mutuallySingular`: a family converging in measure under
  two measures to limits that differ almost everywhere makes the measures mutually singular.
* {forward}`MeasureTheory.TendstoInMeasure.bdd_smul`: pointwise scalar multiplication by a uniformly
  bounded function preserves convergence in measure without measurability or finiteness.
* {forward}`MeasureTheory.tendstoInMeasure_of_tendsto_integral_norm_sq`: convergence in mean square
  implies convergence in measure for any measure and filter.
* {forward}`MeasureTheory.tendsto_measure_compl_of_ae_eventually_mem`: on a finite measure space,
  the complements of measurable events containing almost every point eventually along a countably
  generated filter have measure tending to zero.
* {forward}`MeasureTheory.tendsto_measure_ge_of_ae_eventually_le`: fixed-threshold tail convergence
  to zero of measurable $`\mathbb{R}\ge0\infty`-valued errors transfers along a countably generated
  filter on a finite measure space to a measurable family dominated eventually in the filter for
  almost every sample point.
* {forward}`MeasureTheory.tendsto_measure_lintegral_mono`,
  {forward}`MeasureTheory.tendsto_measure_lintegral_enorm_sq_bdd_mul`, and
  {forward}`MeasureTheory.tendsto_measure_lintegral_enorm_add_sq`: inner-measure monotonicity
  transfer and algebraic stability for convergence in measure of slice square lower integrals.
* {forward}`MeasureTheory.tendsto_measure_ge_of_eventually_le`: tail-measure convergence transfers
  along any filter from a dominating family to a family dominated outside exceptional sets of
  vanishing measure.
* {forward}`MeasureTheory.exists_subseq_ae_tendsto_of_tendsto_integral_norm_sub_sq`: a sequence
  converging in mean square has an almost everywhere convergent subsequence.
* {forward}`MeasureTheory.exists_subseq_ae_tendsto_of_tendsto_lintegral_enorm_sub`: the same for a
  sequence converging in $`L^1`; in particular an $`L^1` limit of constants is almost everywhere
  constant ({forward}`MeasureTheory.exists_ae_eq_const_of_tendsto_lintegral_enorm_sub`).
* {forward}`MeasureTheory.exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm`: extended nonnegative
  functions tending to $`0` in $`L^p` along a countably generated filter tend to $`0` almost
  everywhere along a sequence, without any measurability assumption.
* {forward}`MeasureTheory.exists_seq_tendsto_ae_zero_of_le_sum` and
  {forward}`MeasureTheory.tendsto_eLpNorm_of_le_sum`: the same for a family dominated almost
  everywhere by a finite sum of families tending to $`0` in $`L^p`, which then tends to $`0` in
  $`L^p` itself when it is almost everywhere measurable and $`1 \le p`.
* {forward}`MeasureTheory.ae_le_of_tendsto_integral_norm_sub_sq`: almost everywhere bounds
  $`\varphi(x, f(n, x)) \le c(n)`, for continuous $`\varphi x`, pass to the limit in mean square.
* {forward}`MeasureTheory.tendsto_measure_lt_of_le_add`: vanishing upper tails pass to a function
  dominated by another one plus a deterministic term tending to $`0`.
* {forward}`MeasureTheory.tendsto_measure_of_subset_biUnion_finset`: an event eventually covered by
  finitely many events of vanishing measure has vanishing measure, along any filter and on varying
  spaces.
* {forward}`Topology.IsInducing.tendsto_measure_notMem_nhds_iff`: convergence in measure to a
  constant can be checked on a family of metric-valued tests inducing the topology, even when the
  measure spaces vary with the index.
* {forward}`TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_edist`: the {name}`edist`
  form, for an $`\mathbb{R}\ge0\infty`-valued rate and a target with an extended distance.
* {forward}`TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_dist`: the {name}`dist`
  form, for a real-valued rate and a pseudometric target.
* {forward}`TauCeti.tendstoInMeasure_of_tendsto_measure_dist_le_rate`: the high-probability phrasing
  for a probability measure, with hypothesis
  $`\mu\{x \mid \operatorname{dist}(f(i, x), g(x)) \le \operatorname{rate}(i)\} \to 1`; here
  null-measurability of the good events (eventually along the filter) is genuinely needed, since an
  outer measure can assign full measure to both a set and its complement.
* {forward}`TauCeti.tendsto_measure_of_le_ofReal_div_sq_add`: a measure bounded by
  $`\delta / \varepsilon^2` plus a term tending to zero for every $`\delta > 0` tends to zero.
* {forward}`TauCeti.tendsto_measure_lt_of_tendstoInMeasure`: real functions tending to zero in
  measure have upper tails of measure tending to zero.
* {forward}`TauCeti.tendsto_measure_dist_ge_of_tendsto`: for a fixed threshold $`\varepsilon > 0`, a
  vanishing concentration tail at $`\varepsilon / 2` around centers $`a(i)` converging to $`c`
  yields a vanishing tail around $`c` at $`\varepsilon` on possibly varying measure spaces.
* {forward}`TauCeti.TendstoInProbability`: convergence to a constant in probability on varying
  measure spaces, characterized by vanishing positive-threshold deviation tails in
  {forward}`TauCeti.tendstoInProbability_iff_dist`.
* {forward}`TauCeti.TendstoInProbability.of_tendsto_center`: vanishing tails at every positive
  threshold around convergent centers give convergence in probability to the limit.
  {forward}`TauCeti.tendstoInProbability_iff_tendstoInMeasure` identifies it with convergence in
  measure when the domain and measure are fixed.
* {forward}`MeasureTheory.TendstoInMeasure.prodMk`: convergence in measure of paired functions,
  for arbitrary measures and filters, without measurability assumptions.
* {forward}`MeasureTheory.TendstoInMeasure.continuous_comp`: continuous unary transformations on
  finite measure spaces along arbitrary filters.
* {forward}`MeasureTheory.TendstoInMeasure.continuous_comp₂`: the corresponding binary
  transformation theorem, obtained by pairing and unary composition.
* {forward}`MeasureTheory.TendstoInMeasure.congr_of_tendsto_measure_ne`: convergence in measure
  survives changing the functions on events whose measures tend to $`0`.
* {forward}`MeasureTheory.TendstoInMeasure.uniformContinuous_comp` and
  {forward}`MeasureTheory.TendstoInMeasure.uniformContinuous₂_comp`: post-composition with uniformly
  continuous unary and binary maps on arbitrary measure spaces.
* {forward}`MeasureTheory.TendstoInMeasure.tendsto_measure_dist_ge_prod`: a family converging in
  measure is Cauchy in measure, by composing with the distance.
* {forward}`MeasureTheory.TendstoInMeasure.add`,
  {forward (full := MeasureTheory.TendstoInMeasure.neg)}`neg`,
  {forward (full := MeasureTheory.TendstoInMeasure.sub)}`sub`,
  {forward (full := MeasureTheory.TendstoInMeasure.const_smul)}`const_smul`: uniform-group and
  constant scalar operations on arbitrary measure spaces.
* {forward}`MeasureTheory.tendsto_measure_dist_ge_atTop`: distance tightness of almost-everywhere
  strongly measurable functions on finite measure spaces, and its real-measure norm form
  {forward}`MeasureTheory.tendsto_measureReal_norm_ge_atTop`.
* {forward}`MeasureTheory.TendstoInMeasure.smul`, {forward}`Filter.Tendsto.smul_tendstoInMeasure`,
  and {forward}`MeasureTheory.TendstoInMeasure.mul`: joint bounded scalar multiplication and
  multiplication on finite measure spaces.

## Source

The high-probability rate lemmas in the namespace TauCeti are adapted from the Davis--Kahan/DKPS
formalization, the file ForMathlib/MeasureTheory/Function/ConvergenceInMeasure.lean at commit
fc38eb4, by Claude Fable 5 (Kitware, Inc., Apache-2.0).
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι}

/--
If $`f(i)` is within $`\operatorname{rate}(i)` of {lean}`g` outside a set whose measure tends to
$`0`, and {lean}`rate` tends to $`0`, then {lean}`f` tends to {lean}`g` in measure.

This is the form in which concentration inequalities ("with high probability,
$`\operatorname{edist}(f(i, x), g(x)) \le \operatorname{rate}(i)`") are consumed. No measurability
of the exceptional sets is needed: the proof only uses monotonicity of the measure.
-/
theorem tendstoInMeasure_of_tendsto_measure_rate_lt_edist [EDist E]
    {f : ι → α → E} {g : α → E} {rate : ι → ℝ≥0∞} (hrate : Tendsto rate l (𝓝 0))
    (h : Tendsto (fun i => μ {x | rate i < edist (f i x) (g x)}) l (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hrate.eventually_lt_const hε] with i hi
  exact measure_mono fun x hx => hi.trans_le hx

/--
If a real-valued rate tends to zero and the measure of the events
$`\{x \mid \operatorname{rate}(i) < \operatorname{dist}(f(i, x), g(x))\}` tends to zero, then
{lean}`f` converges to {lean}`g` in measure. The rate may be negative, and no measurability
assumption on the exceptional sets is required.
-/
theorem tendstoInMeasure_of_tendsto_measure_rate_lt_dist [PseudoMetricSpace E]
    {f : ι → α → E} {g : α → E} {rate : ι → ℝ} (hrate : Tendsto rate l (𝓝 0))
    (h : Tendsto (fun i => μ {x | rate i < dist (f i x) (g x)}) l (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hrate.eventually_lt_const hε] with i hi
  exact measure_mono fun x hx => hi.trans_le hx

/--
*High-probability phrasing.* If, for a probability measure, the events "$`f(i)` is within
$`\operatorname{rate}(i)` of {lean}`g`" have probability tending to $`1` and {lean}`rate` tends to
$`0`, then {lean}`f` tends to {lean}`g` in measure.

Unlike {name}`tendstoInMeasure_of_tendsto_measure_rate_lt_dist`, null-measurability
of the good events cannot be dropped here (it is required only eventually along
{lean}`l`): an outer measure can assign measure $`1` to both a set and its complement,
so $`\mu s \to 1` alone says nothing about $`\mu s^c`.
-/
theorem tendstoInMeasure_of_tendsto_measure_dist_le_rate [PseudoMetricSpace E]
    [IsProbabilityMeasure μ] {f : ι → α → E} {g : α → E} {rate : ι → ℝ}
    (hrate : Tendsto rate l (𝓝 0))
    (hmeas : ∀ᶠ i in l, NullMeasurableSet {x | dist (f i x) (g x) ≤ rate i} μ)
    (hprob : Tendsto (fun i => μ {x | dist (f i x) (g x) ≤ rate i}) l (𝓝 1)) :
    TendstoInMeasure μ f l g := by
  refine tendstoInMeasure_of_tendsto_measure_rate_lt_dist hrate ?_
  have h := ENNReal.Tendsto.sub tendsto_const_nhds hprob (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h
  refine h.congr' ?_
  filter_upwards [hmeas] with i hi
  rw [← prob_compl_eq_one_sub₀ hi, Set.compl_ofPred]
  simp_rw [not_le]

/-- If, for every $`\delta > 0`, the measure of $`A(k)` is at most $`\delta / \varepsilon^2` plus a
term $`B \delta k` tending to zero along {lean}`l`, then the measure of $`A(k)` tends to zero. This
is how Chebyshev-type estimates with an auxiliary truncation level $`\delta` are turned into
convergence in probability. -/
theorem tendsto_measure_of_le_ofReal_div_sq_add {A : ι → Set α} {B : ℝ → ι → ℝ≥0∞} {ε : ℝ}
    (htail : ∀ δ > 0, Tendsto (B δ) l (𝓝 0))
    (hbound : ∀ δ > 0, ∀ k, μ (A k) ≤ ENNReal.ofReal (δ / ε ^ 2) + B δ k) :
    Tendsto (fun k ↦ μ (A k)) l (𝓝 0) := by
  -- For `ε = 0` the bound is `B 1 k` itself.
  by_cases hε : ε = 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail 1 one_pos)
      (fun _ ↦ zero_le) fun k ↦ ?_
    simpa [hε] using hbound 1 one_pos k
  refine ENNReal.tendsto_nhds_zero.2 fun c hc ↦ ?_
  by_cases hctop : c = ∞
  · simp [hctop]
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop
  let δ := c.toReal * ε ^ 2 / 2
  have hδ : 0 < δ := by positivity
  have hhalf : 0 < ENNReal.ofReal (c.toReal / 2) := by positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (htail δ hδ) _ hhalf] with k hk
  have hquot : δ / ε ^ 2 = c.toReal / 2 := by
    dsimp [δ]
    field_simp
  calc
    μ (A k) ≤ ENNReal.ofReal (δ / ε ^ 2) + B δ k := hbound δ hδ k
    _ ≤ ENNReal.ofReal (c.toReal / 2) + ENNReal.ofReal (c.toReal / 2) := by
      rw [hquot]
      exact add_le_add le_rfl hk
    _ = c := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal hctop]

/-- If real functions $`f(i)` tend to zero in measure, then for every $`\delta > 0` the measure of
the upper tail $`\{x \mid \delta < f(i, x)\}` tends to zero. -/
theorem tendsto_measure_lt_of_tendstoInMeasure {f : ι → α → ℝ}
    (hf : TendstoInMeasure μ f l fun _ ↦ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ μ {x | δ < f i x}) l (𝓝 0) := by
  have htail := (tendstoInMeasure_iff_norm.1 hf) δ hδ
  simp only [sub_zero, Real.norm_eq_abs] at htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact hx.le.trans (le_abs_self _)

end TauCeti

namespace TauCeti

open Filter MeasureTheory
open scoped Topology

/-- {lean}`X` converges in probability to {lean}`c` along {lean}`l` if, for each positive threshold,
the outer measure under $`\mu i` of deviations at least that large tends to zero. No measurability
of $`X(i)` is required. -/
def TendstoInProbability {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [Dist E] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (l : Filter ι)
    (c : E) : Prop :=
  ∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0)

/-- Convergence in probability on varying spaces is equivalent to vanishing deviation tails
at every positive distance threshold. -/
theorem tendstoInProbability_iff_dist {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [Dist E] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E} {l : Filter ι}
    {c : E} :
    TendstoInProbability μ X l c ↔
      ∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) :=
  Iff.rfl

/-- For a fixed measure {lean}`μ` and a pseudometric codomain, {name}`TendstoInProbability` is
Mathlib's {name (full := MeasureTheory.TendstoInMeasure)}`TendstoInMeasure` to the constant
function. Finiteness of {lean}`μ` is not required. -/
@[simp]
theorem tendstoInProbability_iff_tendstoInMeasure {ι Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {c : E} :
    TendstoInProbability (fun _ ↦ μ) X l c ↔ TendstoInMeasure μ X l (fun _ ↦ c) :=
  tendstoInMeasure_iff_dist.symm

/-- *Tail transfer from center convergence and concentration.* If deterministic centers
$`a : \iota \to E` converge to {lean}`c` along a filter {lean}`l` and, for a fixed threshold
$`0 < \varepsilon`, the measure of the concentration tail
$`\varepsilon / 2 \le \operatorname{dist}(X(i, \omega), a(i))` on possibly varying measure spaces
tends to $`0`, then the measure of $`\varepsilon \le \operatorname{dist}(X(i, \omega), c)` tends to
$`0` along {lean}`l`. See {forward}`TendstoInProbability.of_tendsto_center` for the all-threshold
conclusion. -/
theorem tendsto_measure_dist_ge_of_tendsto {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {X : (i : ι) → Ω i → E} {a : ι → E} {c : E}
    (ha : Tendsto a l (𝓝 c))
    {ε : ℝ} (hε : 0 < ε)
    (hfluc : Tendsto (fun i ↦ P i {ω | ε / 2 ≤ dist (X i ω) (a i)}) l (𝓝 0)) :
    Tendsto (fun i ↦ P i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfluc
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε)] with i hi
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [dist_triangle (X i ω) (a i) c]

/-- If the centers $`a(i)` tend to {lean}`c` and the deviation tails around them vanish at every
positive threshold, then {lean}`X` converges in probability to {lean}`c` on the varying measure
spaces. -/
theorem TendstoInProbability.of_tendsto_center {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → E} {c : E} (ha : Tendsto a l (𝓝 c))
    (hfluc : ∀ ε > 0, Tendsto (fun i ↦ P i {ω | ε ≤ dist (X i ω) (a i)}) l (𝓝 0)) :
    TendstoInProbability P X l c :=
  tendstoInProbability_iff_dist.mpr fun ε hε ↦
    tendsto_measure_dist_ge_of_tendsto ha hε (hfluc (ε / 2) (half_pos hε))

end TauCeti

namespace MeasureTheory.TendstoInMeasure

open Filter
open scoped Topology ENNReal

/-- Pairing functions preserves convergence in measure, without measurability or finiteness
assumptions on the measure, and along an arbitrary filter. -/
theorem prodMk {α ι E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂] {l : Filter ι}
    {f₁ : ι → α → E₁} {f₂ : ι → α → E₂} {g₁ : α → E₁} {g₂ : α → E₂}
    (h₁ : TendstoInMeasure μ f₁ l g₁) (h₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ (f₁ i x, f₂ i x)) l (fun x ↦ (g₁ x, g₂ x)) := by
  intro ε hε
  have hsum := (h₁ ε hε).add (h₂ ε hε)
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun i ↦ ?_
  simpa only [Prod.edist_eq, le_max_iff, Set.ofPred_or] using
    measure_union_le {x | ε ≤ edist (f₁ i x) (g₁ x)} {x | ε ≤ edist (f₂ i x) (g₂ x)}

/-- A continuous transformation preserves convergence in measure on a finite measure space
along an arbitrary filter, provided the transformed functions are eventually almost everywhere
strongly measurable. The transformation need not be uniformly continuous or bounded. -/
theorem continuous_comp {α ι E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂]
    {l : Filter ι} {f : ι → α → E₁} {g : α → E₁}
    (h : TendstoInMeasure μ f l g) {φ : E₁ → E₂} (hφ : Continuous φ)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ φ (f i x)) μ) :
    TendstoInMeasure μ (fun i x ↦ φ (f i x)) l (fun x ↦ φ (g x)) := by
  classical
  rw [tendstoInMeasure_iff_tendsto_toNNReal]
  intro ε hε
  by_contra hbad
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hbad
  obtain ⟨δ, hδ, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.1 hs
  let r : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hselect (n : ℕ) : ∃ i, AEStronglyMeasurable (fun x ↦ φ (f i x)) μ ∧
      μ {x | r n ≤ edist (f i x) (g x)} ≤ r n ∧
      δ ≤ (μ {x | ε ≤ edist (φ (f i x)) (φ (g x))}).toNNReal := by
    have hrpos : 0 < r n := ENNReal.pow_pos (by norm_num) _
    have hevent := (h (r n) hrpos).eventually (gt_mem_nhds hrpos)
    obtain ⟨i, hi, hfi, hri⟩ := (hfreq.and_eventually (hf.and hevent)).exists
    exact ⟨i, hfi, hri.le, Set.notMem_Iio.1 (Set.notMem_subset hsub hi)⟩
  choose ns hmeas hbound hbadbound using hselect
  have hseq : TendstoInMeasure μ (fun n ↦ f (ns n)) atTop g := by
    apply TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_edist hr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ ↦ zero_le)
    intro n
    have hsubset : {x | r n < edist (f (ns n) x) (g x)} ⊆
        {x | r n ≤ edist (f (ns n) x) (g x)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt hx
    exact (measure_mono hsubset).trans (hbound n)
  obtain ⟨ks, _, hlim⟩ := hseq.exists_seq_tendsto_ae
  have hcomp := tendstoInMeasure_of_tendsto_ae (fun n ↦ hmeas (ks n))
    (hlim.mono fun x hx ↦ (hφ.tendsto (g x)).comp hx)
  have hzero := tendstoInMeasure_iff_tendsto_toNNReal.mp hcomp ε hε
  exact (not_lt_of_ge (ge_of_tendsto' hzero (fun n ↦ hbadbound (ks n)))) hδ

/-- A continuous binary transformation preserves convergence in measure on a finite measure
space along an arbitrary filter, provided the transformed functions are eventually
almost everywhere strongly measurable. -/
theorem continuous_comp₂ {α ι E₁ E₂ E₃ : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂]
    [PseudoEMetricSpace E₃] {l : Filter ι}
    {f₁ : ι → α → E₁} {f₂ : ι → α → E₂} {g₁ : α → E₁} {g₂ : α → E₂}
    (h₁ : TendstoInMeasure μ f₁ l g₁) (h₂ : TendstoInMeasure μ f₂ l g₂)
    {φ : E₁ → E₂ → E₃} (hφ : Continuous (Function.uncurry φ))
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ φ (f₁ i x) (f₂ i x)) μ) :
    TendstoInMeasure μ (fun i x ↦ φ (f₁ i x) (f₂ i x)) l
      (fun x ↦ φ (g₁ x) (g₂ x)) :=
  (h₁.prodMk h₂).continuous_comp hφ hf

end MeasureTheory.TendstoInMeasure

namespace MeasureTheory

open Filter Topology
open scoped ENNReal

/-- Sectionwise convergence in measure almost everywhere implies convergence in measure on a
product of two finite measures if the distances to the limit are eventually jointly measurable. -/
theorem tendstoInMeasure_prod_of_ae_tendstoInMeasure
    {α β E ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [EDist E]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α × β → E} {g : α × β → E}
    (hf : ∀ᶠ i in l, Measurable (fun p ↦ edist (f i p) (g p)))
    (h : ∀ᵐ x ∂μ, TendstoInMeasure ν (fun n y ↦ f n (x, y)) l (fun y ↦ g (x, y))) :
    TendstoInMeasure (μ.prod ν) f l g := by
  intro ε hε
  let s (n : ι) := {p | ε ≤ edist (f n p) (g p)}
  have hs : ∀ᶠ i in l, MeasurableSet (s i) :=
    hf.mono fun _ hi ↦ measurableSet_le measurable_const hi
  refine Tendsto.congr' (hs.mono fun _ hi ↦ (Measure.prod_apply hi).symm) ?_
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ν (Prod.mk x ⁻¹' s n)) l (𝓝 0) :=
    h.mono fun x hx ↦ hx ε hε
  simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
    (fun _ ↦ ν Set.univ) (hs.mono fun _ hi ↦ measurable_measure_prodMk_left hi)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ measure_mono (Set.subset_univ _))
    (by rw [lintegral_const]; finiteness) hlim

/-- Convergence in measure transfers to an absolutely continuous finite measure. No
measurability of the functions, finiteness of the original measure, or countability of the
index filter is required. In particular, convergence in probability survives an absolutely
continuous change of probability measure. -/
theorem TendstoInMeasure.mono_ac {α E ι : Type*} {_ : MeasurableSpace α}
    {μ ν : Measure α} [IsFiniteMeasure ν] [EDist E] {l : Filter ι}
    {f : ι → α → E} {g : α → E} (hf : TendstoInMeasure μ f l g) (hνμ : ν ≪ μ) :
    TendstoInMeasure ν f l g :=
  fun ε hε ↦ hνμ.tendsto_measure_zero (hf ε hε)

/-- Equivalent finite measures have the same convergent-in-measure families. This does not
assert preservation of any Lᵖ moment. -/
theorem tendstoInMeasure_iff_of_mutuallyAbsolutelyContinuous {α E ι : Type*}
    {_ : MeasurableSpace α} {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [EDist E] {l : Filter ι} {f : ι → α → E} {g : α → E}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    TendstoInMeasure μ f l g ↔ TendstoInMeasure ν f l g :=
  ⟨fun h ↦ h.mono_ac hνμ, fun h ↦ h.mono_ac hμν⟩

/-- A family that converges in measure to {lean}`g` under {lean}`μ` and to {lean}`h` under
{lean}`ν`, along a countably generated filter, separates the two measures when {lean}`g` and
{lean}`h` differ {lean}`μ`-almost everywhere: {lean}`μ` and {lean}`ν` are mutually singular. No
measurability of the functions and no finiteness of the measures is required. The proof adapts the
subsequence-extraction argument of Mathlib's {name}`MeasureTheory.tendstoInMeasure_ae_unique` to two
measures. -/
theorem TendstoInMeasure.mutuallySingular {α ι E : Type*} {_ : MeasurableSpace α}
    {μ ν : Measure α} [EMetricSpace E] {u : Filter ι} [NeBot u] [IsCountablyGenerated u]
    {f : ι → α → E} {g h : α → E} (hμ : TendstoInMeasure μ f u g)
    (hν : TendstoInMeasure ν f u h) (hgh : ∀ᵐ x ∂μ, g x ≠ h x) : μ ⟂ₘ ν := by
  obtain ⟨ns, hns, hg⟩ := hμ.exists_seq_tendsto_ae'
  obtain ⟨ms, hms, hh⟩ := (hν.comp hns).exists_seq_tendsto_ae'
  -- Off a `μ`-null set the subsequence `f ∘ ns` tends to `g ≠ h`, and off a `ν`-null set its
  -- further subsequence tends to `h`; no point lies outside both null sets.
  refine .mk (ae_iff.1 (hgh.and hg)) (ae_iff.1 hh) fun x _ ↦ ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact not_and_or.1 fun ⟨⟨hne, hxg⟩, hxh⟩ ↦ hne (tendsto_nhds_unique (hxg.comp hms) hxh)

/-- If the mean norms tend to zero, every positive norm tail has vanishing measure, even
on varying measure spaces. Integrability of the norms is only needed eventually. -/
theorem tendsto_measure_norm_ge_of_tendsto_integral_norm {ι E : Type*}
    [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    {l : Filter ι} {f : ∀ i, Ω i → E}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ ‖f i ω‖) (μ i))
    (hlim : Tendsto (fun i ↦ ∫ ω, ‖f i ω‖ ∂μ i) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i {ω | ε ≤ ‖f i ω‖}) l (𝓝 0) := by
  have hupper := ENNReal.tendsto_ofReal (hlim.div_const ε)
  simp only [zero_div, ENNReal.ofReal_zero] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hint] with i hi
  have hMarkov := meas_ge_le_lintegral_div hi.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω ↦ norm_nonneg (f i ω)),
    ← ENNReal.ofReal_div_of_pos hε] at hMarkov
  simpa only [ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using hMarkov

/-- Convergence in mean square implies convergence in measure, for any measure and filter.
Integrability of the squared deviations is needed only eventually. -/
theorem tendstoInMeasure_of_tendsto_integral_norm_sq {Ω E ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SeminormedAddCommGroup E]
    {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (hint : ∀ᶠ k in l, Integrable (fun ω ↦ ‖f k ω - g ω‖ ^ 2) μ)
    (hlim : Tendsto (fun k ↦ ∫ ω, ‖f k ω - g ω‖ ^ 2 ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦ ?_
  have hbound := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hlim.div_const (ε ^ 2))
  simp only [zero_div, ENNReal.ofReal_zero, Function.comp_def] at hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hint] with k hk
  exact TauCeti.meas_ge_le_integral_sq_div_sq hk hε

/-- *Convergence in mean square gives an almost everywhere convergent subsequence.* If
$`\|f(n) - g\|^2` is eventually integrable and $`\int \|f(n) - g\|^2 \to 0`, then a subsequence of
$`f(n)` converges to {lean}`g` almost everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto_integral_norm_sub_sq {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [SeminormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hint : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖f n x - g x‖ ^ 2) μ)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_integral_norm_sq hint h).exists_seq_tendsto_ae

/-- *Convergence in $`L^1` gives an almost everywhere convergent subsequence.* If the $`f(n)` and
{lean}`g` are almost everywhere strongly measurable and $`\int^{-} \|f(n) - g\|_e \to 0`, then a
subsequence of $`f(n)` converges to {lean}`g` almost everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto_lintegral_enorm_sub {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun n ↦ ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (h.congr fun n ↦
    (eLpNorm_one_eq_lintegral_eNorm ((hf n).sub hg)).symm)).exists_seq_tendsto_ae

/-- *Convergence in $`L^p` of extended nonnegative functions gives an almost everywhere convergent
sequence.* If $`e i : \alpha \to \mathbb{R}\ge0\infty` satisfy $`\|e i\|_p \to 0` along a countably
generated filter {lean}`l`, for some $`p \ne 0`, then there is a sequence $`\operatorname{ns}(k)`
tending to {lean}`l` along which $`e(\operatorname{ns}(k)) \to 0` almost everywhere. No
measurability is assumed: the seminorms are eventually finite, which forces it. -/
theorem exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : p ≠ 0) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {e : ι → α → ℝ≥0∞} (he : Tendsto (fun i ↦ eLpNorm (e i) p μ) l (𝓝 0)) :
    ∃ ns : ℕ → ι, Tendsto ns atTop l ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ e (ns k) x) atTop (𝓝 0) := by
  -- The real parts `(e i x).toReal` tend to `0` in measure.
  have hle (i : ι) : eLpNorm (fun x ↦ (e i x).toReal) p μ ≤ eLpNorm (e i) p μ := by
    by_cases hm : AEStronglyMeasurable (e i) μ
    · exact eLpNorm_mono_eNorm hm.aemeasurable.ennreal_toReal.aestronglyMeasurable fun x ↦ by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, eNorm_eq_self]
        exact ENNReal.ofReal_toReal_le
    · simp [eLpNorm_of_not_aestronglyMeasurable hm]
  have hmeas : TendstoInMeasure μ (fun i x ↦ (e i x).toReal) l 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm hp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds he (fun _ ↦ zero_le) fun i ↦ by simpa using hle i)
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae'
  -- From some `K` on, the functions `e (ns k)` are finite almost everywhere.
  obtain ⟨K, hK⟩ :=
    eventually_atTop.1 (hns.eventually (he.eventually_lt_const ENNReal.zero_lt_top))
  have hfin : ∀ᵐ x ∂μ, ∀ k, e (ns (k + K)) x < ∞ :=
    ae_all_iff.2 fun k ↦ TauCeti.ae_lt_top_of_eLpNorm_ne_top hp (hK _ (Nat.le_add_left K k)).ne
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hfin] with x hx hxf
  rw [← tendsto_add_atTop_iff_nat K]
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp ((tendsto_add_atTop_iff_nat K).2 hx)
  simp only [Function.comp_def, ENNReal.ofReal_zero] at h
  exact h.congr fun k ↦ ENNReal.ofReal_toReal (hxf k).ne

/-- *Domination by a finite sum gives an almost everywhere convergent sequence.* If
$`e(i) \le \sum_{k \in s} f(k, i)` almost everywhere, simultaneously for all $`i`, and
$`\|f k i\|_p \to 0` along a countably generated filter {lean}`l` for every $`k \in s`, for some
$`p \ne 0`, then there is a sequence $`\operatorname{ns}(m)` tending to {lean}`l` along which
$`e(\operatorname{ns}(m)) \to 0` almost everywhere. No measurability is assumed. -/
theorem exists_seq_tendsto_ae_zero_of_le_sum {α ι κ : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : p ≠ 0) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {s : Finset κ} {e : ι → α → ℝ≥0∞} {f : κ → ι → α → ℝ≥0∞}
    (hle : ∀ᵐ x ∂μ, ∀ i, e i x ≤ ∑ k ∈ s, f k i x)
    (hf : ∀ k ∈ s, Tendsto (fun i ↦ eLpNorm (f k i) p μ) l (𝓝 0)) :
    ∃ ns : ℕ → ι, Tendsto ns atTop l ∧ ∀ᵐ x ∂μ, Tendsto (fun m ↦ e (ns m) x) atTop (𝓝 0) := by
  classical
  -- Extract the almost everywhere convergent sequences of the summands one after the other.
  have key : ∃ ns : ℕ → ι, Tendsto ns atTop l ∧
      ∀ k ∈ s, ∀ᵐ x ∂μ, Tendsto (fun m ↦ f k (ns m) x) atTop (𝓝 0) := by
    clear hle
    induction s using Finset.induction_on with
    | empty => exact l.exists_seq_tendsto.imp fun _ h ↦ ⟨h, by simp⟩
    | insert a s ha ih =>
      obtain ⟨ns, hns, hae⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      obtain ⟨n₂, hn₂, hae₂⟩ :=
        exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm hp ((hf a (s.mem_insert_self a)).comp hns)
      refine ⟨ns ∘ n₂, hns.comp hn₂, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hae₂
      · filter_upwards [hae k hk] with x hx using hx.comp hn₂
  obtain ⟨ns, hns, hae⟩ := key
  refine ⟨ns, hns, ?_⟩
  filter_upwards [(eventually_all_finset s).2 hae, hle] with x hx hxle
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum s hx) (fun _ ↦ zero_le) fun m ↦ hxle (ns m)

/-- *Domination by a finite sum preserves convergence to $`0` in $`L^p`.* If the $`e(i)` are almost
everywhere measurable, $`e(i) \le \sum_{k \in s} f(k, i)` almost everywhere for every $`i`, and
$`\|f k i\|_p \to 0` along {lean}`l` for every $`k \in s`, for some $`1 \le p`, then
$`\|e i\|_p \to 0`. -/
theorem tendsto_eLpNorm_of_le_sum {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {l : Filter ι} {s : Finset κ} {e : ι → α → ℝ≥0∞}
    {f : κ → ι → α → ℝ≥0∞} (he : ∀ i, AEMeasurable (e i) μ)
    (hle : ∀ i, ∀ᵐ x ∂μ, e i x ≤ ∑ k ∈ s, f k i x)
    (hf : ∀ k ∈ s, Tendsto (fun i ↦ eLpNorm (f k i) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (e i) p μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum s hf) (fun _ ↦ zero_le) fun i ↦ ?_
  calc eLpNorm (e i) p μ ≤ eLpNorm (∑ k ∈ s, f k i) p μ :=
        eLpNorm_mono_eNorm_ae (he i).aestronglyMeasurable (by
          filter_upwards [hle i] with x hx
          simpa using hx)
    _ ≤ ∑ k ∈ s, eLpNorm (f k i) p μ := eLpNorm_sum_le hp

/-- *An $`L^1` limit of constants is almost everywhere constant.* If the constants $`c(n)` converge
in $`L^1(\mu)` to {lean}`v`, for a nonzero measure {lean}`μ`, then {lean}`v` agrees almost
everywhere with a constant. -/
theorem exists_ae_eq_const_of_tendsto_lintegral_enorm_sub {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] (hμ : μ ≠ 0) {v : α → E}
    (hv : AEStronglyMeasurable v μ) {c : ℕ → E}
    (hc : Tendsto (fun n ↦ ∫⁻ x, ‖c n - v x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∃ c₀ : E, ∀ᵐ x ∂μ, v x = c₀ := by
  obtain ⟨ns, -, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_lintegral_enorm_sub
    (f := fun n _ ↦ c n) (fun _ ↦ aestronglyMeasurable_const) hv hc
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨x₀, hx₀⟩ := hae.exists
  exact ⟨v x₀, hae.mono fun x hx ↦ tendsto_nhds_unique hx hx₀⟩

/-- *Pointwise bounds pass to limits in mean square.* If $`\|f(n) - g\|^2` is eventually integrable
and $`\int \|f(n) - g\|^2 \to 0`, each $`\varphi x` is continuous and
$`\varphi(x, f(n, x)) \le c(n)` almost everywhere with $`c n \to M`, then $`\varphi(x, g(x)) \le M`
almost everywhere. -/
theorem ae_le_of_tendsto_integral_norm_sub_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddCommGroup E] {f : ℕ → α → E} {g : α → E} {φ : α → E → ℝ} {c : ℕ → ℝ} {M : ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖f n x - g x‖ ^ 2) μ)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) (hφ : ∀ x, Continuous (φ x))
    (hc : Tendsto c atTop (𝓝 M)) (hle : ∀ n, ∀ᵐ x ∂μ, φ x (f n x) ≤ c n) :
    ∀ᵐ x ∂μ, φ x (g x) ≤ M := by
  obtain ⟨ns, hns, hlim⟩ := exists_subseq_ae_tendsto_of_tendsto_integral_norm_sub_sq hint h
  exact TauCeti.ae_le_of_tendsto_of_tendsto_of_frequently (F₂ := fun k _ ↦ c (ns k))
    (G₂ := fun _ ↦ M) (hlim.mono fun x hx ↦ ((hφ x).tendsto (g x)).comp hx)
    (Eventually.of_forall fun _ ↦ hc.comp hns.tendsto_atTop)
    (Eventually.of_forall fun k ↦ hle (ns k)).frequently

section Algebra

variable {α ι 𝕜 E E₁ E₂ F R : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι}

/-- A constant family of functions converges in measure to itself along any filter. -/
theorem tendstoInMeasure_const [PseudoEMetricSpace E] (g : α → E) :
    TendstoInMeasure μ (fun _ : ι ↦ g) l g := by
  intro ε hε
  simpa [edist_self, hε.ne'] using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ≥0∞)) l (𝓝 0))

/-- A deterministic family $`c : \iota \to E` converging to {lean}`c₀` in {lean}`E` converges to the
constant function {lean}`fun _ ↦ c₀` in measure on any measure space. -/
theorem _root_.Filter.Tendsto.tendstoInMeasure_const [PseudoEMetricSpace E]
    {c : ι → E} {c₀ : E} (hc : Tendsto c l (𝓝 c₀)) :
    TendstoInMeasure μ (fun i _ ↦ c i) l (fun _ ↦ c₀) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [EMetric.tendsto_nhds.mp hc ε hε] with i hi
  simp [hi.not_ge]

/-- Post-composing with a uniformly continuous map preserves convergence in measure on any
measure space, without measurability hypotheses. -/
theorem TendstoInMeasure.uniformContinuous_comp [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {Φ : E → F} (hΦ : UniformContinuous Φ) {f : ι → α → E} {g : α → E}
    (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ Φ (f i x)) l (fun x ↦ Φ (g x)) := by
  intro ε hε
  obtain ⟨δ, hδ, hΦδ⟩ := EMetric.uniformContinuous_iff.mp hΦ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ)
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq] at hx ⊢
  by_contra! hlt
  exact hx.not_gt (hΦδ hlt)

/-- Combining two families that converge in measure via a uniformly continuous binary operation
preserves convergence in measure on any measure space, without measurability hypotheses. -/
theorem TendstoInMeasure.uniformContinuous₂_comp [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂]
    [PseudoEMetricSpace F] {Ψ : E₁ → E₂ → F} (hΨ : UniformContinuous₂ Ψ)
    {f₁ : ι → α → E₁} {g₁ : α → E₁} {f₂ : ι → α → E₂} {g₂ : α → E₂}
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ Ψ (f₁ i x) (f₂ i x)) l (fun x ↦ Ψ (g₁ x) (g₂ x)) :=
  (hf₁.prodMk hf₂).uniformContinuous_comp hΨ

/-- A family converging in measure is Cauchy in measure: for every $`\varepsilon > 0`, the measure
of the set where two of its members are at least {lean}`ε` apart tends to $`0` as both indices tend
along {lean}`l`. No measurability or finiteness assumption is needed. -/
theorem TendstoInMeasure.tendsto_measure_dist_ge_prod [PseudoMetricSpace E] {f : ι → α → E}
    {g : α → E} (h : TendstoInMeasure μ f l g) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p : ι × ι ↦ μ {x | ε ≤ dist (f p.1 x) (f p.2 x)}) (l ×ˢ l) (𝓝 0) := by
  have hd : TendstoInMeasure μ (fun p x ↦ dist (f p.1 x) (f p.2 x)) (l ×ˢ l)
      (fun x ↦ dist (g x) (g x)) :=
    TendstoInMeasure.uniformContinuous₂_comp (Ψ := fun a b : E ↦ dist a b) uniformContinuous_dist
      (h.comp tendsto_fst) (h.comp tendsto_snd)
  simpa only [dist_self, Real.dist_0_eq_abs, abs_dist] using tendstoInMeasure_iff_dist.1 hd ε hε

/-- Pointwise addition preserves convergence in measure in any uniform additive group and on
any measure space. -/
theorem TendstoInMeasure.add [AddGroup E] [PseudoEMetricSpace E] [IsUniformAddGroup E]
    {f₁ f₂ : ι → α → E} {g₁ g₂ : α → E}
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ f₁ i x + f₂ i x) l (fun x ↦ g₁ x + g₂ x) :=
  hf₁.uniformContinuous₂_comp uniformContinuous_add hf₂

/-- Pointwise negation preserves convergence in measure in any uniform additive group and on
any measure space. -/
theorem TendstoInMeasure.neg [AddGroup E] [PseudoEMetricSpace E] [IsUniformAddGroup E]
    {f : ι → α → E} {g : α → E} (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ -f i x) l (fun x ↦ -g x) :=
  hf.uniformContinuous_comp uniformContinuous_neg

/-- Pointwise subtraction preserves convergence in measure in any uniform additive group and on
any measure space. -/
theorem TendstoInMeasure.sub [AddGroup E] [PseudoEMetricSpace E] [IsUniformAddGroup E]
    {f₁ f₂ : ι → α → E} {g₁ g₂ : α → E}
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ f₁ i x - f₂ i x) l (fun x ↦ g₁ x - g₂ x) :=
  hf₁.uniformContinuous₂_comp uniformContinuous_sub hf₂

/-- Pointwise multiplication by a fixed scalar preserves convergence in measure whenever
constant scalar multiplication is uniformly continuous, on any measure space. -/
theorem TendstoInMeasure.const_smul [SMul 𝕜 E] [PseudoEMetricSpace E]
    [UniformContinuousConstSMul 𝕜 E] {f : ι → α → E} {g : α → E}
    (hf : TendstoInMeasure μ f l g) (c : 𝕜) :
    TendstoInMeasure μ (fun i x ↦ c • f i x) l (fun x ↦ c • g x) :=
  hf.uniformContinuous_comp (uniformContinuous_const_smul c)

/-- Pointwise scalar multiplication by a uniformly bounded function preserves convergence in
measure, with no measurability or finite-measure assumptions. -/
theorem TendstoInMeasure.bdd_smul [SeminormedAddCommGroup 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] {c : α → 𝕜} {C : ℝ} {f : ι → α → E} {g : α → E}
    (hc : ∀ x, ‖c x‖ ≤ C) (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ c x • f i x) l (fun x ↦ c x • g x) :=
  tendstoInMeasure_iff_dist.2 fun ε hε ↦ by
    have hM : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.1 hf (ε / max C 1) (div_pos hε hM))
      (fun _ ↦ zero_le) fun i ↦ measure_mono fun x hx ↦ (div_le_iff₀' hM).2 <|
        hx.trans ((dist_smul_pair (c x) (f i x) (g x)).trans <| by
          rw [dist_zero_right]
          exact mul_le_mul_of_nonneg_right ((hc x).trans (le_max_left C 1)) dist_nonneg)

/-- Finite sums preserve convergence in measure in any uniform additive commutative group and on
any measure space. -/
theorem TendstoInMeasure.finset_sum {κ : Type*} [AddCommGroup E] [PseudoEMetricSpace E]
    [IsUniformAddGroup E] (s : Finset κ) {f : κ → ι → α → E} {g : κ → α → E}
    (hf : ∀ j ∈ s, TendstoInMeasure μ (f j) l (g j)) :
    TendstoInMeasure μ (fun i x ↦ ∑ j ∈ s, f j i x) l (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInMeasure_const (μ := μ) (l := l) fun _ : α ↦ (0 : E)
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- On a finite measure space, the measure of $`\{x \mid r \le \operatorname{dist}(g(x), y_0)\}`
tends to $`0` as $`r \to \infty` for every almost-everywhere strongly measurable function {lean}`g`.
Both finiteness of {lean}`μ` and measurability of {lean}`g` are essential. -/
theorem tendsto_measure_dist_ge_atTop [PseudoMetricSpace E] [IsFiniteMeasure μ]
    {g : α → E} (hg : AEStronglyMeasurable g μ) (y₀ : E) :
    Tendsto (fun r : ℝ ↦ μ {x | r ≤ dist (g x) y₀}) atTop (𝓝 0) := by
  let g' : α → E := hg.mk g
  have hmeas : ∀ r : ℝ, MeasurableSet {x | r ≤ dist (g' x) y₀} := fun r ↦
    measurableSet_le measurable_const
      (hg.stronglyMeasurable_mk.dist stronglyMeasurable_const).measurable
  have hanti : Antitone (fun r : ℝ ↦ {x | r ≤ dist (g' x) y₀}) := fun r s hrs x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact hrs.trans hx
  have hinter : (⋂ r : ℝ, {x | r ≤ dist (g' x) y₀}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact exists_gt (dist (g' x) y₀)
  have hlim := tendsto_measure_iInter_atTop (fun r ↦ (hmeas r).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  rw [hinter, measure_empty] at hlim
  refine hlim.congr fun r ↦ measure_congr ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  simp [g', hx]

/-- On a finite measure space, the real measure of the upper tail $`\{x \mid r \le \|g(x)\|\}` tends
to $`0` as $`r \to \infty` for every almost-everywhere strongly measurable function {lean}`g`. -/
theorem tendsto_measureReal_norm_ge_atTop [SeminormedAddGroup E] [IsFiniteMeasure μ]
    {g : α → E} (hg : AEStronglyMeasurable g μ) :
    Tendsto (fun r : ℝ ↦ μ.real {x | r ≤ ‖g x‖}) atTop (𝓝 0) := by
  simpa [measureReal_def, Function.comp_def, dist_zero_right] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_dist_ge_atTop hg 0)

/-- On a finite measure space, let extended nonnegative functions $`f(i)` tend to zero in measure,
in the sense that their upper tails $`\{x \mid \varepsilon \le f(i, x)\}` have measure tending to
zero. Then so do their products with the extended norm of a fixed almost-everywhere strongly
measurable function. The values $`f i x = \infty` are allowed, as for lower Lebesgue integrals. -/
theorem tendsto_measure_le_enorm_mul [SeminormedAddGroup E] [IsFiniteMeasure μ] {g : α → E}
    (hg : AEStronglyMeasurable g μ) {f : ι → α → ℝ≥0∞}
    (hf : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ μ {x | ε ≤ f i x}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ {x | ε ≤ ‖g x‖ₑ * f i x}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  -- Outside a set of measure at most `η / 2`, the factor is bounded by some `R`.
  obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.mp (tendsto_measure_dist_ge_atTop hg 0))
    (η / 2) hη2).exists
  have hRε : 0 < ε / ENNReal.ofReal R := ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hf _ hRε) (η / 2) hη2] with i hi
  have hsub : {x | ε ≤ ‖g x‖ₑ * f i x} ⊆
      {x | R ≤ dist (g x) 0} ∪ {x | ε / ENNReal.ofReal R ≤ f i x} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    by_cases hgx : R ≤ dist (g x) 0
    · exact Or.inl hgx
    · right
      have hle : ‖g x‖ₑ ≤ ENNReal.ofReal R := by
        rw [← ofReal_norm, ← dist_zero_right]
        exact ENNReal.ofReal_le_ofReal (not_le.mp hgx).le
      exact ENNReal.div_le_of_le_mul' (hx.trans (mul_le_mul_left hle _))
  calc μ {x | ε ≤ ‖g x‖ₑ * f i x}
      ≤ μ {x | R ≤ dist (g x) 0} + μ {x | ε / ENNReal.ofReal R ≤ f i x} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 := add_le_add hR hi
    _ = η := ENNReal.add_halves η

/-- Deterministic four-tail deviation estimate for a binary map uniformly continuous on a ball:
outside the two cutoff tails for the limit pair $`(g_1, g_2)` and the two proximity tails for
$`(f_1, g_1)` and $`(f_2, g_2)`, both pairs lie in {lean}`Metric.ball (y₁, y₂) (M + r)` at distance
$`< \delta_0`, so the output deviation is $`< \varepsilon`. -/
private theorem measure_dist_ge_le_of_ball_bound [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    [PseudoMetricSpace F] {Ψ : E₁ × E₂ → F} {y₁ : E₁} {y₂ : E₂} {M r ε δ₀ δ : ℝ}
    (hδ₀ : δ ≤ δ₀) (hδr : δ ≤ r)
    (huc : ∀ p ∈ Metric.ball (y₁, y₂) (M + r), ∀ q ∈ Metric.ball (y₁, y₂) (M + r),
      dist p q < δ₀ → dist (Ψ p) (Ψ q) < ε)
    (f₁ g₁ : α → E₁) (f₂ g₂ : α → E₂) :
    μ {x | ε ≤ dist (Ψ (f₁ x, f₂ x)) (Ψ (g₁ x, g₂ x))} ≤
      (μ {x | M ≤ dist (g₁ x) y₁} + μ {x | M ≤ dist (g₂ x) y₂}) +
        (μ {x | δ ≤ dist (f₁ x) (g₁ x)} + μ {x | δ ≤ dist (f₂ x) (g₂ x)}) := by
  have hsub : {x | ε ≤ dist (Ψ (f₁ x, f₂ x)) (Ψ (g₁ x, g₂ x))} ⊆
      ({x | M ≤ dist (g₁ x) y₁} ∪ {x | M ≤ dist (g₂ x) y₂}) ∪
      ({x | δ ≤ dist (f₁ x) (g₁ x)} ∪ {x | δ ≤ dist (f₂ x) (g₂ x)}) := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨⟨hg₁, hg₂⟩, ⟨hf₁, hf₂⟩⟩
    have hr : 0 < r := (dist_nonneg.trans_lt hf₁).trans_le hδr
    have hp₁ : (f₁ x, f₂ x) ∈ Metric.ball (y₁, y₂) (M + r) := by
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_triangle (f₁ x) (g₁ x) y₁).trans_lt (by linarith),
        (dist_triangle (f₂ x) (g₂ x) y₂).trans_lt (by linarith)⟩
    have hp₀ : (g₁ x, g₂ x) ∈ Metric.ball (y₁, y₂) (M + r) := by
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hp_dist : dist (f₁ x, f₂ x) (g₁ x, g₂ x) < δ₀ :=
      (max_lt hf₁ hf₂).trans_le hδ₀
    exact hx.not_gt (huc (f₁ x, f₂ x) hp₁ (g₁ x, g₂ x) hp₀ hp_dist)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_union_le _ _)))

/-- On a finite measure space, bounded scalar multiplication preserves convergence in measure
jointly in the scalar and vector families along any filter, provided both limit functions are
almost-everywhere strongly measurable. -/
theorem TendstoInMeasure.smul [Zero 𝕜] [Zero E] [PseudoMetricSpace 𝕜] [PseudoMetricSpace E]
    [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] [IsFiniteMeasure μ]
    {c : ι → α → 𝕜} {c₀ : α → 𝕜} {f : ι → α → E} {g : α → E}
    (hc₀ : AEStronglyMeasurable c₀ μ) (hg : AEStronglyMeasurable g μ)
    (hc : TendstoInMeasure μ c l c₀) (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ c i x • f i x) l (fun x ↦ c₀ x • g x) := by
  rw [tendstoInMeasure_iff_dist] at hc hf ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  have hη4 : 0 < η / 2 / 2 := ENNReal.div_pos hη2.ne' ENNReal.ofNat_ne_top
  -- Use tightness of the limit functions to confine `(c₀, g)` to a bounded ball up to `η / 2`.
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.mp
    (tendsto_measure_dist_ge_atTop hc₀ 0) (η / 2 / 2) hη4
  obtain ⟨N₂, hN₂⟩ := ENNReal.tendsto_atTop_zero.mp
    (tendsto_measure_dist_ge_atTop hg 0) (η / 2 / 2) hη4
  let M : ℝ := max N₁ N₂
  have hMc₀ : μ {x | M ≤ dist (c₀ x) 0} ≤ η / 2 / 2 := hN₁ M (le_max_left _ _)
  have hMg : μ {x | M ≤ dist (g x) 0} ≤ η / 2 / 2 := hN₂ M (le_max_right _ _)
  -- Bounded scalar multiplication is uniformly continuous on the enlarged ball of radius `M + 1`.
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (Metric.isBounded_ball (x := (0 : 𝕜 × E)) (r := M + 1)).uniformContinuousOn_smul ε hε
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  -- Apply the four-tail measure bound once `c i` and `f i` are within `δ` of their limits.
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hc δ hδ)) (η / 2 / 2) hη4,
    (ENNReal.tendsto_nhds_zero.mp (hf δ hδ)) (η / 2 / 2) hη4] with i hic hif
  calc μ {x | ε ≤ dist (c i x • f i x) (c₀ x • g x)}
      ≤ (μ {x | M ≤ dist (c₀ x) 0} + μ {x | M ≤ dist (g x) 0}) +
          (μ {x | δ ≤ dist (c i x) (c₀ x)} + μ {x | δ ≤ dist (f i x) (g x)}) :=
        measure_dist_ge_le_of_ball_bound (Ψ := fun p : 𝕜 × E ↦ p.1 • p.2)
          (min_le_left δ₀ 1) (min_le_right δ₀ 1) huc (c i) c₀ (f i) g
    _ ≤ (η / 2 / 2 + η / 2 / 2) + (η / 2 / 2 + η / 2 / 2) :=
        add_le_add (add_le_add hMc₀ hMg) (add_le_add hic hif)
    _ = η := by simp only [ENNReal.add_halves]

/-- On a finite measure space, multiplying by a deterministic scalar family $`c i \to c_0`
preserves convergence in measure when the limit function is almost-everywhere strongly
measurable. -/
theorem _root_.Filter.Tendsto.smul_tendstoInMeasure [Zero 𝕜] [Zero E] [PseudoMetricSpace 𝕜]
    [PseudoMetricSpace E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] [IsFiniteMeasure μ]
    {c : ι → 𝕜} {c₀ : 𝕜} {f : ι → α → E} {g : α → E}
    (hc : Tendsto c l (𝓝 c₀)) (hg : AEStronglyMeasurable g μ)
    (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ c i • f i x) l (fun x ↦ c₀ • g x) :=
  hc.tendstoInMeasure_const.smul aestronglyMeasurable_const hg hf

/-- On a finite measure space, bounded pointwise multiplication preserves convergence in measure
along any filter when both limit functions are almost-everywhere strongly measurable. -/
theorem TendstoInMeasure.mul [Zero R] [Mul R] [PseudoMetricSpace R] [IsBoundedSMul R R]
    [IsFiniteMeasure μ] {f₁ f₂ : ι → α → R} {g₁ g₂ : α → R}
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ f₁ i x * f₂ i x) l (fun x ↦ g₁ x * g₂ x) :=
  hf₁.smul hg₁ hg₂ hf₂

end Algebra

/-- On a finite measure space, the complements of measurable events containing almost every point
eventually along a countably generated filter have measure tending to $`0`. -/
theorem tendsto_measure_compl_of_ae_eventually_mem {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι → Set α} (hG : ∀ i, MeasurableSet (G i))
    (hmem : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ G i) :
    Tendsto (fun i ↦ μ (G i)ᶜ) l (𝓝 0) := by
  simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (As := fun i ↦ (G i)ᶜ) l
    MeasurableSet.empty (fun i ↦ (hG i).compl) <| hmem.mono fun x hx ↦ hx.mono fun i hi ↦ by
      simp [hi]

/-- On a finite measure space, fixed-threshold tail convergence to $`0` of measurable
$`\mathbb{R}\ge0\infty`-valued errors transfers along any countably generated filter to another
measurable error family that is dominated by it eventually in the filter for almost every sample
point. -/
theorem tendsto_measure_ge_of_ae_eventually_le {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {E F : ι → α → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) (hF : ∀ i, Measurable (F i))
    {ε : ℝ≥0∞} (hlim : Tendsto (fun i ↦ μ {x | ε ≤ F i x}) l (𝓝 0))
    (hle : ∀ᵐ x ∂μ, ∀ᶠ i in l, E i x ≤ F i x) :
    Tendsto (fun i ↦ μ {x | ε ≤ E i x}) l (𝓝 0) := by
  let B (i : ι) : Set α := {x | ε ≤ E i x} \ {x | ε ≤ F i x}
  have hB : Tendsto (fun i ↦ μ (B i)) l (𝓝 0) := by
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (As := B) l
      MeasurableSet.empty
      (fun i ↦ (measurableSet_le measurable_const (hE i)).diff
        (measurableSet_le measurable_const (hF i)))
      (hle.mono fun x hx ↦ hx.mono fun i hi ↦ by
        simp only [B, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_not]
        exact fun hεE ↦ hεE.trans hi)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hlim.add hB) (fun _ ↦ zero_le) fun i ↦
    (measure_mono fun x hx ↦ by simp only [B, Set.mem_union, Set.mem_sdiff]; tauto).trans
      (measure_union_le _ _)

/-- Monotonicity in the inner measure transfers convergence to $`0` in {lean}`ν`-measure of lower
integrals $`y \mapsto \int^{-} f(i, x, y) \, d\mu_2(x)` to any dominated inner measure
$`\mu_1 \le \mu_2`, with no measurability or finiteness assumptions. -/
theorem tendsto_measure_lintegral_mono {α β ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ₁ μ₂ : Measure α} {ν : Measure β}
    (hμ : μ₁ ≤ μ₂) {l : Filter ι} {f : ι → α → β → ℝ≥0∞}
    (he : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, f i x y ∂μ₂}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, f i x y ∂μ₁}) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (he ε hε)
    (fun _ ↦ zero_le) fun _ ↦ measure_mono fun _ hω ↦ hω.trans (lintegral_mono' hμ le_rfl)

/-- If $`\|f(i, x, y)\|_e \le \|\xi(y)\|_e \cdot \|g(i, x, y)\|_e` with {lean}`ξ` uniformly
norm-bounded and the slice square lower integrals
$`y \mapsto \int^{-} \|g(i, x, y)\|_e^2 \, d\mu(x)` converge to $`0` in {lean}`ν`-measure along
{lean}`l`, then so do the slice square lower integrals of $`f(i)`. Neither measurability nor
finiteness of {lean}`μ` or {lean}`ν` is needed. -/
theorem tendsto_measure_lintegral_enorm_sq_bdd_mul {α β ι E F G : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}
    [ENorm E] [ENorm F] [SeminormedAddCommGroup G] {l : Filter ι}
    {f : ι → α → β → E} {g : ι → α → β → F} {ξ : β → G} {C : ℝ}
    (hC : ∀ y, ‖ξ y‖ ≤ C)
    (he : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0))
    (hle : ∀ i x y, ‖f i x y‖ₑ ≤ ‖ξ y‖ₑ * ‖g i x y‖ₑ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0) := by
  let M : NNReal := ⟨max C 1, by positivity⟩
  have hM0 : (M : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (NNReal.coe_pos.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne'
  have hξM (y : β) : ‖ξ y‖ₑ ≤ M := by
    rw [eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]; exact (hC y).trans (le_max_left _ _)
  have hM2_pos : (0 : ℝ≥0∞) < (M : ℝ≥0∞) ^ 2 := sq (M : ℝ≥0∞) ▸ ENNReal.mul_pos hM0 hM0
  have hM2_top : (M : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he (ε / (M : ℝ≥0∞) ^ 2) (ENNReal.div_pos hε.ne' hM2_top))
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq, ENNReal.div_le_iff_le_mul (Or.inl hM2_pos.ne') (Or.inl hM2_top), mul_comm]
  exact hy.trans <| (lintegral_mono fun x ↦ ((pow_le_pow_left (hle i x y) 2).trans_eq
    (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left (hξM y) 2)
      zero_le)).trans_eq (lintegral_const_mul' _ _ hM2_top)

/-- If eventually in {lean}`l`, for every $`y`, the squared norm $`x \mapsto \|f(i, x, y)\|_e^2` of
the first slice is {lean}`μ`-almost-everywhere measurable, and the slice square lower integrals
$`y \mapsto \int^{-} \|f(i, x, y)\|_e^2 \, d\mu(x)` and
$`y \mapsto \int^{-} \|g(i, x, y)\|_e^2 \, d\mu(x)` both converge to $`0` in {lean}`ν`-measure along
{lean}`l`, then so does the slice square lower integral of $`f(i) + g(i)`. -/
theorem tendsto_measure_lintegral_enorm_add_sq {α β ι E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}
    [SeminormedAddCommGroup E] {l : Filter ι} {f g : ι → α → β → E}
    (hf : ∀ᶠ i in l, ∀ y, AEMeasurable (fun x ↦ ‖f i x y‖ₑ ^ 2) μ)
    (he₁ : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0))
    (he₂ : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖f i x y + g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0) := by
  have hδ : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  have hsum : Tendsto (fun i ↦ ν {y | ε / 4 ≤ ∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ} +
      ν {y | ε / 4 ≤ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0) := by
    simpa using (he₁ _ hδ).add (he₂ _ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) (hf.mono fun i hi ↦ (measure_mono fun y hy ↦ ?_).trans
      (measure_union_le _ _))
  have hbd : (∫⁻ x, ‖f i x y + g i x y‖ₑ ^ 2 ∂μ) ≤
      2 * ((∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ) + ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ) := by
    simpa only [Pi.zero_apply, sub_zero, sub_neg_eq_add, eNorm_neg] using
      TauCeti.lintegral_enorm_sub_sq_le_two_mul (f := (f i · y)) (g := fun x ↦ -g i x y)
        (h := 0) (by simpa only [Pi.zero_apply, sub_zero] using hi y)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have h4 : (2 : ℝ≥0∞) * (ε / 4 + ε / 4) ≤ ε := by
    calc (2 : ℝ≥0∞) * (ε / 4 + ε / 4) = 4 * (ε / 4) := by ring
      _ ≤ ε := ENNReal.mul_div_le
  exact (hy.trans hbd).not_gt <|
    (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num)
      (ENNReal.add_lt_add hnot.1 hnot.2)).trans_le h4

/-- *A finite union bound along a filter.* If each of finitely many events $`A(j, i)` has measure
tending to zero along {lean}`l` and $`B(i)` is eventually covered by them, then $`P(i)(B(i))` tends
to zero. The sample spaces and measures may vary with the index, and no measurability is needed
because the statement uses outer measures. -/
theorem tendsto_measure_of_subset_biUnion_finset {ι J : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} {l : Filter ι} (s : Finset J)
    {A : J → (i : ι) → Set (Ω i)} {B : (i : ι) → Set (Ω i)}
    (hA : ∀ j ∈ s, Tendsto (fun i ↦ P i (A j i)) l (𝓝 0))
    (hB : ∀ᶠ i in l, B i ⊆ ⋃ j ∈ s, A j i) :
    Tendsto (fun i ↦ P i (B i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_finsetSum s hA) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hB] with i hi
  exact (measure_mono hi).trans (measure_biUnion_finset_le s _)

/-- Moving-threshold tail-measure transfer along an arbitrary filter: if $`E k x \le F k x`
eventually outside exceptional sets $`B(k)` of vanishing measure,
$`\operatorname{rate}(k) \le \delta(k)` eventually, and
$`\mu\{x \mid \operatorname{rate}(k) \le F(k, x)\} \to 0`, then
$`\mu\{x \mid \delta(k) \le E(k, x)\} \to 0`. No measurability of the functions or exceptional sets,
nor finiteness of {lean}`μ`, is required. -/
theorem tendsto_measure_ge_of_eventually_le {α β ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [Preorder β] {l : Filter ι}
    {E F : ι → α → β} {rate δ : ι → β} {B : ι → Set α}
    (hδ : ∀ᶠ k in l, rate k ≤ δ k)
    (hB : Tendsto (fun k ↦ μ (B k)) l (𝓝 0))
    (hF : Tendsto (fun k ↦ μ {x | rate k ≤ F k x}) l (𝓝 0))
    (hdom : ∀ᶠ k in l, ∀ x, x ∉ B k → E k x ≤ F k x) :
    Tendsto (fun k ↦ μ {x | δ k ≤ E k x}) l (𝓝 0) := by
  refine tendsto_measure_of_subset_biUnion_finset (Finset.univ : Finset Bool)
    (A := fun b k ↦ if b then B k else {x | rate k ≤ F k x})
    (fun b _ ↦ Bool.rec hF hB b) ((hδ.and hdom).mono fun k ⟨hk, hdomk⟩ x hx ↦ ?_)
  by_cases hxB : x ∈ B k
  · exact Set.mem_biUnion (Finset.mem_univ true) hxB
  · exact Set.mem_biUnion (Finset.mem_univ false) (hk.trans (hx.trans (hdomk x hxB)))

/-- Convergence in measure transfers to a family {lean}`f'` that differs from the convergent family
{lean}`f` only on events whose measures tend to $`0`. No measurability is needed, since only the
monotonicity and subadditivity of the outer measure are used. -/
theorem TendstoInMeasure.congr_of_tendsto_measure_ne {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [EDist E] {l : Filter ι} {f f' : ι → α → E} {g : α → E}
    (h_tendsto : TendstoInMeasure μ f l g)
    (h : Tendsto (fun i ↦ μ {x | f i x ≠ f' i x}) l (𝓝 0)) : TendstoInMeasure μ f' l g :=
  fun ε hε ↦ tendsto_measure_ge_of_eventually_le (rate := fun _ ↦ ε) (δ := fun _ ↦ ε)
    (.of_forall fun _ ↦ le_rfl) h (h_tendsto ε hε)
    (.of_forall fun i x hx ↦ by rw [not_not.1 hx])

/-- Convergence to $`0` in outer measure of the upper tails is stable under deterministic
perturbations that tend to $`0`: if $`d i x \le e i x + c i` with $`c i \to 0`, and
$`\mu\{x \mid \varepsilon < e(i, x)\} \to 0` for every $`\varepsilon > 0`, then
$`\mu\{x \mid \varepsilon < d(i, x)\} \to 0` for every $`\varepsilon > 0`. No measurability of the
functions, nor finiteness of {lean}`μ`, is required. -/
theorem tendsto_measure_lt_of_le_add {α ι : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {l : Filter ι} {d e : ι → α → ℝ} {c : ι → ℝ} (hc : Tendsto c l (𝓝 0))
    (hle : ∀ i x, d i x ≤ e i x + c i)
    (he : ∀ ε > 0, Tendsto (fun i ↦ μ {x | ε < e i x}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun i ↦ μ {x | ε < d i x}) l (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos hε))] with i hi
  refine measure_mono fun x (hx : ε < d i x) ↦ (?_ : ε / 2 < e i x)
  linarith [hle i x]

/-- Almost everywhere vanishing above a moving real threshold passes to an $`L^p` limit. -/
theorem Lp.ae_eq_zero_of_lt_of_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} [Fact (1 ≤ p)]
    {u : ℕ → Lp E p μ} {v : Lp E p μ} {a : ℕ → ℝ} {t : ℝ} {w : α → ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (ha : Tendsto a atTop (𝓝 t))
    (hs : ∀ n, ∀ᵐ ξ ∂μ, a n < w ξ → u n ξ = 0) :
    ∀ᵐ ξ ∂μ, t < w ξ → v ξ = 0 := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hall : ∀ᵐ ξ ∂μ, ∀ n, a (ns n) < w ξ → u (ns n) ξ = 0 :=
    ae_all_iff.mpr fun n ↦ hs (ns n)
  filter_upwards [hae, hall] with ξ hξ hξn hx
  have he : (fun n ↦ u (ns n) ξ) =ᶠ[atTop] fun _ ↦ 0 :=
    ((ha.comp hns.tendsto_atTop).eventually (gt_mem_nhds hx)).mono fun n hn ↦ hξn n hn
  exact tendsto_nhds_unique hξ (tendsto_const_nhds.congr' he.symm)

/-- *Localization of convergence in measure.* Suppose that for each level $`R` the family {lean}`f`
and its limit {lean}`g` agree on a set $`A(R)` with families $`F(R)` converging in measure to
$`G(R)`, and that the complements of the sets $`A(R)` have measure tending to zero along a
nontrivial filter. Then {lean}`f` converges in measure to {lean}`g`. Neither the sets $`A(R)` nor
the functions need be measurable. -/
theorem tendstoInMeasure_of_eqOn_of_tendsto_measure_compl {α ι κ E : Type*} [EDist E]
    {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι} {L : Filter κ} [L.NeBot]
    {f : ι → α → E} {g : α → E} {F : κ → ι → α → E} {G : κ → α → E} {A : κ → Set α}
    (hF : ∀ R, TendstoInMeasure μ (F R) l (G R))
    (hf : ∀ R i, Set.EqOn (f i) (F R i) (A R)) (hg : ∀ R, Set.EqOn g (G R) (A R))
    (hA : Tendsto (fun R ↦ μ (A R)ᶜ) L (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη₂ : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.1 hA (η / 2) hη₂).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hF R ε hε) (η / 2) hη₂] with i hi
  calc
    _ ≤ μ ({x | ε ≤ edist (F R i x) (G R x)} ∪ (A R)ᶜ) := measure_mono fun x hx ↦ by
        by_cases hxA : x ∈ A R
        · left
          simpa only [Set.mem_ofPred_eq, hf R i hxA, hg R hxA] using hx
        · exact Or.inr hxA
    _ ≤ μ {x | ε ≤ edist (F R i x) (G R x)} + μ (A R)ᶜ := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hi hR
    _ = η := ENNReal.add_halves η

end MeasureTheory

namespace Topology.IsInducing

open Filter MeasureTheory Set
open scoped Topology

/-- For a family of tests inducing the topology, convergence in measure to a constant is
equivalent to convergence of each test. The sample spaces and measures may vary, and the
filter is arbitrary. No measurability is needed because the statement uses outer measures. -/
theorem tendsto_measure_notMem_nhds_iff {X J E ι : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {T : X → J → E} (hT : IsInducing T)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    (Y : (i : ι) → Ω i → X) (l : Filter ι) (x : X) :
    (∀ U ∈ 𝓝 x, Tendsto (fun i ↦ P i {ω | Y i ω ∉ U}) l (𝓝 0)) ↔
      ∀ j ε, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε ≤ dist (T (Y i ω) j) (T x j)}) l (𝓝 0) := by
  classical
  constructor
  · intro h j ε hε
    have hU : {y | dist (T y j) (T x j) < ε} ∈ 𝓝 x :=
      ((continuous_apply j).comp hT.continuous).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ hε)
    simpa only [mem_ofPred_eq, not_lt] using h _ hU
  · intro h U hU
    rw [hT.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨s, W, hW, hWV⟩ := hV
    choose δ hδ hδW using fun j ↦ Metric.mem_nhds_iff.1 (hW j)
    refine tendsto_measure_of_subset_biUnion_finset s (fun j _ ↦ h j (δ j) (hδ j))
      (Eventually.of_forall fun i ω hω ↦ ?_)
    simp only [mem_iUnion, mem_ofPred_eq]
    by_contra! hgood
    exact hω (hVU (hWV fun j hj ↦ hδW j (hgood j hj)))

end Topology.IsInducing
