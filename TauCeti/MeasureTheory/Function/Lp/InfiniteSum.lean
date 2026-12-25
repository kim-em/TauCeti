/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinite sums in $`L^p`: pointwise behaviour and absolutely convergent series in $`L^r`

If a family $`u` in $`L^p` has sum $`v` in the $`L^p` norm, then
$`\|v(x)\|_e \le \sum_i \|u(i, x)\|_e` at almost every point. Unlike
{name}`MeasureTheory.Lp.hasSum_coeFn_tsum`, this needs neither a countable index type nor
summability of the norms $`\|u i\|`: it only uses that some sequence of finite partial sums
converges to $`v` almost everywhere. A typical use is a sum of functions with disjoint supports in
$`L^2`, whose norms are square-summable but need not be summable.

Countably many integrable functions with summable $`L^1` norms have an absolutely convergent
pointwise series at almost every point. In the other direction, nonnegative functions whose partial
sums are dominated by one integrable function have summable integrals.

Conversely, a series $`\sum_i x_i` of $`L^p` functions whose $`L^r` seminorms are summable has a sum
$`v` in the Banach space $`L^r`, even though the $`x_i` are a priori elements of a different space
$`L^p`, and the tails of the series obey
$`\|v - \sum_{i \in s} x_i\|_{L^r} \le \sum_{i \notin s} \|x_i\|_{L^r}`.

For $`1 \le p < \infty`, cutting an $`L^p` function off to countably many pairwise disjoint
measurable pieces covering almost every point where it does not vanish decomposes it as a sum in
$`L^p`, by dominated convergence.

## Main declarations

* {forward}`MeasureTheory.Lp.ae_enorm_le_tsum_enorm_of_hasSum`: the pointwise bound.
* {forward}`MeasureTheory.Lp.ae_eq_of_hasSum_of_ae_hasSum`: for a countable family, the sum in
  $`L^p` agrees almost everywhere with the pointwise sum, wherever the latter exists.
* {forward}`MeasureTheory.Lp.ae_hasSum_of_hasSum`: for a countable family in $`L^p` with sum $`v`
  and summable $`L^p` norms, the pointwise series converges absolutely to $`v` almost everywhere.
* {forward}`MeasureTheory.ae_summable_norm_of_summable_integral_norm`: countably many integrable
  functions with summable $`L^1` norms have an almost everywhere absolutely convergent pointwise
  series.
* {forward}`MeasureTheory.ae_summable_of_summable_integral`: the same for almost everywhere
  nonnegative real functions with summable integrals.
* {forward}`MeasureTheory.summable_integral_of_ae_sum_range_le`: almost everywhere nonnegative real
  functions whose partial sums are dominated by one integrable function have summable integrals.
* {forward}`MeasureTheory.exists_eLpNorm_sub_sum_le_tsum_compl`: a series of $`L^p` functions whose
  $`L^r` seminorms are summable has a sum in $`L^r`, with the tail bound
  $`\|v - \sum_{i \in s} x_i\|_{L^r} \le \sum_{i \notin s} \|x_i\|_{L^r}`.
* {forward}`MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum`: a sum in $`L^r` agrees
  almost everywhere with a limit in $`L^p` of partial sums along an exhausting sequence of finite
  sets.
* {forward}`MeasureTheory.MemLp.hasSum_toLp_indicator`: for $`1 \le p < \infty`, a function in
  $`L^p` is the sum in $`L^p` of its cut-offs to countably many disjoint pieces covering almost
  every point of its support.
* {forward}`CompactlySupportedContinuousMap.ae_hasSum_of_hasSum_toLp`: for a countable family of
  compactly supported continuous functions whose $`L^p` classes sum to $`v` with summable $`L^p`
  norms, the pointwise series converges absolutely to $`v` almost everywhere.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

namespace Lp

variable {α E κ : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a family {lean}`u` in $`L^p` has sum {lean}`v`, then at almost every point the extended norm
of {lean}`v` is at most the sum of the extended norms of the $`u(i)`. -/
theorem ae_enorm_le_tsum_enorm_of_hasSum {u : κ → Lp E p μ} {v : Lp E p μ} (h : HasSum u v) :
    ∀ᵐ x ∂μ, ‖v x‖ₑ ≤ ∑' i, ‖u i x‖ₑ := by
  -- A summable family in the metric space `Lᵖ` has countable support, so we may sum over it.
  have := h.summable.countable_support.to_subtype
  obtain ⟨S, -, hS⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hasSum_subtype_support.2 h)).exists_seq_tendsto_ae'
  have hsum : ∀ᵐ x ∂μ, ∀ n, (⇑(∑ i ∈ S n, u i) : α → E) x = ∑ i ∈ S n, u i x :=
    ae_all_iff.2 fun n => coeFn_fun_finsetSum (S n) _
  filter_upwards [hS, hsum] with x hx hxsum
  refine le_of_tendsto' (continuous_eNorm.tendsto _ |>.comp hx) fun n => ?_
  simp only [Function.comp_apply, hxsum n]
  exact (eNorm_sum_le _ _).trans <| (_root_.sum_le_tsum _).trans <|
    tsum_comp_le_tsum_of_injective Subtype.val_injective fun i => ‖u i x‖ₑ

/-- If a countable family {lean}`u` in $`L^p` has sum {lean}`v`, and at almost every point the
values $`u(i, x)` have sum $`g(x)`, then $`v = g` almost everywhere: the $`L^p` sum agrees with the
pointwise sum. -/
theorem ae_eq_of_hasSum_of_ae_hasSum [Countable κ] {u : κ → Lp E p μ} {v : Lp E p μ}
    {g : α → E} (h : HasSum u v) (hg : ∀ᵐ x ∂μ, HasSum (fun i ↦ u i x) (g x)) :
    v =ᵐ[μ] g := by
  obtain ⟨S, hS, hSv⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae'
  have hsum : ∀ᵐ x ∂μ, ∀ n, (⇑(∑ i ∈ S n, u i) : α → E) x = ∑ i ∈ S n, u i x :=
    ae_all_iff.2 fun n => coeFn_fun_finsetSum (S n) _
  filter_upwards [hSv, hsum, hg] with x hx hxsum hgx
  simp only [hxsum] at hx
  exact tendsto_nhds_unique hx (hgx.comp hS)

/-- If a countable family {lean}`u` in $`L^p` has sum {lean}`v` with summable $`L^p` norms, then at
almost every point $`x` the pointwise series $`u(i, x)` converges absolutely to $`v(x)`. -/
theorem ae_hasSum_of_hasSum [Countable κ] {u : κ → Lp E p μ} {v : Lp E p μ}
    (hsum : HasSum u v) (hnorm : Summable fun i => ‖u i‖) :
    ∀ᵐ x ∂μ, HasSum (fun i => u i x) (v x) ∧ Summable fun i => ‖u i x‖ := by
  have heNorm : ∑' i, ‖u i‖ₑ ≠ ∞ := tsum_eNorm_ne_top_iff_summable_norm.2 hnorm
  obtain ⟨S, hS, hSv⟩ := (tendstoInMeasure_of_tendsto_Lp hsum).exists_seq_tendsto_ae'
  have hfin : ∀ᵐ x ∂μ, ∀ n, (⇑(∑ i ∈ S n, u i) : α → E) x = ∑ i ∈ S n, u i x :=
    ae_all_iff.2 fun n => coeFn_fun_finsetSum (S n) _
  filter_upwards [hSv, hfin,
    summable_norm_of_tsum_eLpNorm_ne_top Fact.out (by simpa [Lp.eNorm_def] using heNorm)]
    with x hx hfx hnx
  simp only [hfx] at hx
  exact ⟨hasSum_of_subseq_of_summable hnx hS hx, hnx⟩

end Lp

variable {α ι F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup F]
  {p r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- If countably many integrable functions have summable $`L^1` norms $`\int \|f(i)\|`, then the
pointwise series $`\sum_i \|f(i, x)\|` converges at almost every point. -/
theorem ae_summable_norm_of_summable_integral_norm [Countable ι] {f : ι → α → F}
    (hf : ∀ i, Integrable (f i) μ) (hs : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ) :
    ∀ᵐ x ∂μ, Summable fun i ↦ ‖f i x‖ := by
  refine summable_norm_of_tsum_eLpNorm_ne_top le_rfl ?_
  simp_rw [fun i ↦ (hf i).eLpNorm_one_eq_ofReal_integral_norm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hs]
  exact ENNReal.ofReal_ne_top

/-- If countably many almost everywhere nonnegative integrable real functions have summable
integrals, then the pointwise series $`\sum_i f(i, x)` converges at almost every point. -/
theorem ae_summable_of_summable_integral [Countable ι] {f : ι → α → ℝ} (hf0 : ∀ i, 0 ≤ᵐ[μ] f i)
    (hf : ∀ i, Integrable (f i) μ) (hs : Summable fun i ↦ ∫ x, f i x ∂μ) :
    ∀ᵐ x ∂μ, Summable fun i ↦ f i x := by
  have hs' : Summable fun i ↦ ∫ x, ‖f i x‖ ∂μ := hs.congr fun i ↦ integral_congr_ae <| by
    filter_upwards [hf0 i] with x hx using (Real.norm_of_nonneg hx).symm
  filter_upwards [ae_summable_norm_of_summable_integral_norm hf hs'] with x hx using hx.of_norm

/-- If the partial sums of almost everywhere nonnegative real functions $`f(i)` are dominated almost
everywhere by one integrable function {lean}`G`, then the integrals $`\int f(i)` are summable. -/
theorem summable_integral_of_ae_sum_range_le {f : ℕ → α → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hf0 : ∀ i, 0 ≤ᵐ[μ] f i) {G : α → ℝ}
    (hG : Integrable G μ) (hsum : ∀ n, ∀ᵐ x ∂μ, ∑ i ∈ Finset.range n, f i x ≤ G x) :
    Summable fun i ↦ ∫ x, f i x ∂μ := by
  have hint (i : ℕ) : Integrable (f i) μ := by
    refine hG.mono' (hf i) ?_
    filter_upwards [ae_all_iff.2 hf0, hsum (i + 1)] with x hx0 hx
    rw [Real.norm_of_nonneg (hx0 i)]
    exact (Finset.single_le_sum (fun j _ ↦ hx0 j) (Finset.self_mem_range_succ i)).trans hx
  refine summable_of_sum_range_le (c := ∫ x, G x ∂μ) (fun i ↦ integral_nonneg_of_ae (hf0 i))
    fun n ↦ ?_
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ ↦ hint i) hG (hsum n)

/-- *Absolutely convergent series in $`L^r`.* If $`x_i \in L^p(\mu)` have summable $`L^r` seminorms,
then $`\sum_i x_i` has a sum $`v` in $`L^r(\mu)`: for every finite set $`s` of indices,
$`\|v - \sum_{i \in s} x_i\|_{L^r} \le \sum_{i \notin s} \|x_i\|_{L^r}`, and
$`\|\sum_{i \in t} x_i - \sum_{i \in s} x_i\|_{L^r} \to \|v - \sum_{i \in s} x_i\|_{L^r}` as the
finite set $`t` grows. -/
theorem exists_eLpNorm_sub_sum_le_tsum_compl [CompleteSpace F] {x : ι → Lp F p μ}
    (hx : ∑' i, eLpNorm (x i) r μ ≠ ∞) :
    ∃ v : Lp F r μ,
      (∀ s : Finset ι,
        eLpNorm (⇑v - ⇑(∑ i ∈ s, x i)) r μ ≤ ∑' i : ↥(s : Set ι)ᶜ, eLpNorm (x i) r μ) ∧
      ∀ s : Finset ι, Tendsto (fun t : Finset ι ↦ eLpNorm (⇑(∑ i ∈ t, x i) - ⇑(∑ i ∈ s, x i)) r μ)
        atTop (𝓝 (eLpNorm (⇑v - ⇑(∑ i ∈ s, x i)) r μ)) := by
  have hmem (i : ι) : MemLp (x i) r μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
      ((le_tsum _ i).trans_lt hx.lt_top)
  set y : ι → Lp F r μ := fun i ↦ (hmem i).toLp _
  have hy (i : ι) : ‖y i‖ₑ = eLpNorm (x i) r μ := Lp.eNorm_toLp _
  have hsum : Summable y :=
    .of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 (by simpa only [hy] using hx))
  -- A partial sum of the `xᵢ` and the same partial sum of the `yᵢ` are the same function.
  have hcoe (t : Finset ι) : ⇑(∑ i ∈ t, x i) =ᵐ[μ] ⇑(∑ i ∈ t, y i) := by
    filter_upwards [Lp.coeFn_finsetSum t x, Lp.coeFn_finsetSum t y,
      t.eventually_all.2 fun i _ ↦ (hmem i).coeFn_toLp] with a h₁ h₂ h₃
    simp only [h₁, h₂, Finset.sum_apply, y]
    exact Finset.sum_congr rfl fun i hi ↦ (h₃ i hi).symm
  have hnorm (v : Lp F r μ) (s : Finset ι) :
      eLpNorm (⇑v - ⇑(∑ i ∈ s, x i)) r μ = ‖v - ∑ i ∈ s, y i‖ₑ := by
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae
      (((EventuallyEq.refl _ (⇑v)).sub (hcoe s)).trans (Lp.coeFn_sub _ _).symm)
  refine ⟨∑' i, y i, fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [hnorm _ s, ← hsum.sum_add_tsum_compl, add_sub_cancel_left]
    refine eNorm_tsum_le_tsum_eNorm.trans_eq ?_
    simp only [hy]
  · have hlim := ((hsum.hasSum.sub_const (∑ i ∈ s, y i)).eNorm)
    rw [← hnorm _ s] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [eLpNorm_congr_ae ((hcoe t).sub (hcoe s) |>.trans (Lp.coeFn_sub _ _).symm), ← Lp.eNorm_def]

/-- *A sum in $`L^r` agrees with a limit in $`L^p` of its partial sums.* If the partial sums
$`\sum_{i \in s} g_i` of $`g_i \in L^p(\mu)` converge to {lean}`U` in $`L^r(\mu)` along the finite
sets {lean}`s` of indices, and along an exhausting sequence $`s_n` of finite sets they converge to
{lean}`v` in $`L^p(\mu)`, then $`U = v` almost everywhere: both limits are limits in measure. -/
theorem ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum [Fact (1 ≤ p)] {g : ι → Lp F p μ}
    {U : Lp F r μ}
    (hU : Tendsto (fun s : Finset ι ↦ eLpNorm (⇑U - ⇑(∑ i ∈ s, g i)) r μ) atTop (𝓝 0))
    {s : ℕ → Finset ι} (hs : Tendsto s atTop atTop) {v : Lp F p μ}
    (hv : Tendsto (fun n ↦ ∑ i ∈ s n, g i) atTop (𝓝 v)) :
    ⇑U =ᵐ[μ] ⇑v := by
  refine tendstoInMeasure_ae_unique ?_ (tendstoInMeasure_of_tendsto_Lp hv)
  refine tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' ?_
  refine (hU.comp hs).congr fun n ↦ ?_
  rw [Function.comp_apply, eLpNorm_sub_comm]

namespace MemLp

open Function

variable {α E ι : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} {f : α → E} {s : ι → Set α}

/-- Cutting {lean}`f` off to the union of finitely many pairwise disjoint null-measurable sets gives
the sum of its cut-offs to these sets, in $`L^p`. -/
theorem sum_toLp_indicator (hf : MemLp f p μ)
    (hs : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (Disjoint on s)) (F : Finset ι) :
    ∑ i ∈ F, (hf.indicator (hs i)).toLp ((s i).indicator f) =
      (hf.indicator (F.nullMeasurableSet_biUnion fun i _ ↦ hs i)).toLp
        ((⋃ i ∈ F, s i).indicator f) := by
  refine Lp.ext ((Lp.coeFn_finsetSum _ _).trans ?_)
  filter_upwards [MemLp.coeFn_toLp (hf.indicator (F.nullMeasurableSet_biUnion fun i _ ↦ hs i)),
    ae_all_iff.2 fun i : F ↦ MemLp.coeFn_toLp (hf.indicator (hs i))] with x hx hxi
  rw [hx, Finset.indicator_biUnion_apply F s (hd.set_pairwise _), Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ hxi ⟨i, hi⟩

/-- *Decomposition of an $`L^p` function along a countable partition*, for $`1 \le p < \infty`. If
pairwise disjoint null-measurable sets $`s_i` cover almost every point where {lean}`f` does not
vanish, the classes of the cut-offs of {lean}`f` to the $`s_i` sum to the class of {lean}`f` in
$`L^p`. -/
theorem hasSum_toLp_indicator [Countable ι] [Fact (1 ≤ p)] (hf : MemLp f p μ) (hp : p ≠ ∞)
    (hs : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (Disjoint on s))
    (hcov : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ ⋃ i, s i) :
    HasSum (fun i ↦ (hf.indicator (hs i)).toLp ((s i).indicator f)) (hf.toLp f) := by
  unfold HasSum
  simp only [SummationFilter.unconditional_filter, hf.sum_toLp_indicator hs hd]
  refine TauCeti.tendsto_toLp_of_ae_tendsto_of_norm_le hp _ (MemLp.coeFn_toLp hf)
    (fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
  filter_upwards [hcov] with x hx
  by_cases hfx : f x = 0
  · rw [hfx]
    exact tendsto_const_nhds.congr fun F ↦ (Set.indicator_apply_eq_zero.2 fun _ ↦ hfx).symm
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hx hfx)
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop {i}).mono fun F hF ↦ ?_)
  exact (Set.indicator_of_mem (Set.mem_biUnion (Finset.singleton_subset_iff.1 hF) hi) f).symm

end MemLp

end MeasureTheory

namespace CompactlySupportedContinuousMap

open MeasureTheory
open scoped CompactlySupported

/-- If a countable family of compactly supported continuous functions has sum {lean}`v` in $`L^p`
with summable $`L^p` norms, then at almost every point $`t` the pointwise series $`\psi i t`
converges absolutely to $`v(t)`. -/
theorem ae_hasSum_of_hasSum_toLp {X E ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {ψ : ι → C_c(X, E)} {v : Lp E p μ}
    (hsum : HasSum (fun i => toLp p μ 𝕜 (ψ i)) v)
    (hnorm : Summable fun i => ‖toLp p μ 𝕜 (ψ i)‖) :
    ∀ᵐ t ∂μ, HasSum (fun i => ψ i t) (v t) ∧ Summable fun i => ‖ψ i t‖ := by
  filter_upwards [Lp.ae_hasSum_of_hasSum hsum hnorm,
    ae_all_iff.2 fun i => coeFn_toLp (p := p) (μ := μ) 𝕜 (ψ i)] with t ⟨ht, hnt⟩ hcoe
  simpa only [hcoe] using And.intro ht hnt

end CompactlySupportedContinuousMap
