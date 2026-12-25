/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.AtTopBotIxx
import scripts.DocRoles

set_option doc.verso true

/-!
# Measures of intervals

Mathlib's {name}`MeasureTheory.tendsto_measure_Ioc_atBot` lets the left endpoint of $`(x, a]` go to
$`-\infty`. This file adds the analogous limits for $`(x, a)` and $`[x, a]`, and the
right-continuity of $`x \mapsto \mu (-\infty, x]` and $`x \mapsto \mu (-\infty, x)` at $`a` from the
right, where both tend to $`\mu (-\infty, a]`. Reflection exchanges the two open tails, and a
negation-invariant measure gives $`(-\infty, x]` and $`(-x, \infty)` the same mass when $`\{-x\}` is
null.

On $`\mathbb{R}`, a uniform bound $`C` on the mass of the unit windows $`[a, a + 1]` bounds the mass
of longer windows linearly in their length, and so makes the measure locally finite.

## Main results

* {forward}`MeasureTheory.tendsto_measure_Ioo_atBot`,
  {forward}`MeasureTheory.tendsto_measure_Icc_atBot`: $`\mu (x, a) \to \mu (-\infty, a)` and
  $`\mu [x, a] \to \mu (-\infty, a]` as $`x \to -\infty`.
* {forward}`MeasureTheory.tendsto_measure_Iio_nhdsGT`,
  {forward}`MeasureTheory.tendsto_measure_Iic_nhdsGT`: $`\mu (-\infty, x) \to \mu (-\infty, a]` and
  $`\mu (-\infty, x] \to \mu (-\infty, a]` as $`x \to a^+`, provided some $`\mu (-\infty, r)`,
  respectively $`\mu (-\infty, r]`, with $`r > a` is finite;
  {forward}`MeasureTheory.tendsto_measureReal_Iio_nhdsGT` is the real-valued form of the first for a
  finite measure, and {forward}`MeasureTheory.tendsto_measureReal_Ioi_nhdsLT` is its order dual.
* {forward}`MeasureTheory.Measure.continuousWithinAt_Iio_measure_Iic`: the cumulative function of an
  atomless measure is left-continuous, without a finiteness assumption.
* {forward}`MeasureTheory.Measure.continuous_cumulative_restrict_lt_top`: restricting an atomless
  measure to points with finite original cumulative mass makes its extended-valued cumulative
  function continuous, even in the presence of immediate right-hand explosion.
* {forward}`MeasureTheory.continuousOn_measure_Ico`: if $`\mu [a, b)` is finite and no point of
  $`[a, b)` has positive mass, then $`t \mapsto \mu [a, t)` is continuous on $`[a, b]`.
* {forward}`MeasureTheory.Measure.tendsto_measureReal_Icc_neg_mul_atTop`: the real mass of symmetric
  intervals with endpoints $`\pm\delta x` tends to the total mass of a finite real measure when
  $`\delta > 0`.
* {forward}`MeasureTheory.tendsto_measureReal_Ioi_atBot`: the real mass of the ray $`(x, \infty)`
  tends to the total mass of a finite measure as $`x \to -\infty`.
* {forward}`MeasureTheory.Measure.tendsto_measureReal_Ioi_atTop`,
  {forward}`MeasureTheory.Measure.tendsto_rpow_mul_measureReal_Ioi_of_nonpos`: the real mass
  {forward_lean (ns := MeasureTheory)}`(μ : Measure ℝ).real (Set.Ioi x)` of the open right tail of a
  measure tends to $`0` (infinite right tails have real mass $`0` by convention), also after
  weighting by $`x^{\alpha}` for $`\alpha \le 0`.
* {forward}`MeasureTheory.Measure.map_neg_real_Ioi`: the right tail of a reflected measure is its
  left tail.
* {forward}`MeasureTheory.Measure.measure_Iic_neg_eq_measure_Ici`,
  {forward (full := MeasureTheory.Measure.measure_Iio_neg_eq_measure_Ioi)}`measure_Iio_neg_eq_measure_Ioi`,
  {forward (full := MeasureTheory.Measure.measure_Iic_eq_measure_Ioi_neg)}`measure_Iic_eq_measure_Ioi_neg`,
  {forward (full := MeasureTheory.Measure.measureReal_Iic_eq_measureReal_Ioi_neg)}`measureReal_Iic_eq_measureReal_Ioi_neg`:
  a negation-invariant measure on an ordered additive group assigns equal measure to opposite
  half-lines (and to $`\operatorname{Iic}(x)` and $`\operatorname{Ioi}(-x)` when
  $`\mu(\{-x\}) = 0`). For a negation-invariant probability measure on a linearly ordered additive
  group, $`\operatorname{Ici}(0)` and $`\operatorname{Iic}(0)` have measure at least $`2^{-1}`,
  $`\operatorname{Ioi}(0)` and $`\operatorname{Iio}(0)` have measure at most $`2^{-1}`, and all four
  have measure $`2^{-1}` when $`\mu(\{0\}) = 0`
  ({forward (full := MeasureTheory.Measure.inv_two_le_measure_Ici_zero)}`inv_two_le_measure_Ici_zero`,
  {forward (full := MeasureTheory.Measure.inv_two_le_measure_Iic_zero)}`inv_two_le_measure_Iic_zero`,
  {forward (full := MeasureTheory.Measure.measure_Ioi_zero_le_inv_two)}`measure_Ioi_zero_le_inv_two`,
  {forward (full := MeasureTheory.Measure.measure_Iio_zero_le_inv_two)}`measure_Iio_zero_le_inv_two`,
  {forward (full := MeasureTheory.Measure.measure_Ioi_zero_eq_inv_two)}`measure_Ioi_zero_eq_inv_two`,
  {forward (full := MeasureTheory.Measure.measure_Iio_zero_eq_inv_two)}`measure_Iio_zero_eq_inv_two`,
  {forward (full := MeasureTheory.Measure.measure_Ici_zero_eq_inv_two)}`measure_Ici_zero_eq_inv_two`,
  {forward (full := MeasureTheory.Measure.measure_Iic_zero_eq_inv_two)}`measure_Iic_zero_eq_inv_two`).
* {forward}`MeasureTheory.Measure.measure_Icc_add_natCast_le`,
  {forward}`MeasureTheory.Measure.isLocallyFiniteMeasure_of_measure_Icc_add_one_le`: a measure on
  $`\mathbb{R}` whose unit windows $`[a, a + 1]` have mass at most $`C` gives $`[a, a + n]` mass at
  most $`(n + 1) \cdot C`, and is locally finite.
* {forward}`MeasureTheory.Measure.measureReal_inter_Iio_add_one`,
  {forward}`MeasureTheory.Measure.measureReal_Iio_add_one`: for a finite measure on $`\mathbb{N}`,
  moving the cut from $`k` to $`k + 1` adds the mass at $`k`.
-/

public section

open Set Filter
open scoped Topology ENNReal NNReal

namespace MeasureTheory

namespace Measure

section NegInvariant

variable {α : Type*} [AddCommGroup α] [MeasurableSpace α] [MeasurableNeg α]

section
variable [PartialOrder α] [IsOrderedAddMonoid α] (μ : Measure α) [μ.IsNegInvariant]

/-- A negation-invariant measure on an ordered additive group gives {lean}`Iic (-x)` and
{lean}`Ici x` the same measure. -/
theorem measure_Iic_neg_eq_measure_Ici (x : α) : μ (Iic (-x)) = μ (Ici x) := by
  simpa only [Set.neg_Ici] using measure_neg μ (Ici x)

/-- A negation-invariant measure on an ordered additive group gives {lean}`Iio (-x)` and
{lean}`Ioi x` the same measure. -/
theorem measure_Iio_neg_eq_measure_Ioi (x : α) : μ (Iio (-x)) = μ (Ioi x) := by
  simpa only [Set.neg_Ioi] using measure_neg μ (Ioi x)

/-- A negation-invariant measure on an ordered additive group gives the same measure to
{lean}`Iic x` as to {lean}`Ioi (-x)`, provided the point $`-x` is null. -/
theorem measure_Iic_eq_measure_Ioi_neg {x : α} (hnull : μ {-x} = 0) : μ (Iic x) = μ (Ioi (-x)) := by
  rw [← neg_neg x, μ.measure_Iic_neg_eq_measure_Ici (-x), neg_neg,
    ← measure_congr (Ioi_ae_eq_Ici' hnull)]

/-- A negation-invariant measure on an ordered additive group gives the same mass to {lean}`Iic x`
as to {lean}`Ioi (-x)`, provided the point $`-x` is null. -/
theorem measureReal_Iic_eq_measureReal_Ioi_neg {x : α} (hnull : μ {-x} = 0) :
    μ.real (Iic x) = μ.real (Ioi (-x)) := by
  rw [Measure.real, Measure.real, measure_Iic_eq_measure_Ioi_neg μ hnull]

end

section
variable [LinearOrder α] [IsOrderedAddMonoid α] (μ : Measure α) [IsProbabilityMeasure μ]
  [μ.IsNegInvariant]

/-- A negation-invariant probability measure on a linearly ordered additive group gives
{lean}`Ici 0` measure at least $`2^{-1}`. -/
theorem inv_two_le_measure_Ici_zero : (2⁻¹ : ℝ≥0∞) ≤ μ (Ici 0) := by
  have hneg : μ (Iic 0) = μ (Ici 0) := by simpa [neg_zero] using μ.measure_Iic_neg_eq_measure_Ici 0
  have h1 : (1 : ℝ≥0∞) ≤ 2 * μ (Ici 0) := by
    simpa only [Iic_union_Ici, measure_univ, hneg, two_mul] using
      measure_union_le (μ := μ) (Iic 0) (Ici 0)
  simpa [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ← mul_assoc] using
    mul_le_mul_of_nonneg_left h1 (bot_le : (0 : ℝ≥0∞) ≤ 2⁻¹)

/-- A negation-invariant probability measure on a linearly ordered additive group gives
{lean}`Iic 0` measure at least $`2^{-1}`. -/
theorem inv_two_le_measure_Iic_zero : (2⁻¹ : ℝ≥0∞) ≤ μ (Iic 0) := by
  rw [← neg_zero, μ.measure_Iic_neg_eq_measure_Ici]; exact μ.inv_two_le_measure_Ici_zero

section
variable [TopologicalSpace α] [ClosedIicTopology α] [OpensMeasurableSpace α]

/-- A negation-invariant probability measure on a linearly ordered additive group with measurable
open rays gives {lean}`Ioi 0` measure at most $`2^{-1}`. -/
theorem measure_Ioi_zero_le_inv_two : μ (Ioi 0) ≤ 2⁻¹ := by
  have hneg : μ (Iio 0) = μ (Ioi 0) := by simpa [neg_zero] using μ.measure_Iio_neg_eq_measure_Ioi 0
  have h2 : 2 * μ (Ioi 0) ≤ 1 := by
    rw [two_mul]; nth_rw 1 [← hneg]
    rw [← measure_union (disjoint_left.mpr fun _ h₁ h₂ ↦ (lt_trans h₁ h₂).false) measurableSet_Ioi]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ
  simpa [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, ← mul_assoc] using
    mul_le_mul_of_nonneg_left h2 (bot_le : (0 : ℝ≥0∞) ≤ 2⁻¹)

/-- A negation-invariant probability measure on a linearly ordered additive group with measurable
open rays gives {lean}`Iio 0` measure at most $`2^{-1}`. -/
theorem measure_Iio_zero_le_inv_two : μ (Iio 0) ≤ 2⁻¹ := by
  rw [← neg_zero, μ.measure_Iio_neg_eq_measure_Ioi]; exact μ.measure_Ioi_zero_le_inv_two

/-- A negation-invariant probability measure on a linearly ordered additive group with
{lean}`μ {0} = 0` gives {lean}`Ioi 0` measure $`2^{-1}`. -/
theorem measure_Ioi_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Ioi 0) = 2⁻¹ :=
  le_antisymm μ.measure_Ioi_zero_le_inv_two
    (measure_congr (Ioi_ae_eq_Ici' h0) ▸ μ.inv_two_le_measure_Ici_zero)

/-- A negation-invariant probability measure on a linearly ordered additive group with
{lean}`μ {0} = 0` gives {lean}`Iio 0` measure $`2^{-1}`. -/
theorem measure_Iio_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Iio 0) = 2⁻¹ := by
  rw [← neg_zero, μ.measure_Iio_neg_eq_measure_Ioi]; exact μ.measure_Ioi_zero_eq_inv_two h0

/-- A negation-invariant probability measure on a linearly ordered additive group with
{lean}`μ {0} = 0` gives {lean}`Ici 0` measure $`2^{-1}`. -/
theorem measure_Ici_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Ici 0) = 2⁻¹ :=
  (measure_congr (Ioi_ae_eq_Ici' h0)).symm.trans (μ.measure_Ioi_zero_eq_inv_two h0)

/-- A negation-invariant probability measure on a linearly ordered additive group with
{lean}`μ {0} = 0` gives {lean}`Iic 0` measure $`2^{-1}`. -/
theorem measure_Iic_zero_eq_inv_two (h0 : μ {0} = 0) : μ (Iic 0) = 2⁻¹ := by
  rw [← neg_zero, μ.measure_Iic_neg_eq_measure_Ici]; exact μ.measure_Ici_zero_eq_inv_two h0

end
end
end NegInvariant

end Measure

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

section Preorder

variable [Preorder α] [(atBot : Filter α).IsCountablyGenerated]

/-- The measure of $`(x, a)` tends to the measure of $`(-\infty, a)` as $`x \to -\infty`. -/
theorem tendsto_measure_Ioo_atBot [NoMinOrder α] (μ : Measure α) (a : α) :
    Tendsto (fun x => μ (Ioo x a)) atBot (𝓝 (μ (Iio a))) := by
  rw [← iUnion_Ioo_left]
  exact tendsto_measure_iUnion_atBot (monotone_id.Ioo antitone_const)

/-- The measure of $`[x, a]` tends to the measure of $`(-\infty, a]` as $`x \to -\infty`. -/
theorem tendsto_measure_Icc_atBot (μ : Measure α) (a : α) :
    Tendsto (fun x => μ (Icc x a)) atBot (𝓝 (μ (Iic a))) := by
  rw [← iUnion_Icc_left]
  exact tendsto_measure_iUnion_atBot (monotone_id.Icc antitone_const)

/-- For a finite measure, the real mass of $`(x, \infty)` tends to the total real mass as
$`x \to -\infty`. -/
theorem tendsto_measureReal_Ioi_atBot [NoMinOrder α] (μ : Measure α) [IsFiniteMeasure μ] :
    Tendsto (fun x => μ.real (Ioi x)) atBot (𝓝 (μ.real univ)) := by
  have h := tendsto_measure_iUnion_atBot (μ := μ) (s := fun x : α ↦ Ioi x)
    fun _ _ ↦ Ioi_subset_Ioi
  rw [iUnion_Ioi] at h
  simp only [measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp h

end Preorder

section LinearOrder

variable [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [FirstCountableTopology α] [OpensMeasurableSpace α] {a : α}

/-- If some $`\mu (-\infty, r)` with $`r > a` is finite, then the measure of $`(-\infty, x)` tends
to the measure of $`(-\infty, a]` as $`x \to a^+`. -/
theorem tendsto_measure_Iio_nhdsGT (hf : ∃ r > a, μ (Iio r) ≠ ∞) :
    Tendsto (fun x => μ (Iio x)) (𝓝[>] a) (𝓝 (μ (Iic a))) := by
  have h : ⋂ r > a, Iio r = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iio, mem_Iic]
    exact ⟨fun h => not_lt.1 fun hx => lt_irrefl x (h x hx), fun h r hr => h.trans_lt hr⟩
  rw [← h]
  exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iio.nullMeasurableSet)
    (fun _ _ _ hij => Iio_subset_Iio hij) hf

/-- If some $`\mu (-\infty, r]` with $`r > a` is finite, then $`x \mapsto \mu (-\infty, x]` is
right-continuous at {lean}`a`. -/
theorem tendsto_measure_Iic_nhdsGT (hf : ∃ r > a, μ (Iic r) ≠ ∞) :
    Tendsto (fun x => μ (Iic x)) (𝓝[>] a) (𝓝 (μ (Iic a))) := by
  by_cases hbot : 𝓝[>] a = ⊥
  · rw [hbot]
    exact tendsto_bot
  have h : ⋂ r > a, Iic r = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iic]
    refine ⟨fun h => not_lt.1 fun hx => ?_, fun h r hr => h.trans hr.le⟩
    have hcov : ¬ a ⋖ x := fun hcov => hbot (nhdsGT_eq_bot_iff.2 (.inr ⟨x, hcov⟩))
    obtain ⟨c, hac, hcx⟩ := (not_covBy_iff hx).1 hcov
    exact (h c hac).not_gt hcx
  rw [← h]
  exact tendsto_measure_biInter_gt (fun _ _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ _ hij => Iic_subset_Iic.2 hij) hf

/-- For a finite measure, the real mass of $`(-\infty, x)` tends to the real mass of $`(-\infty, a]`
as $`x \to a^+`. -/
theorem tendsto_measureReal_Iio_nhdsGT [IsFiniteMeasure μ] (a : α) :
    Tendsto (fun x => μ.real (Iio x)) (𝓝[>] a) (𝓝 (μ.real (Iic a))) := by
  by_cases h : ∃ r, a < r
  · obtain ⟨r, hr⟩ := h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_Iio_nhdsGT ⟨r, hr, measure_ne_top μ _⟩)
  · rw [show Ioi a = ∅ from eq_empty_of_forall_notMem fun r hr => h ⟨r, hr⟩, nhdsWithin_empty]
    exact tendsto_bot

/-- For a finite measure, the real mass of $`(x, \infty)` tends to the real mass of $`[a, \infty)`
as $`x \to a^-`. -/
theorem tendsto_measureReal_Ioi_nhdsLT [IsFiniteMeasure μ] (a : α) :
    Tendsto (fun x => μ.real (Ioi x)) (𝓝[<] a) (𝓝 (μ.real (Ici a))) := by
  -- This is `tendsto_measureReal_Iio_nhdsGT` for the order dual `αᵒᵈ`. The statement for `αᵒᵈ`
  -- unfolds to this one by the definition of `OrderDual`: the measurable space of `αᵒᵈ` is that
  -- of `α`, `Iio` and `Iic` of `αᵒᵈ` are `Ioi` and `Ici` of `α`, and `𝓝[>]` is `𝓝[<]`.
  have : @IsFiniteMeasure αᵒᵈ mα μ := ‹IsFiniteMeasure μ›
  exact tendsto_measureReal_Iio_nhdsGT (α := αᵒᵈ) (μ := μ) a

namespace Measure

omit [OpensMeasurableSpace α] in
/-- The cumulative function of an atomless measure is left-continuous, with values in
$`\mathbb{R}\ge0\infty`. No finiteness assumption is needed. -/
theorem continuousWithinAt_Iio_measure_Iic (μ : Measure α) [NullSingletonClass μ] (a : α) :
    ContinuousWithinAt (fun x ↦ μ (Iic x)) (Iio a) a := by
  by_cases ha : Order.IsSuccPrelimit a
  swap
  · obtain ⟨b, hb⟩ := Order.not_isSuccPrelimit_iff.1 ha
    rw [ContinuousWithinAt, show 𝓝[Iio a] a = ⊥ from nhdsLT_eq_bot_iff.2 (.inr ⟨b, hb⟩)]
    exact tendsto_bot
  have : IsCountablyGenerated (atTop : Filter (Iio a)) := by
    rw [← comap_coe_Iio_nhdsLT a ha]
    infer_instance
  have hUnion : (⋃ x : Iio a, Iic (x : α)) = Iio a := by
    rw [iUnion_coe_set]
    exact ha.isLUB_Iio.biUnion_Iic_eq_Iio (lt_irrefl a)
  have h := tendsto_measure_iUnion_atTop (μ := μ)
    (s := fun x : Iio a ↦ Iic (x : α)) (fun _ _ h ↦ Iic_subset_Iic.mpr h)
  rw [hUnion, measure_congr Iio_ae_eq_Iic] at h
  exact (tendsto_comp_coe_Iio_atTop ha (f := fun x ↦ μ (Iic x))).mp h

/-- Removing points with infinite original cumulative mass makes the cumulative function of an
atomless measure continuous, with values in $`\mathbb{R}\ge0\infty`. No local finiteness is assumed.
-/
theorem continuous_cumulative_restrict_lt_top (μ : Measure α) [NullSingletonClass μ] :
    Continuous (fun t ↦ (μ.restrict {s | μ (Iic s) < ∞}) (Iic t)) := by
  let ν := μ.restrict {s | μ (Iic s) < ∞}
  rw [continuous_iff_continuousAt]
  intro t
  refine continuousAt_iff_continuous_left'_right'.mpr
    ⟨ν.continuousWithinAt_Iio_measure_Iic t, ?_⟩
  by_cases hfinite : ∃ u, t < u ∧ μ (Iic u) < ∞
  · -- One finite original tail supplies continuity from above locally.
    obtain ⟨u, htu, hu⟩ := hfinite
    exact tendsto_measure_Iic_nhdsGT (μ := ν)
      ⟨u, htu, ne_top_of_le_ne_top hu.ne (Measure.restrict_le_self _)⟩
  · -- Otherwise the cutoff removes everything strictly to the right of `t`.
    have heq : ∀ x ∈ Ioi t, ν (Iic x) = ν (Iic t) := by
      intro x hx
      simp only [ν, Measure.restrict_apply measurableSet_Iic]
      congr 1
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_ofPred_eq]
      constructor
      · rintro ⟨_, hy⟩
        exact ⟨le_of_not_gt (fun hty ↦ hfinite ⟨y, hty, hy⟩), hy⟩
      · exact fun ⟨hyt, hy⟩ ↦ ⟨hyt.trans hx.le, hy⟩
    exact continuousWithinAt_const.congr (fun x hx ↦ heq x hx) rfl

end Measure

/-- If $`\mu [a, b)` is finite and no point of $`[a, b)` has positive mass, then the measure of
$`[a, t)` depends continuously on $`t \in [a, b]`. -/
theorem continuousOn_measure_Ico {b : α} (hfin : μ (Ico a b) ≠ ∞)
    (hatom : ∀ t ∈ Ico a b, μ {t} = 0) : ContinuousOn (fun t ↦ μ (Ico a t)) (Icc a b) := by
  -- The restriction `ν` of `μ` to `[a, b)` is finite and atomless, so its cumulative function is
  -- continuous, and it agrees with `t ↦ μ [a, t)` on `[a, b]`.
  set ν := μ.restrict (Ico a b)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hfin
  have : NullSingletonClass ν := ⟨fun t ↦ by
    rw [Measure.restrict_apply' measurableSet_Ico]
    by_cases ht : t ∈ Ico a b
    · exact measure_mono_null inter_subset_left (hatom t ht)
    · rw [singleton_inter_eq_empty.2 ht, measure_empty]⟩
  have hcont : Continuous fun t ↦ ν (Iic t) := by
    simpa only [measure_lt_top, ofPred_true, Measure.restrict_univ] using
      ν.continuous_cumulative_restrict_lt_top
  refine hcont.continuousOn.congr fun t ht ↦ ?_
  dsimp only
  rw [← measure_congr (Iio_ae_eq_Iic (μ := ν)), Measure.restrict_apply measurableSet_Iio,
    inter_comm, Ico_inter_Iio, min_eq_right ht.2]

end LinearOrder

/-- Reflection turns the real mass of an open right tail into that of the opposite left tail. -/
@[simp]
theorem Measure.map_neg_real_Ioi (μ : Measure ℝ) (x : ℝ) :
    (μ.map (fun y ↦ -y)).real (Ioi x) = μ.real (Iio (-x)) := by
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
  congr 1
  ext y
  simp

/-- Symmetric intervals growing at any positive rate exhaust a finite measure on the real line.
Their real masses therefore tend to the total real mass. -/
theorem Measure.tendsto_measureReal_Icc_neg_mul_atTop (μ : Measure ℝ) [IsFiniteMeasure μ]
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ ↦ μ.real (Icc (-(δ * x)) (δ * x))) atTop (𝓝 (μ.real univ)) := by
  have hcover : (⋃ x : ℝ, Icc (-x) x) = univ := by
    rw [iUnion_eq_univ_iff]
    intro x
    exact ⟨|x|, neg_abs_le x, le_abs_self x⟩
  have hm := tendsto_measure_iUnion_atTop
    (μ := μ) (fun x y (hxy : x ≤ y) ↦ Icc_subset_Icc (neg_le_neg hxy) hxy)
  rw [hcover] at hm
  exact ((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp hm).comp
    (tendsto_id.const_mul_atTop hδ)

/-- The real mass of the open right tail $`(x, \infty)` of a measure tends to $`0` at $`+\infty`. If
every right tail has infinite mass, the real mass is $`0` by convention. -/
theorem Measure.tendsto_measureReal_Ioi_atTop {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIicTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [(atTop : Filter α).IsCountablyGenerated] (μ : Measure α) :
    Tendsto (fun x : α ↦ μ.real (Ioi x)) atTop (𝓝 0) := by
  by_cases h : ∃ a, μ (Ioi a) ≠ ∞
  · obtain ⟨a, ha⟩ := h
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun x : α ↦ Ioi x)
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) (fun _ _ hab ↦ Ioi_subset_Ioi hab)
      ⟨a, ha⟩
    rw [Set.eq_empty_of_forall_notMem (s := ⋂ x : α, Ioi x) fun y hy ↦
      lt_irrefl y (mem_iInter.1 hy y), measure_empty] at h
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · push Not at h
    simpa [measureReal_def, h] using tendsto_const_nhds

/-- For a nonpositive exponent {lean}`α`, the weighted real mass
{lean}`fun x : ℝ ↦ x ^ α * μ.real (Ioi x)` of the right tail of a measure on $`\mathbb{R}` tends to
$`0`. As in
{name (full := MeasureTheory.Measure.tendsto_measureReal_Ioi_atTop)}`tendsto_measureReal_Ioi_atTop`,
infinite right tails have real mass $`0` by convention. -/
theorem Measure.tendsto_rpow_mul_measureReal_Ioi_of_nonpos (μ : Measure ℝ)
    {α : ℝ} (hα : α ≤ 0) :
    Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (μ.tendsto_measureReal_Ioi_atTop)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx α) measureReal_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    calc x ^ α * μ.real (Ioi x) ≤ 1 * μ.real (Ioi x) := by
          gcongr
          exact Real.rpow_le_one_of_one_le_of_nonpos hx hα
      _ = μ.real (Ioi x) := one_mul _

namespace Measure

/-- A measure on $`\mathbb{R}` whose unit windows $`[a, a + 1]` have mass at most {lean}`C` gives
every window $`[a, a + n]` of natural length {lean}`n` mass at most $`(n + 1) \cdot C`. -/
theorem measure_Icc_add_natCast_le {η : Measure ℝ} {C : ℝ≥0∞}
    (hC : ∀ a : ℝ, η (Icc a (a + 1)) ≤ C) (a : ℝ) (n : ℕ) :
    η (Icc a (a + n)) ≤ (n + 1) * C := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, zero_add, one_mul]
    exact (measure_mono (Icc_subset_Icc_right (by linarith))).trans (hC a)
  | succ n ih =>
    calc η (Icc a (a + (n + 1 : ℕ)))
        ≤ η (Icc a (a + n) ∪ Icc (a + n) (a + n + 1)) := by
          refine measure_mono fun x hx ↦ ?_
          push_cast at hx
          rcases le_total x (a + n) with h | h
          · exact Or.inl ⟨hx.1, h⟩
          · exact Or.inr ⟨h, by linarith [hx.2]⟩
      _ ≤ (n + 1) * C + C := (measure_union_le _ _).trans (add_le_add ih (hC _))
      _ = ((n + 1 : ℕ) + 1) * C := by push_cast; ring

/-- A measure on $`\mathbb{R}` with uniformly bounded mass on unit windows is locally finite. -/
theorem isLocallyFiniteMeasure_of_measure_Icc_add_one_le {η : Measure ℝ} {C : ℝ≥0}
    (hC : ∀ a : ℝ, η (Icc a (a + 1)) ≤ C) : IsLocallyFiniteMeasure η :=
  ⟨fun x ↦ ⟨Icc (x - 2⁻¹) (x - 2⁻¹ + 1), Icc_mem_nhds (by linarith) (by linarith),
    (hC _).trans_lt ENNReal.coe_lt_top⟩⟩

/-- For a finite measure on $`\mathbb{N}`, moving the cut of {lean}`A` from {lean}`k` to $`k + 1`
adds the mass of {lean}`A ∩ {k}`. -/
theorem measureReal_inter_Iio_add_one (μ : Measure ℕ) [IsFiniteMeasure μ] (A : Set ℕ) (k : ℕ) :
    μ.real (A ∩ Iio (k + 1)) = μ.real (A ∩ Iio k) + μ.real (A ∩ {k}) := by
  rw [← measureReal_union (Set.disjoint_left.2 fun n h₁ h₂ ↦ by
    simp only [mem_inter_iff, mem_Iio, mem_singleton_iff] at h₁ h₂; omega) .of_discrete]
  congr 1
  ext n
  simp only [mem_inter_iff, mem_Iio, mem_union, mem_singleton_iff]
  grind

/-- For a finite measure on $`\mathbb{N}`, moving the cut from {lean}`k` to $`k + 1` adds the mass
of {lean}`({k} : Set ℕ)`. -/
theorem measureReal_Iio_add_one (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    μ.real (Iio (k + 1)) = μ.real (Iio k) + μ.real {k} := by
  simpa using measureReal_inter_Iio_add_one μ univ k

end Measure

end MeasureTheory
