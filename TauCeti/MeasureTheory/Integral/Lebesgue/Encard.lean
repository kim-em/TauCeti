/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import scripts.DocRoles

set_option doc.verso true

/-!
# Lebesgue integrals of counting functions

For a countable family of null-measurable predicates $`P(k)` on a measure space, the number of
indices $`k` with $`P(k, x)` is a function of $`x` with values in {lean}`ℕ∞`. Its Lebesgue integral
is the sum of the measures of the sets $`\{x \mid P(k, x)\}`, by exchanging the sum and the
integral. For a countable family of arbitrary sets, Markov's inequality bounds the outer measure of
points in more than $`k` sets by the sum of their outer measures divided by $`k + 1`.

## Main statements

* {forward}`MeasureTheory.lintegral_encard_setOf_eq_tsum₀`,
  {forward}`MeasureTheory.lintegral_encard_setOf_eq_tsum` and
  {forward}`MeasureTheory.lintegral_encard_setOf_le_tsum`:
  $`\int^{-} \#\{k \mid P(k, x)\} \, d\mu(x)` equals $`\sum_k \mu(\{x \mid P(k, x)\})` for
  null-measurable (in particular measurable) predicates and is bounded above by that outer-measure
  sum in general.
* {forward}`MeasureTheory.measure_lt_encard_setOf_le`: the outer measure of points in more than $`k`
  sets of a countable family is at most the sum of their outer measures divided by $`k + 1`.
* {forward}`MeasureTheory.measure_lt_card_filter_le`: the finite-family version using
  {name}`Finset.filter`.
* {forward}`MeasureTheory.lintegral_enat_eq_tsum₀`, {forward}`MeasureTheory.lintegral_enat_eq_tsum`
  and {forward}`MeasureTheory.lintegral_enat_le_tsum`: $`\int^{-} f(x) \, d\mu(x)` equals
  $`\sum_k \mu(\{x \mid k < f(x)\})` when strict superlevel sets are null-measurable (in particular
  measurable), and is bounded above by $`\sum_k \mu(\{x \mid k < f(x)\})` for arbitrary
  {forward_lean (ns := MeasureTheory)}`(f : β → ℕ∞)`.
* {forward}`ENNReal.le_encard_setOf_natCast_lt`: an extended nonnegative number is at most the
  number of natural numbers below it.
* {forward}`MeasureTheory.lintegral_le_tsum_measure_natCast_lt`: for an arbitrary
  $`f : \beta \to \mathbb{R}\ge0\infty`, $`\int^{-} f(x) \, d\mu(x)` is bounded above by
  $`\sum_{m \in \mathbb{N}} \mu(\{x \mid m < f(x)\})`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- The mean number of indices $`k` with $`P(k, x)` is {lean}`∑' k, μ {x | P k x}`, for
null-measurable events $`\{x \mid P(k, x)\}`. -/
theorem lintegral_encard_setOf_eq_tsum₀ {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (μ : Measure β) {P : ι → β → Prop} (hP : ∀ k, NullMeasurableSet {x | P k x} μ) :
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ = ∑' k, μ {x | P k x} := by
  have hcount : ∀ x, ({k | P k x}.encard : ℝ≥0∞) = ∑' k, {x | P k x}.indicator (fun _ => 1) x :=
    fun x => by
    rw [← ENNReal.tsum_indicator_one]
    exact tsum_congr fun k => by simp only [Set.indicator, Set.mem_ofPred_eq]
  simp_rw [hcount]
  rw [lintegral_tsum fun k => aemeasurable_const.indicator₀ (hP k)]
  simp_rw [lintegral_indicator_const₀ (hP _), one_mul]

/-- The mean number of indices $`k` with $`P(k, x)` is {lean}`∑' k, μ {x | P k x}`. -/
theorem lintegral_encard_setOf_eq_tsum {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (μ : Measure β) {P : ι → β → Prop} (hP : ∀ k, MeasurableSet {x | P k x}) :
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ = ∑' k, μ {x | P k x} :=
  lintegral_encard_setOf_eq_tsum₀ μ fun k => (hP k).nullMeasurableSet

/-- For an arbitrary countable family of (not necessarily measurable) predicates $`P(k)`, the lower
Lebesgue integral of $`\#\{k \mid P(k, x)\}` is bounded above by the sum of the outer measures
$`\mu(\{x \mid P(k, x)\})`. -/
theorem lintegral_encard_setOf_le_tsum {ι β : Type*} [Countable ι] [MeasurableSpace β]
    (μ : Measure β) (P : ι → β → Prop) :
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ ≤ ∑' k, μ {x | P k x} := by
  let M : ι → Set β := fun k => toMeasurable μ {x | P k x}
  have hM : ∀ k, MeasurableSet {x | x ∈ M k} := fun k => measurableSet_toMeasurable μ _
  calc
    ∫⁻ x, ({k | P k x}.encard : ℝ≥0∞) ∂μ ≤ ∫⁻ x, ({k | x ∈ M k}.encard : ℝ≥0∞) ∂μ :=
      lintegral_mono fun x =>
        ENat.toENNReal_mono (Set.encard_le_encard fun k hk => subset_toMeasurable μ _ hk)
    _ = ∑' k, μ (M k) := lintegral_encard_setOf_eq_tsum μ hM
    _ = ∑' k, μ {x | P k x} := tsum_congr fun k => measure_toMeasurable _

/-- *Tail-sum formula for {lean}`ℕ∞`-valued functions.* The Lebesgue integral of an
{lean}`ℕ∞`-valued function whose strict superlevel sets are null-measurable is
{lean}`∑' k : ℕ, μ {x | (k : ℕ∞) < f x}`. -/
theorem lintegral_enat_eq_tsum₀ {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {f : β → ℕ∞} (hf : ∀ k : ℕ, NullMeasurableSet {x | (k : ℕ∞) < f x} μ) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ {x | (k : ℕ∞) < f x} :=
  (lintegral_congr fun _ => by simp).trans (lintegral_encard_setOf_eq_tsum₀ μ hf)

/-- *Tail-sum formula for {lean}`ℕ∞`-valued functions.* The Lebesgue integral of an
{lean}`ℕ∞`-valued function whose strict superlevel sets are measurable is
{lean}`∑' k : ℕ, μ {x | (k : ℕ∞) < f x}`. -/
theorem lintegral_enat_eq_tsum {β : Type*} [MeasurableSpace β] (μ : Measure β)
    {f : β → ℕ∞} (hf : ∀ k : ℕ, MeasurableSet {x | (k : ℕ∞) < f x}) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ = ∑' k : ℕ, μ {x | (k : ℕ∞) < f x} :=
  lintegral_enat_eq_tsum₀ μ fun k => (hf k).nullMeasurableSet

/-- *Outer-measure tail-sum bound for {lean}`ℕ∞`-valued functions.* For any (not necessarily
measurable) {lean}`f : β → ℕ∞`, the lower Lebesgue integral of {lean}`f` is bounded above by the sum
of the outer measures $`\mu(\{x \mid k < f(x)\})`. -/
theorem lintegral_enat_le_tsum {β : Type*} [MeasurableSpace β] (μ : Measure β) (f : β → ℕ∞) :
    ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≤ ∑' k : ℕ, μ {x | (k : ℕ∞) < f x} :=
  (lintegral_congr fun _ => by simp).trans_le
    (lintegral_encard_setOf_le_tsum μ fun (k : ℕ) x => (k : ℕ∞) < f x)

/-- An extended nonnegative number {lean}`r` is at most the number of natural numbers below it. -/
theorem _root_.ENNReal.le_encard_setOf_natCast_lt (r : ℝ≥0∞) :
    r ≤ ({m : ℕ | (m : ℝ≥0∞) < r}.encard : ℝ≥0∞) := by
  -- The set is `{m | m < ⌈r⌉ₑ}`, whose cardinality is the extended ceiling `⌈r⌉ₑ ≥ r`.
  have hset : {m : ℕ | (m : ℝ≥0∞) < r} = {m : ℕ | (m : ℕ∞) < ⌈r⌉ₑ} := by
    ext
    simp [ENat.lt_ceil]
  rw [hset, Set.encard_setOf_natCast_lt]
  exact ENat.le_ceil_self

/-- *Outer-measure tail-sum bound for $`\mathbb{R}\ge0\infty`-valued functions.* For any (not
necessarily measurable) $`f : \beta \to \mathbb{R}\ge0\infty`, the lower Lebesgue integral of
{lean}`f` is bounded above by the sum of the outer measures $`\mu(\{x \mid m < f(x)\})` over the
natural numbers $`m`: $`f(x)` is at most the number of natural numbers below it. -/
theorem lintegral_le_tsum_measure_natCast_lt {β : Type*} [MeasurableSpace β] (μ : Measure β)
    (f : β → ℝ≥0∞) : ∫⁻ x, f x ∂μ ≤ ∑' m : ℕ, μ {x | (m : ℝ≥0∞) < f x} :=
  (lintegral_mono fun x => ENNReal.le_encard_setOf_natCast_lt (f x)).trans
    (lintegral_encard_setOf_le_tsum μ fun (m : ℕ) x => (m : ℝ≥0∞) < f x)

/-- The outer measure of points lying in more than {lean}`k` sets of a countable family is at most
the sum of their outer measures divided by $`k + 1`. The sets need not be measurable. -/
theorem measure_lt_encard_setOf_le {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    (μ : Measure Ω) (s : ι → Set Ω) (k : ℕ) :
    μ {ω | (k : ℕ∞) < {i | ω ∈ s i}.encard} ≤
      (∑' i, μ (s i)) / (k + 1 : ℝ≥0∞) := by
  let f (ω : Ω) : ℝ≥0∞ := {i | ω ∈ toMeasurable μ (s i)}.encard
  have hf : Measurable f := (Measurable.of_discrete (f := ENat.toENNReal)).comp <|
    measurable_encard.comp <| Measurable.of_mem fun i ↦
      (measurableSet_toMeasurable μ (s i)).mem
  have hfi : ∫⁻ ω, f ω ∂μ = ∑' i, μ (s i) := by
    simpa only [f, Set.ofPred_mem_eq, measure_toMeasurable] using
      lintegral_encard_setOf_eq_tsum μ
        (P := fun i ω ↦ ω ∈ toMeasurable μ (s i))
        (fun i ↦ measurableSet_toMeasurable μ (s i))
  have hsub : {ω | (k : ℕ∞) < {i | ω ∈ s i}.encard} ⊆
      {ω | (k + 1 : ℝ≥0∞) ≤ f ω} := by
    intro ω hω
    have hcount : {i | ω ∈ s i}.encard ≤ {i | ω ∈ toMeasurable μ (s i)}.encard :=
      Set.encard_mono fun i hi ↦ subset_toMeasurable μ (s i) hi
    have hge := ENat.natCast_add_one_le_iff.mpr (hω.trans_le hcount)
    simpa [f] using ENat.toENNReal_mono hge
  exact (measure_mono hsub).trans <|
    (meas_ge_le_lintegral_div hf.aemeasurable (by positivity) (by finiteness)).trans_eq
      (by rw [hfi])

/-- The outer measure of points lying in more than {lean}`k` sets of a finite family is at most
the sum of their outer measures divided by $`k + 1`. The sets need not be measurable. -/
theorem measure_lt_card_filter_le {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (I : Finset ι) (s : ι → Set Ω) [∀ ω i, Decidable (ω ∈ s i)] (k : ℕ) :
    P {ω | k < (I.filter fun i ↦ ω ∈ s i).card} ≤
      (∑ i ∈ I, P (s i)) / (k + 1 : ℝ≥0∞) := by
  have hcount (ω : Ω) : {i : I | ω ∈ s i}.encard =
      ((I.filter fun i ↦ ω ∈ s i).card : ℕ∞) := by
    rw [← Subtype.val_injective.encard_image]
    have himage : Subtype.val '' {i : I | ω ∈ s i} = ↑(I.filter fun i ↦ ω ∈ s i) := by
      ext i
      simp [and_comm]
    rw [himage, Set.encard_coe_eq_coe_finsetCard]
  simpa only [hcount, ENat.natCast_lt_natCast, I.tsum_subtype (fun i ↦ P (s i))]
    using measure_lt_encard_setOf_le P (fun i : I ↦ s i) k

end MeasureTheory
