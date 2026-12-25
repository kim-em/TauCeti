/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
import TauCeti.MeasureTheory.Measure.Bool
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Total variation distance and event excess on countable spaces

For two finite measures on a countable space with measurable singletons, total variation
distance is the sum of the absolute differences of their singleton masses. We give the extended
and real formulas, together with summability of the real series. No probability normalization
is required, and the formulas also cover the empty space. On a finite type, convergence of
every singleton mass therefore gives convergence in total variation.

Without any finiteness assumption on either measure, the supremum of measurable-event excesses
$`\sup_A \mu(A) - \nu(A)` on a countable space with measurable singletons equals the sum of the
truncated singleton differences $`\sum_x (\mu(\{x\}) - \nu(\{x\}))`, and the positive set
$`\{x \mid \nu(\{x\}) < \mu(\{x\})\}` attains it whenever $`\nu` gives that set finite mass — in
particular unconditionally on any {name}`Fintype`.

These identities identify total variation distance between distributions on a countable state
space with the ℓ¹ distance of their point masses, and event excess with the sum of positive parts
of singleton differences. We use Mathlib's normalization: the total variation distance between
probability measures is at most two, not one.

## Main statements

* {forward}`MeasureTheory.etvDist_eq_tsum_enorm_singleton`,
  {forward}`MeasureTheory.tvDist_eq_tsum_abs_singleton`: extended and real total variation distances
  as singleton series;
* {forward}`MeasureTheory.tvDist_sq_le_card_mul_sum_sq`: on a finite type, the Cauchy–Schwarz bound
  of the squared total variation distance by the cardinality times the squared ℓ² distance of the
  singleton masses;
* {forward}`MeasureTheory.tvDist_sq_le_measureReal_univ_mul_sum_sq_div`: on a finite type, the bound
  of the squared total variation distance by the total mass of $`\nu` times the chi-squared sum
  $`\sum_x (\mu(\{x\}) - \nu(\{x\}))^2 / \nu(\{x\})`, when $`\nu` charges every point;
* {forward}`MeasureTheory.tendsto_tvDist_of_tendsto_measureReal_singleton`: on a finite type,
  convergence of every singleton mass gives convergence in total variation;
* {forward}`MeasureTheory.tvDist_eq_two_mul_abs_measureReal_true`: on {name}`Bool`, for measures of
  equal total mass, the distance is twice the difference of the masses at {name}`true`;
* {forward}`MeasureTheory.tvDist_eq_two_mul_abs_measureReal_const_true`: the same on the maps from a
  type with one element to {name}`Bool`, at the constant map {name}`true`;
* {forward}`MeasureTheory.iSup_measure_sub_eq_tsum_singleton`,
  {forward}`MeasureTheory.measure_setOf_lt_sub_eq_tsum_singleton`: event excess on countable spaces
  and its attainment on $`\{x \mid \nu(\{x\}) < \mu(\{x\})\}`;
* {forward}`MeasureTheory.iSup_measure_sub_eq_sum_singleton`,
  {forward}`MeasureTheory.measure_setOf_lt_sub_eq_sum_singleton`: the corresponding finite sums on
  finite types;
* {forward}`MeasureTheory.etvDist_eq_two_mul_tsum_singleton`,
  {forward}`MeasureTheory.etvDist_eq_two_mul_sum_singleton`: for a finite measure and a measure of
  the same total mass, extended total variation distance is twice the sum of the truncated singleton
  differences;
* {forward}`MeasureTheory.tvDist_div_two_le_of_forall_one_sub_mul_le`: on a countable type, if
  $`(1 - s)\,\nu(\{x\}) \le \mu(\{x\})` at every point, then half the distance between the
  probability measures $`\mu` and $`\nu` is at most $`s`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, _Markov Chains and Mixing Times_,
  second edition, American Mathematical Society, 2017, Proposition 4.2 and Remark 4.3, p. 48.
-/

public section

open scoped ENNReal

namespace MeasureTheory

section TotalVariation

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- On a countable space, extended total variation distance is the sum of the extended norms
of the differences of singleton masses. -/
theorem etvDist_eq_tsum_enorm_singleton :
    etvDist μ ν = ∑' x, ‖μ.real {x} - ν.real {x}‖ₑ := by
  rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
  rw [← (μ.toSignedMeasure - ν.toSignedMeasure).variation.tsum_indicator_apply_singleton
    Set.univ MeasurableSet.univ]
  simp [VectorMeasure.variation_apply_singleton, Measure.toSignedMeasure_apply]

/-- The absolute differences of singleton masses of two finite measures form a summable family
on a countable space. -/
theorem summable_abs_measureReal_singleton_sub :
    Summable (fun x => |μ.real {x} - ν.real {x}|) := by
  have h := ENNReal.summable_toReal (etvDist_eq_tsum_enorm_singleton (μ := μ) (ν := ν) ▸
    etvDist_ne_top μ ν)
  simpa using h

/-- On a countable space, total variation distance is the ℓ¹ distance of the singleton masses.
In particular, no factor of one half occurs with Mathlib's normalization. -/
theorem tvDist_eq_tsum_abs_singleton :
    tvDist μ ν = ∑' x, |μ.real {x} - ν.real {x}| := by
  rw [tvDist, etvDist_eq_tsum_enorm_singleton, ENNReal.tsum_toReal_eq (by simp)]
  simp

end TotalVariation

/-- For a finite measure on $`\mathbb{N}`, the masses of the points $`k + m` add up to at most the
mass of {lean}`Set.Ici m`. This bounds the tail of the singleton series of
{name}`tvDist_eq_tsum_abs_singleton`. -/
theorem tsum_measureReal_singleton_add_le (μ : Measure ℕ) [IsFiniteMeasure μ] (m : ℕ) :
    ∑' k, μ.real {k + m} ≤ μ.real (Set.Ici m) := by
  refine Real.tsum_le_of_sum_range_le (fun _ => measureReal_nonneg) fun n => ?_
  calc ∑ k ∈ Finset.range n, μ.real {k + m}
      = μ.real ↑((Finset.range n).map (addRightEmbedding m)) := by
        rw [← sum_measureReal_singleton, Finset.sum_map]
        simp only [addRightEmbedding_apply]
    _ ≤ μ.real (Set.Ici m) := by
        refine measureReal_mono fun x hx => ?_
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hx)
        simp

/-- On a finite type, the squared total variation distance is at most the cardinality times the
sum of the squared differences of singleton masses, by the Cauchy–Schwarz inequality applied to
{name}`tvDist_eq_tsum_abs_singleton`. -/
theorem tvDist_sq_le_card_mul_sum_sq {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist μ ν ^ 2 ≤ Fintype.card α * ∑ x, (μ.real {x} - ν.real {x}) ^ 2 := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun x => |μ.real {x} - ν.real {x}|)

/-- On a finite type, if {lean}`ν` charges every point, the squared total variation distance is at
most the total mass of {lean}`ν` times the chi-squared sum
$`\sum_x (\mu(\{x\}) - \nu(\{x\}))^2 / \nu(\{x\})`. -/
theorem tvDist_sq_le_measureReal_univ_mul_sum_sq_div {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ∀ x, ν {x} ≠ 0) :
    tvDist μ ν ^ 2 ≤ ν.real Set.univ * ∑ x, (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x} := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, ← Finset.coe_univ,
    ← sum_measureReal_singleton]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => measureReal_nonneg)
    (fun _ _ => div_nonneg (sq_nonneg _) measureReal_nonneg) fun x _ => ?_
  rw [sq_abs, mul_div_cancel₀ _ ((measureReal_ne_zero_iff).2 (hν x))]

open Filter Topology in
/-- On a finite space, a family of finite measures converges in total variation to a finite
measure {lean}`ν` as soon as the mass of each point converges to its mass under {lean}`ν`. -/
theorem tendsto_tvDist_of_tendsto_measureReal_singleton {α ι : Type*} [MeasurableSpace α]
    [Finite α] [MeasurableSingletonClass α] {l : Filter ι} {μ : ι → Measure α} {ν : Measure α}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
    (h : ∀ x, Tendsto (fun i ↦ (μ i).real {x}) l (𝓝 (ν.real {x}))) :
    Tendsto (fun i ↦ tvDist (μ i) ν) l (𝓝 0) := by
  cases nonempty_fintype α
  simp_rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simpa using tendsto_finsetSum Finset.univ fun x _ ↦ ((h x).sub_const (ν.real {x})).abs

/-- On {name}`Bool`, the total variation distance between two finite measures of the same total mass
(e.g. two probability measures) is twice the absolute difference of their masses at {name}`true`. -/
theorem tvDist_eq_two_mul_abs_measureReal_true {μ ν : Measure Bool} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) :
    tvDist μ ν = 2 * |μ.real {true} - ν.real {true}| := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  have huniv : μ.real Set.univ = ν.real Set.univ := by simp only [measureReal_def, h]
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, Fintype.sum_bool,
    measureReal_singleton_false (μ := μ), measureReal_singleton_false (μ := ν), huniv,
    show ν.real Set.univ - μ.real {true} - (ν.real Set.univ - ν.real {true}) =
      -(μ.real {true} - ν.real {true}) by ring,
    abs_neg, two_mul]

/-- On the maps from a type with one element to {name}`Bool`, the total variation distance between
two finite measures of the same total mass (e.g. two probability measures) is twice the absolute
difference of their masses at the constant map {name}`true`. -/
theorem tvDist_eq_two_mul_abs_measureReal_const_true {ι : Type*} [Unique ι]
    {μ ν : Measure (ι → Bool)} [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    tvDist μ ν = 2 * |μ.real {fun _ ↦ true} - ν.real {fun _ ↦ true}| := by
  let e := MeasurableEquiv.funUnique ι Bool
  have hsingle (ρ : Measure (ι → Bool)) : (ρ.map e).real {true} = ρ.real {fun _ ↦ true} := by
    rw [map_measureReal_apply e.measurable (measurableSet_singleton _)]
    congr 1
    ext v
    simp [e, funext_iff, Unique.forall_iff]
  have hmap : μ.map e Set.univ = ν.map e Set.univ := by
    simp only [e.map_apply, Set.preimage_univ, h]
  rw [← e.tvDist_map, tvDist_eq_two_mul_abs_measureReal_true hmap, hsingle, hsingle]

section Excess

variable {α : Type*} [MeasurableSpace α]

/-- A finite set of points where $`\nu(\{x\}) < \mu(\{x\})` has finite {lean}`ν`-mass. -/
private theorem measure_coe_finset_ne_top_of_forall_lt [MeasurableSingletonClass α]
    {μ ν : Measure α} {s : Finset α} (hs : ∀ x ∈ s, ν {x} < μ {x}) : ν (s : Set α) ≠ ∞ := by
  rw [← sum_measure_singleton]
  exact (ENNReal.sum_lt_top.2 fun x hx => (hs x hx).trans_le le_top).ne

section Countable

variable [Countable α] [MeasurableSingletonClass α] {μ ν : Measure α}

/-- On a countable space with measurable singletons, if $`\nu(\{x\}) \le \mu(\{x\})` on {lean}`S`
and {lean}`ν S ≠ ∞`, then {lean}`μ S - ν S` equals the sum of $`\mu(\{x\}) - \nu(\{x\})` over
{lean}`S`. -/
private theorem measure_sub_eq_tsum_indicator_singleton {S : Set α}
    (hν : ν S ≠ ∞) (hle : ∀ x ∈ S, ν {x} ≤ μ {x}) :
    μ S - ν S = ∑' x, S.indicator (fun y => μ {y} - ν {y}) x := by
  have hsum : μ S = ν S + ∑' x, S.indicator (fun y => μ {y} - ν {y}) x := by
    rw [← μ.tsum_indicator_apply_singleton S .of_discrete,
      ← ν.tsum_indicator_apply_singleton S .of_discrete, ← tsum_add]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      exact (add_tsub_cancel_of_le (hle x hx)).symm
    · simp [Set.indicator_of_notMem hx]
  rw [hsum, ENNReal.add_sub_cancel_left hν]

/-- On a countable space with measurable singletons, the positive set {lean}`{x | ν {x} < μ {x}}`
attains the sum of the truncated singleton differences $`\mu(\{x\}) - \nu(\{x\})` whenever {lean}`ν`
gives that set finite mass (for instance when {lean}`ν` is finite or {lean}`α` is finite). Without
{lean}`hν` the left-hand side can vanish as $`\infty - \infty` while the right-hand side is
$`\infty` (e.g. $`\mu = 2 \cdot \operatorname{count}` and $`\nu = \operatorname{count}` on
$`\mathbb{N}`). -/
theorem measure_setOf_lt_sub_eq_tsum_singleton (hν : ν {x | ν {x} < μ {x}} ≠ ∞) :
    μ {x | ν {x} < μ {x}} - ν {x | ν {x} < μ {x}} = ∑' x, (μ {x} - ν {x}) := by
  rw [measure_sub_eq_tsum_indicator_singleton hν fun _ hx => hx.le]
  refine tsum_congr fun x => ?_
  by_cases hx : ν {x} < μ {x}
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx, tsub_eq_zero_of_le (not_lt.1 hx)]

/-- On a countable space with measurable singletons, the supremum of $`\mu A - \nu A` over
measurable events is the sum of the truncated singleton differences $`\mu(\{x\}) - \nu(\{x\})`. No
finiteness hypothesis on {lean}`μ` or {lean}`ν` is required. -/
theorem iSup_measure_sub_eq_tsum_singleton :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) = ∑' x, (μ {x} - ν {x}) := by
  classical
  refine le_antisymm (iSup₂_le fun A hA => tsub_le_iff_left.2 ?_) ?_
  · rw [← μ.tsum_indicator_apply_singleton A hA, ← ν.tsum_indicator_apply_singleton A hA,
      ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx, le_add_tsub]
    · simp [Set.indicator_of_notMem hx]
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun t => ?_
    let B : Finset α := t.filter fun x => ν {x} < μ {x}
    have hB : ∀ x ∈ B, ν {x} < μ {x} := fun _ hx => (Finset.mem_filter.1 hx).2
    have hsum : ∑ x ∈ t, (μ {x} - ν {x}) = μ (B : Set α) - ν (B : Set α) := by
      rw [← Finset.sum_filter_of_ne (p := fun x => ν {x} < μ {x}) fun x _ hne =>
          not_le.1 fun hle => hne (tsub_eq_zero_of_le hle),
        sum_eq_tsum_indicator,
        measure_sub_eq_tsum_indicator_singleton (measure_coe_finset_ne_top_of_forall_lt hB)
          fun x hx => (hB x hx).le]
    rw [hsum]
    exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) => μ A - ν A)
      (B : Set α) .of_discrete

/-- On a countable space with measurable singletons, for a finite measure {lean}`μ` and a measure
{lean}`ν` of the same total mass (e.g. two probability measures), extended total variation distance
is twice the sum of the truncated singleton differences $`\mu(\{x\}) - \nu(\{x\})`. -/
theorem etvDist_eq_two_mul_tsum_singleton [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    etvDist μ ν = 2 * ∑' x, (μ {x} - ν {x}) := by
  rw [etvDist_eq_two_mul_iSup_sub h, iSup_measure_sub_eq_tsum_singleton]

end Countable

section Fintype

variable [Fintype α] [MeasurableSingletonClass α] {μ ν : Measure α}

/-- On a finite type with measurable singletons, the positive set {lean}`{x | ν {x} < μ {x}}`
attains the sum of the truncated singleton differences $`\mu(\{x\}) - \nu(\{x\})`. No finiteness
hypothesis on {lean}`μ` or {lean}`ν` is required, since {lean}`ν` is finite at every point where
$`\nu(\{x\}) < \mu(\{x\})`.
-/
theorem measure_setOf_lt_sub_eq_sum_singleton :
    μ {x | ν {x} < μ {x}} - ν {x | ν {x} < μ {x}} = ∑ x, (μ {x} - ν {x}) := by
  classical
  have hν : ν {x | ν {x} < μ {x}} ≠ ∞ := by
    rw [← Finset.coe_filter_univ]
    exact measure_coe_finset_ne_top_of_forall_lt fun _ hx => (Finset.mem_filter.1 hx).2
  rw [measure_setOf_lt_sub_eq_tsum_singleton hν, tsum_fintype]

/-- On a finite type with measurable singletons, the largest excess $`\mu A - \nu A` over measurable
events is {lean}`∑ x, (μ {x} - ν {x})`. For probability measures this is the finite-space excess
identity of Levin–Peres–Wilmer, Proposition 4.2 and Remark 4.3; here no finiteness or
normalization hypothesis is needed. -/
theorem iSup_measure_sub_eq_sum_singleton :
    (⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν A) = ∑ x, (μ {x} - ν {x}) := by
  rw [iSup_measure_sub_eq_tsum_singleton, tsum_fintype]

/-- On a finite type with measurable singletons, for a finite measure {lean}`μ` and a measure
{lean}`ν` of the same total mass (e.g. two probability measures), extended total variation distance
is twice the sum of the truncated singleton differences $`\mu(\{x\}) - \nu(\{x\})`; see
Levin–Peres–Wilmer, Proposition 4.2 and Remark 4.3. -/
theorem etvDist_eq_two_mul_sum_singleton [IsFiniteMeasure μ] (h : μ Set.univ = ν Set.univ) :
    etvDist μ ν = 2 * ∑ x, (μ {x} - ν {x}) := by
  rw [etvDist_eq_two_mul_tsum_singleton h, tsum_fintype]

end Fintype

end Excess

section Overlap

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {μ ν : Measure α}

/-- *Total variation from a pointwise minorization.* On a countable type, if the probability measure
{lean}`μ` dominates $`(1 - s) \cdot \nu` at every point, then half the total variation distance
between {lean}`μ` and the probability measure {lean}`ν` is at most {lean}`s`. The hypothesis forces
$`0 \le s`. -/
theorem tvDist_div_two_le_of_forall_one_sub_mul_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : ℝ} (h : ∀ x, (1 - s) * ν.real {x} ≤ μ.real {x}) :
    tvDist μ ν / 2 ≤ s := by
  -- Summing the pointwise bound over the points of a measurable set gives `(1 - s) • ν ≤ μ`.
  refine tvDist_div_two_le_of_smul_le <| Measure.le_iff.2 fun A hA ↦ ?_
  rw [← Measure.tsum_indicator_apply_singleton _ A hA,
    ← Measure.tsum_indicator_apply_singleton μ A hA]
  refine tsum_le_tsum fun x ↦ Set.indicator_le_indicator ?_
  rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, ← ofReal_measureReal,
    ← ENNReal.ofReal_mul' measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x)

end Overlap

end MeasureTheory
