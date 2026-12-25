/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar integration on discrete quotients by open subgroups

Let $`G` be a separable group with separately continuous multiplication, an open subgroup
$`J \le G`, and a left-invariant measure $`\mu`. Then the quotient $`G / J` is discrete and
countable ({name}`QuotientGroup.countable_of_isOpen`), and the pushforward of $`\mu` along
{name}`QuotientGroup.mk` $`: G \to G / J` is $`\mu(J)` times {name}`MeasureTheory.Measure.count`
({forward}`MeasureTheory.Measure.map_quotientGroup_mk_of_isOpen`). Consequently:

* Lebesgue integrals of functions factoring through $`G / J` (or invariant under right
  multiplication by $`J`) reduce to $`\mu(J) \cdot \sum_{q \in G / J} f(q)`
  ({forward}`MeasureTheory.lintegral_comp_quotientGroup_mk_of_isOpen`,
  {forward}`MeasureTheory.lintegral_eq_mul_tsum_quotientGroup_of_isOpen`).
* When $`\mu J \ne 0` and $`\mu J \ne \top`, integrability of $`f` composed with
  {name}`QuotientGroup.mk` is equivalent to summability of $`q \mapsto \|f q\|`
  ({forward}`MeasureTheory.integrable_comp_quotientGroup_mk_iff`).
* Bochner integrals into any real normed space reduce to the real-valued measure of $`J` times
  $`\int f(q) \, d\operatorname{count}(q)`
  ({forward}`MeasureTheory.integral_comp_quotientGroup_mk_eq_smul_integral_count`); into any
  finite-dimensional real normed space they reduce unconditionally to the real-valued measure of
  $`J` times $`\sum_{q \in G / J} f(q)`
  ({forward}`MeasureTheory.integral_comp_quotientGroup_mk_of_isOpen`,
  {forward}`MeasureTheory.integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen`), and into an
  arbitrary real Banach space the same identity holds whenever $`q \mapsto \|f q\|` is summable
  ({forward}`MeasureTheory.integral_comp_quotientGroup_mk_of_summable_norm`).
* All of these have additive companions via {attr}`@[to_additive]`.

Compare
{name (scope := "TauCeti.MeasureTheory.Group.OpenSubgroup")}`MeasureTheory.OpenSubgroup.integral_eq_measureReal_smul_sum`
in {module -checked}`TauCeti.MeasureTheory.Group.OpenSubgroup`, which expresses the integral of an
integrable right-$`H`-invariant function vanishing off finitely many cosets as a finite sum over a
{name}`Finset` of coset representatives; here the sum may run over infinitely many cosets of
$`G / J` via {name}`tsum`, without assuming finitely many supporting cosets or finiteness of
$`\mu J`.

## Provenance

Adapted from the source's lemma on integrals composed with the quotient map in
[src/New/Spanning/MainTerm/KloostermanSum.lean][KloostermanSum] of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1] (Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from $`\mathbb{C}` and second-countable Borel topological groups to arbitrary
finite-dimensional real normed spaces and real Banach spaces, separable {name}`OpensMeasurableSpace`
groups with separately continuous multiplication, arbitrary open subgroups (dropping
$`\mu J \ne \top`), and {attr}`@[to_additive]` companions.

[KloostermanSum]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/MainTerm/KloostermanSum.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory Measure Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

/-! ### Pushforward of a left-invariant measure to $`G / J` -/

section QuotientPushforward

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {J : Subgroup G}

/-- The quotient projection $`G \to G / J` onto the discrete quotient by an open subgroup {lean}`J`
is measurable for any measurable space structure on $`G / J`. -/
@[to_additive /-- The quotient projection $`G \to G / J` onto the discrete quotient by an open
additive subgroup {lean}`J` is measurable for any measurable space structure on $`G / J`. -/]
theorem measurable_quotientGroup_mk_of_isOpen (hJ : IsOpen (J : Set G))
    [MeasurableSpace (G ⧸ J)] :
    Measurable (QuotientGroup.mk : G → G ⧸ J) := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  exact fun s _ ↦ ((isOpen_discrete s).preimage QuotientGroup.continuous_mk).measurableSet

variable [SeparableSpace G] [MeasurableMul G]

/-- Pushing forward a left-invariant measure {lean}`μ` on a separable group with separately
continuous multiplication along the quotient map $`G \to G / J` by an open subgroup {lean}`J` yields
$`\mu(J)` times {name}`MeasureTheory.Measure.count`. -/
@[to_additive /-- Pushing forward a left-invariant measure {lean}`μ` on a separable additive group
with separately continuous addition along the quotient map $`G \to G / J` by an open additive
subgroup {lean}`J` yields $`\mu(J)` times {name}`MeasureTheory.Measure.count`. -/]
theorem Measure.map_quotientGroup_mk_of_isOpen (μ : Measure G) [μ.IsMulLeftInvariant]
    (hJ : IsOpen (J : Set G)) [MeasurableSpace (G ⧸ J)] [DiscreteMeasurableSpace (G ⧸ J)] :
    μ.map (QuotientGroup.mk : G → G ⧸ J) = μ J • Measure.count := by
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  refine Measure.ext_of_singleton fun q ↦ ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  have hcoset : (QuotientGroup.mk : G → G ⧸ J) ⁻¹' {(a : G ⧸ J)} = (fun y : G ↦ a⁻¹ * y) ⁻¹' J :=
    Set.ext fun y ↦ by simp [eq_comm (b := (a : G ⧸ J)), QuotientGroup.eq]
  rw [Measure.map_apply hmk (measurableSet_singleton _), hcoset, measure_preimage_mul,
    smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

variable {μ : Measure G} [μ.IsMulLeftInvariant]

/-- The Lebesgue integral over {lean}`G` of a function factoring through the discrete quotient
$`G / J` by an open subgroup {lean}`J` equals {lean}`μ J * ∑' q : G ⧸ J, f q`. -/
@[to_additive /-- The Lebesgue integral over {lean}`G` of a function factoring through the discrete
quotient $`G / J` by an open additive subgroup {lean}`J` equals {lean}`μ J * ∑' q : G ⧸ J, f q`. -/]
theorem lintegral_comp_quotientGroup_mk_of_isOpen (hJ : IsOpen (J : Set G)) (f : G ⧸ J → ℝ≥0∞) :
    ∫⁻ y : G, f (y : G ⧸ J) ∂μ = μ J * ∑' q : G ⧸ J, f q := by
  let _ : MeasurableSpace (G ⧸ J) := ⊤
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  rw [← lintegral_map (f := f) measurable_from_top hmk, μ.map_quotientGroup_mk_of_isOpen hJ,
    lintegral_smul_measure, lintegral_count, smul_eq_mul]

/-- The Lebesgue integral over {lean}`G` of a right-{lean}`J`-invariant function
$`f : G \to \mathbb{R}\ge0\infty` equals {lean}`μ J * ∑' q : G ⧸ J, f q.out`. -/
@[to_additive lintegral_eq_mul_tsum_quotientAddGroup_of_isOpen
  /-- The Lebesgue integral over `G` of a right-`J`-invariant function `f : G → ℝ≥0∞`
  equals `μ J * ∑' q : G ⧸ J, f q.out`. -/]
theorem lintegral_eq_mul_tsum_quotientGroup_of_isOpen (hJ : IsOpen (J : Set G)) {f : G → ℝ≥0∞}
    (hf : ∀ y : G, ∀ k ∈ J, f (y * k) = f y) :
    ∫⁻ y : G, f y ∂μ = μ J * ∑' q : G ⧸ J, f q.out := by
  simpa only [QuotientGroup.apply_out_mk hf] using
    lintegral_comp_quotientGroup_mk_of_isOpen (μ := μ) hJ (fun q : G ⧸ J ↦ f q.out)

end QuotientPushforward

/-! ### Bochner integration on discrete quotients by open subgroups -/

section QuotientBochner

variable {G E : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [SeparableSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant] {J : Subgroup G} [NormedAddCommGroup E]

/-- When {lean}`J` is an open subgroup with $`0 < \mu J < \top`, a function
{lean}`f ∘ QuotientGroup.mk` on {lean}`G` is integrable with respect to a left-invariant measure
{lean}`μ` if and only if $`q \mapsto \|f q\|` is summable. -/
@[to_additive /-- When {lean}`J` is an open additive subgroup with $`0 < \mu J < \top`, a function
{lean}`f ∘ QuotientAddGroup.mk` on {lean}`G` is integrable with respect to a left-invariant measure
{lean}`μ` if and only if $`q \mapsto \|f q\|` is summable. -/]
theorem integrable_comp_quotientGroup_mk_iff (hJ : IsOpen (J : Set G))
    (h0 : μ J ≠ 0) (htop : μ J ≠ ⊤) (f : G ⧸ J → E) :
    Integrable (fun y : G ↦ f (y : G ⧸ J)) μ ↔ Summable fun q : G ⧸ J ↦ ‖f q‖ := by
  let _ : MeasurableSpace (G ⧸ J) := ⊤
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  rw [← Function.comp_def f QuotientGroup.mk,
    ← integrable_map_measure (StronglyMeasurable.of_discrete.aestronglyMeasurable)
      hmk.aemeasurable,
    μ.map_quotientGroup_mk_of_isOpen hJ, integrable_smul_measure h0 htop, integrable_count_iff]

/-- The Bochner integral over {lean}`G` of a function factoring through the discrete quotient
$`G / J` by an open subgroup {lean}`J` equals {lean}`μ.real J • ∫ q : G ⧸ J, f q ∂Measure.count`. -/
@[to_additive integral_comp_quotientAddGroup_mk_eq_smul_integral_count
  /-- The Bochner integral over `G` of a function factoring through the discrete
  quotient `G ⧸ J` by an open additive subgroup `J` equals
  `μ.real J • ∫ q : G ⧸ J, f q ∂Measure.count`. -/]
theorem integral_comp_quotientGroup_mk_eq_smul_integral_count [NormedSpace ℝ E]
    (hJ : IsOpen (J : Set G)) [MeasurableSpace (G ⧸ J)] [DiscreteMeasurableSpace (G ⧸ J)]
    (f : G ⧸ J → E) :
    ∫ y : G, f (y : G ⧸ J) ∂μ = μ.real J • ∫ q : G ⧸ J, f q ∂Measure.count := by
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  rw [← integral_map hmk.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
    μ.map_quotientGroup_mk_of_isOpen hJ, integral_smul_measure, measureReal_def]

/-- The Bochner integral over {lean}`G` of an absolutely summable function factoring through the
discrete quotient $`G / J` by an open subgroup {lean}`J` equals
{lean}`μ.real J • ∑' q : G ⧸ J, f q`, for any real Banach space {lean}`E`. -/
@[to_additive /-- The Bochner integral over {lean}`G` of an absolutely summable function factoring
through the discrete quotient $`G / J` by an open additive subgroup {lean}`J` equals
{lean}`μ.real J • ∑' q : G ⧸ J, f q`, for any real Banach space {lean}`E`. -/]
theorem integral_comp_quotientGroup_mk_of_summable_norm [NormedSpace ℝ E] [CompleteSpace E]
    (hJ : IsOpen (J : Set G)) {f : G ⧸ J → E} (hf : Summable fun q : G ⧸ J ↦ ‖f q‖) :
    ∫ y : G, f (y : G ⧸ J) ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by
  let _ : MeasurableSpace (G ⧸ J) := ⊤
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  rw [integral_comp_quotientGroup_mk_eq_smul_integral_count hJ f]
  simpa using congrArg (μ.real J • ·) (integral_countable (integrable_count_iff.2 hf))

/-- The Bochner integral over {lean}`G` of a function factoring through the discrete quotient
$`G / J` by an open subgroup {lean}`J` into a finite-dimensional real normed space {lean}`E` equals
{lean}`μ.real J • ∑' q : G ⧸ J, f q`. If the sum fails to converge or {lean}`μ J = ⊤`, both sides
are $`0`. -/
@[to_additive /-- The Bochner integral over {lean}`G` of a function factoring through the discrete
quotient $`G / J` by an open additive subgroup {lean}`J` into a finite-dimensional real normed space
{lean}`E` equals {lean}`μ.real J • ∑' q : G ⧸ J, f q`. If the sum fails to converge or
{lean}`μ J = ⊤`, both sides are $`0`. -/]
theorem integral_comp_quotientGroup_mk_of_isOpen [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hJ : IsOpen (J : Set G)) (f : G ⧸ J → E) :
    ∫ y : G, f (y : G ⧸ J) ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by
  by_cases hf : Summable fun q : G ⧸ J ↦ ‖f q‖
  · exact integral_comp_quotientGroup_mk_of_summable_norm hJ hf
  · let _ : MeasurableSpace (G ⧸ J) := ⊤
    have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
    rw [integral_comp_quotientGroup_mk_eq_smul_integral_count hJ f,
      integral_undef (mt integrable_count_iff.1 hf),
      tsum_eq_zero_of_not_summable (mt summable_norm_iff.2 hf), smul_zero]

/-- The Bochner integral over {lean}`G` of a right-{lean}`J`-invariant function $`f : G \to E` into
a finite-dimensional real normed space {lean}`E` equals {lean}`μ.real J • ∑' q : G ⧸ J, f q.out`.
Compare
{name (scope := "TauCeti.MeasureTheory.Group.OpenSubgroup")}`MeasureTheory.OpenSubgroup.integral_eq_measureReal_smul_sum`
for the case of finitely many supporting cosets. -/
@[to_additive integral_eq_measureReal_smul_tsum_quotientAddGroup_of_isOpen
  /-- The Bochner integral over `G` of a right-`J`-invariant function `f : G → E` into a
  finite-dimensional real normed space `E` equals `μ.real J • ∑' q : G ⧸ J, f q.out`. -/]
theorem integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hJ : IsOpen (J : Set G)) {f : G → E}
    (hf : ∀ y : G, ∀ k ∈ J, f (y * k) = f y) :
    ∫ y : G, f y ∂μ = μ.real J • ∑' q : G ⧸ J, f q.out := by
  simpa only [QuotientGroup.apply_out_mk hf] using
    integral_comp_quotientGroup_mk_of_isOpen (μ := μ) hJ (fun q : G ⧸ J ↦ f q.out)

end QuotientBochner

end MeasureTheory
