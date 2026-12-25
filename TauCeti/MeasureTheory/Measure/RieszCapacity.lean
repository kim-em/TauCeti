/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.OuterMeasure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Riesz capacity

For a real exponent $`s`, the $`s`-energy $`\operatorname{energy}(s, \mu)` of a measure $`\mu` on an
extended metric space is the double integral
$`\int\int \operatorname{edist}(x, y)^{-s}\, d\mu(y)\, d\mu(x)`, with {name}`ENNReal.rpow`: for
$`s > 0` the kernel is $`\infty` on the diagonal, for $`s = 0` it is $`1`. The $`s`-capacity
{forward}`TauCeti.capacity` $`s` $`A` of a set $`A` is the supremum of the inverse energies of the
probability measures $`\mu` with $`\mu A^c = 0`, where $`\infty^{-1} = 0`. A set carried by no
probability measure, the empty set for instance, has capacity $`0`, and a set has nonzero capacity
exactly when it carries a probability measure of finite energy
({forward}`TauCeti.capacity_ne_zero_iff`).

Capacity measures how far a set can spread mass. For a compact subset of a finite-dimensional
real normed space, Frostman's lemma makes the critical exponent of capacity equal to the Hausdorff
dimension (Bishop and Peres, Theorem 3.4.2), so that dimension estimates, for projections in
particular, can be proved by pushing measures of finite energy forward. This file develops the
basic theory of capacity, including its inner regularity, which reduces such arguments to compact
sets.

## Main results

* {forward}`TauCeti.capacity_ne_zero_iff`: $`\operatorname{capacity}(s, A) \ne 0` exactly when some
  probability measure carried by $`A` has finite $`s`-energy.
* {forward}`TauCeti.energy_map`: the energy of a pushforward measure, as an integral against the
  measure.
* {forward}`TauCeti.capacity_mono`: capacity is monotone in the set.
* {forward}`TauCeti.capacity_zero_left`: a nonempty set has $`0`-capacity $`1`, when singletons are
  measurable.
* {forward}`TauCeti.capacity_eq_zero_of_countable`: for $`s > 0`, a countable set has capacity $`0`,
  since a measure with an atom has infinite $`s`-energy
  ({forward}`TauCeti.energy_eq_top_of_measure_singleton_ne_zero`).
* {forward}`TauCeti.energy_cond_le`: the energy of the conditional measure $`\mu[|K]` is at most the
  energy of $`\mu` divided by $`\mu K^2`.
* {forward}`TauCeti.capacity_eq_iSup_isCompact`: in a second-countable space with a completely
  metrizable topology and its Borel σ-algebra (the metric itself need not be complete), the
  capacity of any set is the supremum of the capacities of its compact subsets;
  in particular a set of nonzero capacity contains a compact set of nonzero capacity
  ({forward}`TauCeti.exists_isCompact_subset_capacity_ne_zero`).

## References

* C. J. Bishop and Y. Peres, _Fractals in Probability and Analysis_, draft of 1 December 2015,
  Definition 3.4.1 and Theorem 3.4.2.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- The *{lean}`s`-energy* of a measure {lean}`μ`: the double integral of the Riesz kernel
$`\operatorname{edist}(x, y)^{-s}`, computed with {name}`ENNReal.rpow`, so that for $`s > 0` the
kernel is $`\infty` on the diagonal. -/
noncomputable def energy (s : ℝ) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ

/-- Unfold {name}`energy` into its double integral. -/
theorem energy_def (s : ℝ) (μ : Measure X) :
    energy s μ = ∫⁻ x, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ := by
  rw [energy]

/-- The zero measure has {lean}`s`-energy $`0`. -/
@[simp]
theorem energy_zero_measure (s : ℝ) : energy s (0 : Measure X) = 0 := by
  simp [energy]

/-- Scaling a measure by a finite constant {lean}`c` scales its {lean}`s`-energy by $`c^2`. -/
theorem energy_smul_measure (s : ℝ) (μ : Measure X) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    energy s (c • μ) = c ^ 2 * energy s μ := by
  simp only [energy, lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ hc]
  ring

/-- The {lean}`s`-energy is monotone in the measure. -/
@[gcongr]
theorem energy_mono {μ ν : Measure X} (h : μ ≤ ν) (s : ℝ) : energy s μ ≤ energy s ν :=
  lintegral_mono' h fun _ ↦ lintegral_mono' h le_rfl

/-- The $`0`-energy of a measure is the square of its total mass: the kernel is $`1`. -/
@[simp]
theorem energy_zero_left (μ : Measure X) : energy 0 μ = μ univ ^ 2 := by
  simp [energy, pow_two]

/-- The {lean}`s`-energy of the pushforward of an s-finite measure {lean}`μ` along a measurable map
{lean}`f`, as an integral against {lean}`μ`. -/
theorem energy_map [OpensMeasurableSpace X] [SecondCountableTopology X] {Z : Type*}
    [MeasurableSpace Z] {f : Z → X} (hf : Measurable f) (μ : Measure Z) [SFinite μ] (s : ℝ) :
    energy s (μ.map f) = ∫⁻ x, ∫⁻ y, edist (f x) (f y) ^ (-s) ∂μ ∂μ := by
  have hk : Measurable fun p : X × X ↦ edist p.1 p.2 ^ (-s) := measurable_edist.pow_const _
  rw [energy_def, lintegral_map hk.lintegral_prod_right' hf]
  congr 1 with x
  exact lintegral_map (hk.comp measurable_prodMk_left) hf

/-- The *Riesz {lean}`s`-capacity* of a set {lean}`A`: the supremum, over the probability measures
$`\mu` with $`\mu A^c = 0`, of the inverse {lean}`s`-energy $`\operatorname{energy}(s, \mu)^{-1}`.
Measures of infinite energy contribute $`\infty^{-1} = 0`, and a set carried by no probability
measure has capacity $`0`.
-/
noncomputable def capacity (s : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ Aᶜ = 0), (energy s μ)⁻¹

variable {s : ℝ} {A B : Set X}

/-- The inverse energy of a probability measure carried by {lean}`A` is at most the capacity of
{lean}`A`. -/
theorem inv_energy_le_capacity (μ : Measure X) [IsProbabilityMeasure μ] (hμ : μ Aᶜ = 0) :
    (energy s μ)⁻¹ ≤ capacity s A :=
  le_iSup₂_of_le μ ‹_› <| le_iSup_of_le hμ le_rfl

/-- The capacity of {lean}`A` is at most {lean}`c` exactly when every probability measure carried by
{lean}`A` has inverse energy at most {lean}`c`. -/
theorem capacity_le_iff {c : ℝ≥0∞} :
    capacity s A ≤ c ↔ ∀ (μ : Measure X) [IsProbabilityMeasure μ], μ Aᶜ = 0 →
      (energy s μ)⁻¹ ≤ c := by
  simp only [capacity, iSup_le_iff]

/-- A set has nonzero {lean}`s`-capacity exactly when it carries a probability measure of finite
{lean}`s`-energy. -/
theorem capacity_ne_zero_iff :
    capacity s A ≠ 0 ↔ ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ Aᶜ = 0 ∧ energy s μ < ∞ := by
  simp [capacity, ENNReal.iSup_eq_zero, lt_top_iff_ne_top]

/-- A set has zero {lean}`s`-capacity exactly when every probability measure it carries has infinite
{lean}`s`-energy. -/
theorem capacity_eq_zero_iff :
    capacity s A = 0 ↔ ∀ (μ : Measure X) [IsProbabilityMeasure μ], μ Aᶜ = 0 → energy s μ = ∞ := by
  simp [capacity, ENNReal.iSup_eq_zero]

/-- Capacity is monotone in the set: a measure carried by {lean}`A` is carried by every superset. -/
@[gcongr]
theorem capacity_mono (h : A ⊆ B) : capacity s A ≤ capacity s B :=
  capacity_le_iff.2 fun μ _ hμ ↦
    inv_energy_le_capacity μ (measure_mono_null (compl_subset_compl.2 h) hμ)

/-- The empty set carries no probability measure, so its capacity is $`0`. -/
@[simp]
theorem capacity_empty : capacity s (∅ : Set X) = 0 :=
  capacity_eq_zero_iff.2 fun μ _ hμ ↦ by simp at hμ

/-- With measurable singletons, a nonempty set has $`0`-capacity $`1`: every probability measure has
$`0`-energy $`1`, and the unit mass at a point of the set is carried by it. -/
theorem capacity_zero_left [MeasurableSingletonClass X] (hA : A.Nonempty) : capacity 0 A = 1 := by
  obtain ⟨a, ha⟩ := hA
  refine le_antisymm (capacity_le_iff.2 fun μ _ _ ↦ by simp) ?_
  have hδ : Measure.dirac a Aᶜ = 0 := by simp [Measure.dirac_apply, ha]
  simpa using inv_energy_le_capacity (s := 0) (Measure.dirac a) hδ

/-- For $`s > 0`, a measure with an atom has infinite {lean}`s`-energy: the kernel is $`\infty` on
the diagonal. -/
theorem energy_eq_top_of_measure_singleton_ne_zero [MeasurableSingletonClass X] (hs : 0 < s)
    {μ : Measure X} {a : X} (ha : μ {a} ≠ 0) : energy s μ = ∞ := by
  refine top_le_iff.1 ?_
  calc ∞ = (∫⁻ y in {a}, edist a y ^ (-s) ∂μ) * μ {a} := by
        simp [ENNReal.zero_rpow_of_neg (neg_neg_of_pos hs), ENNReal.mul_top ha,
          ENNReal.top_mul ha]
    _ ≤ (∫⁻ y, edist a y ^ (-s) ∂μ) * μ {a} := mul_le_mul_left (setLIntegral_le_lintegral _ _) _
    _ = ∫⁻ x in {a}, ∫⁻ y, edist x y ^ (-s) ∂μ ∂μ := by simp [mul_comm]
    _ ≤ energy s μ := setLIntegral_le_lintegral _ _

/-- For $`s > 0`, a countable set has {lean}`s`-capacity $`0`: a probability measure carried by it
has an atom, hence infinite {lean}`s`-energy. -/
theorem capacity_eq_zero_of_countable [MeasurableSingletonClass X] (hs : 0 < s)
    (hA : A.Countable) : capacity s A = 0 := by
  refine capacity_eq_zero_iff.2 fun μ _ hμ ↦ ?_
  obtain ⟨a, -, ha⟩ := exists_mem_measure_singleton_ne_zero (μ := μ) hA fun hA0 ↦ by
    simpa [hA0, hμ] using measure_univ_le_add_compl (μ := μ) A
  exact energy_eq_top_of_measure_singleton_ne_zero hs ha

/-- The {lean}`s`-energy of the conditional measure $`\mu[|K]` is at most the {lean}`s`-energy of
{lean}`μ` divided by {lean}`μ K ^ 2`. No hypothesis on {lean}`K` or on {lean}`μ` is needed. -/
theorem energy_cond_le (μ : Measure X) (K : Set X) (s : ℝ) :
    energy s μ[|K] ≤ energy s μ / μ K ^ 2 := by
  rcases eq_or_ne (μ K) 0 with hK | hK
  · simp [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 hK]
  calc energy s μ[|K] = (μ K)⁻¹ ^ 2 * energy s (μ.restrict K) :=
        energy_smul_measure s _ (ENNReal.inv_ne_top.2 hK)
    _ ≤ (μ K)⁻¹ ^ 2 * energy s μ := by gcongr; exact Measure.restrict_le_self
    _ = energy s μ / μ K ^ 2 := by rw [← ENNReal.inv_pow, div_eq_mul_inv, mul_comm]

section Regularity

variable [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X]

/-- *Inner regularity of capacity.* In a second-countable space with a completely metrizable
topology and its Borel σ-algebra, the capacity of any set {lean}`A` is the supremum of the
capacities of the compact sets it contains. Neither completeness of the metric nor measurability of
{lean}`A` is assumed. -/
theorem capacity_eq_iSup_isCompact (s : ℝ) (A : Set X) :
    capacity s A = ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), capacity s K := by
  refine le_antisymm (capacity_le_iff.2 fun μ _ hμ ↦ ?_)
    (iSup₂_le fun K hK ↦ iSup_le fun _ ↦ capacity_mono hK)
  -- a measurable subset `Tᶜ` of `A` of full measure; conditioning `μ` on compact subsets of
  -- `Tᶜ` of measure close to `1` gives measures carried by them with energy close to `energy s μ`
  obtain ⟨T, hAT, hT, hμT⟩ := exists_measurable_superset_of_null hμ
  have hBA : Tᶜ ⊆ A := compl_subset_comm.1 hAT
  have hμB : μ Tᶜ = 1 := by rw [measure_compl hT (measure_ne_top μ T), hμT]; simp
  -- two approximation parameters `a, b < 1`, so that `b * a ≤ μ K ^ 2` follows from
  -- `max a b < μ K` without taking a square root
  refine ENNReal.le_of_forall_lt_one_mul_le fun a ha ↦ ENNReal.le_of_forall_lt_one_mul_le
    fun b hb ↦ ?_
  -- a closed compact `K ⊆ Tᶜ` with `max a b < μ K`
  obtain ⟨K₀, hK₀B, hK₀, hK₀μ⟩ :=
    hT.compl.exists_lt_isCompact (μ := μ) (r := max a b) (by rw [hμB]; exact max_lt ha hb)
  set K := closure K₀
  have hKμ : max a b < μ K := by rwa [hK₀.measure_closure]
  have hK0 : μ K ≠ 0 := (zero_le.trans_lt hKμ).ne'
  have hcond : μ[|K] Kᶜ = 0 := by
    rw [cond_apply isClosed_closure.measurableSet, inter_compl_self, measure_empty, mul_zero]
  have : IsProbabilityMeasure μ[|K] := cond_isProbabilityMeasure hK0
  calc b * (a * (energy s μ)⁻¹) ≤ μ K ^ 2 * (energy s μ)⁻¹ := by
        rw [← mul_assoc, pow_two]
        gcongr
        · exact (le_max_right a b).trans hKμ.le
        · exact (le_max_left a b).trans hKμ.le
    _ = (energy s μ / μ K ^ 2)⁻¹ := by
        rw [ENNReal.inv_div (.inl (ENNReal.pow_ne_top (measure_ne_top μ K)))
          (.inl (pow_ne_zero 2 hK0)), div_eq_mul_inv]
    _ ≤ (energy s μ[|K])⁻¹ := ENNReal.inv_le_inv.2 (energy_cond_le ..)
    _ ≤ capacity s K := inv_energy_le_capacity _ hcond
    _ ≤ ⨆ (K : Set X) (_ : K ⊆ A) (_ : IsCompact K), capacity s K :=
        le_iSup₂_of_le K ((hK₀.closure_subset_measurableSet hT.compl hK₀B).trans hBA) <|
          le_iSup_of_le hK₀.closure le_rfl

/-- In a second-countable space with a completely metrizable topology and its Borel σ-algebra, a
set of nonzero capacity contains a compact set of nonzero capacity. -/
theorem exists_isCompact_subset_capacity_ne_zero (h : capacity s A ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ capacity s K ≠ 0 := by
  simpa [capacity_eq_iSup_isCompact s A, ENNReal.iSup_eq_zero] using h

end Regularity

end TauCeti
