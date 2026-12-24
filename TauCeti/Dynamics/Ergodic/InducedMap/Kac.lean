/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Ergodic.InducedMap
import TauCeti.Data.ENat.ENNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Kac's formula for noninvertible maps

For a measure-preserving map $`T` of a finite measure space, not necessarily invertible, and a
measurable set $`A`, the extended integral of the positive return time over $`A` is the measure of
the set of points whose forward orbit meets $`A`:

{forward_lean (ns := TauCeti)}`∫⁻ x in A, positiveReturnTime T A x ∂μ = μ (⋃ n, T^[n] ⁻¹' A)`
({forward}`TauCeti.lintegral_positiveReturnTime_eq_measure_iUnion_preimage`).

For ergodic $`T` and $`\mu A \ne 0` this set is conull, so the integral is
$`\mu(\operatorname{univ})`, and $`1` for a probability measure
({forward}`TauCeti.lintegral_positiveReturnTime_eq_one`); the real form with finiteness and
integrability is Kac's lemma {forward}`TauCeti.kac_return_time_integral`. Conullness is
{forward}`Ergodic.measure_iUnion_preimage_iterate_eq_measure_univ`.

The proof telescopes. Let $`G(n) = \operatorname{firstEntrySet}(T, A, \operatorname{univ}, n)` be
the set of points avoiding $`A` at the times $`0, \ldots, n - 1`. Splitting $`T^{-1}(G(n))`
according to $`A` gives
$`T^{-1}(G(n)) \cap A = A \cap \{n < \operatorname{positiveReturnTime}(T, A)\}` and
$`T^{-1}(G(n)) \setminus A = G(n + 1)`, so measure preservation gives

$`\mu(\operatorname{univ}) = \sum_{k < n} \mu(A \cap \{k < \operatorname{positiveReturnTime}(T, A)\}) + \mu(G(n))`.

The sets $`G(n)` decrease to the set of points that never visit $`A`, the complement of
{forward_lean}`⋃ n, T^[n] ⁻¹' A` ({forward}`TauCeti.tendsto_measure_firstEntrySet_univ`), and the
layer-cake formula {name}`TauCeti.lintegral_positiveReturnTime_eq_tsum` finishes the proof.

Telescoping $`\mu(E \setminus A)` in the same way, for $`A` whose forward saturation has full
measure, gives the level decomposition
$`\mu(E) = \sum_{k} \mu(\{x \mid k < \operatorname{positiveReturnTime}(T, A, x)\} \cap A \cap (T^{k})^{-1}(E))`
({forward}`TauCeti.measure_eq_tsum_lt_positiveReturnTime_inter_preimage`), which for
$`E = \operatorname{univ}` is the $`n \to \infty` limit of the identity above, that is
$`\int^{-}_{x \in A} \operatorname{positiveReturnTime}(T, A, x) \, \partial\mu = \mu(\operatorname{univ})`.

## Main results

* {forward}`Ergodic.measure_iUnion_preimage_iterate_eq_measure_univ`: for ergodic $`T` and
  $`\mu A \ne 0`, the forward saturation {forward_lean}`⋃ n, T^[n] ⁻¹' A` is conull.
* {forward}`TauCeti.measure_univ_eq_sum_add_firstEntrySet`: the telescoped identity above, the case
  $`B = \operatorname{univ}` of {name}`TauCeti.measure_eq_sum_preimage_firstEntrySet_inter_add`.
* {forward}`TauCeti.lintegral_positiveReturnTime_eq_measure_iUnion_preimage`.
* {forward}`TauCeti.measure_eq_tsum_lt_positiveReturnTime_inter_preimage`: the level decomposition.
* {forward}`TauCeti.lintegral_positiveReturnTime_eq_measure_univ`,
  {forward}`TauCeti.lintegral_positiveReturnTime_eq_one`,
  {forward}`TauCeti.kac_return_time_integral`.

## References

* M. Kac, _On the notion of recurrence in discrete stochastic processes_, Bull. Amer. Math. Soc.
  53 (1947), 1002–1010.
* O. Sarig, _Lecture Notes on Ergodic Theory_ (author notes dated 3 April 2023), the section on
  induced transformations (Theorem 1.7, p. 28) and Kac's formula, which follows it there.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Ergodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {A : Set X}

/-- For ergodic {lean}`T` of a finite measure space and measurable {lean}`A` with {lean}`μ A ≠ 0`,
the forward saturation {lean}`⋃ n, T^[n] ⁻¹' A` of {lean}`A` has full measure. -/
theorem measure_iUnion_preimage_iterate_eq_measure_univ [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    μ (⋃ n, T^[n] ⁻¹' A) = μ univ := by
  set B : Set X := ⋃ n, T^[n] ⁻¹' A
  have hB : MeasurableSet B := MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have hsub : T ⁻¹' B ⊆ B := fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n + 1, by rwa [mem_preimage, Function.iterate_succ_apply]⟩
  rcases hT.ae_empty_or_univ_of_preimage_ae_le hB.nullMeasurableSet
    (LE.le.eventuallySubset hsub) with h | h
  · have h0 : μ B = 0 := by rw [measure_congr h, measure_empty]
    exact absurd (measure_mono_null (fun x hx ↦ mem_iUnion.2 ⟨0, hx⟩) h0) hμA
  · rw [measure_congr h]

end Ergodic

namespace TauCeti

variable {X : Type*} {T : X → X} {A : Set X}

/-- The points of $`T^{-1}(\operatorname{firstEntrySet}(T, A, \operatorname{univ}, n))` lying in
{lean}`A` are the points of {lean}`A` with return time greater than {lean}`n`. -/
theorem preimage_firstEntrySet_univ_inter (n : ℕ) :
    T ⁻¹' firstEntrySet T A univ n ∩ A = {x | (n : ℕ∞) < positiveReturnTime T A x} ∩ A := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_firstEntrySet_iff, mem_univ, and_true,
    mem_ofPred_eq, lt_positiveReturnTime_iff, ← Function.iterate_succ_apply]
  refine and_congr_left fun _ ↦ ⟨fun h i hi hin ↦ ?_, fun h i hi ↦ h (i + 1) (by omega) hi⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
  exact h j (by omega)

/-- The points avoiding {lean}`A` at every time are the complement of the forward saturation of
{lean}`A`. -/
theorem iInter_firstEntrySet_univ :
    ⋂ n, firstEntrySet T A univ n = (⋃ n, T^[n] ⁻¹' A)ᶜ := by
  ext x
  simp only [mem_iInter, mem_firstEntrySet_iff, mem_univ, and_true, compl_iUnion]
  exact ⟨fun h n ↦ h (n + 1) n (by omega), fun h _ i _ ↦ h i⟩

/-- The points $`x \in A` with $`T(x), \ldots, T^{k + 1}(x) \notin A` and $`T^{k + 1}(x) \in E`,
that is the points of {lean}`A` whose image $`T(x)` lands in {lean}`E \ A` at time {lean}`k` without
visiting {lean}`A` before, are the points of {lean}`A` returning after time $`k + 1` whose
$`(k + 1)`-st iterate lies in {lean}`E`. -/
theorem preimage_firstEntrySet_sdiff_inter (E : Set X) (k : ℕ) :
    T ⁻¹' firstEntrySet T A (E \ A) k ∩ A =
      {x | ((k + 1 : ℕ) : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k + 1] ⁻¹' E := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_firstEntrySet_iff, Set.mem_sdiff, mem_ofPred_eq,
    lt_positiveReturnTime_iff, ← Function.iterate_succ_apply]
  constructor
  · rintro ⟨⟨h, hE, hA'⟩, hx⟩
    refine ⟨⟨fun i hi hik hiA ↦ ?_, hx⟩, hE⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hik)) with hj | rfl
    · exact h j hj hiA
    · exact hA' hiA
  · rintro ⟨⟨h, hx⟩, hE⟩
    exact ⟨⟨fun i hi ↦ h (i + 1) (by omega) (by omega), hE, h (k + 1) (by omega) le_rfl⟩, hx⟩

variable [MeasurableSpace X] {μ : Measure X}

/-- The measure of the points avoiding {lean}`A` at the times $`0, \ldots, n - 1` tends to the
measure of the points whose forward orbit never meets {lean}`A`. -/
theorem tendsto_measure_firstEntrySet_univ [IsFiniteMeasure μ] (hT : Measurable T)
    (hA : MeasurableSet A) :
    Tendsto (fun n ↦ μ (firstEntrySet T A univ n)) atTop (𝓝 (μ (⋃ n, T^[n] ⁻¹' A)ᶜ)) := by
  have hanti : Antitone (firstEntrySet T A univ) := antitone_nat_of_succ_le fun n x hx ↦ by
    rw [mem_firstEntrySet_iff] at hx ⊢
    exact ⟨fun i hi ↦ hx.1 i (by omega), mem_univ _⟩
  rw [← iInter_firstEntrySet_univ]
  exact tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_firstEntrySet hT hA MeasurableSet.univ n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩

/-- *Telescoped Kac identity.* For a measure-preserving map and a measurable set {lean}`A`,
$`\mu(\operatorname{univ}) = \sum_{k < n} \mu(A \cap \{k < \operatorname{positiveReturnTime}(T, A)\}) + \mu(\operatorname{firstEntrySet}(T, A, \operatorname{univ}, n))`.
-/
theorem measure_univ_eq_sum_add_firstEntrySet (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (n : ℕ) :
    μ univ = ∑ k ∈ Finset.range n, μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A) +
      μ (firstEntrySet T A univ n) := by
  simpa only [preimage_firstEntrySet_univ_inter] using
    measure_eq_sum_preimage_firstEntrySet_inter_add hT hA MeasurableSet.univ n

/-- *Kac's identity for noninvertible maps.* For a measure-preserving map {lean}`T` of a finite
measure space and a measurable set {lean}`A`, the extended integral of the return time over
{lean}`A` is the measure of the set of points whose forward orbit meets {lean}`A`. -/
theorem lintegral_positiveReturnTime_eq_measure_iUnion_preimage [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = μ (⋃ n, T^[n] ⁻¹' A) := by
  have hsum := (ENNReal.tendsto_nat_tsum
    fun k ↦ μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A)).add
      (tendsto_measure_firstEntrySet_univ (μ := μ) hT.measurable hA)
  have hU : MeasurableSet (⋃ n, T^[n] ⁻¹' A) :=
    MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have h := tendsto_nhds_unique (tendsto_const_nhds.congr
    (measure_univ_eq_sum_add_firstEntrySet hT hA)) hsum
  rw [← measure_add_measure_compl hU] at h
  rw [lintegral_positiveReturnTime_eq_tsum hT.measurable hA]
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 h.symm

/-- *Level decomposition.* For a measure-preserving map {lean}`T` of a finite measure space and a
measurable set {lean}`A` whose forward saturation has full measure, every measurable {lean}`E`
satisfies
$`\mu(E) = \sum_{k} \mu(\{x \mid k < \operatorname{positiveReturnTime}(T, A, x)\} \cap A \cap (T^{k})^{-1}(E))`.
-/
theorem measure_eq_tsum_lt_positiveReturnTime_inter_preimage [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ)
    {E : Set X} (hE : MeasurableSet E) :
    μ E = ∑' k : ℕ, μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E) := by
  set f : ℕ → ℝ≥0∞ := fun k ↦ μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)
  have hEA : MeasurableSet (E \ A) := hE.diff hA
  -- the remainders avoid `A` before time `n`, so they shrink to a null set
  have hU : MeasurableSet (⋃ n, T^[n] ⁻¹' A) :=
    MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have hlim := tendsto_measure_firstEntrySet_univ (μ := μ) hT.measurable hA
  rw [measure_compl hU (measure_ne_top _ _), hsat, tsub_self] at hlim
  have hrem : Tendsto (fun n ↦ μ (firstEntrySet T A (E \ A) n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun n ↦ measure_mono fun x hx ↦ by
        rw [mem_firstEntrySet_iff] at hx ⊢
        exact ⟨hx.1, mem_univ _⟩
  -- telescoping `μ (E \ A)` along the splitting by `A`
  have htel (n : ℕ) : μ (E \ A) = ∑ k ∈ Finset.range n, f (k + 1) +
      μ (firstEntrySet T A (E \ A) n) := by
    simpa only [preimage_firstEntrySet_sdiff_inter] using
      measure_eq_sum_preimage_firstEntrySet_inter_add hT hA hEA n
  have hsum := (ENNReal.tendsto_nat_tsum fun k ↦ f (k + 1)).add hrem
  rw [add_zero] at hsum
  have hdiff : μ (E \ A) = ∑' k, f (k + 1) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr htel) hsum
  have hf0 : f 0 = μ (E ∩ A) := by
    simp only [f, Nat.cast_zero, Function.iterate_zero, preimage_id_eq, id_eq]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦
      ⟨⟨(zero_lt_one.trans_le (one_le_positiveReturnTime T A x)), h.2⟩, h.1⟩⟩
  rw [← measure_inter_add_sdiff E hA, hdiff, ← hf0]
  exact (tsum_eq_zero_add' CompleteLattice.summable).symm

/-- *Kac's formula for noninvertible maps.* For an ergodic map {lean}`T` of a finite measure space
and a measurable set {lean}`A` with {lean}`μ A ≠ 0`, the extended integral of the return time over
{lean}`A` is {lean}`μ univ`. -/
theorem lintegral_positiveReturnTime_eq_measure_univ [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = μ univ := by
  rw [lintegral_positiveReturnTime_eq_measure_iUnion_preimage hT.toMeasurePreserving hA,
    hT.measure_iUnion_preimage_iterate_eq_measure_univ hA hμA]

/-- *Kac's formula for noninvertible maps.* For an ergodic map {lean}`T` of a probability space and
a measurable set {lean}`A` with {lean}`μ A ≠ 0`, {lean}`∫⁻ x in A, positiveReturnTime T A x ∂μ = 1`.
-/
theorem lintegral_positiveReturnTime_eq_one [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = 1 := by
  rw [lintegral_positiveReturnTime_eq_measure_univ hT hA hμA, measure_univ]

/-- *Kac's lemma for noninvertible maps.* Let {lean}`T` be an ergodic map of a probability space,
not necessarily invertible, and {lean}`A` a measurable set of positive measure. Then the positive
return time to {lean}`A` is finite almost everywhere on {lean}`A`, its value is integrable on
{lean}`A`, and its integral over {lean}`A` is $`1`. -/
theorem kac_return_time_integral [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : 0 < μ A) :
    (∀ᵐ x ∂μ.restrict A, positiveReturnTime T A x ≠ ⊤) ∧
      Integrable (fun x ↦ ((positiveReturnTime T A x).toNat : ℝ)) (μ.restrict A) ∧
        ∫ x in A, ((positiveReturnTime T A x).toNat : ℝ) ∂μ = 1 := by
  have hint := lintegral_positiveReturnTime_eq_one hT hA hμA.ne'
  have hm : Measurable fun x ↦ (positiveReturnTime T A x : ℝ≥0∞) :=
    (measurable_of_countable _).comp (measurable_positiveReturnTime hT.measurable hA)
  have hfin : ∀ᵐ x ∂μ.restrict A, (positiveReturnTime T A x : ℝ≥0∞) < ∞ :=
    ae_lt_top hm (by simp [hint])
  simp_rw [← ENat.toReal_toENNReal]
  refine ⟨hfin.mono fun x hx ↦ by simpa using hx.ne, integrable_toReal_of_lintegral_ne_top
    hm.aemeasurable (by simp [hint]), ?_⟩
  rw [integral_toReal hm.aemeasurable hfin, hint, ENNReal.toReal_one]

end TauCeti
