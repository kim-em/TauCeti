/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.MeasureTheory.Measure.Weighted
public import Mathlib.Probability.Distributions.Uniform
import scripts.DocRoles

set_option doc.verso true

/-!
# One step of the spine of Kesten's tree

For an offspring law $`\nu` on $`\mathbb{N}` with mean $`m`,
{forward_lean (ns := MeasureTheory.Measure)}`spineStepLaw ν` is the law of a pair $`(k, j)`: $`k` is
the number of children of a spine vertex of Kesten's tree (the size-biased Bienaymé–Galton–Watson
tree), and $`j \in \{1, \ldots, k\}` is the position of the next spine vertex among these children.
Its mass at $`(k, j)` is $`\nu(\{k\}) / m` when $`1 \le j \le k`, and zero otherwise; it is the zero
measure when $`m = 0` or $`m = \infty`.

The first marginal is the size-biased law
{forward_lean (ns := MeasureTheory.Measure)}`MeasureTheory.Measure.weighted (ν : MeasureTheory.Measure ℕ) (fun k ↦ (k : NNReal))`,
with mass $`k \, \nu(\{k\}) / m` at $`k`. When $`m` is finite and $`\nu(\{k\}) \ne 0`, the
conditional law of $`j` given $`k` is uniform on $`\{1, \ldots, k\}`; at $`k = 0` both sides are
zero.

## Main declarations

* {forward}`MeasureTheory.Measure.spineStepLaw`: the joint law of the number of children of a spine
  vertex and the position of the next spine vertex.
* {forward}`MeasureTheory.Measure.spineStepLaw_singleton`: its mass at a pair.
* {forward}`MeasureTheory.Measure.map_fst_spineStepLaw`: the first marginal is the size-biased law,
  for every measure $`\nu` on $`\mathbb{N}` (both sides vanish at zero or infinite mean).
* {forward}`MeasureTheory.Measure.isZeroOrProbabilityMeasure_spineStepLaw`: the joint law is always
  either zero or a probability measure.
* {forward}`MeasureTheory.Measure.spineStepLaw_singleton_eq_weighted_mul_uniformOfFinset`: the mass
  at $`(k, j)` is the size-biased mass at $`k` times the uniform mass of $`j` on
  $`\{1, \ldots, k\}`.
* {forward}`MeasureTheory.Measure.map_snd_cond_spineStepLaw`: when $`m` is finite and
  $`\nu(\{k\}) \ne 0`, the conditional law of the position given $`k` is uniform on
  $`\{1, \ldots, k\}`; at $`k = 0` both sides are zero.
* {forward}`MeasureTheory.Measure.isProbabilityMeasure_spineStepLaw_iff`:
  {forward_lean (ns := MeasureTheory.Measure)}`spineStepLaw ν` is a probability measure exactly when
  $`0 < m < \infty`.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé-Galton-Watson trees and their local
  limits*, arXiv:1506.05571v3, Definition 2.10, p. 11.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), §5, construction (T1), p. 13, and Remark 5.7,
  p. 16.
* I. Kortchemski, _random-trees-lean_ v1.0.1, module BGW.Spine.SizeBias, theorems about the first
  marginal and the source's conditional-law theorem: an earlier formalization of this law as a PMF
  on the valid pairs; the proof of
  {forward (full := MeasureTheory.Measure.map_snd_cond_spineStepLaw)}`map_snd_cond_spineStepLaw`
  follows that of the source's conditional-law theorem.
* R. Lyons, Y. Peres, _Probability on Trees and Networks_, corrected and updated paperback
  edition, version of 19 August 2026, §12.1, p. 415.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- One step of the spine of Kesten's tree: the number $`k` of children of a spine vertex and the
position $`1 \le j \le k` of the next spine vertex, with mass
{forward_lean}`ν {k} / offspringMean ν` at each such pair. It is the zero measure when the offspring
mean is $`0` or $`\infty`. -/
def spineStepLaw (ν : Measure ℕ) : Measure (ℕ × ℕ) :=
  Measure.sum fun p : ℕ × ℕ ↦
    (if 1 ≤ p.2 ∧ p.2 ≤ p.1 then ν {p.1} / offspringMean ν else 0) • Measure.dirac p

/-- The defining sum-of-Dirac-masses formula for {name}`spineStepLaw`. -/
theorem spineStepLaw_def (ν : Measure ℕ) :
    spineStepLaw ν = Measure.sum fun p : ℕ × ℕ ↦
      (if 1 ≤ p.2 ∧ p.2 ≤ p.1 then ν {p.1} / offspringMean ν else 0) • Measure.dirac p :=
  (rfl)

/-- The mass of {lean}`spineStepLaw ν` at $`(k, j)` is $`\nu(\{k\}) / m` if $`1 \le j \le k`, and
zero otherwise. -/
@[simp]
theorem spineStepLaw_singleton (ν : Measure ℕ) (k j : ℕ) :
    spineStepLaw ν {(k, j)} = if 1 ≤ j ∧ j ≤ k then ν {k} / offspringMean ν else 0 := by
  rw [spineStepLaw_def, Measure.sum_smul_dirac_singleton]

/-- The mass of the first marginal at {lean}`k` is $`k \, \nu(\{k\}) / m`, including the totalized
cases. -/
@[simp]
theorem map_fst_spineStepLaw_singleton (ν : Measure ℕ) (k : ℕ) :
    (spineStepLaw ν).map Prod.fst {k} = k * ν {k} / offspringMean ν := by
  classical
  rw [Measure.map_apply measurable_fst (measurableSet_singleton k),
    measure_preimage_fst_singleton_eq_tsum]
  simp only [spineStepLaw_singleton]
  simpa [Set.indicator_apply, Finset.mem_Icc, Nat.card_Icc, nsmul_eq_mul, mul_div_assoc] using
    (sum_eq_tsum_indicator (fun _ : ℕ ↦ ν {k} / offspringMean ν) (Finset.Icc 1 k)).symm

/-- The first marginal of {lean}`spineStepLaw ν` is the size-biased law
{lean}`ν.weighted (fun k ↦ k)`. No probability or nonzero, finite-mean hypothesis is needed: at mean
zero or infinity both sides are zero. -/
theorem map_fst_spineStepLaw (ν : Measure ℕ) :
    (spineStepLaw ν).map Prod.fst = ν.weighted fun k ↦ (k : ℝ≥0) := by
  apply Measure.ext_of_singleton
  intro k
  rw [map_fst_spineStepLaw_singleton, weighted_apply _ _ (measurableSet_singleton k),
    lintegral_singleton]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, div_eq_mul_inv, mul_comm]

/-- {lean}`spineStepLaw ν` is always either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_spineStepLaw (ν : Measure ℕ) :
    IsZeroOrProbabilityMeasure (spineStepLaw ν) := by
  rw [isZeroOrProbabilityMeasure_iff, ← Measure.fst_univ, Measure.fst, map_fst_spineStepLaw]
  exact IsZeroOrProbabilityMeasure.measure_univ

/-- The joint mass factors as the size-biased mass of {lean}`k` times the mass of {lean}`j` under
the uniform law on $`\{1, \ldots, k\}`. This identity also holds for zero or infinite mean and when
$`k = 0`. -/
theorem spineStepLaw_singleton_eq_weighted_mul_uniformOfFinset (ν : Measure ℕ) (k j : ℕ) :
    spineStepLaw ν {(k, j)} =
      (ν.weighted fun k ↦ (k : ℝ≥0)) {k} * Measure.uniformOfFinset (Finset.Icc 1 k) {j} := by
  classical
  rw [spineStepLaw_singleton, ← map_fst_spineStepLaw, map_fst_spineStepLaw_singleton,
    Measure.uniformOfFinset_apply_singleton]
  rcases k with _ | k
  · have hj : ¬(1 ≤ j ∧ j ≤ 0) := by omega
    rw [ite_eq_right hj]
    simp
  by_cases hj : 1 ≤ j ∧ j ≤ k + 1
  · rw [ite_eq_left hj, ite_eq_left (by simpa [Finset.mem_Icc] using hj)]
    simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hk0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
    have hktop : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp only [div_eq_mul_inv]
    rw [mul_comm ((k + 1 : ℕ) : ℝ≥0∞) (ν {k + 1}), mul_right_comm,
      ENNReal.mul_inv_cancel_right hk0 hktop]
  · rw [ite_eq_right hj, ite_eq_right (by simpa [Finset.mem_Icc] using hj), mul_zero]

/-- Given that the first coordinate is {lean}`k`, the position of the next spine vertex is uniform
on $`\{1, \ldots, k\}`. For $`k \ge 1`, {lean}`hm` and {lean}`hνk` make the mass of the conditioning
event nonzero; at $`k = 0` both sides are the zero measure. Infinite mean is excluded because
{lean}`spineStepLaw ν` is then the zero measure. -/
theorem map_snd_cond_spineStepLaw (ν : Measure ℕ) (hm : offspringMean ν ≠ ⊤)
    {k : ℕ} (hνk : ν {k} ≠ 0) :
    ((spineStepLaw ν)[|Prod.fst ⁻¹' {k}]).map Prod.snd =
      Measure.uniformOfFinset (Finset.Icc 1 k) := by
  classical
  have hpre : MeasurableSet (Prod.fst ⁻¹' {k} : Set (ℕ × ℕ)) :=
    (measurableSet_singleton k).preimage measurable_fst
  have hden : spineStepLaw ν (Prod.fst ⁻¹' {k}) = k * ν {k} / offspringMean ν := by
    rw [← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k),
      map_fst_spineStepLaw_singleton]
  rcases k with _ | k
  · rw [cond_eq_zero_of_meas_eq_zero (by simpa using hden),
      Finset.Icc_eq_empty (by omega)]
    refine Measure.ext_of_singleton fun j ↦ ?_
    simp [Measure.uniformOfFinset_apply_singleton]
  have hprod : ((k + 1 : ℕ) : ℝ≥0∞) * ν {k + 1} ≠ 0 :=
    mul_ne_zero (by simp) hνk
  have hden0 : (k + 1 : ℕ) * ν {k + 1} / offspringMean ν ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hprod, hm⟩
  have hdentop : (k + 1 : ℕ) * ν {k + 1} / offspringMean ν ≠ ⊤ := by
    rw [← hden]
    exact measure_ne_top _ _
  have hweighted : (ν.weighted fun n : ℕ ↦ (n : ℝ≥0)) {k + 1} =
      (k + 1 : ℕ) * ν {k + 1} / offspringMean ν := by
    rw [← map_fst_spineStepLaw, map_fst_spineStepLaw_singleton]
  apply Measure.ext_of_singleton
  intro j
  have hinter : Prod.fst ⁻¹' {k + 1} ∩ Prod.snd ⁻¹' {j} = {(k + 1, j)} := by
    rw [← Set.prod_eq, Set.singleton_prod_singleton]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j),
    ProbabilityTheory.cond_apply hpre, hinter, hden,
    spineStepLaw_singleton_eq_weighted_mul_uniformOfFinset, hweighted,
    ENNReal.inv_mul_cancel_left hden0 hdentop]

/-- The total mass is $`m / m`, without any assumption on {lean}`ν`. -/
@[simp low]
theorem spineStepLaw_univ (ν : Measure ℕ) :
    spineStepLaw ν Set.univ = offspringMean ν / offspringMean ν := by
  rw [← Measure.fst_univ, Measure.fst, map_fst_spineStepLaw,
    weighted_apply _ _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, div_eq_mul_inv, mul_comm]

/-- {lean}`spineStepLaw ν` is zero exactly at zero or infinite offspring mean. -/
theorem spineStepLaw_eq_zero_iff (ν : Measure ℕ) :
    spineStepLaw ν = 0 ↔ offspringMean ν = 0 ∨ offspringMean ν = ⊤ := by
  rw [← Measure.map_eq_zero_iff (μ := spineStepLaw ν) measurable_fst.aemeasurable,
    map_fst_spineStepLaw, weighted_eq_zero_iff]
  simp only [ENNReal.coe_natCast, ← offspringMean_def]

/-- {lean}`spineStepLaw ν` is a probability measure exactly when its offspring mean is positive and
finite. No probability-measure assumption on {lean}`ν` is needed. -/
theorem isProbabilityMeasure_spineStepLaw_iff (ν : Measure ℕ) :
    IsProbabilityMeasure (spineStepLaw ν) ↔ offspringMean ν ≠ 0 ∧ offspringMean ν ≠ ⊤ := by
  rw [← Measure.isProbabilityMeasure_map_iff (μ := spineStepLaw ν) measurable_fst.aemeasurable,
    map_fst_spineStepLaw, isProbabilityMeasure_weighted_iff]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, pos_iff_ne_zero]

end MeasureTheory.Measure
