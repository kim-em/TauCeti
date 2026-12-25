/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.FixedPoint
public import TauCeti.Probability.GaltonWatson.Process
import TauCeti.Probability.MarkovChain.Reachability
import scripts.DocRoles

set_option doc.verso true

/-!
# The extinction probability of a Galton–Watson process

Let $`\nu` be an offspring law, a probability measure on $`\mathbb{N}`, with generating function
{forward_lean (ns := TauCeti.Probability)}`f = pgf id ν` and mean $`m` =
{forward_lean (ns := MeasureTheory.Measure)}`ν.offspringMean` in $`[0, \infty]`. The extinction
probability {forward}`MeasureTheory.Measure.extinctionProb` of $`\nu` is the probability that the
Galton–Watson chain started from one individual reaches $`0`, computed under its path law on
$`\mathbb{N} \to \mathbb{N}`.

Since $`0` is absorbing, almost every path that has reached $`0` stays there
({name}`ProbabilityTheory.Kernel.ae_markovChainLaw_eq_of_le` with
{name}`MeasureTheory.Measure.gwKernel_zero`), so up to null sets the events $`\{Z_n = 0\}` of
extinction by generation $`n` increase, and their union is the event of extinction. They have
probability $`f^n 0`, so the extinction probability is the limit of the iterates $`f^n 0`, and by
the fixed-point analysis of $`f` it is the least fixed point of $`f` in $`[0, 1]`; it is $`1`
exactly when $`m \le 1` and $`\nu` is not the point mass at $`1`. Started from $`j` individuals, the
chain dies out with probability $`q^j`, where $`q` is the extinction probability.

## Main definitions

* {forward}`MeasureTheory.Measure.extinctionProb` of $`\nu`: the extinction probability of the
  Galton–Watson process with offspring law $`\nu`.

## Main results

* {forward}`MeasureTheory.Measure.measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero`: the
  chain started from $`j` individuals dies out with probability $`q^j`.
* {forward}`MeasureTheory.Measure.extinctionProb_eq_iSup`: $`q` is the supremum of the iterates
  $`f^n 0`.
* {forward}`MeasureTheory.Measure.isLeast_extinctionProb`: $`q` is the least fixed point of $`f` in
  $`[0, 1]`; in particular $`0 \le q \le 1` and $`f(q) = q`
  ({forward (full := MeasureTheory.Measure.extinctionProb_nonneg)}`extinctionProb_nonneg`,
  {forward (full := MeasureTheory.Measure.extinctionProb_le_one)}`extinctionProb_le_one`,
  {forward (full := MeasureTheory.Measure.pgf_extinctionProb)}`pgf_extinctionProb`).
* {forward}`MeasureTheory.Measure.extinctionProb_eq_one_iff`: $`q = 1` if and only if $`m \le 1` and
  $`\nu(\{1\}) \ne 1`.
* {forward}`TauCeti.Probability.tendsto_iterate_pgf_zero_nhdsLT_one`: if $`0 < m \le 1` and $`\nu`
  is not the point mass at $`1`, the iterates $`f^n 0` tend to $`1` from below.
* {forward}`MeasureTheory.Measure.IsGaltonWatson.measureReal_eq_zero`,
  {forward}`MeasureTheory.Measure.IsGaltonWatson.measure_pos`,
  {forward}`MeasureTheory.Measure.IsGaltonWatson.measureReal_pos`: for a Galton–Watson process $`Z`,
  $`P(Z n = 0) = f^n 0` and $`P(Z n > 0) = 1 - f^n 0`.
* {forward}`MeasureTheory.Measure.IsGaltonWatson.measureReal_pos_pos`: if $`m \ne 0`, then
  $`P(Z_n > 0) > 0` for every $`n`.
* {forward}`MeasureTheory.Measure.IsGaltonWatson.measureReal_exists_eq_zero`:
  $`P(\exists n, Z_n = 0) = q`.

## References

* R. Lyons and Y. Peres, _Probability on Trees and Networks_, Cambridge University Press (2016),
  Section 5.1, Corollary 5.3 and Proposition 5.4.
* R. Durrett, _Probability: Theory and Examples_, fifth edition, Cambridge University Press
  (2019), Section 4.3.4, Theorems 4.3.10 to 4.3.12 and Exercise 4.3.12.
-/

public section

noncomputable section

open Filter Set ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- After {lean}`n` generations, the descendants of {lean}`j` individuals have died out with
probability $`(f^n 0)^j`, where $`f` is the offspring generating function. -/
theorem gwKernel_pow_apply_real_singleton_zero (n j : ℕ) :
    ((ν.gwKernel ^ n) j).real {0} = (pgf id ν)^[n] 0 ^ j := by
  rw [← pgf_zero, pgf_gwKernel_pow_apply n j (by simp)]

/-- For a Galton–Watson chain with an arbitrary initial measure, the measures of the events of
extinction by generation $`n` converge to the measure of the event of extinction. -/
theorem tendsto_markovChainLaw_gwKernel_setOf_eq_zero (ρ : Measure ℕ) :
    Tendsto (fun n => markovChainLaw ρ ν.gwKernel {x | x n = 0}) atTop
      (𝓝 (markovChainLaw ρ ν.gwKernel {x | ∃ n, x n = 0})) :=
  Kernel.tendsto_markovChainLaw_setOf_eq_of_absorbing gwKernel_zero ρ

/-- The *extinction probability* of the Galton–Watson process with offspring law {lean}`ν`: the
probability that the chain with kernel {lean}`ν.gwKernel` started from one individual reaches $`0`.
-/
def extinctionProb (ν : Measure ℕ) [IsProbabilityMeasure ν] : ℝ :=
  (markovChainLaw (dirac 1) ν.gwKernel).real {x | ∃ n, x n = 0}

/-- The extinction probability is the probability that the chain started at $`1` reaches $`0`. -/
theorem extinctionProb_def :
    ν.extinctionProb = (markovChainLaw (dirac 1) ν.gwKernel).real {x | ∃ n, x n = 0} :=
  (rfl)

/-- The probability that the chain started from {lean}`j` individuals has died out by generation
{lean}`n` is $`(f^n 0)^j`. -/
theorem measureReal_markovChainLaw_dirac_gwKernel_eq_zero (n j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | x n = 0} = (pgf id ν)^[n] 0 ^ j := by
  rw [measureReal_def, markovChainLaw_setOf_apply_eq_comp, dirac_bind (Kernel.measurable _),
    ← measureReal_def, gwKernel_pow_apply_real_singleton_zero]

/-- The chain started from {lean}`j` individuals dies out with probability
{forward_lean}`(⨆ n, f^[n] 0) ^ j`. -/
private theorem measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero_eq_iSup (j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | ∃ n, x n = 0} =
      (⨆ n, (pgf id ν)^[n] 0) ^ j := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_markovChainLaw_gwKernel_setOf_eq_zero (ν := ν) (dirac j))
  refine tendsto_nhds_unique h ?_
  simp only [Function.comp_def, ← measureReal_def,
    measureReal_markovChainLaw_dirac_gwKernel_eq_zero]
  exact (tendsto_iterate_pgf_zero ν).pow j

/-- The extinction probability $`q` is the supremum of the probabilities $`f^n 0` of extinction by
generation $`n`. -/
theorem extinctionProb_eq_iSup : ν.extinctionProb = ⨆ n, (pgf id ν)^[n] 0 := by
  rw [extinctionProb_def, measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero_eq_iSup,
    pow_one]

/-- The chain started from {lean}`j` individuals dies out with probability $`q^j`, where $`q` is the
extinction probability. -/
theorem measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero (j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel).real {x | ∃ n, x n = 0} = ν.extinctionProb ^ j := by
  rw [measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero_eq_iSup, extinctionProb_eq_iSup]

/-- The extinction probability is the least fixed point of the offspring generating function in
$`[0, 1]`. -/
theorem isLeast_extinctionProb :
    IsLeast {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ pgf id ν s = s} ν.extinctionProb := by
  rw [extinctionProb_eq_iSup]
  exact isLeast_iSup_iterate_pgf_zero ν

/-- The extinction probability is nonnegative. -/
theorem extinctionProb_nonneg : 0 ≤ ν.extinctionProb :=
  isLeast_extinctionProb.1.1

/-- The extinction probability is at most $`1`. -/
theorem extinctionProb_le_one : ν.extinctionProb ≤ 1 :=
  isLeast_extinctionProb.1.2.1

/-- The extinction probability is a fixed point of the offspring generating function. -/
@[simp]
theorem pgf_extinctionProb : pgf id ν ν.extinctionProb = ν.extinctionProb :=
  isLeast_extinctionProb.1.2.2

/-- *Criterion for extinction.* The extinction probability is $`1` if and only if the mean offspring
number $`m` is at most $`1` and {lean}`ν` is not the point mass at $`1`. An offspring law of
infinite mean has $`m > 1`. -/
theorem extinctionProb_eq_one_iff : ν.extinctionProb = 1 ↔ ν.offspringMean ≤ 1 ∧ ν {1} ≠ 1 := by
  rw [← isLeast_pgf_eq_self_one_iff]
  exact ⟨fun h => h ▸ isLeast_extinctionProb, fun h => isLeast_extinctionProb.unique h⟩

/-- If a critical or subcritical offspring law has nonzero mean and is not the point mass at $`1`,
the iterates of its generating function at zero tend to $`1` from below. -/
theorem _root_.TauCeti.Probability.tendsto_iterate_pgf_zero_nhdsLT_one
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≤ 1) (h1 : ν {1} ≠ 1) :
    Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝[<] 1) := by
  have hext : ν.extinctionProb = 1 := Measure.extinctionProb_eq_one_iff.2 ⟨hm, h1⟩
  have hs_top : Tendsto (fun n ↦ (pgf id ν)^[n] 0) atTop (𝓝 1) := by
    have ht := tendsto_iterate_pgf_zero ν
    rwa [← Measure.extinctionProb_eq_iSup, hext] at ht
  exact tendsto_nhdsWithin_iff.2 ⟨hs_top,
    .of_forall fun n ↦ (iterate_pgf_zero_mem_Ico hm0 n).2⟩

/-- When every individual has exactly one child, the population never dies out. -/
@[simp]
theorem extinctionProb_dirac_one : (dirac 1 : Measure ℕ).extinctionProb = 0 :=
  isLeast_extinctionProb.unique ⟨⟨le_rfl, zero_le_one, by simp⟩,
    fun _ hs => hs.1⟩

/-- When every individual has no child, the population dies out after one generation. -/
@[simp]
theorem extinctionProb_dirac_zero : (dirac 0 : Measure ℕ).extinctionProb = 1 :=
  extinctionProb_eq_one_iff.2 ⟨by simp, by simp⟩

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- A Galton–Watson process has died out by generation {lean}`n` with probability $`f^n 0`. -/
theorem IsGaltonWatson.measureReal_eq_zero (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    μ.real {ω | Z n ω = 0} = (pgf id ν)^[n] 0 := by
  rw [isGaltonWatson_iff.1 h |>.measureReal_eq (p := fun x => x n = 0)
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const),
    measureReal_markovChainLaw_dirac_gwKernel_eq_zero, pow_one]

/-- A Galton–Watson process with offspring generating function $`f` survives to generation {lean}`n`
with probability $`1 - f^n 0`. -/
theorem IsGaltonWatson.measure_pos (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    μ {ω | 0 < Z n ω} = ENNReal.ofReal (1 - (pgf id ν)^[n] 0) := by
  have := h.isProbabilityMeasure
  have hnull : NullMeasurableSet {ω | Z n ω = 0} μ :=
    (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  have hcompl : {ω | 0 < Z n ω} = {ω | Z n ω = 0}ᶜ := by
    ext ω
    simp [Nat.pos_iff_ne_zero]
  rw [hcompl, prob_compl_eq_one_sub₀ hnull, ← ofReal_measureReal, h.measureReal_eq_zero,
    ENNReal.ofReal_sub _ (iterate_pgf_zero_mem_Icc ν n).1, ENNReal.ofReal_one]

/-- A Galton–Watson process with offspring generating function $`f` survives to generation {lean}`n`
with real-valued probability $`1 - f^n 0`. -/
theorem IsGaltonWatson.measureReal_pos (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} = 1 - (pgf id ν)^[n] 0 := by
  rw [measureReal_def, h.measure_pos,
    ENNReal.toReal_ofReal (sub_nonneg.2 (iterate_pgf_zero_mem_Icc ν n).2)]

/-- If the offspring mean is not zero, then for each generation {lean}`n`, a
Bienaymé–Galton–Watson process survives to generation {lean}`n` with positive probability:
$`0 < P(Z_n > 0)`. -/
theorem IsGaltonWatson.measureReal_pos_pos (h : IsGaltonWatson ν Z μ)
    (hm : ν.offspringMean ≠ 0) (n : ℕ) : 0 < μ.real {ω | 0 < Z n ω} := by
  rw [h.measureReal_pos]
  exact one_sub_iterate_pgf_zero_pos hm n

/-- A Galton–Watson process dies out with probability {lean}`ν.extinctionProb`. -/
theorem IsGaltonWatson.measureReal_exists_eq_zero (h : IsGaltonWatson ν Z μ) :
    μ.real {ω | ∃ n, Z n ω = 0} = ν.extinctionProb := by
  have measurableSet_exists_apply_eq_zero : MeasurableSet {x : ℕ → ℕ | ∃ n, x n = 0} := by
    rw [ofPred_exists]
    exact .iUnion fun n => measurableSet_eq_fun (measurable_pi_apply n) measurable_const
  rw [isGaltonWatson_iff.1 h |>.measureReal_eq (p := fun x => ∃ n, x n = 0)
    measurableSet_exists_apply_eq_zero, extinctionProb_def]

/-- The probabilities that a Galton–Watson process has died out by generation $`n` converge to its
extinction probability. -/
theorem IsGaltonWatson.tendsto_measureReal_eq_zero (h : IsGaltonWatson ν Z μ) :
    Tendsto (fun n => μ.real {ω | Z n ω = 0}) atTop (𝓝 ν.extinctionProb) := by
  simp only [h.measureReal_eq_zero, extinctionProb_eq_iSup]
  exact tendsto_iterate_pgf_zero ν

end Process

end MeasureTheory.Measure
