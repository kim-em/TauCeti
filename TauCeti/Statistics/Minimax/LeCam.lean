/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import TauCeti.InformationTheory.KullbackLeibler.BretagnolleHuber
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.TotalVariation
import TauCeti.Statistics.Minimax.ReductionToTesting
import scripts.DocRoles

set_option doc.verso true

/-!
# Le Cam's two-point method

Let $`(Y, d)` be a pseudometric space, $`\theta_0 \theta_1 : Y` two parameters with
$`2 s \le d \theta_0 \theta_1`, and $`P(0)`, $`P(1)` the corresponding observation laws on $`X`. An
estimator is a Markov kernel $`\kappa : \operatorname{Kernel}(X, Y)`. Writing
$`e(j) = (\kappa \circ_m P(j))(\{y \mid s \le d(y, \theta(j))\})` for the probability that the
estimate misses $`\theta j` by at least $`s`, Le Cam's two-point method bounds the larger of the two
errors from below by the overlap of the two laws:
$$`\max(e(0), e(1)) \ge \frac{1 - \operatorname{tvDist}(P(0), P(1)) / 2}{2}.`
The open ball of radius $`s` around $`\theta_0` lies in the event
$`\{y \mid s \le d(y, \theta_1)\}`, so $`e(0) + e(1)` is at least one minus the difference of the
masses of a single event under $`\kappa \circ_m P(0)` and $`\kappa \circ_m P(1)`; that difference is
at most half their total variation, and the kernel does not increase total variation. The events
need not be measurable: their measurable hulls take their place.

## Main results

* {forward}`TauCeti.one_sub_tvDist_div_two_le_measureReal_add_measureReal`: $`e(0) + e(1)` is at
  least $`1 - \operatorname{tvDist}(P(0), P(1)) / 2`.
* {forward}`TauCeti.max_measure_ge_of_tvDist`: Le Cam's two-point bound in total variation.
* {forward}`TauCeti.max_measure_ge_of_klDiv`: its Kullback–Leibler form, through the
  Bretagnolle–Huber and Pinsker inequalities: if $`\operatorname{klDiv}(P(0), P(1)) \le \alpha` with
  $`0 \le \alpha`, then
  $`\max (e 0) (e 1) \ge \max (\exp (-\alpha) / 4) ((1 - \sqrt{\alpha / 2}) / 2)`.
* {forward}`TauCeti.minimaxRisk_ge_of_tvDist`: for a data generating kernel
  $`P : \operatorname{Kernel}(\Theta, X)`, a map $`g : \Theta \to Y` with
  $`2 s \le d(g(\theta_0), g(\theta_1))` and $`0 \le s`, Mathlib's
  {name}`ProbabilityTheory.minimaxRisk` under the squared distance loss is at least
  $`s^2(1 - \operatorname{tvDist}(P(\theta_0), P(\theta_1)) / 2) / 2`.
* {forward}`TauCeti.minimaxRisk_ge_of_klDiv`: its Kullback–Leibler form: if
  $`\operatorname{klDiv}(P(\theta_0), P(\theta_1)) \le \alpha` with $`0 \le \alpha`, then
  {name}`ProbabilityTheory.minimaxRisk` is at least
  $`s^2 \max (\exp (-\alpha) / 4) ((1 - \sqrt{\alpha / 2}) / 2)`.

## References

* A. B. Tsybakov, _Introduction to Nonparametric Estimation_, Springer (2009), Theorem 2.2,
  p. 90.
* M. J. Wainwright, _High-Dimensional Statistics_, Cambridge University Press (2019), (15.13),
  p. 491.
* R. J. Samworth and R. D. Shah, _Modern Statistical Methods_, Lemma 8.4, p. 225.

The total variation form is adapted from B. Braams, lean-CKSD
({url}`https://github.com/bjbraams/lean-CKSD`), the file CKSD/Nonparametric/LowerBounds/Testing.lean
(the source's two-point lower bound lemma on the maximum of the two errors, for a measurable
deterministic estimator into a Borel metric space), here for Markov kernels and without
measurability of the events.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace TauCeti

variable {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- *Le Cam's two-point inequality for the sum of the errors.* If
$`2 s \le \operatorname{dist} \theta_0 \theta_1`, then for probability measures {lean}`μ`, {lean}`ν`
and every estimator {lean}`κ`, the probabilities that the estimate misses {lean}`θ₀` under {lean}`μ`
and {lean}`θ₁` under {lean}`ν` by at least {lean}`s` sum to at least {lean}`1 - tvDist μ ν / 2`. -/
theorem one_sub_tvDist_div_two_le_measureReal_add_measureReal (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (θ₀ θ₁ : Y) {s : ℝ}
    (hs : 2 * s ≤ dist θ₀ θ₁) (κ : Kernel X Y) [IsMarkovKernel κ] :
    1 - tvDist μ ν / 2 ≤
      (κ ∘ₘ μ).real {y | s ≤ dist y θ₀} + (κ ∘ₘ ν).real {y | s ≤ dist y θ₁} := by
  set T := toMeasurable (κ ∘ₘ μ) {y | s ≤ dist y θ₀}
  -- outside the measurable hull `T` of the first event, the estimate is within `s` of `θ₀`,
  -- hence at distance at least `s` from `θ₁`
  have hsub : Tᶜ ⊆ {y | s ≤ dist y θ₁} := fun y hy ↦ by
    have hy₀ : dist y θ₀ < s := by
      by_contra h
      exact hy (subset_toMeasurable _ _ (not_lt.1 h))
    have := dist_triangle_left θ₀ θ₁ y
    simp only [mem_ofPred_eq]
    linarith
  have hT : (κ ∘ₘ μ).real {y | s ≤ dist y θ₀} = 1 - (κ ∘ₘ μ).real Tᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _), sub_sub_cancel,
      measureReal_def, measureReal_def, measure_toMeasurable]
  have htv := abs_measureReal_sub_le_tvDist_div_two (μ := κ ∘ₘ μ) (ν := κ ∘ₘ ν) (by simp) Tᶜ
  linarith [Measure.tvDist_comp_le κ μ ν, measureReal_mono (μ := κ ∘ₘ ν) hsub,
    le_abs_self ((κ ∘ₘ μ).real Tᶜ - (κ ∘ₘ ν).real Tᶜ)]

/-- *Le Cam's two-point bound in total variation.* If
$`2 s \le \operatorname{dist} (\theta 0) (\theta 1)`, every estimator {lean}`κ` misses one of the
two parameters by at least {lean}`s` with probability at least
{lean}`(1 - tvDist (P 0) (P 1) / 2) / 2` under the corresponding law. -/
theorem max_measure_ge_of_tvDist (P : Fin 2 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (θ : Fin 2 → Y) {s : ℝ} (hs : 2 * s ≤ dist (θ 0) (θ 1)) (κ : Kernel X Y)
    [IsMarkovKernel κ] :
    (1 - tvDist (P 0) (P 1) / 2) / 2 ≤
      max ((κ ∘ₘ P 0).real {y | s ≤ dist y (θ 0)}) ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)}) := by
  have := one_sub_tvDist_div_two_le_measureReal_add_measureReal (P 0) (P 1) (θ 0) (θ 1) hs κ
  linarith [le_max_left ((κ ∘ₘ P 0).real {y | s ≤ dist y (θ 0)})
    ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)}), le_max_right ((κ ∘ₘ P 0).real
    {y | s ≤ dist y (θ 0)}) ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)})]

/-- *Le Cam's two-point bound in Kullback–Leibler form.* If
$`2 s \le \operatorname{dist} (\theta 0) (\theta 1)` and
$`\operatorname{klDiv}(P(0), P(1)) \le \alpha` with $`0 \le \alpha`, every estimator {lean}`κ`
misses one of the two parameters by at least {lean}`s` with probability at least
$`\max (\exp (-\alpha) / 4) ((1 - \sqrt{\alpha / 2}) / 2)`. -/
theorem max_measure_ge_of_klDiv (P : Fin 2 → Measure X) [∀ i, IsProbabilityMeasure (P i)]
    (θ : Fin 2 → Y) {s α : ℝ} (hs : 2 * s ≤ dist (θ 0) (θ 1)) (hα0 : 0 ≤ α)
    (hα : klDiv (P 0) (P 1) ≤ ENNReal.ofReal α) (κ : Kernel X Y) [IsMarkovKernel κ] :
    max (Real.exp (-α) / 4) ((1 - √(α / 2)) / 2) ≤
      max ((κ ∘ₘ P 0).real {y | s ≤ dist y (θ 0)}) ((κ ∘ₘ P 1).real {y | s ≤ dist y (θ 1)}) := by
  refine le_trans ?_ (max_measure_ge_of_tvDist P θ hs κ)
  have h := max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two hα0 hα
  rw [max_le_iff] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- *Le Cam's bound for the minimax risk.* For a data generating kernel {lean}`P : Kernel Θ X` and a
map $`g : \Theta \to Y` with $`2 s \le \operatorname{dist}(g(\theta_0), g(\theta_1))` and
$`0 \le s`, Mathlib's minimax risk under the squared distance loss is at least
$`s^2(1 - \operatorname{tvDist}(P(\theta_0), P(\theta_1)) / 2) / 2`. -/
theorem minimaxRisk_ge_of_tvDist [OpensMeasurableSpace Y] {Θ : Type*} [MeasurableSpace Θ]
    (P : Kernel Θ X) [IsMarkovKernel P] (g : Θ → Y) (θ₀ θ₁ : Θ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : 2 * s ≤ dist (g θ₀) (g θ₁)) :
    ENNReal.ofReal (s ^ 2 * (1 - tvDist (P θ₀) (P θ₁) / 2) / 2) ≤
      minimaxRisk (fun θ y ↦ ENNReal.ofReal (dist y (g θ) ^ 2)) P := by
  rw [mul_div_assoc]
  refine ofReal_sq_mul_le_minimaxRisk P g hs0 fun κ _ ↦ ?_
  have h := one_sub_tvDist_div_two_le_measureReal_add_measureReal (P θ₀) (P θ₁) (g θ₀) (g θ₁) hs κ
  -- one of the two errors is at least half their sum
  rcases le_total ((κ ∘ₘ P θ₁).real {y | s ≤ dist y (g θ₁)})
    ((κ ∘ₘ P θ₀).real {y | s ≤ dist y (g θ₀)}) with hle | hle
  · exact ⟨θ₀, by linarith⟩
  · exact ⟨θ₁, by linarith⟩

/-- *Le Cam's bound for the minimax risk in Kullback–Leibler form.* For a data generating kernel
{lean}`P : Kernel Θ X` and a map $`g : \Theta \to Y` with
$`2 s \le \operatorname{dist}(g(\theta_0), g(\theta_1))` and $`0 \le s`, if
$`\operatorname{klDiv}(P(\theta_0), P(\theta_1)) \le \alpha` with $`0 \le \alpha`, then Mathlib's
minimax risk under the squared distance loss is at least
$`s^2 \max (\exp (-\alpha) / 4) ((1 - \sqrt{\alpha / 2}) / 2)`. -/
theorem minimaxRisk_ge_of_klDiv [OpensMeasurableSpace Y] {Θ : Type*} [MeasurableSpace Θ]
    (P : Kernel Θ X) [IsMarkovKernel P] (g : Θ → Y) (θ₀ θ₁ : Θ) {s α : ℝ} (hs0 : 0 ≤ s)
    (hs : 2 * s ≤ dist (g θ₀) (g θ₁)) (hα0 : 0 ≤ α)
    (hα : klDiv (P θ₀) (P θ₁) ≤ ENNReal.ofReal α) :
    ENNReal.ofReal (s ^ 2 * max (Real.exp (-α) / 4) ((1 - √(α / 2)) / 2)) ≤
      minimaxRisk (fun θ y ↦ ENNReal.ofReal (dist y (g θ) ^ 2)) P := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (minimaxRisk_ge_of_tvDist P g θ₀ θ₁ hs0 hs)
  have h := max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two hα0 hα
  rw [mul_div_assoc]
  gcongr
  rw [max_le_iff] at h ⊢
  constructor <;> linarith [h.1, h.2]

end TauCeti
