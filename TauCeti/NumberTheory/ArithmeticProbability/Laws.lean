/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import TauCeti.NumberTheory.ArithmeticProbability.RepeatedFactors
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import scripts.DocRoles

set_option doc.verso true

/-!
# Laws of arithmetic observations and the passage from $`\omega` to $`\Omega`

For $`m : \mathbb{N}` put $`N = m + 1` and let
$`\mu_N = \operatorname{empiricalMeasure}(\cdot + 1, m)` be the uniform probability measure on
$`\{1, \ldots, N\}`. An arithmetic observation $`f : \mathbb{N} \to \mathbb{R}` has the law the
pushforward of $`\mu_N` along $`f` ({name}`MeasureTheory.Measure.map`), a probability measure on
$`\mathbb{R}`. Its masses, its cumulative distribution function and its characteristic function are
finite averages over the sample $`1, \ldots, N`, counted with multiplicity: the mass of a measurable
set $`B` is $`\#\{k < N \mid f(k + 1) \in B\} / N`, the cumulative distribution function at $`x` is
$`\#\{k < N \mid f(k + 1) \le x\} / N`, and the characteristic function at $`t` is
$`(1 / N) \sum_{k < N} \exp (i t f (k + 1))`. These are the sample $`f(1), \ldots, f(N)` cases of
the formulas for empirical measures of arbitrary sequences in
{module}`TauCeti.Probability.Process.EmpiricalMeasure`. Limit laws of probabilistic number theory,
such as the Erdős–Kac theorem, are statements about the weak convergence of these laws.

The second half compares the number of distinct prime factors $`\omega` with the number $`\Omega` of
prime factors counted with multiplicity. Their difference $`D = \Omega - \omega` is nonnegative with
mean at most $`1 - 1 / N` under $`\mu_N`. With a common center $`b` and scale $`s \ge 0`, the
observations $`X = (\omega - b) / s` and $`Y = (\Omega - b) / s` differ by $`D / s`, so for every
$`L`-Lipschitz $`g` the expectations of $`g \circ X` and $`g \circ Y` differ by at most
$`L(1 - 1 / N) / s`. When the scale tends to infinity, the mean of $`|D / s|` and the frequency of
$`\varepsilon \le |D / s|` both tend to $`0`, and $`(\omega - b_m) / s_m` converges in distribution
to a limit if and only if $`(\Omega - b_m) / s_m` does. The limit law is arbitrary; in particular it
may have atoms. This is how a central limit theorem for $`\omega`, such as the Erdős–Kac theorem,
passes to $`\Omega`.

## Main statements

All names are in the namespace TauCeti.Probability.

* {forward (full := TauCeti.Probability.empiricalMeasure_add_one_map_real_apply)}`empiricalMeasure_add_one_map_real_apply`:
  the mass of a measurable set under the law of an arithmetic observation is a frequency count.
* {forward (full := TauCeti.Probability.cdf_empiricalMeasure_add_one_map)}`cdf_empiricalMeasure_add_one_map`:
  the cumulative distribution function of the law of an arithmetic observation.
* {forward (full := TauCeti.Probability.charFun_empiricalMeasure_add_one_map)}`charFun_empiricalMeasure_add_one_map`:
  the characteristic function of the law of an arithmetic observation is a finite average of
  exponentials.
* {forward (full := TauCeti.Probability.abs_integral_comp_cardFactors_sub_integral_comp_cardDistinctFactors_le)}`abs_integral_comp_cardFactors_sub_integral_comp_cardDistinctFactors_le`:
  the Lipschitz comparison of the $`\omega` and $`\Omega` observations.
* {forward (full := TauCeti.Probability.tendsto_integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div)}`tendsto_integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div`
  and
  {forward (full := TauCeti.Probability.tendsto_empiricalMeasure_add_one_real_le_abs_cardFactors_sub_cardDistinctFactors_div)}`tendsto_empiricalMeasure_add_one_real_le_abs_cardFactors_sub_cardDistinctFactors_div`:
  the normalized excess $`(\Omega - \omega) / s_m` tends to $`0` in mean and in frequency.
* {forward (full := TauCeti.Probability.tendstoInDistribution_cardDistinctFactors_sub_div_iff)}`tendstoInDistribution_cardDistinctFactors_sub_div_iff`:
  $`(\omega - b_m) / s_m` converges in distribution if and only if $`(\Omega - b_m) / s_m` does, to
  the same limit.

## References

* T. Tao, _254A, Notes 1: Elementary multiplicative number theory_, web exposition,
  23 November 2014, Section 4.
* T. Tao, _254A, Notes 2: The central limit theorem_, web exposition, 5 January 2010,
  Sections 1 and 2.
-/

public section

noncomputable section

open MeasureTheory Filter Finset ArithmeticFunction ProbabilityTheory Complex
open scoped NNReal Topology ArithmeticFunction.omega ArithmeticFunction.Omega

namespace TauCeti

namespace Probability

/-! ### Laws of arithmetic observations -/

/-- Under the law of an arithmetic observation {lean}`f` on the uniform sample $`\{1, \ldots, N\}`,
the mass of a measurable set {lean}`B` is the proportion $`\#\{k < N \mid f(k + 1) \in B\} / N` of
sample points that {lean}`f` sends into {lean}`B`, counted with multiplicity. -/
theorem empiricalMeasure_add_one_map_real_apply {β : Type*} [MeasurableSpace β] (m : ℕ)
    (f : ℕ → β) {B : Set β} [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    ((empiricalMeasure (· + 1) m : Measure ℕ).map f).real B =
      #{k ∈ range (m + 1) | f (k + 1) ∈ B} / (m + 1 : ℝ) := by
  rw [← ProbabilityMeasure.toMeasure_map, map_empiricalMeasure (measurable_of_countable f)]
  exact empiricalMeasure_real_apply_eq_card_filter hB

/-- The cumulative distribution function of the law of an arithmetic observation {lean}`f` on the
uniform sample $`\{1, \ldots, N\}` at {lean}`x` is the proportion
$`\#\{k < N \mid f(k + 1) \le x\} / N`. -/
theorem cdf_empiricalMeasure_add_one_map (m : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    cdf ((empiricalMeasure (· + 1) m : Measure ℕ).map f) x =
      #{k ∈ range (m + 1) | f (k + 1) ≤ x} / (m + 1 : ℝ) := by
  rw [cdf_eq_real, empiricalMeasure_add_one_map_real_apply m f measurableSet_Iic]
  simp only [Set.mem_Iic]

/-- The characteristic function of the law of an arithmetic observation {lean}`f` on the uniform
sample $`\{1, \ldots, N\}` at {lean}`t` is the average $`(1 / N) \sum_{k < N} \exp (i t f (k + 1))`.
-/
theorem charFun_empiricalMeasure_add_one_map (m : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    charFun ((empiricalMeasure (· + 1) m : Measure ℕ).map f) t =
      (∑ k ∈ range (m + 1), cexp (t * f (k + 1) * I)) / (m + 1 : ℂ) := by
  rw [← ProbabilityMeasure.toMeasure_map, map_empiricalMeasure (measurable_of_countable f)]
  exact charFun_empiricalMeasure _ m t

/-! ### From $`\omega` to $`\Omega` -/

/-- *Lipschitz comparison of $`\omega` and $`\Omega`.* With a common center {lean}`b`, a scale
$`s \ge 0` and an {lean}`L`-Lipschitz function {lean}`g`, under the uniform probability measure on
$`\{1, \ldots, N\}` the expectations of $`g ((\Omega n - b) / s)` and $`g ((\omega n - b) / s)`
differ by at most $`L(1 - 1 / N) / s`. -/
theorem abs_integral_comp_cardFactors_sub_integral_comp_cardDistinctFactors_le (m : ℕ) (b : ℝ)
    {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    |∫ n, g (((Ω n : ℝ) - b) / s) ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
        ∫ n, g (((ω n : ℝ) - b) / s) ∂(empiricalMeasure (· + 1) m : Measure ℕ)| ≤
      L * ((1 - (m + 1 : ℝ)⁻¹) / s) := by
  rw [← integral_sub (integrable_empiricalMeasure _) (integrable_empiricalMeasure _)]
  calc _ ≤ ∫ n, |g (((Ω n : ℝ) - b) / s) - g (((ω n : ℝ) - b) / s)|
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) := abs_integral_le_integral_abs
    _ ≤ ∫ n, L * |((Ω n : ℝ) - ω n) / s| ∂(empiricalMeasure (· + 1) m : Measure ℕ) := by
        refine integral_mono (integrable_empiricalMeasure _) (integrable_empiricalMeasure _)
          fun n => ?_
        -- the common center cancels: `(Ω n - b) / s - (ω n - b) / s = (Ω n - ω n) / s`
        have h := hg.dist_le_mul (((Ω n : ℝ) - b) / s) (((ω n : ℝ) - b) / s)
        rwa [Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right] at h
    _ = L * ∫ n, |((Ω n : ℝ) - ω n) / s| ∂(empiricalMeasure (· + 1) m : Measure ℕ) :=
        integral_const_mul _ _
    _ ≤ L * ((1 - (m + 1 : ℝ)⁻¹) / s) := mul_le_mul_of_nonneg_left
        (integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_le m hs)
        L.coe_nonneg

/-- The bound $`(1 - 1 / N) / s` of the normalized repeated-factor mean is at most $`1 / s`. -/
private lemma one_sub_inv_div_le_inv (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (1 - (m + 1 : ℝ)⁻¹) / s ≤ s⁻¹ := by
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 hs.le) (sub_le_self _ (by positivity))

/-- For a scale $`s_m` tending to infinity, the mean of $`|(\Omega n - \omega n) / s_m|` under the
uniform probability measure on $`\{1, \ldots, m + 1\}` tends to $`0`. Finitely many nonpositive
scales are allowed. -/
theorem tendsto_integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    Tendsto (fun m => ∫ n, |((Ω n : ℝ) - ω n) / s m| ∂(empiricalMeasure (· + 1) m : Measure ℕ))
      atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun m => integral_nonneg fun _ => abs_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp hs)
  filter_upwards [hs.eventually_gt_atTop 0] with m hm
  exact (integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_le m
    hm.le).trans (one_sub_inv_div_le_inv m hm)

/-- For a scale $`s_m` tending to infinity and $`\varepsilon > 0`, the frequency of
$`\varepsilon \le |(\Omega n - \omega n) / s_m|` under the uniform probability measure on
$`\{1, \ldots, m + 1\}` tends to $`0`. -/
theorem tendsto_empiricalMeasure_add_one_real_le_abs_cardFactors_sub_cardDistinctFactors_div
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => (empiricalMeasure (· + 1) m : Measure ℕ).real
      {n | ε ≤ |((Ω n : ℝ) - ω n) / s m|}) atTop (𝓝 0) := by
  have h := (tendsto_integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div
    hs).div_const ε
  rw [zero_div] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) h
  rw [le_div_iff₀' hε]
  exact mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (integrable_empiricalMeasure _) ε

/-- For a scale $`s_m` tending to infinity and a Lipschitz test function {lean}`F`, the expectations
of {lean}`F` under the laws of $`(\omega - b_m) / s_m` and $`(\Omega - b_m) / s_m` on
$`\{1, \ldots, m + 1\}` become close. -/
private lemma tendsto_dist_integral_map_cardDistinctFactors_cardFactors {b s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun m =>
      dist (∫ x, F x ∂(empiricalMeasure (· + 1) m : Measure ℕ).map
          fun n => ((ω n : ℝ) - b m) / s m)
        (∫ x, F x ∂(empiricalMeasure (· + 1) m : Measure ℕ).map
          fun n => ((Ω n : ℝ) - b m) / s m)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp hs).const_mul (L : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [hs.eventually_gt_atTop 0] with m hm
  rw [integral_map (measurable_of_countable _).aemeasurable
      hF.continuous.aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable hF.continuous.aestronglyMeasurable,
    dist_comm, Real.dist_eq]
  refine (abs_integral_comp_cardFactors_sub_integral_comp_cardDistinctFactors_le m (b m) hm.le
    hF).trans (mul_le_mul_of_nonneg_left (one_sub_inv_div_le_inv m hm) L.coe_nonneg)

/-- *From $`\omega` to $`\Omega` in distribution.* For arbitrary centers $`b_m` and a scale $`s_m`
tending to infinity, under the uniform probability measures on $`\{1, \ldots, m + 1\}` the
observations $`(\omega n - b_m) / s_m` converge in distribution to {lean}`Z` if and only if the
observations $`(\Omega n - b_m) / s_m` do. The law of {lean}`Z` is arbitrary; it may have atoms. -/
theorem tendstoInDistribution_cardDistinctFactors_sub_div_iff {γ : Type*} [MeasurableSpace γ]
    {ν : Measure γ} [IsProbabilityMeasure ν] {Z : γ → ℝ} (b : ℕ → ℝ) {s : ℕ → ℝ}
    (hs : Tendsto s atTop atTop) :
    TendstoInDistribution (fun m n => ((ω n : ℝ) - b m) / s m) atTop Z
        (fun m => (empiricalMeasure (· + 1) m : Measure ℕ)) ν ↔
      TendstoInDistribution (fun m n => ((Ω n : ℝ) - b m) / s m) atTop Z
        (fun m => (empiricalMeasure (· + 1) m : Measure ℕ)) ν := by
  -- the expectations of bounded Lipschitz test functions under the two laws become close
  exact ⟨fun h => h.congr_dist_integral (fun _ => (measurable_of_countable _).aemeasurable)
      fun _ _ ⟨_, hF⟩ => tendsto_dist_integral_map_cardDistinctFactors_cardFactors hs hF,
    fun h => h.congr_dist_integral (fun _ => (measurable_of_countable _).aemeasurable)
      fun _ _ ⟨_, hF⟩ => by
        simpa only [dist_comm] using
          tendsto_dist_integral_map_cardDistinctFactors_cardFactors hs hF⟩

end Probability

end TauCeti
