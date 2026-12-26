/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Recurrence
public import TauCeti.Probability.Process.HittingTime.Basic
public import TauCeti.Probability.Process.PathLaw.Filtration
public import TauCeti.Probability.Process.PathLaw.Shift
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import scripts.DocRoles

set_option doc.verso true

/-!
# Mean hitting times of a Markov chain

For a set $`A` of states, let $`\tau_A(\omega) = \operatorname{hittingAfter}(\omega, A, 0)`
({name}`Function.hittingAfter`) be the first entrance time of
$`A` by a path $`\omega : \mathbb{N} \to S`, counting time zero, with value $`\top` when the path
never enters $`A`. The _mean hitting time_ $`\operatorname{meanHittingTime}(\kappa, \nu, A)`,
written $`E_{\nu} \tau_A`, is the lower integral of $`\tau_A`, read in $`\mathbb{R}\ge0\infty`
through {name}`ENat.toENNReal`, against the path law $`\operatorname{markovChainLaw}(\nu, \kappa)`
of the chain with initial law $`\nu` and Markov kernel $`\kappa`. Means are taken in $`[0, \infty]`:
a hitting time that is infinite with positive probability has infinite mean
({forward}`ProbabilityTheory.Kernel.meanHittingTime_eq_top_of_measure_ne_zero`).

The main result is the classical characterization of mean hitting times by first-step analysis: the
function $`x \mapsto E_x \tau_A` of the starting state is the least function
$`h : S \to \mathbb{R}\ge0\infty` with

* $`h(a) = 0` for $`a \in A`, and
* $`h(x) = 1 + \int^{-} h(y) \, \partial\kappa(x)` for $`x \notin A`.

Only the measurability of $`A` is needed: no irreducibility, and no finiteness or countability of
the state space. That the mean solves these equations is the Markov property at time $`1`: for a
path started outside $`A`, the hitting time is one more than that of the path shifted by one step,
including the value $`\top`. Minimality holds even among supersolutions
({forward}`ProbabilityTheory.Kernel.meanHittingTime_dirac_le`): an induction on $`m` bounds the
means of the truncated times $`\min \tau_A m` by every supersolution, and monotone convergence lets
$`m \to \infty`. On a countable state space the integral against $`\kappa x` is the series
$`\sum'_{y} \kappa(x)(\{y\}) \cdot h(y)`, the familiar form of the equations
({forward}`ProbabilityTheory.Kernel.isLeast_meanHittingTime_of_countable`).

## Main definitions

* $`\operatorname{meanHittingTime}(\kappa, \nu, A)`: the mean $`E_{\nu} \tau_A` of the first
  entrance time of $`A`, in $`\mathbb{R}\ge0\infty`.

## Main results

* {forward}`ProbabilityTheory.Kernel.meanHittingTime_eq_lintegral`: the mean from an initial law is
  the average of the means from fixed states,
  $`E_{\nu} \tau_A = \int^{-} E_x \tau_A \, \partial\nu(x)`;
  {forward}`ProbabilityTheory.Kernel.meanHittingTime_eq_tsum` and
  {forward}`ProbabilityTheory.Kernel.meanHittingTime_eq_sum` are its forms on countable and finite
  state spaces.
* {forward}`ProbabilityTheory.Kernel.meanHittingTime_dirac_of_mem`: $`E_x \tau_A = 0` for
  $`x \in A`; {forward}`ProbabilityTheory.Kernel.meanHittingTime_empty`:
  $`E_{\nu} \tau_{\emptyset} = \top` for $`\nu \ne 0`.
* {forward}`TauCeti.Probability.lintegral_markovChainLaw_dirac_hittingAfter_one` and
  {forward}`TauCeti.Probability.lintegral_markovChainLaw_dirac_hittingAfter_of_notMem`: first-step
  analysis for any function of the first entrance time after time one, and of the first entrance
  time from a state outside $`A`.
* {forward}`ProbabilityTheory.Kernel.meanHittingTime_dirac_of_notMem`: first-step analysis,
  $`E_x \tau_A = 1 + \int^{-} E_y \tau_A \, \partial\kappa(x)` for $`x \notin A`;
  {forward}`ProbabilityTheory.Kernel.one_le_meanHittingTime_dirac_of_notMem`: hence
  $`1 \le E_x \tau_A` there;
  {forward}`ProbabilityTheory.Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac`:
  $`E_x \tau_A = \top` at an absorbing state $`x \notin A`;
  {forward}`ProbabilityTheory.Kernel.meanReturnTime_eq_one_add_lintegral_meanHittingTime`: the mean
  return time is $`E_x \tau_x^{+} = 1 + \int^{-} E_y \tau_x \, \partial\kappa(x)`.
* {forward}`ProbabilityTheory.Kernel.meanHittingTime_dirac_le`: every supersolution of the
  first-step equations dominates the mean hitting times.
* {forward}`ProbabilityTheory.Kernel.isLeast_meanHittingTime`: the mean hitting times are the least
  solution of the first-step equations;
  {forward}`ProbabilityTheory.Kernel.isLeast_meanHittingTime_of_countable` is the series form on a
  countable state space.

## References

* J. R. Norris, _Markov Chains_, Cambridge University Press, 1997, §1.3, Theorem 1.3.5.
* D. A. Levin and Y. Peres, _Markov chains and mixing times_, second edition, American
  Mathematical Society, 2017, §10.2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Probability

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S}

/-- *Hitting after time one, for functionals of the hitting time.* The first entrance time of
{lean}`A` after time one is one more than the first entrance time of {lean}`A` by the path seen from
time one, including the value $`\top`. So for the chain started at {lean}`x`, the mean of any
function {lean}`F` of the first entrance time of {lean}`A` after time one is the mean of
$`F (\tau_A + 1)` for the chain started at the first step, averaged over the first step. -/
theorem lintegral_markovChainLaw_dirac_hittingAfter_one (hA : MeasurableSet A) (x : S)
    (F : WithTop ℕ → ℝ≥0∞) :
    ∫⁻ ω, F (Function.hittingAfter ω A 1) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ ω, F (Function.hittingAfter ω A 0 + 1)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x := by
  have hF : Measurable fun ω : ℕ → S => F (Function.hittingAfter ω A 0 + 1) :=
    (measurable_of_countable fun t : WithTop ℕ => F (t + 1)).comp
      (measurable_hittingAfter_coord hA 0)
  simp_rw [hittingAfter_coord_succ A 0]
  rw [← Function.iterate_one (shift S), lintegral_markovChainLaw_dirac_comp_shift_iterate κ 1 hF,
    pow_one]

/-- *First-step analysis for functionals of a hitting time.* Started at a state $`x \notin A`, the
chain enters {lean}`A` at the same time as it does after time one. So the mean of any function
{lean}`F` of the first entrance time of {lean}`A` from {lean}`x` is the mean of $`F (\tau_A + 1)`
for the chain started at the first step, averaged over the first step. -/
theorem lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (hA : MeasurableSet A) {x : S}
    (hxA : x ∉ A) (F : WithTop ℕ → ℝ≥0∞) :
    ∫⁻ ω, F (Function.hittingAfter ω A 0) ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, ∫⁻ ω, F (Function.hittingAfter ω A 0 + 1)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x := by
  rw [← lintegral_markovChainLaw_dirac_hittingAfter_one hA x F]
  refine lintegral_congr_ae ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  rw [hittingAfter_succ_of_notMem (u := fun n (ω : ℕ → S) ↦ ω n) ((not_congr hω).2 hxA)]

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- *The mean hitting time* $`E_{\nu} \tau_A` of a set {lean}`A` of states, for the Markov chain
with initial law {lean}`ν` and transition kernel {lean}`κ`: the lower integral, against the path law
{lean}`markovChainLaw ν κ`, of the first entrance time {lean}`(fun ω ↦ Function.hittingAfter ω A 0)`
of {lean}`A`, counting time zero and read in $`\mathbb{R}\ge0\infty`. It is $`\top` when {lean}`A`
is missed with positive probability. -/
noncomputable def meanHittingTime (ν : Measure S) (A : Set S) : ℝ≥0∞ :=
  ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0) ∂markovChainLaw ν κ

/-- The mean hitting time is the lower integral of the first entrance time. -/
theorem meanHittingTime_def (ν : Measure S) (A : Set S) :
    κ.meanHittingTime ν A =
      ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0)
        ∂markovChainLaw ν κ :=
  (rfl)

variable {κ} {A : Set S}

/-- The first entrance time of a measurable set, read in $`\mathbb{R}\ge0\infty`, is measurable on
path space. -/
private theorem measurable_toENNReal_hittingAfter (hA : MeasurableSet A) :
    Measurable fun ω : ℕ → S => ENat.toENNReal (Function.hittingAfter ω A 0) :=
  (measurable_of_countable fun t : WithTop ℕ => ENat.toENNReal t).comp
    (measurable_hittingAfter_coord hA 0)

/-- The mean hitting time of a measurable set from a fixed state, $`y \mapsto E_y \tau_A`, is
measurable. -/
theorem measurable_meanHittingTime_dirac (hA : MeasurableSet A) :
    Measurable fun y => κ.meanHittingTime (Measure.dirac y) A := by
  simpa only [meanHittingTime_def, markovChainKernel_apply] using
    (measurable_toENNReal_hittingAfter hA).lintegral_kernel (κ := κ.markovChainKernel)

/-- *Mixture over the initial law.* The mean hitting time from an initial law {lean}`ν` is the
average over {lean}`ν` of the mean hitting times from fixed states. -/
theorem meanHittingTime_eq_lintegral (hA : MeasurableSet A) (ν : Measure S) :
    κ.meanHittingTime ν A = ∫⁻ x, κ.meanHittingTime (Measure.dirac x) A ∂ν := by
  simp_rw [meanHittingTime_def]
  rw [Measure.markovChainLaw_eq_comp, Measure.lintegral_bind κ.markovChainKernel.aemeasurable
    (measurable_toENNReal_hittingAfter hA).aemeasurable]
  simp only [markovChainKernel_apply]

/-- On a countable state space, the mean hitting time from an initial law {lean}`ν` is
$`\sum'_{x} \nu(\{x\}) \cdot E_x \tau_A`. -/
theorem meanHittingTime_eq_tsum [Countable S] [MeasurableSingletonClass S] (ν : Measure S)
    (A : Set S) :
    κ.meanHittingTime ν A = ∑' x, ν {x} * κ.meanHittingTime (Measure.dirac x) A := by
  rw [meanHittingTime_eq_lintegral (Set.to_countable A).measurableSet, lintegral_countable']
  simp_rw [mul_comm]

/-- On a finite state space, the mean hitting time from an initial law {lean}`ν` is
$`\sum_{x} \nu(\{x\}) \cdot E_x \tau_A`. -/
theorem meanHittingTime_eq_sum [Fintype S] [MeasurableSingletonClass S] (ν : Measure S)
    (A : Set S) :
    κ.meanHittingTime ν A = ∑ x, ν {x} * κ.meanHittingTime (Measure.dirac x) A := by
  rw [meanHittingTime_eq_tsum, tsum_fintype]

/-- A hitting time that is infinite with positive probability has infinite mean. -/
theorem meanHittingTime_eq_top_of_measure_ne_zero {ν : Measure S} (hA : MeasurableSet A)
    (h : markovChainLaw ν κ {ω | Function.hittingAfter ω A 0 = ⊤} ≠ 0) :
    κ.meanHittingTime ν A = ⊤ := by
  rw [meanHittingTime_def]
  have hset : {ω | ENat.toENNReal (Function.hittingAfter ω A 0) = ∞} =
      {ω | Function.hittingAfter ω A 0 = ⊤} :=
    Set.ext fun _ => ENat.toENNReal_eq_top
  exact lintegral_eq_top_of_measure_eq_top_ne_zero
    (measurable_toENNReal_hittingAfter hA).aemeasurable (hset ▸ h)

/-- The empty set is never entered: from every nonzero initial measure its mean hitting time is
$`\top`. -/
@[simp]
theorem meanHittingTime_empty {ν : Measure S} (hν : ν ≠ 0) :
    κ.meanHittingTime ν ∅ = ⊤ := by
  refine meanHittingTime_eq_top_of_measure_ne_zero MeasurableSet.empty ?_
  simp only [Function.hittingAfter_empty, Set.ofPred_true, ne_eq, Measure.measure_univ_eq_zero]
  intro h
  exact hν (by rw [← markovChainLaw_map_eval_zero ν κ, h, Measure.map_zero])

/-- Started in {lean}`A`, the chain enters {lean}`A` at time zero, so the mean hitting time of
{lean}`A` is $`0`. -/
@[simp]
theorem meanHittingTime_dirac_of_mem (hA : MeasurableSet A) {x : S} (hx : x ∈ A) :
    κ.meanHittingTime (Measure.dirac x) A = 0 := by
  rw [meanHittingTime_def]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA x] with ω hω
  have h0 : Function.hittingAfter ω A 0 = 0 :=
    nonpos_iff_eq_zero.1 (Function.hittingAfter_le_of_mem le_rfl (hω.2 hx))
  rw [h0]
  exact ENat.toENNReal_zero

/-- Reading $`t + 1` in $`\mathbb{R}\ge0\infty` adds one. This is {name}`ENat.toENNReal_add` for the
values in {lean}`WithTop ℕ` of {name}`Function.hittingAfter`, whose addition is not
syntactically that of {lean}`ℕ∞`. -/
private theorem toENNReal_add_one (t : WithTop ℕ) :
    ENat.toENNReal (t + 1 : WithTop ℕ) = ENat.toENNReal t + 1 :=
  (ENat.toENNReal_add t 1).trans (by rw [ENat.toENNReal_one])

/-- The mean of $`\tau_A + 1` from the first step, averaged over the first step, is one more than
the average of the mean hitting times from the first step. -/
private theorem lintegral_lintegral_toENNReal_hittingAfter_add_one (x : S) :
    ∫⁻ y, ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω A 0 + 1 : WithTop ℕ)
        ∂markovChainLaw (Measure.dirac y) κ ∂κ x =
      1 + ∫⁻ y, κ.meanHittingTime (Measure.dirac y) A ∂κ x := by
  simp only [meanHittingTime_def, toENNReal_add_one, lintegral_add_right, measurable_const,
    lintegral_one, measure_univ]
  rw [add_comm]

/-- *First-step analysis of mean hitting times.* Started outside {lean}`A`, the chain needs one step
and then, from the state it moves to, the mean hitting time from there:
$`E_x \tau_A = 1 + \int^{-} E_y \tau_A \, \partial\kappa(x)`. -/
theorem meanHittingTime_dirac_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A) :
    κ.meanHittingTime (Measure.dirac x) A =
      1 + ∫⁻ y, κ.meanHittingTime (Measure.dirac y) A ∂κ x := by
  have h := lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (κ := κ) hA hx
    fun t => ENat.toENNReal t
  beta_reduce at h
  rw [meanHittingTime_def, h, lintegral_lintegral_toENNReal_hittingAfter_add_one]

/-- Started outside {lean}`A`, the chain needs at least one step to reach {lean}`A`:
$`1 \le E_x \tau_A`. -/
theorem one_le_meanHittingTime_dirac_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A) :
    1 ≤ κ.meanHittingTime (Measure.dirac x) A := by
  rw [meanHittingTime_dirac_of_notMem hA hx]
  exact le_self_add

/-- At a state $`x \notin A` that the kernel {lean}`κ` never leaves, the first-step equation reads
$`E_x \tau_A = 1 + E_x \tau_A`, so $`E_x \tau_A = \top`. -/
theorem meanHittingTime_dirac_eq_top_of_apply_eq_dirac (hA : MeasurableSet A) {x : S}
    (hxA : x ∉ A) (hκx : κ x = Measure.dirac x) :
    κ.meanHittingTime (Measure.dirac x) A = ⊤ := by
  have h := meanHittingTime_dirac_of_notMem (κ := κ) hA hxA
  rw [hκx, lintegral_dirac' _ (measurable_meanHittingTime_dirac hA)] at h
  by_contra hne
  exact one_ne_zero ((ENNReal.add_left_inj hne).1 (h.symm.trans (zero_add _).symm))

/-- *First-step analysis of the mean return time.* The mean return time to a state {lean}`x` is one
step plus the mean hitting time of {lean}`x` from the state the chain moves to:
$`E_x \tau_x^{+} = 1 + \int^{-} E_y \tau_x \, \partial\kappa(x)`. -/
theorem meanReturnTime_eq_one_add_lintegral_meanHittingTime [MeasurableSingletonClass S]
    (x : S) :
    κ.meanReturnTime x = 1 + ∫⁻ y, κ.meanHittingTime (Measure.dirac y) {x} ∂κ x := by
  have h := lintegral_markovChainLaw_dirac_hittingAfter_one (κ := κ)
    (MeasurableSet.singleton x) x fun t => ENat.toENNReal t
  beta_reduce at h
  rw [meanReturnTime_def, h, lintegral_lintegral_toENNReal_hittingAfter_add_one]

/-- The mean of the hitting time of {lean}`A` truncated at time {lean}`m`, from a state {lean}`x`.
-/
private noncomputable def truncatedMean (κ : Kernel S S) [IsMarkovKernel κ] (A : Set S) (m : ℕ)
    (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, min (ENat.toENNReal (Function.hittingAfter ω A 0)) m
    ∂markovChainLaw (Measure.dirac x) κ

/-- First-step analysis of the truncated means. -/
private theorem truncatedMean_succ_of_notMem (hA : MeasurableSet A) {x : S} (hx : x ∉ A)
    (m : ℕ) :
    truncatedMean κ A (m + 1) x = 1 + ∫⁻ y, truncatedMean κ A m y ∂κ x := by
  have hmin (a : ℝ≥0∞) : min (a + 1) ((m + 1 : ℕ) : ℝ≥0∞) = min a m + 1 := by
    rw [Nat.cast_succ]
    exact ((monotone_id.add_const 1).map_min).symm
  have h := lintegral_markovChainLaw_dirac_hittingAfter_of_notMem (κ := κ) hA hx
    fun t => min (ENat.toENNReal t) ((m + 1 : ℕ) : ℝ≥0∞)
  beta_reduce at h
  unfold truncatedMean
  simp only [h, toENNReal_add_one, hmin, lintegral_add_right, measurable_const, lintegral_one,
    measure_univ]
  rw [add_comm]

/-- Every supersolution of the first-step equations dominates the truncated means. -/
private theorem truncatedMean_le (hA : MeasurableSet A) {h : S → ℝ≥0∞}
    (hh : ∀ x ∉ A, 1 + ∫⁻ y, h y ∂κ x ≤ h x) (m : ℕ) (x : S) :
    truncatedMean κ A m x ≤ h x := by
  induction m generalizing x with
  | zero => simp [truncatedMean]
  | succ m ih =>
    by_cases hx : x ∈ A
    · refine ((lintegral_mono fun ω => min_le_left _ _).trans_eq ?_).trans zero_le
      rw [← meanHittingTime_def, meanHittingTime_dirac_of_mem hA hx]
    · rw [truncatedMean_succ_of_notMem hA hx]
      exact (add_le_add le_rfl (lintegral_mono fun y => ih y)).trans (hh x hx)

/-- *Mean hitting times are dominated by every supersolution of the first-step equations.* If a
function $`h : S \to \mathbb{R}\ge0\infty` satisfies {lean}`1 + ∫⁻ y, h y ∂κ x ≤ h x` at every state
$`x \notin A`, then $`E_x \tau_A \le h x` for every state {lean}`x`. No condition is imposed on
{lean}`h` in {lean}`A`, and none on the chain. -/
theorem meanHittingTime_dirac_le (hA : MeasurableSet A) {h : S → ℝ≥0∞}
    (hh : ∀ x ∉ A, 1 + ∫⁻ y, h y ∂κ x ≤ h x) (x : S) :
    κ.meanHittingTime (Measure.dirac x) A ≤ h x := by
  have hlim (a : ℝ≥0∞) : ⨆ m : ℕ, min a (m : ℝ≥0∞) = a := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast]
    exact min_top_right a
  have hmeas (m : ℕ) : Measurable fun ω : ℕ → S =>
      min (ENat.toENNReal (Function.hittingAfter ω A 0)) (m : ℝ≥0∞) :=
    (measurable_of_countable fun t : WithTop ℕ => min (ENat.toENNReal t) (m : ℝ≥0∞)).comp
      (measurable_hittingAfter_coord hA 0)
  have hmono : Monotone fun (m : ℕ) (ω : ℕ → S) =>
      min (ENat.toENNReal (Function.hittingAfter ω A 0)) (m : ℝ≥0∞) :=
    fun m k hmk ω => min_le_min_left _ (Nat.cast_le.2 hmk)
  rw [meanHittingTime_def, lintegral_congr fun ω => (hlim _).symm, lintegral_iSup hmeas hmono]
  exact iSup_le fun m => truncatedMean_le hA hh m x

/-- *The mean hitting times are the least solution of the first-step equations.* For every Markov
kernel and every measurable set {lean}`A` of states, the function $`x \mapsto E_x \tau_A` is the
least function $`h : S \to \mathbb{R}\ge0\infty` with $`h(a) = 0` for $`a \in A` and
$`h(x) = 1 + \int^{-} h(y) \, \partial\kappa(x)` for $`x \notin A`. -/
theorem isLeast_meanHittingTime (hA : MeasurableSet A) :
    IsLeast {h : S → ℝ≥0∞ | (∀ a ∈ A, h a = 0) ∧ ∀ x ∉ A, h x = 1 + ∫⁻ y, h y ∂κ x}
      fun x => κ.meanHittingTime (Measure.dirac x) A :=
  ⟨⟨fun _ ha => meanHittingTime_dirac_of_mem hA ha,
      fun _ hx => meanHittingTime_dirac_of_notMem hA hx⟩,
    fun _ hh => meanHittingTime_dirac_le hA fun x hx => (hh.2 x hx).ge⟩

/-- *The first-step equations on a countable state space.* The function $`x \mapsto E_x \tau_A` is
the least function $`h : S \to \mathbb{R}\ge0\infty` with $`h(a) = 0` for $`a \in A` and
$`h(x) = 1 + \sum'_{y} \kappa(x)(\{y\}) \cdot h(y)` for $`x \notin A`. -/
theorem isLeast_meanHittingTime_of_countable [Countable S] [MeasurableSingletonClass S]
    (A : Set S) :
    IsLeast {h : S → ℝ≥0∞ | (∀ a ∈ A, h a = 0) ∧ ∀ x ∉ A, h x = 1 + ∑' y, κ x {y} * h y}
      fun x => κ.meanHittingTime (Measure.dirac x) A := by
  simpa only [lintegral_countable', mul_comm] using
    isLeast_meanHittingTime (κ := κ) (Set.to_countable A).measurableSet

end ProbabilityTheory.Kernel
