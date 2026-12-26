/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Invariant
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Process.Excursion.MarkovChain
import TauCeti.Data.List.Intervals
import TauCeti.Probability.MarkovChain.Returns
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums over a return cycle and the cycle formula

Write $`\mathbb{P}_x = \operatorname{markovChainLaw}(\operatorname{dirac}(x), \kappa)` for the path
law of a Markov chain started at $`x`, and
$`T_x^+(w) = \operatorname{hittingAfter}(w, \{x\}, 1)` (see {name}`Function.hittingAfter`) for the
first return time of a path $`w` to $`x` at a positive time. The _cycle sum_ of a function $`h` on
the state space along a path $`w` is

```
cycleSum x h w = ∑_{k < T_x⁺(w)} h (w k),
```

the sum of $`h` over the states visited in the first return cycle, the starting state included and
the return excluded; where the path never returns it is the empty sum $`0`.

The cycle occupation measure $`\lambda_x = \operatorname{cycleOccupation}(\kappa, x)` is the
expected occupation measure of one return cycle, so integrating against it is taking expectations of
cycle sums. This file proves this *cycle formula* at a recurrent state, both for the lower integral
of a function with values in $`[0, \infty]` and for the Bochner integral of a
$`\lambda_x`-integrable function with values in a normed space, whose cycle sum is
$`\mathbb{P}_x`-integrable (at any state):

```
∫⁻ w, cycleSum x h w ∂ℙ_x = ∫⁻ y, h y ∂λ_x,      ∫ w, cycleSum x h w ∂ℙ_x = ∫ y, h y ∂λ_x.
```

On a counting-measure-irreducible chain with $`x` recurrent, every invariant measure $`\mu` with
$`\mu(\{x\}) \ne \infty` is $`\mu(\{x\}) \bullet \lambda_x`, which turns the cycle formula into
$`\int h \, d\mu = \mu(\{x\}) \cdot E_x[\operatorname{cycleSum}(x, h)]` for every invariant measure
$`\mu`, finite or not (if $`\mu(\{x\}) = \infty`, then every state has infinite mass and both sides
degenerate).

These identities are the basic input of the regenerative approach to limit theorems for additive
functionals $`\sum_{k < n} h (X_k)`. On a countable state space, the sums of $`h` over the
successive return cycles of the chain started at a recurrent state $`x` are independent copies of
$`\operatorname{cycleSum}(x, h)`, so by the strong law of large numbers their averages converge
almost surely to $`\int h \, d\lambda_x`.

## Main definitions

* {forward}`TauCeti.Probability.cycleSum`: the sum of a function over the first return cycle of a
  path.

## Main statements

* {forward}`TauCeti.Probability.hasSum_cycleSum`: on a path that returns, the cycle sum is the sum
  over all times $`n` of $`h(w(n))` restricted to $`\{n < T_x^+\}`.
* {forward}`TauCeti.Probability.cycleSum_eq_add_sum_excursion_zero`: on a path started at $`x` that
  returns, the cycle sum is $`h(x)` plus the sum of $`h` over the first excursion.
* {forward}`ProbabilityTheory.Kernel.integrable_cycleSum`,
  {forward}`ProbabilityTheory.Kernel.IsRecurrent.lintegral_cycleSum` and
  {forward}`ProbabilityTheory.Kernel.IsRecurrent.integral_cycleSum`: the cycle formula against the
  cycle occupation measure.
* {forward}`ProbabilityTheory.Kernel.Invariant.lintegral_eq_mul_lintegral_cycleSum`,
  {forward}`ProbabilityTheory.Kernel.Invariant.integrable_cycleSum` and
  {forward}`ProbabilityTheory.Kernel.Invariant.integral_eq_measureReal_smul_integral_cycleSum`: the
  cycle formula against an invariant measure of an irreducible chain.
* {forward}`ProbabilityTheory.Kernel.IsRecurrent.ae_tendsto_inv_smul_sum_excursion`: the strong law
  of large numbers for the Banach-valued sums over successive return cycles.

## References

* R. Durrett, _Probability: Theory and Examples_, 5th edition, Cambridge University Press, 2019,
  Theorem 5.5.7 and Exercise 5.6.5.
* J. R. Norris, _Markov Chains_, Cambridge University Press, 1997, Theorem 1.7.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability

open scoped ENNReal Topology

namespace TauCeti.Probability

variable {α M : Type*}

section Algebraic

variable [AddCommMonoid M]

/-- The *cycle sum* of $`h : \alpha \to M` along a path $`w : \mathbb{N} \to \alpha`: the sum of
$`h(w(k))` over the times $`k < T_x^+(w)` before the first return
$`T_x^+(w)` = {lean}`Function.hittingAfter w {x} 1` of {lean}`w` to {lean}`x` at a positive time.
For a path started at {lean}`x` this sums {lean}`h` over the first return cycle, the start included
and the return excluded. Where the path never returns to {lean}`x`, the cycle sum is the empty sum
$`0`. -/
noncomputable def cycleSum (x : α) (h : α → M) (w : ℕ → α) : M :=
  ∑ k ∈ range ((Function.hittingAfter w {x} 1).untopD 0), h (w k)

theorem cycleSum_def (x : α) (h : α → M) (w : ℕ → α) :
    cycleSum x h w = ∑ k ∈ range ((Function.hittingAfter w {x} 1).untopD 0), h (w k) :=
  (rfl)

/-- On a path returning to {lean}`x` at time {lean}`n`, the cycle sum is the sum of {lean}`h` over
the times before {lean}`n`. -/
theorem cycleSum_of_hittingAfter_eq {x : α} {w : ℕ → α} {n : ℕ}
    (hn : Function.hittingAfter w {x} 1 = n) (h : α → M) :
    cycleSum x h w = ∑ k ∈ range n, h (w k) := by
  rw [cycleSum_def, hn]
  norm_cast

/-- On a path that never returns to {lean}`x`, the cycle sum is $`0`. -/
@[simp]
theorem cycleSum_of_hittingAfter_eq_top {x : α} {w : ℕ → α}
    (hw : Function.hittingAfter w {x} 1 = ⊤) (h : α → M) :
    cycleSum x h w = 0 := by
  rw [cycleSum_def, hw, WithTop.untopD_top, range_zero, sum_empty]

@[simp]
theorem cycleSum_zero (x : α) : cycleSum x (0 : α → M) = 0 := by
  funext w
  simp [cycleSum_def]

theorem cycleSum_add (x : α) (h g : α → M) (w : ℕ → α) :
    cycleSum x (h + g) w = cycleSum x h w + cycleSum x g w := by
  simp [cycleSum_def, sum_add_distrib]

/-- The cycle sum of a constant is the constant times the length of the cycle. -/
theorem cycleSum_const (x : α) (c : M) (w : ℕ → α) :
    cycleSum x (fun _ => c) w = (Function.hittingAfter w {x} 1).untopD 0 • c := by
  simp [cycleSum_def]

theorem cycleSum_sub {G : Type*} [AddCommGroup G] (x : α) (h g : α → G) (w : ℕ → α) :
    cycleSum x (h - g) w = cycleSum x h w - cycleSum x g w := by
  simp [cycleSum_def, sum_sub_distrib]

/-- The extended norm of a cycle sum is at most the cycle sum of the extended norms. -/
theorem eNorm_cycleSum_le {E : Type*} [TopologicalSpace E] [ESeminormedAddCommMonoid E] (x : α)
    (h : α → E) (w : ℕ → α) :
    ‖cycleSum x h w‖ₑ ≤ cycleSum x (fun y => ‖h y‖ₑ) w :=
  eNorm_sum_le _ _

/-- On a path that returns to {lean}`x`, the cycle sum is the sum over all times $`n` of $`h(w(n))`
restricted to the event $`\{n < T_x^+\}`. -/
theorem hasSum_cycleSum [TopologicalSpace M] {x : α} {w : ℕ → α}
    (hw : Function.hittingAfter w {x} 1 ≠ ⊤) (h : α → M) :
    HasSum (fun n : ℕ => {w : ℕ → α | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}.indicator
      (fun w => h (w n)) w) (cycleSum x h w) := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hw
  have hsum : cycleSum x h w = ∑ n ∈ range m,
      {w : ℕ → α | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}.indicator
        (fun w => h (w n)) w := by
    rw [cycleSum_of_hittingAfter_eq hm.symm]
    refine sum_congr rfl fun n hn => ?_
    rw [Set.indicator_of_mem]
    simpa [← hm] using mem_range.mp hn
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [Set.indicator_of_notMem]
  simpa [← hm] using hn

/-- On a path started at {lean}`x` that returns to {lean}`x`, the cycle sum of {lean}`h` is
{lean}`h x` plus the sum of {lean}`h` over the first excursion of the path from {lean}`x`. -/
theorem cycleSum_eq_add_sum_excursion_zero {x : α} {w : ℕ → α} (h0 : w 0 = x)
    (hw : Function.hittingAfter w {x} 1 ≠ ⊤) (h : α → M) :
    cycleSum x h w = h x + ((excursion w x 0).map h).sum := by
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hw
  have hm1 : 1 ≤ m := by
    exact_mod_cast hm.symm ▸ Function.start_le_hittingAfter (f := w) (A := {x}) (t₀ := 1)
  have hmx : w m = x := by
    have hmem := Function.hittingAfter_mem_of_ne_top hw
    rw [← hm] at hmem
    exact hmem
  -- The return at time `m` is the first visit after the visit at time `0`.
  have hcount : visitCount w x m = 1 := by
    have hne : ∀ j, 0 < j → j < m → w j ≠ w 0 := fun j hj hjm => h0 ▸
      Function.notMem_of_lt_hittingAfter (A := {x}) (Nat.one_le_iff_ne_zero.mpr hj.ne')
        (by rw [← hm]; exact_mod_cast hjm)
    simpa [h0] using visitCount_eq_succ_of_forall_ne w (by omega) hne
  have hv1 : visitTime w x 1 = m := hcount ▸ visitTime_visitCount hmx
  rw [cycleSum_of_hittingAfter_eq hm.symm, sum_range_eq_add_Ico _ hm1]
  simp [excursion_def, visitTime_zero_of_eq h0, hv1, List.sum_map_Ico, h0]

end Algebraic

section Measurability

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The cycle sum of a strongly measurable function is a strongly measurable function of the
path. -/
theorem stronglyMeasurable_cycleSum [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    [TopologicalSpace.PseudoMetrizableSpace M] (x : α) {h : α → M} (hh : StronglyMeasurable h) :
    StronglyMeasurable (cycleSum x h) := by
  have hT := measurable_hittingAfter_coord (measurableSet_singleton x) 1
  -- The cycle sum is the sum over `N` of the sum up to `N`, restricted to `{T_x⁺ = N}`.
  refine stronglyMeasurable_of_tendsto (f := fun (L : ℕ) w => ∑ N ∈ range L,
      {w : ℕ → α | Function.hittingAfter w {x} 1 = N}.indicator
        (fun w => ∑ k ∈ range N, h (w k)) w) atTop (fun L => ?_) (tendsto_pi_nhds.mpr fun w => ?_)
  · exact Finset.stronglyMeasurable_fun_sum _ fun N _ =>
      (Finset.stronglyMeasurable_fun_sum _ fun k _ =>
        hh.comp_measurable (measurable_pi_apply k)).indicator
          ((measurableSet_singleton (N : WithTop ℕ)).preimage hT)
  · refine HasSum.tendsto_sum_nat ?_
    cases hw : Function.hittingAfter w {x} 1 with
    | top =>
      rw [cycleSum_of_hittingAfter_eq_top hw]
      convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : M)) 0) with N
      rw [Set.indicator_of_notMem]
      simp [hw]
    | coe m =>
      rw [cycleSum_of_hittingAfter_eq hw]
      convert hasSum_single m fun N hN => ?_ using 1
      · rw [Set.indicator_of_mem]
        simp [hw]
      · rw [Set.indicator_of_notMem]
        simpa [hw] using Ne.symm hN

end Measurability

end TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {α M E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {x : α}

/-! ### The cycle formula against the cycle occupation measure -/

/-- A property holding almost everywhere for the cycle occupation measure at {lean}`x` holds, almost
surely for the chain started at {lean}`x`, at every state visited before the first return to
{lean}`x`. -/
theorem ae_forall_lt_hittingAfter_of_ae_cycleOccupation {p : α → Prop}
    (hp : ∀ᵐ y ∂κ.cycleOccupation x, p y) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      ∀ n : ℕ, (n : WithTop ℕ) < Function.hittingAfter w {x} 1 → p (w n) := by
  rw [ae_all_iff]
  intro n
  refine (ae_restrict_iff'
    (measurable_hittingAfter_coord (measurableSet_singleton x) 1 measurableSet_Ioi)).mp ?_
  refine ae_of_ae_map (measurable_pi_apply n).aemeasurable ?_
  rw [cycleOccupation_eq_occupationMeasure, Measure.occupationMeasure_def] at hp
  exact ae_mono (Measure.le_sum _ n) hp

/-- Functions that agree almost everywhere for the cycle occupation measure at {lean}`x` have almost
surely equal cycle sums under the chain started at {lean}`x`. -/
theorem cycleSum_ae_eq_of_ae_eq [AddCommMonoid M] {h g : α → M}
    (hhg : h =ᵐ[κ.cycleOccupation x] g) :
    cycleSum x h =ᵐ[markovChainLaw (Measure.dirac x) κ] cycleSum x g := by
  filter_upwards [ae_forall_lt_hittingAfter_of_ae_cycleOccupation hhg] with w hw
  cases hT : Function.hittingAfter w {x} 1 with
  | top => rw [cycleSum_of_hittingAfter_eq_top hT, cycleSum_of_hittingAfter_eq_top hT]
  | coe m =>
    rw [cycleSum_of_hittingAfter_eq hT, cycleSum_of_hittingAfter_eq hT]
    exact sum_congr rfl fun k hk => hw k (by simpa [hT] using mem_range.mp hk)

/-- The cycle sum of a function that is almost everywhere strongly measurable for the cycle
occupation measure is almost everywhere strongly measurable for the chain started at {lean}`x`. -/
theorem aestronglyMeasurable_cycleSum [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M]
    [TopologicalSpace.PseudoMetrizableSpace M] {h : α → M}
    (hh : AEStronglyMeasurable h (κ.cycleOccupation x)) :
    AEStronglyMeasurable (cycleSum x h) (markovChainLaw (Measure.dirac x) κ) :=
  (stronglyMeasurable_cycleSum x hh.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (cycleSum_ae_eq_of_ae_eq hh.ae_eq_mk).symm

/-- At any state {lean}`x`, the expected cycle sum of a function with values in $`[0, \infty]` under
the chain started at {lean}`x` is at most the integral of the function against the cycle occupation
measure; the paths that never return contribute to the latter but not to the former. -/
theorem lintegral_cycleSum_le {h : α → ℝ≥0∞} (hh : AEMeasurable h (κ.cycleOccupation x)) :
    ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ ≤
      ∫⁻ y, h y ∂κ.cycleOccupation x := by
  rw [lintegral_congr_ae (cycleSum_ae_eq_of_ae_eq hh.ae_eq_mk), lintegral_congr_ae hh.ae_eq_mk,
    lintegral_cycleOccupation κ x hh.measurable_mk]
  refine lintegral_mono fun w => ?_
  by_cases hw : Function.hittingAfter w {x} 1 = ⊤
  · rw [cycleSum_of_hittingAfter_eq_top hw]
    exact bot_le
  · exact (hasSum_cycleSum hw _).tsum_eq.ge

/-- *The cycle formula* for functions with values in $`[0, \infty]`: at a recurrent state {lean}`x`,
the expected cycle sum of {lean}`h` under the chain started at {lean}`x` is the integral of
{lean}`h` against the cycle occupation measure. -/
theorem IsRecurrent.lintegral_cycleSum (hx : κ.IsRecurrent x) {h : α → ℝ≥0∞}
    (hh : AEMeasurable h (κ.cycleOccupation x)) :
    ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ =
      ∫⁻ y, h y ∂κ.cycleOccupation x := by
  rw [lintegral_congr_ae (cycleSum_ae_eq_of_ae_eq hh.ae_eq_mk), lintegral_congr_ae hh.ae_eq_mk,
    lintegral_cycleOccupation κ x hh.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
  exact (hasSum_cycleSum hw _).tsum_eq.symm

variable [NormedAddCommGroup E]

/-- At any state {lean}`x`, the cycle sum of a function integrable for the cycle occupation measure
is integrable for the chain started at {lean}`x`. -/
theorem integrable_cycleSum {h : α → E} (hh : Integrable h (κ.cycleOccupation x)) :
    Integrable (cycleSum x h) (markovChainLaw (Measure.dirac x) κ) := by
  refine ⟨aestronglyMeasurable_cycleSum hh.1, ?_⟩
  rw [hasFiniteIntegral_def]
  calc ∫⁻ w, ‖cycleSum x h w‖ₑ ∂markovChainLaw (Measure.dirac x) κ
      ≤ ∫⁻ w, cycleSum x (fun y => ‖h y‖ₑ) w ∂markovChainLaw (Measure.dirac x) κ :=
        lintegral_mono fun w => eNorm_cycleSum_le x h w
    _ ≤ ∫⁻ y, ‖h y‖ₑ ∂κ.cycleOccupation x := lintegral_cycleSum_le hh.1.eNorm
    _ < ∞ := hh.2

variable [NormedSpace ℝ E]

/-- *The cycle formula*: at a recurrent state {lean}`x`, for a function {lean}`h` integrable for the
cycle occupation measure, the expected cycle sum of {lean}`h` under the chain started at {lean}`x`
is the integral of {lean}`h` against the cycle occupation measure. -/
theorem IsRecurrent.integral_cycleSum (hx : κ.IsRecurrent x) {h : α → E}
    (hh : Integrable h (κ.cycleOccupation x)) :
    ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ = ∫ y, h y ∂κ.cycleOccupation x := by
  set P := markovChainLaw (Measure.dirac x) κ
  set A : ℕ → Set (ℕ → α) := fun n => {w | (n : WithTop ℕ) < Function.hittingAfter w {x} 1}
  set ν : ℕ → Measure α := fun n => (P.restrict (A n)).map fun w => w n
  have hcyc : κ.cycleOccupation x = Measure.sum ν :=
    (cycleOccupation_eq_occupationMeasure κ x).trans (Measure.occupationMeasure_def _ _ _)
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    measurable_hittingAfter_coord (measurableSet_singleton x) 1 measurableSet_Ioi
  have hhν : ∀ n, AEStronglyMeasurable h (ν n) := fun n =>
    hh.1.mono_measure (hcyc ▸ Measure.le_sum ν n)
  have hmeas : ∀ n, AEStronglyMeasurable (fun w => (A n).indicator (fun w => h (w n)) w) P :=
    fun n => (aestronglyMeasurable_indicator_iff (hA n)).mpr
      ((hhν n).comp_aemeasurable (measurable_pi_apply n).aemeasurable)
  have hlin : ∀ n, ∫⁻ w, ‖(A n).indicator (fun w => h (w n)) w‖ₑ ∂P = ∫⁻ y, ‖h y‖ₑ ∂ν n :=
    fun n => by
      simp_rw [eNorm_indicator_eq_indicator_eNorm]
      rw [lintegral_indicator (hA n),
        lintegral_map' (hhν n).eNorm (measurable_pi_apply n).aemeasurable]
  have hsum : ∑' n, ∫⁻ w, ‖(A n).indicator (fun w => h (w n)) w‖ₑ ∂P ≠ ∞ := by
    simp_rw [hlin]
    rw [← lintegral_sum_measure, ← hcyc]
    exact hh.2.ne
  calc ∫ w, cycleSum x h w ∂P = ∫ w, ∑' n, (A n).indicator (fun w => h (w n)) w ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hx.ae_hittingAfter_one_ne_top] with w hw
        exact (hasSum_cycleSum hw h).tsum_eq.symm
    _ = ∑' n, ∫ w, (A n).indicator (fun w => h (w n)) w ∂P := integral_tsum hmeas hsum
    _ = ∑' n, ∫ y, h y ∂ν n := by
        refine tsum_congr fun n => ?_
        rw [integral_indicator (hA n), integral_map (measurable_pi_apply n).aemeasurable (hhν n)]
    _ = ∫ y, h y ∂κ.cycleOccupation x := by
        rw [hcyc, integral_sum_measure (hcyc ▸ hh)]

/-! ### The cycle formula against an invariant measure -/

section Irreducible

variable [IsIrreducible Measure.count κ] {μ : Measure α}

/-- *The cycle formula against an invariant measure*, for functions with values in $`[0, \infty]`:
on an irreducible chain with {lean}`x` recurrent, every invariant measure {lean}`μ`, finite or not,
integrates {lean}`h` to {lean}`μ {x}` times the expected cycle sum of {lean}`h` under the chain
started at {lean}`x`. -/
theorem Invariant.lintegral_eq_mul_lintegral_cycleSum (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    (h : α → ℝ≥0∞) :
    ∫⁻ y, h y ∂μ = μ {x} * ∫⁻ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ := by
  have := countable_of_isIrreducible_count (κ := κ)
  rw [hx.lintegral_cycleSum Measurable.of_discrete.aemeasurable]
  rcases ne_or_eq (μ {x}) ∞ with hμx | hμx
  · rw [← smul_eq_mul, ← lintegral_smul_measure, ← hμ.eq_smul_cycleOccupation hx hμx]
  -- If `μ {x} = ∞`, every state has infinite `μ`-mass and positive cycle occupation, so both
  -- sides are `∞` unless `h` vanishes identically.
  have hreach := isIrreducible_count_iff_forall_reaches.mp ‹_› x
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hne
  have key (ν : Measure α) : h y * ν {y} ≤ ∫⁻ z, h z ∂ν :=
    (lintegral_singleton h y).symm.trans_le (setLIntegral_le_lintegral {y} h)
  have hpos : 0 < ∫⁻ z, h z ∂κ.cycleOccupation x :=
    (ENNReal.mul_pos hy (hx.cycleOccupation_singleton_pos_of_reaches (hreach y)).ne').trans_le
      (key _)
  have hle := key μ
  rw [hμ.apply_singleton_eq_top_of_reaches hμx (hreach y), ENNReal.mul_top hy] at hle
  rw [hμx, ENNReal.top_mul hpos.ne', top_le_iff.mp hle]

omit [NormedSpace ℝ E] in
/-- On an irreducible chain with {lean}`x` recurrent, a function integrable for an invariant measure
{lean}`μ` with $`0 < \mu(\{x\}) < \infty` is integrable for the cycle occupation measure of
{lean}`x`, which is $`\mu / \mu(\{x\})`. -/
theorem Invariant.integrable_cycleOccupation (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    (hμx₀ : μ {x} ≠ 0) (hμx : μ {x} ≠ ∞) {h : α → E} (hh : Integrable h μ) :
    Integrable h (κ.cycleOccupation x) := by
  refine (integrable_smul_measure (c := μ {x}) hμx₀ hμx).mp ?_
  rwa [← hμ.eq_smul_cycleOccupation hx hμx]

omit [NormedSpace ℝ E] in
/-- On an irreducible chain with {lean}`x` recurrent, the cycle sum of a function integrable for an
invariant measure {lean}`μ` with {lean}`μ {x} ≠ 0` is integrable for the chain started at {lean}`x`.
-/
theorem Invariant.integrable_cycleSum (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    (hμx₀ : μ {x} ≠ 0) {h : α → E} (hh : Integrable h μ) :
    Integrable (cycleSum x h) (markovChainLaw (Measure.dirac x) κ) := by
  rcases eq_or_ne (μ {x}) ∞ with hμx | hμx
  · simp [hμ.eq_zero_of_integrable_of_apply_singleton_eq_top hμx hh]
  exact Kernel.integrable_cycleSum (hμ.integrable_cycleOccupation hx hμx₀ hμx hh)

/-- *The cycle formula against an invariant measure*: on an irreducible chain with {lean}`x`
recurrent, every invariant measure {lean}`μ` integrates a {lean}`μ`-integrable function {lean}`h` to
{lean}`μ {x}` times the expected cycle sum of {lean}`h` under the chain started at {lean}`x`. -/
theorem Invariant.integral_eq_measureReal_smul_integral_cycleSum (hμ : κ.Invariant μ)
    (hx : κ.IsRecurrent x) {h : α → E} (hh : Integrable h μ) :
    ∫ y, h y ∂μ = μ.real {x} • ∫ w, cycleSum x h w ∂markovChainLaw (Measure.dirac x) κ := by
  rcases eq_or_ne (μ {x}) ∞ with hμx | hμx
  · simp [hμ.eq_zero_of_integrable_of_apply_singleton_eq_top hμx hh]
  have hμeq := hμ.eq_smul_cycleOccupation hx hμx
  rcases eq_or_ne (μ {x}) 0 with hμx₀ | hμx₀
  · rw [hμx₀, zero_smul] at hμeq
    simp [hμeq]
  rw [hx.integral_cycleSum (hμ.integrable_cycleOccupation hx hμx₀ hμx hh), measureReal_def,
    ← integral_smul_measure, ← hμeq]

end Irreducible

/-! ### The strong law for the sums over successive excursions -/

section Excursion

variable [Countable α] [CompleteSpace E]

/-- *The strong law for excursion sums.* At a recurrent state {lean}`x` of a chain on a countable
state space, let {lean}`h`, with values in a Banach space, be integrable for the cycle occupation
measure. The sums $`h(x) + \sum_{y \in \operatorname{excursion}(w, x, j)} h(y)` of {lean}`h` over
the successive return cycles of the chain started at {lean}`x` are independent copies of the cycle
sum of {lean}`h`, so their averages converge almost surely to
{lean}`∫ y, h y ∂(κ.cycleOccupation x)`. -/
theorem IsRecurrent.ae_tendsto_inv_smul_sum_excursion (hx : κ.IsRecurrent x) {h : α → E}
    (hh : Integrable h (κ.cycleOccupation x)) :
    ∀ᵐ w ∂markovChainLaw (Measure.dirac x) κ,
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ j ∈ range N, (h x + ((excursion w x j).map h).sum))
        atTop (𝓝 (∫ y, h y ∂κ.cycleOccupation x)) := by
  borelize E
  set P := markovChainLaw (Measure.dirac x) κ
  have hret : ∀ᵐ w ∂P, {n | w n = x}.Infinite :=
    (κ.ae_infinite_setOf_eq_markovChainLaw_dirac_iff x).mpr (isRecurrent_iff.mp hx)
  set G : List α → E := fun l => h x + (l.map h).sum
  set F : ℕ → (ℕ → α) → E := fun j => G ∘ excursionProcess (fun n (w : ℕ → α) => w n) x j
  have hF : ∀ j w, F j w = h x + ((excursion w x j).map h).sum := fun j w => by
    simp [F, G, excursionProcess_apply]
  have hG : Measurable G := Measurable.of_discrete
  have hexc : ∀ j, AEMeasurable (excursionProcess (fun n (w : ℕ → α) => w n) x j) P := fun j =>
    aemeasurable_excursionProcess (fun i => (measurable_pi_apply i).aemeasurable) x
      (measurableSet_singleton x) j
  have hlaw : ∀ j, P.map (excursionProcess (fun n (w : ℕ → α) => w n) x j) = excursionLaw κ x :=
    fun j => map_excursionProcess_eq_excursionLaw j
      (hret.mono fun _ hw => exists_visitCount_of_infinite hw (j + 1))
  have hindep : ProbabilityTheory.iIndepFun F P :=
    (iIndepFun_excursionProcess hret).comp (fun _ => G) fun _ => hG
  have hident : ∀ j, IdentDistrib (F j) (F 0) P P := fun j =>
    (IdentDistrib.mk (hexc j) (hexc 0) ((hlaw j).trans (hlaw 0).symm)).comp hG
  -- The sum over the first cycle is the cycle sum, whose law the cycle formula controls.
  have hF0 : F 0 =ᵐ[P] cycleSum x h := by
    filter_upwards [hx.ae_hittingAfter_one_ne_top, markovChainLaw_dirac_ae_apply_zero κ x]
      with w hw h0
    rw [hF]
    exact (cycleSum_eq_add_sum_excursion_zero h0 hw h).symm
  have hint : Integrable (F 0) P := (integrable_cycleSum hh).congr hF0.symm
  have hmean : ∫ w, F 0 w ∂P = ∫ y, h y ∂κ.cycleOccupation x := by
    rw [integral_congr_ae hF0, hx.integral_cycleSum hh]
  filter_upwards [strong_law_ae F hint (fun i j hij => hindep.indepFun hij) hident] with w hw
  rw [hmean] at hw
  simpa only [hF] using hw

end Excursion

end ProbabilityTheory.Kernel
