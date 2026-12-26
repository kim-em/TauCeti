/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.Kernel.Invariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The reversed output condition and the discrete output theorem

Let $`K` be a Markov kernel on a countable state space $`S` with measurable singletons, and let
$`\operatorname{mark} : S \to S \to C` sort the steps of a path into classes: step $`k` of $`\omega`
has class $`\operatorname{mark}(\omega(k), \omega(k + 1))`. Self-loops $`\omega (k + 1) = \omega k`
are steps too. Given a measure $`\pi` on $`S` and weights $`p : C \to \mathbb{R}\ge0\infty`, the
_reversed output condition_ {forward}`TauCeti.Probability.IsReversedOutput` π K mark p says that for
every class $`c` and state $`x` the flow
$`\sum_y [\operatorname{mark}(y, x) = c]\, \pi\{y\}\, K(y)\{x\}` into $`x` through steps of class
$`c` is $`p(c) \cdot \pi\{x\}`. The constant $`p(c)` does not depend on $`x`. Read backwards in time
from $`x`, the stationary chain then takes a step of class $`c` with probability $`p(c)`, whatever
$`x` is.

This is the uniformized form of Kelly's condition (3.10) for quasi-reversibility. The output
theorem below is the discrete-time core of the output theorems for queues and networks: the
condition holds, for instance, for the departures from a stable $`M/M/1` queue in uniformized time
(Burke's theorem) and for the exits from an open Jackson network. No reversibility of $`K` is
assumed.

## Main definitions

* {forward}`TauCeti.Probability.IsReversedOutput` π K mark p: the stationary flow into each state
  through steps of class $`c` is $`p(c)` times the mass of the state.

## Main statements

* {forward}`TauCeti.Probability.markovChainLaw_marks_eq`: *the discrete output theorem*. Under the
  reversed output condition, the paths of $`\operatorname{markovChainLaw}(\pi, K)` whose first $`T`
  steps have the classes $`w 0, \ldots, w (T - 1)` and whose state at time $`T` is $`x` have mass
  $`\left(\prod_k p(w(k))\right) \cdot \pi\{x\}`.
* {forward}`TauCeti.Probability.markovChainLaw_marks_mem_eq`: the same for the paths whose word of
  the first $`T` classes lies in a finite set $`W`, with mass
  $`\left(\sum_{w \in W} \prod_k p(w(k))\right) \cdot \pi\{x\}`.
* {forward}`TauCeti.Probability.markovChainLaw_marks_eq_mul_univ`: summed over the final state, the
  first $`T` steps have the classes $`w` with mass
  $`\left(\prod_k p(w(k))\right) \cdot \pi(\operatorname{univ})`.
* {forward}`TauCeti.Probability.IsReversedOutput.tsum_eq_one`: for a finite nonzero $`\pi`, the
  weights $`p` sum to $`1`.
* {forward}`TauCeti.Probability.IsReversedOutput.invariant`: when the weights $`p` sum to $`1`,
  $`\pi` is invariant for $`K`.

For a probability measure $`\pi`, these say that the classes of the first $`T` steps are
independent, each with law $`p`, that the state at time $`T` has law $`\pi`, and that the classes
are independent of that state.

## References

* F. P. Kelly, _Reversibility and Stochastic Networks_, Wiley, 1979: Section 3.2, (3.8), p. 66,
  and (3.10), p. 67, for quasi-reversibility; the proof of Theorem 3.6 (ii), p. 66, and
  Corollary 2.6, p. 52, for the independence of the output classes.
-/

public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TauCeti.Probability

variable {S C : Type*} [MeasurableSpace S]

/-- The *reversed output condition*: for every class $`c` and every state $`x`, the flow
$`\sum_y [\operatorname{mark}(y, x) = c]\, \pi\{y\}\, K(y)\{x\}` into $`x` through steps of class
$`c` is $`p(c) \cdot \pi\{x\}`. In the chain read backwards from $`x`, the next step has class $`c`
with probability $`p(c)`, whatever $`x` is. -/
def IsReversedOutput (π : Measure S) (K : Kernel S S) (mark : S → S → C) (p : C → ℝ≥0∞) :
    Prop :=
  ∀ c x, ∑' y, {y | mark y x = c}.indicator (fun y ↦ π {y} * K y {x}) y = p c * π {x}

/-- The equations defining {name}`IsReversedOutput`. -/
theorem isReversedOutput_iff {π : Measure S} {K : Kernel S S} {mark : S → S → C}
    {p : C → ℝ≥0∞} :
    IsReversedOutput π K mark p ↔
      ∀ c x, ∑' y, {y | mark y x = c}.indicator (fun y ↦ π {y} * K y {x}) y = p c * π {x} :=
  Iff.rfl

variable {π : Measure S} {K : Kernel S S} {mark : S → S → C} {p : C → ℝ≥0∞}

namespace IsReversedOutput

/-- Summed over the classes, the reversed output condition says that the total flow into {lean}`x`
is {lean}`(∑' c, p c) * π {x}`. -/
private theorem tsum_mul_apply_singleton (h : IsReversedOutput π K mark p) (x : S) :
    ∑' y, π {y} * K y {x} = (∑' c, p c) * π {x} := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← h _ x]
  rw [tsum_comm]
  refine tsum_congr fun y ↦ ?_
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  exact (tsum_ite_eq' (mark y x) fun _ ↦ π {y} * K y {x}).symm

/-- For a finite nonzero measure {lean}`π` and a Markov kernel, the class weights of the reversed
output condition sum to $`1`: summing the condition over the classes and the states gives
{lean}`π Set.univ = (∑' c, p c) * π Set.univ`. -/
theorem tsum_eq_one [Countable S] [MeasurableSingletonClass S] [IsFiniteMeasure π] [NeZero π]
    [IsMarkovKernel K] (h : IsReversedOutput π K mark p) : ∑' c, p c = 1 := by
  have key : (∑' c, p c) * π Set.univ = π Set.univ := by
    calc (∑' c, p c) * π Set.univ = ∑' x, ∑' y, π {y} * K y {x} := by
          rw [← Measure.tsum_apply_singleton π, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun x ↦ (h.tsum_mul_apply_singleton x).symm
      _ = ∑' y, π {y} * ∑' x, K y {x} := by
          rw [tsum_comm]
          exact tsum_congr fun y ↦ ENNReal.tsum_mul_left
      _ = π Set.univ := by
          simp_rw [Measure.tsum_apply_singleton, measure_univ, mul_one,
            Measure.tsum_apply_singleton]
  have h0 : π Set.univ ≠ 0 := by simpa using NeZero.ne π
  exact (ENNReal.mul_eq_right h0 (measure_ne_top π _)).mp key

/-- If the class weights of the reversed output condition sum to $`1`, then {lean}`π` is invariant
for {lean}`K`. No finiteness of {lean}`π` is needed. -/
theorem invariant [Countable S] [MeasurableSingletonClass S] (h : IsReversedOutput π K mark p)
    (hp : ∑' c, p c = 1) : K.Invariant π :=
  Kernel.invariant_iff_singleton.mpr fun x ↦ by rw [h.tsum_mul_apply_singleton x, hp, one_mul]

end IsReversedOutput

/-- *One more step.* The paths whose first $`T + 1` steps have the classes {lean}`w` and whose state
at time $`T + 1` is {lean}`x` are those whose first {lean}`T` steps have the classes
$`w 0, \ldots, w (T - 1)`, whose state $`y` at time {lean}`T` has a step into {lean}`x` of class
{lean}`w (Fin.last T)`, and which then step from $`y` to {lean}`x`. This recursion holds for every
initial measure.
-/
private theorem markovChainLaw_marks_succ [Countable S] [MeasurableSingletonClass S]
    [IsMarkovKernel K] (T : ℕ) (w : Fin (T + 1) → C) (x : S) :
    markovChainLaw π K
        {ω | (∀ k : Fin (T + 1), mark (ω k) (ω ((k : ℕ) + 1)) = w k) ∧ ω (T + 1) = x} =
      ∑' y, {y | mark y x = w (Fin.last T)}.indicator (fun y ↦ markovChainLaw π K
        {ω | (∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k.castSucc) ∧ ω T = y} *
          K y {x}) y := by
  -- The classes of the first `T` steps and the class of the step into `x` are read off the
  -- history up to time `T`; the last step is then one `K`-step out of `ω T`.
  set B : Set (ℕ → S) := {ω | (∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k.castSucc) ∧
    mark (ω T) x = w (Fin.last T)} with hB_def
  have hB : MeasurableSet[Filtration.piLE T] B := by
    rw [Filtration.piLE_eq_comap_prefix]
    refine ⟨{v : Fin (T + 1) → S | (∀ k : Fin T, mark (v k.castSucc) (v k.succ) =
      w k.castSucc) ∧ mark (v (Fin.last T)) x = w (Fin.last T)}, .of_discrete, ?_⟩
    ext ω
    simp [hB_def]
  have hset : {ω : ℕ → S | (∀ k : Fin (T + 1), mark (ω k) (ω ((k : ℕ) + 1)) = w k) ∧
      ω (T + 1) = x} = B ∩ (fun ω ↦ ω (T + 1)) ⁻¹' {x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last, hB_def]
    constructor <;> rintro ⟨⟨hk, hl⟩, rfl⟩ <;> exact ⟨⟨hk, hl⟩, rfl⟩
  -- The part of `B` where the chain is at `y` at time `T` is the event with the first `T` classes
  -- and state `y` when the step from `y` into `x` has the last class, and is empty otherwise.
  have hpiece (y : S) : (Measure.map (fun ω : ℕ → S ↦ ω T) ((markovChainLaw π K).restrict B))
      {y} = {y | mark y x = w (Fin.last T)}.indicator (fun y ↦ markovChainLaw π K
        {ω | (∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k.castSucc) ∧ ω T = y}) y := by
    rw [Measure.map_apply (measurable_pi_apply T) (measurableSet_singleton y),
      Measure.restrict_apply ((measurableSet_singleton y).preimage (measurable_pi_apply T))]
    by_cases hy : mark y x = w (Fin.last T)
    · rw [Set.indicator_of_mem (by exact hy)]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hB_def,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, hk, -⟩
        exact ⟨hk, rfl⟩
      · rintro ⟨hk, rfl⟩
        exact ⟨rfl, hk, hy⟩
    · rw [Set.indicator_of_notMem (by exact hy)]
      refine measure_mono_null (fun ω hω ↦ ?_) measure_empty
      obtain ⟨hωy, -, hl⟩ := hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hωy
      exact hy (hωy ▸ hl)
  rw [hset, Measure.markovChainLaw_inter_preimage_eval_add π K T 1 hB
      (measurableSet_singleton x), pow_one,
    ← lintegral_map (f := fun y ↦ K y {x}) (Measurable.of_discrete) (measurable_pi_apply T),
    lintegral_countable']
  refine tsum_congr fun y ↦ ?_
  classical
  rw [hpiece]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs <;> ring

/-- *The discrete output theorem.* Under the reversed output condition, the mass under
{lean}`markovChainLaw π K` of the paths whose first {lean}`T` steps have the classes
$`w 0, \ldots, w (T - 1)` and whose state at time {lean}`T` is {lean}`x` is
{lean}`(∏ k, p (w k)) * π {x}`. With {name}`TauCeti.Probability.IsReversedOutput.tsum_eq_one` and
{name}`TauCeti.Probability.IsReversedOutput.invariant`, for a probability measure {lean}`π` this
says that the classes of the first {lean}`T` steps are independent, each with law {lean}`p`, and
independent of the state at time {lean}`T`. -/
theorem markovChainLaw_marks_eq [Countable S] [MeasurableSingletonClass S] [IsMarkovKernel K]
    (h : IsReversedOutput π K mark p) (T : ℕ) (w : Fin T → C) (x : S) :
    markovChainLaw π K
        {ω | (∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k) ∧ ω T = x} =
      (∏ k, p (w k)) * π {x} := by
  induction T generalizing x with
  | zero =>
    have hset : {ω : ℕ → S | (∀ k : Fin 0, mark (ω k) (ω ((k : ℕ) + 1)) = w k) ∧ ω 0 = x} =
        (fun ω ↦ ω 0) ⁻¹' {x} := by
      ext ω
      simp
    rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x),
      markovChainLaw_map_eval_zero]
    simp
  | succ T ih =>
    -- By the induction hypothesis the sum of `markovChainLaw_marks_succ` is the flow into `x`
    -- through steps of the last class, times the product over the first `T` classes.
    have ih' (y : S) := ih (w ∘ Fin.castSucc) y
    simp only [Function.comp_apply] at ih'
    simp_rw [markovChainLaw_marks_succ, ih']
    rw [Fin.prod_univ_castSucc, mul_assoc, ← h (w (Fin.last T)) x, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun y ↦ ?_
    classical
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> ring

/-- The paths whose first {lean}`T` steps have the classes $`w 0, \ldots, w (T - 1)` and whose state
at time {lean}`T` is {lean}`x` form a measurable set. -/
theorem measurableSet_marks_eq [Countable S] [MeasurableSingletonClass S] (T : ℕ)
    (w : Fin T → C) (x : S) :
    MeasurableSet
      {ω : ℕ → S | (∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k) ∧ ω T = x} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine .inter (.iInter fun k ↦ ?_) ((measurableSet_singleton x).preimage
    (measurable_pi_apply T))
  have hpair : Measurable fun ω : ℕ → S ↦ (ω k, ω ((k : ℕ) + 1)) := by fun_prop
  exact hpair (MeasurableSet.of_discrete : MeasurableSet {q : S × S | mark q.1 q.2 = w k})

/-- *The discrete output theorem for sets of class words.* Under the reversed output condition, the
mass under {lean}`markovChainLaw π K` of the paths whose word of classes of the first {lean}`T`
steps lies in the finite set {lean}`W` and whose state at time {lean}`T` is {lean}`x` is
{lean}`(∑ w ∈ W, ∏ k, p (w k)) * π {x}`. -/
theorem markovChainLaw_marks_mem_eq [Countable S] [MeasurableSingletonClass S] [IsMarkovKernel K]
    (h : IsReversedOutput π K mark p) (T : ℕ) (W : Finset (Fin T → C)) (x : S) :
    markovChainLaw π K
        {ω | (fun k : Fin T ↦ mark (ω k) (ω ((k : ℕ) + 1))) ∈ W ∧ ω T = x} =
      (∑ w ∈ W, ∏ k, p (w k)) * π {x} := by
  -- Sum the masses of the fibres of the joint label `ω ↦ (word, ω T)` over the pairs `(w, x)`.
  have hfib (w : Fin T → C) : (fun ω : ℕ → S ↦ ((fun k : Fin T ↦ mark (ω k) (ω ((k : ℕ) + 1))),
      ω T)) ⁻¹' {(w, x)} = {ω | (∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k) ∧ ω T = x} := by
    ext ω
    simp [funext_iff]
  have hset : {ω : ℕ → S | (fun k : Fin T ↦ mark (ω k) (ω ((k : ℕ) + 1))) ∈ W ∧ ω T = x} =
      (fun ω ↦ ((fun k : Fin T ↦ mark (ω k) (ω ((k : ℕ) + 1))), ω T)) ⁻¹'
        ↑(W.map (Function.Embedding.sectL _ x)) := by
    ext ω
    simp [@eq_comm _ x]
  rw [hset, ← sum_measure_preimage_singleton _ ?_, Finset.sum_map, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun w _ ↦ by
      rw [Function.Embedding.sectL_apply, hfib, markovChainLaw_marks_eq h T w x]
  · simp only [Finset.mem_map]
    rintro _ ⟨w, -, rfl⟩
    rw [Function.Embedding.sectL_apply, hfib]
    exact measurableSet_marks_eq T w x

/-- *The classes of the first steps.* Under the reversed output condition, the mass under
{lean}`markovChainLaw π K` of the paths whose first {lean}`T` steps have the classes
$`w 0, \ldots, w (T - 1)` is $`\left(\prod_k p(w(k))\right) \cdot \pi(\operatorname{univ})`. -/
theorem markovChainLaw_marks_eq_mul_univ [Countable S] [MeasurableSingletonClass S]
    [IsMarkovKernel K] (h : IsReversedOutput π K mark p) (T : ℕ) (w : Fin T → C) :
    markovChainLaw π K {ω | ∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k} =
      (∏ k, p (w k)) * π Set.univ := by
  -- Split the event by the state at time `T`.
  have hcell (x : S) : {ω : ℕ → S | ∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k} ∩
      (fun ω ↦ ω T) ⁻¹' {x} =
        {ω | (∀ k : Fin T, mark (ω k) (ω ((k : ℕ) + 1)) = w k) ∧ ω T = x} :=
    Set.ext fun _ ↦ Iff.rfl
  rw [← tsum_measure_inter_preimage_singleton (measurable_pi_apply T)]
  simp_rw [hcell, markovChainLaw_marks_eq h]
  rw [ENNReal.tsum_mul_left, Measure.tsum_apply_singleton]

end TauCeti.Probability
