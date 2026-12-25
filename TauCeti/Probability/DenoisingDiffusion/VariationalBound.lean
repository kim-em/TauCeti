/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.DenoisingDiffusion.ForwardChain

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainPath
import scripts.DocRoles

set_option doc.verso true

/-!
# The model path of a denoising diffusion model and the path divergence

A denoising diffusion model generates data by running a Markov chain backwards in time: it draws
$`x_T` from a prior $`\pi` and then $`x_{t-1}` from a reverse model kernel $`\kappa t` at $`x_t`,
for $`t = T, \ldots, 1`. Indexed by the reversed time $`n = T - t`, this is the Markov chain started
from $`\pi` whose step $`n` uses $`\kappa (T - n)`. Its law on paths indexed by the forward time is
$`\operatorname{modelPath}(\pi, \kappa, T)`, the transport of that chain's path law by
{forward}`TauCeti.Probability.reverseIndex` at $`T`. The generated data is the state at time $`0`.

The variational bound says that the relative entropy from the data law $`\mu_0` to the law of the
generated data is at most the relative entropy between the forward noising path law and the model
path law. It is the data processing inequality for evaluation at time $`0`, since the forward chain
starts from $`\mu_0` for every sequence of noise levels. Minimizing the path divergence over models
is how denoising diffusion models are trained.

The reverse kernels of the forward chain,
$`\operatorname{IsReverseKernel}(\mu_0, \beta, T, \operatorname{rev})`, are conditional laws of the
state at time $`t - 1` given the state at time $`t`. They exist because the state space is standard
Borel, and they are the transitions that the reverse model kernels $`\kappa t` approximate. Read
backwards in time, the forward chain is the Markov chain started from its law at time $`T` whose
steps are the reverse kernels: it is the model path with prior
$`\operatorname{forwardMarginal}(\mu_0, \beta, T)` and reverse model kernels
$`\operatorname{rev}(t)`. So the path divergence splits, by the chain rule for relative entropy
along Markov chains, into the divergence of the priors and one divergence of reverse transitions per
step.

## Main definitions

* {forward}`TauCeti.Probability.modelPath`: the law, on paths indexed by the forward time, of the
  chain that starts at time $`T` from $`\pi` and steps from time $`t` to time $`t - 1` by
  $`\kappa t`.
* {forward}`TauCeti.Probability.IsReverseKernel`: the kernels $`\operatorname{rev}(t)` are
  conditional laws of the state at time $`t - 1` given the state at time $`t` under the forward path
  law.

## Main results

* {forward}`TauCeti.Probability.modelPath_map_reverseIndex`: read back by
  $`\operatorname{reverseIndex}(T)`, the model path is the path law of the chain with steps
  $`\kappa (T - n)` started from $`\pi`.
* {forward}`TauCeti.Probability.modelPath_map_pathEval`: the state of the model path at time
  $`t \le T` has the law of the reversed chain after $`T - t` steps; in particular it is $`\pi` at
  time $`T`.
* {forward}`TauCeti.Probability.exists_isReverseKernel`: the forward chain has Markov reverse
  kernels.
* {forward}`TauCeti.Probability.forwardPath_reverse`: *the reverse Markov property*, read backwards
  by $`\operatorname{reverseIndex}(T)` the forward chain is the Markov chain started from its law at
  time $`T` whose steps are the reverse kernels.
* {forward}`TauCeti.Probability.modelPath_forwardMarginal_eq_forwardPath`: the model path with the
  reverse kernels as model kernels and the law of the forward chain at time $`T` as prior is the
  forward path law.
* {forward}`TauCeti.Probability.klDiv_forwardPath_eq`: *the chain rule for the path divergence*,
  $`\operatorname{klDiv}(\operatorname{forwardPath}(\mu_0, \beta, T), \operatorname{modelPath}(\pi, \kappa, T))`
  is the divergence of the law at time $`T` from the prior plus, for $`1 \le t \le T`, the
  divergence of the reverse kernel $`\operatorname{rev}(t)` from the model kernel $`\kappa t`
  averaged over the law at time $`t`.
* {forward}`TauCeti.Probability.klDiv_le_klDiv_forwardPath`: *the variational bound*
  $`\operatorname{klDiv}(\mu_0, \text{law of the generated data}) \le \operatorname{klDiv}(\operatorname{forwardPath}(\mu_0, \beta, T), \operatorname{modelPath}(\pi, \kappa, T))`.

## References

* J. Sohl-Dickstein, E. Weiss, N. Maheswaranathan and S. Ganguli, *Deep unsupervised learning using
  nonequilibrium thermodynamics*, ICML 2015, Section 2.4.
* J. Ho, A. Jain and P. Abbeel, _Denoising diffusion probabilistic models_, NeurIPS 2020,
  equations (1), (3) and (16).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset

namespace TauCeti.Probability

section ModelPath

variable {E : Type*} [MeasurableSpace E]

/-- The law of the model path of a denoising diffusion model through time {lean}`T`, on paths
indexed by the forward time: the state at time {lean}`T` is drawn from the prior {lean}`π`, and the
state at time $`t - 1` from the reverse kernel $`\kappa t` at the state at time $`t`, for
$`t = T, \ldots, 1`. It is the path law of the chain with steps $`\kappa (T - n)` started from
{lean}`π`, read backwards by $`\operatorname{reverseIndex}(T)`. -/
noncomputable def modelPath (π : Measure E) (κ : ℕ → Kernel E E) (T : ℕ) :
    Measure (Iic T → E) :=
  (chainPath π (fun n ↦ κ (T - n)) T).map (reverseIndex T)

/-- Unfolding lemma for {name}`modelPath`. -/
theorem modelPath_def (π : Measure E) (κ : ℕ → Kernel E E) (T : ℕ) :
    modelPath π κ T = (chainPath π (fun n ↦ κ (T - n)) T).map (reverseIndex T) := (rfl)

instance (π : Measure E) [IsFiniteMeasure π] (κ : ℕ → Kernel E E) [∀ t, IsFiniteKernel (κ t)]
    (T : ℕ) : IsFiniteMeasure (modelPath π κ T) := by
  rw [modelPath_def]
  infer_instance

instance (π : Measure E) [IsProbabilityMeasure π] (κ : ℕ → Kernel E E)
    [∀ t, IsMarkovKernel (κ t)] (T : ℕ) : IsProbabilityMeasure (modelPath π κ T) := by
  rw [modelPath_def]
  infer_instance

/-- Reading the model path forwards in the reversed time gives back the path law of the chain with
steps $`\kappa (T - n)` started from {lean}`π`. -/
@[simp]
theorem modelPath_map_reverseIndex (π : Measure E) (κ : ℕ → Kernel E E) (T : ℕ) :
    (modelPath π κ T).map (reverseIndex T) = chainPath π (fun n ↦ κ (T - n)) T := by
  rw [modelPath_def, Measure.map_map (reverseIndex T).measurable (reverseIndex T).measurable]
  simp only [Function.comp_def, reverseIndex_reverseIndex, Measure.map_id']

/-- The state of the model path at time $`t \le T` has the law of the reversed chain after $`T - t`
steps. -/
@[simp]
theorem modelPath_map_pathEval (π : Measure E) (κ : ℕ → Kernel E E) [∀ t, IsMarkovKernel (κ t)]
    {T t : ℕ} (ht : t ≤ T) :
    (modelPath π κ T).map (pathEval t ht) = chainMarginal π (fun n ↦ κ (T - n)) (T - t) := by
  rw [modelPath_def, Measure.map_map (measurable_pathEval t ht) (reverseIndex T).measurable,
    ← chainPath_map_pathEval π (fun n ↦ κ (T - n)) (Nat.sub_le T t)]
  congr 1
  funext x
  exact pathEval_reverseIndex ht x

/-- The model path starts at time {lean}`T` from the prior {lean}`π`. -/
theorem modelPath_map_pathEval_self (π : Measure E) (κ : ℕ → Kernel E E)
    [∀ t, IsMarkovKernel (κ t)] (T : ℕ) :
    (modelPath π κ T).map (pathEval T le_rfl) = π := by
  rw [modelPath_map_pathEval, Nat.sub_self, chainMarginal_zero]

end ModelPath

variable {ι : Type*} [Fintype ι]

/-- The kernels $`\operatorname{rev}(t)` reverse the forward chain through time {lean}`T`: for
$`1 \le t \le T`, the joint law of the states at times $`t` and $`t - 1` under
{lean}`forwardPath μ₀ β T` is
$`\operatorname{forwardMarginal}(\mu_0, \beta, t) \otimes_{m} \operatorname{rev}(t)`, so that
$`\operatorname{rev}(t)` is a conditional law of the state at time $`t - 1` given the state at time
$`t`. For a finite initial law and a noise schedule with levels in $`[0, 1]` such kernels exist
({forward}`exists_isReverseKernel`). -/
def IsReverseKernel (μ₀ : Measure (EuclideanSpace ℝ ι)) (β : ℕ → ℝ) (T : ℕ)
    (rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) : Prop :=
  ∀ t (_ : 1 ≤ t) (ht : t ≤ T),
    (forwardPath μ₀ β T).map (fun x ↦ (pathEval t ht x, pathEval (t - 1) ((t.sub_le 1).trans ht) x))
      = forwardMarginal μ₀ β t ⊗ₘ rev t

/-- Unfolding lemma for {name}`IsReverseKernel`. -/
theorem isReverseKernel_iff {μ₀ : Measure (EuclideanSpace ℝ ι)} {β : ℕ → ℝ} {T : ℕ}
    {rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} :
    IsReverseKernel μ₀ β T rev ↔ ∀ t (_ : 1 ≤ t) (ht : t ≤ T),
      (forwardPath μ₀ β T).map
          (fun x ↦ (pathEval t ht x, pathEval (t - 1) ((t.sub_le 1).trans ht) x)) =
        forwardMarginal μ₀ β t ⊗ₘ rev t :=
  Iff.rfl

/-- For a noise schedule with levels in $`[0, 1]` and a finite initial law, the forward chain
has Markov reverse kernels: the conditional laws of the state at time $`t - 1` given the state at
time $`t`. -/
theorem exists_isReverseKernel (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀]
    {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (T : ℕ) :
    ∃ rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι),
      (∀ t, IsMarkovKernel (rev t)) ∧ IsReverseKernel μ₀ β T rev := by
  refine ⟨fun t ↦ if ht : t ≤ T then condDistrib (pathEval (t - 1) ((t.sub_le 1).trans ht))
    (pathEval t ht) (forwardPath μ₀ β T) else Kernel.id, fun t ↦ ?_, fun t _ ht ↦ ?_⟩
  · dsimp only
    split_ifs <;> infer_instance
  · simp only [ht, ↓reduceDIte]
    rw [← forwardPath_map_eval μ₀ hβ ht,
      compProd_map_condDistrib (by fun_prop) (by fun_prop)]

/-- *The variational bound* of a denoising diffusion model. The relative entropy from the data law
{lean}`μ₀` to the law at time $`0` of the model path, which is the law of the generated data, is at
most the relative entropy between the forward noising path law and the model path law. This holds
for every sequence {lean}`β` of noise levels. -/
theorem klDiv_le_klDiv_forwardPath (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀]
    (β : ℕ → ℝ) (π : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure π]
    (κ : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [∀ t, IsFiniteKernel (κ t)]
    (T : ℕ) :
    klDiv μ₀ ((modelPath π κ T).map (pathEval 0 (Nat.zero_le T))) ≤
      klDiv (forwardPath μ₀ β T) (modelPath π κ T) := by
  simpa only [forwardPath_map_eval_zero] using
    klDiv_map_le (forwardPath μ₀ β T) (modelPath π κ T) (measurable_pathEval 0 (Nat.zero_le T))

/-- *The reverse Markov property* of the forward chain. For a noise schedule with levels in
$`[0, 1]` and reverse kernels {lean}`rev`, the forward path law through time {lean}`T` read
backwards by $`\operatorname{reverseIndex}(T)` is the law of the Markov chain started from the law
{lean}`forwardMarginal μ₀ β T` of the state at time {lean}`T` whose step $`n` is
$`\operatorname{rev}(T - n)`, from time $`T - n` to time $`T - n - 1`. -/
theorem forwardPath_reverse (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀] {β : ℕ → ℝ}
    (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {T : ℕ}
    {rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [∀ t, IsMarkovKernel (rev t)]
    (hrev : IsReverseKernel μ₀ β T rev) :
    (forwardPath μ₀ β T).map (reverseIndex T) =
      chainPath (forwardMarginal μ₀ β T) (fun n ↦ rev (T - n)) T := by
  rw [forwardPath_def, chainPath_map_reverseIndex _ _ (fun t ↦ rev (t + 1)) fun t ht ↦ ?_,
    chainMarginal_noiseKernel μ₀ hβ]
  · exact chainPath_congr _ fun n hn ↦ congrArg rev (by lia)
  · rw [← chainPath_map_pair_succ_swap μ₀ _ ht, chainMarginal_noiseKernel μ₀ hβ]
    simpa only [forwardPath_def, pathEval_apply, Nat.add_sub_cancel] using
      isReverseKernel_iff.mp hrev (t + 1) (by lia) ht

/-- The model path whose prior is the law of the forward chain at time {lean}`T` and whose model
kernels are reverse kernels of the forward chain is the forward path law: such a model reproduces
the forward chain, and in particular generates the data law {lean}`μ₀` at time $`0`. -/
theorem modelPath_forwardMarginal_eq_forwardPath (μ₀ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₀]
    {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) {T : ℕ}
    {rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [∀ t, IsMarkovKernel (rev t)]
    (hrev : IsReverseKernel μ₀ β T rev) :
    modelPath (forwardMarginal μ₀ β T) rev T = forwardPath μ₀ β T := by
  rw [modelPath_def, ← forwardPath_reverse μ₀ hβ hrev,
    Measure.map_map (reverseIndex T).measurable (reverseIndex T).measurable]
  simp only [Function.comp_def, reverseIndex_reverseIndex, Measure.map_id']

/-- *The chain rule for the path divergence* of a denoising diffusion model. For a noise schedule
with levels in $`[0, 1]`, Markov reverse kernels {lean}`rev` of the forward chain and Markov model
kernels {lean}`κ`, the relative entropy between the forward path law and the model path law through
time {lean}`T` is the relative entropy of the law at time {lean}`T` from the prior {lean}`π`, plus,
for each step $`1 \le t \le T`, the relative entropy of the reverse kernel $`\operatorname{rev}(t)`
from the model kernel $`\kappa t` averaged over the law
$`\operatorname{forwardMarginal}(\mu_0, \beta, t)` of the state at time $`t`. -/
theorem klDiv_forwardPath_eq (μ₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ₀]
    {β : ℕ → ℝ} (hβ : ∀ s, 1 ≤ s → 0 ≤ β s ∧ β s ≤ 1) (π : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure π] (κ : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    [∀ t, IsMarkovKernel (κ t)] {T : ℕ}
    {rev : ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)} [∀ t, IsMarkovKernel (rev t)]
    (hrev : IsReverseKernel μ₀ β T rev) :
    klDiv (forwardPath μ₀ β T) (modelPath π κ T) =
      klDiv (forwardMarginal μ₀ β T) π + ∑ t ∈ Icc 1 T,
        klDiv (forwardMarginal μ₀ β t ⊗ₘ rev t) (forwardMarginal μ₀ β t ⊗ₘ κ t) := by
  -- Read both paths backwards: they become Markov chains started from the law at time `T` and
  -- from `π`, with steps `rev (T - n)` and `κ (T - n)`.
  rw [← Measure.klDiv_map_measurableEquiv _ _ (reverseIndex T), forwardPath_reverse μ₀ hβ hrev,
    modelPath_map_reverseIndex, klDiv_chainPath]
  -- The reversed chain is at time `n` in the state of the forward chain at time `T - n`.
  have hmarg : ∀ n ≤ T, chainMarginal (forwardMarginal μ₀ β T) (fun n ↦ rev (T - n)) n =
      forwardMarginal μ₀ β (T - n) := by
    intro n hn
    rw [← chainPath_map_pathEval _ _ hn, ← forwardPath_reverse μ₀ hβ hrev,
      Measure.map_map (measurable_pathEval _ _) (reverseIndex T).measurable,
      ← forwardPath_map_eval μ₀ hβ (Nat.sub_le T n)]
    congr 1
    funext x
    exact pathEval_reverseIndex hn x
  congr 1
  refine sum_nbij' (fun n ↦ T - n) (fun t ↦ T - t) ?_ ?_ ?_ ?_ ?_ <;> intro n hn <;>
    simp only [mem_range, mem_Icc] at hn ⊢
  · lia
  · lia
  · lia
  · lia
  · rw [hmarg n hn.le]

end TauCeti.Probability
