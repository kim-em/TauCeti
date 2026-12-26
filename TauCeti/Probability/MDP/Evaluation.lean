/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.FiniteHorizon
public import TauCeti.Probability.MDP.Optimality
public import TauCeti.Probability.MDP.StationaryKernel
public import TauCeti.Probability.MarkovChain.StateAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Expected returns of stationary policies and optimality among all policies

The value $`V^\pi = \operatorname{value}(M, \gamma, \pi)` of a randomized stationary policy $`\pi`
is defined analytically, as the fixed point of the Bellman evaluation operator $`T^\pi`, given by
{name}`TauCeti.MDP.bellmanEval` of $`M` at $`\gamma` and $`\pi`, while its expected discounted
return $`\operatorname{expectedReturn}(M, \gamma, \operatorname{ofStationary}(\pi), s)`
({name}`TauCeti.MDP.expectedReturn`, {name}`TauCeti.HistoryPolicy.ofStationary`) is an integral
against the trajectory law built by the Ionescu–Tulcea construction. This file identifies the two,
and describes the state process of a stationary policy as a Markov chain.

The $`N`-step return of $`\operatorname{ofStationary}(\pi)` with terminal value $`g` is
$`(T^{\pi})^N g`
({name (full := TauCeti.MDP.finiteReturn_ofStationary_eq_iterate_bellmanEval)}`MDP.finiteReturn_ofStationary_eq_iterate_bellmanEval`),
for every discount. For $`\gamma < 1` the $`N`-step returns with terminal value $`0` converge to the
expected discounted return and the iterates $`(T^{\pi})^N 0` converge to $`V^{\pi}`, so the two
agree.

The same limit applied to backward induction shows that, for $`\gamma < 1`, no history-dependent
randomized policy has an expected discounted return above the optimal value $`V^\star`, given by
{name}`TauCeti.MDP.optimalValue` of $`M` at $`\gamma`, since the $`N`-step returns are at most
$`T^N 0`, which converges to $`V^\star`. A deterministic stationary policy greedy for $`V^\star` has
value $`V^\star`, hence expected return $`V^\star`, so $`V^\star(s)` is the largest expected return
from $`s`.

Under a stationary policy the trajectory is the Markov chain on state-action pairs that draws the
next state from the transition kernel and then the next action from $`\pi` at that state
({name (full := TauCeti.HistoryPolicy.trajLaw_ofStationary)}`HistoryPolicy.trajLaw_ofStationary`).
Its states alone form the Markov chain of the state kernel
$`\operatorname{stationaryKernel}(M, \pi)` ({name}`TauCeti.MDP.stationaryKernel`)
({forward (full := TauCeti.MDP.trajLaw_ofStationary_map_state)}`MDP.trajLaw_ofStationary_map_state`).

## Main results

* {forward (full := TauCeti.MDP.expectedReturn_eq_value)}`MDP.expectedReturn_eq_value`: for
  $`\gamma < 1` the expected discounted return of a stationary policy is its value.
* {forward (full := TauCeti.MDP.trajLaw_ofStationary_map_state)}`MDP.trajLaw_ofStationary_map_state`:
  the state process of a stationary policy is the Markov chain of its state kernel.
* {forward (full := TauCeti.MDP.expectedReturn_le_optimalValue)}`MDP.expectedReturn_le_optimalValue`:
  for $`\gamma < 1` every history-dependent randomized policy has expected discounted return at most
  $`V^\star`.
* {forward (full := TauCeti.MDP.isGreatest_expectedReturn)}`MDP.isGreatest_expectedReturn`,
  {forward (full := TauCeti.MDP.iSup_expectedReturn)}`MDP.iSup_expectedReturn`: for $`\gamma < 1`,
  $`V^\star(s)` is the largest expected discounted return from $`s`.

## References

* M. L. Puterman, _Markov decision processes: discrete stochastic dynamic programming_, Wiley,
  1994, Theorem 6.1.1 and Section 6.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology TauCeti.Probability
open scoped NNReal ENNReal

namespace TauCeti

namespace MDP

open HistoryPolicy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] (M : MDP S A)

/-! ### The state process of a stationary policy -/

section StateProcess

variable [Countable A]

/-- Drawing an action from $`\pi s` and then the next state from the transition kernel gives the
state kernel of {lean}`π`. -/
theorem snd_ofPMF_compProd_transKernel (π : S → PMF A) :
    (Kernel.ofPMF π ⊗ₖ M.transKernel).snd = M.stationaryKernel π := by
  ext s t ht
  rw [Kernel.snd_apply' _ _ ht, Kernel.compProd_apply (measurable_snd ht), stationaryKernel_apply,
    PMF.toMeasure_bind, Measure.bind_apply ht (Kernel.aemeasurable _), Kernel.ofPMF_apply]
  simp [transKernel_apply, Kernel.ofPMF_apply, Set.preimage_preimage]

/-- *The state process of a stationary policy* {lean}`π` is the Markov chain of the state kernel of
{lean}`π` started at the initial state. -/
theorem trajLaw_ofStationary_map_state (π : S → PMF A) (s : S) :
    ((ofStationary π).trajLaw M.transKernel s).map (fun x n ↦ (x n).1) =
      markovChainLaw (Measure.dirac s) (M.stationaryKernel π) := by
  rw [trajLaw_ofStationary, Measure.markovChainLaw_compProd_map_fst]
  simp_rw [snd_ofPMF_compProd_transKernel]

end StateProcess

/-! ### Policy evaluation -/

section Evaluation

variable [Fintype A]

/-- *The value of a stationary policy is its expected return.* For $`\gamma < 1`, the expected
discounted return of {lean}`ofStationary π` from {lean}`s` is the value $`V^{\pi} s`, the fixed
point of the evaluation operator {lean}`M.bellmanEval γ π`. -/
theorem expectedReturn_eq_value {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) (s : S) :
    M.expectedReturn γ (ofStationary π) s = M.value γ π s := by
  refine tendsto_nhds_unique (M.tendsto_finiteReturn (ofStationary π) s hγ) ?_
  have h (N : ℕ) : M.finiteReturn γ N 0 (ofStationary π) s = (M.bellmanEval γ π)^[N] 0 s := by
    rw [← M.finiteReturn_ofStationary_eq_iterate_bellmanEval γ N 0 π s, FunLike.coe_zero]
  simp only [h]
  exact (((continuous_apply s).comp lp.uniformContinuous_coe.continuous).tendsto _).comp
    (M.tendsto_iterate_bellmanEval hγ π 0)

end Evaluation

/-! ### Optimality among history-dependent policies -/

section Optimality

variable [Finite A] [Nonempty A]

/-- *The optimal value dominates every policy.* For $`\gamma < 1`, no history-dependent randomized
policy has an expected discounted return above the optimal value $`V^\star`, given by
{name}`TauCeti.MDP.optimalValue` of $`M` at $`\gamma`. -/
theorem expectedReturn_le_optimalValue {γ : ℝ≥0} (hγ : γ < 1) (π : HistoryPolicy S A) (s : S) :
    M.expectedReturn γ π s ≤ M.optimalValue γ s := by
  have h (N : ℕ) : M.finiteReturn γ N 0 π s ≤ (M.bellman γ)^[N] 0 s := by
    simpa only [FunLike.coe_zero] using M.finiteReturn_le_iterate_bellman γ N 0 π s
  exact le_of_tendsto_of_tendsto' (M.tendsto_finiteReturn π s hγ)
    ((((continuous_apply s).comp lp.uniformContinuous_coe.continuous).tendsto _).comp
      (M.tendsto_iterate_bellman hγ 0)) h

/-- *The optimal value is the largest expected return.* For $`\gamma < 1` and every state {lean}`s`,
$`V^\star(s)` is the largest expected discounted return from {lean}`s` of a history-dependent
randomized policy. -/
theorem isGreatest_expectedReturn {γ : ℝ≥0} (hγ : γ < 1) (s : S) :
    IsGreatest (Set.range fun π : HistoryPolicy S A ↦ M.expectedReturn γ π s)
      (M.optimalValue γ s) := by
  have := Fintype.ofFinite A
  -- The maximum is attained by `ofStationary (ofDet d)` for a deterministic `d` with value `V⋆`.
  obtain ⟨d, hd⟩ := M.exists_value_ofDet_eq_optimalValue hγ
  exact ⟨⟨ofStationary (ofDet d), (M.expectedReturn_eq_value hγ _ s).trans (by rw [hd])⟩,
    Set.forall_mem_range.2 fun π ↦ M.expectedReturn_le_optimalValue hγ π s⟩

/-- For $`\gamma < 1` the optimal value at {lean}`s` is the supremum of the expected discounted
returns from {lean}`s` of history-dependent randomized policies. -/
theorem iSup_expectedReturn {γ : ℝ≥0} (hγ : γ < 1) (s : S) :
    ⨆ π : HistoryPolicy S A, M.expectedReturn γ π s = M.optimalValue γ s := by
  rw [← sSup_range]
  exact (M.isGreatest_expectedReturn hγ s).csSup_eq

end Optimality

end MDP

end TauCeti
