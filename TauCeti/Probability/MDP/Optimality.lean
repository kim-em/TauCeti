/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Bellman
import scripts.DocRoles

set_option doc.verso true

/-!
# Optimality of stationary policies in a discounted Markov decision process

For a discount $`\gamma < 1`, finitely many nonempty actions and a countable state space whose
singletons are measurable, this file compares the value $`\operatorname{value}_M(\gamma, \pi)` of a
stationary policy with the optimal value $`V^{\star}`, given by
{name (full := TauCeti.MDP.optimalValue)}`MDP.optimalValue` of $`M` at $`\gamma`, the fixed point of
the Bellman optimality operator $`T`, given by {name (full := TauCeti.MDP.bellman)}`MDP.bellman` of
$`M` at $`\gamma`.

The value of a randomized stationary policy $`\pi` satisfies
$`V^{\pi} = T^{\pi} V^{\pi} \le T V^{\pi}`, so it is at most $`V^{\star}` by
{name (full := TauCeti.MDP.le_optimalValue_of_le_bellman)}`MDP.le_optimalValue_of_le_bellman`. A
deterministic policy is greedy for $`V^{\star}` exactly when its evaluation operator fixes
$`V^{\star}`, that is, when its value is $`V^{\star}`, and such a policy exists.

## Main results

* {forward (full := TauCeti.MDP.value_le_optimalValue)}`MDP.value_le_optimalValue`: every randomized
  stationary policy has value at most $`V^{\star}`, since its value is at most its Bellman update
  ({name (full := TauCeti.MDP.value_le_bellman_value)}`MDP.value_le_bellman_value`).
* {forward (full := TauCeti.MDP.value_eq_optimalValue_of_isGreedy)}`MDP.value_eq_optimalValue_of_isGreedy`:
  a deterministic policy greedy for $`V^{\star}` attains $`V^{\star}`, and
  {forward (full := TauCeti.MDP.exists_value_ofDet_eq_optimalValue)}`MDP.exists_value_ofDet_eq_optimalValue`:
  such a policy exists.
* {forward (full := TauCeti.MDP.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue)}`MDP.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue`,
  {forward (full := TauCeti.MDP.value_ofDet_eq_optimalValue_iff_isGreedy_value)}`MDP.value_ofDet_eq_optimalValue_iff_isGreedy_value`:
  a deterministic policy is optimal if and only if it is greedy for $`V^{\star}`, and if and only if
  it is greedy for its own value.

## References

* M. L. Puterman, _Markov decision processes: discrete stochastic dynamic programming_, Wiley,
  1994, Section 6.2.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Fintype A] [Nonempty A] (M : MDP S A) {γ : ℝ≥0}

/-- For $`\gamma < 1`, the value of every randomized stationary policy is at most the optimal
value. -/
theorem value_le_optimalValue (hγ : γ < 1) (π : S → PMF A) (s : S) :
    M.value γ π s ≤ M.optimalValue γ s :=
  M.le_optimalValue_of_le_bellman hγ (M.value_le_bellman_value hγ π) s

/-- For $`\gamma < 1`, a deterministic stationary policy attains the optimal value if and only if it
is greedy for the optimal value. -/
theorem value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue (hγ : γ < 1) (π : S → A) :
    M.value γ (ofDet π) = M.optimalValue γ ↔ M.IsGreedy γ (M.optimalValue γ) π := by
  rw [← M.bellmanEval_ofDet_eq_bellman_iff, M.bellman_optimalValue hγ,
    M.bellmanEval_eq_self_iff hγ (ofDet π)]
  exact eq_comm

/-- For $`\gamma < 1`, a deterministic stationary policy that is greedy for the optimal value
attains the optimal value. -/
theorem value_eq_optimalValue_of_isGreedy (hγ : γ < 1) {π : S → A}
    (hπ : M.IsGreedy γ (M.optimalValue γ) π) :
    M.value γ (ofDet π) = M.optimalValue γ :=
  (M.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue hγ π).2 hπ

/-- For $`\gamma < 1`, some deterministic stationary policy attains the optimal value. -/
theorem exists_value_ofDet_eq_optimalValue (hγ : γ < 1) :
    ∃ π : S → A, M.value γ (ofDet π) = M.optimalValue γ := by
  obtain ⟨π, hπ⟩ := M.exists_isGreedy γ (M.optimalValue γ)
  exact ⟨π, M.value_eq_optimalValue_of_isGreedy hγ hπ⟩

/-- For $`\gamma < 1`, a deterministic stationary policy attains the optimal value if and only if it
is greedy for its own value. -/
theorem value_ofDet_eq_optimalValue_iff_isGreedy_value (hγ : γ < 1) (π : S → A) :
    M.value γ (ofDet π) = M.optimalValue γ ↔ M.IsGreedy γ (M.value γ (ofDet π)) π := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact (M.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue hγ π).1 h
  · have h' := (M.bellmanEval_ofDet_eq_bellman_iff γ π _).2 h
    rw [M.bellmanEval_value hγ] at h'
    exact (M.bellman_eq_self_iff hγ).1 h'.symm

end TauCeti.MDP
