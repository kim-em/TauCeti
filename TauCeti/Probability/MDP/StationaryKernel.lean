/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Bellman
public import TauCeti.Probability.MDP.PolicyGradient.Value
public import TauCeti.Probability.Kernel.Matrix.Transition
import scripts.DocRoles

set_option doc.verso true

/-!
# The state kernel of a stationary policy and the matrix form of its value

A randomized stationary policy $`\pi : S \to \operatorname{PMF}(A)` in a Markov decision process
$`M` turns the controlled transitions into a Markov chain on the states: from $`s`, draw an action
from $`\pi s` and then the next state from $`\operatorname{trans}_M(s, a)`. Its transition kernel is
{forward}`TauCeti.MDP.stationaryKernel` of $`M` and π, the
{name (full := ProbabilityTheory.Kernel.ofPMF)}`Kernel.ofPMF` of the binds
$`\operatorname{bind}(\pi(s), \operatorname{trans}_M(s))`, with mass
$`\sum_a \pi(s)(a) \cdot \operatorname{trans}_M(s, a)(s')` at $`s'`.

Integrating a bounded function against this kernel averages its expected next values over the
actions ({forward (full := TauCeti.MDP.integral_stationaryKernel)}`MDP.integral_stationaryKernel`),
so the Bellman evaluation operator of $`\pi` is the mean reward of $`\pi` plus $`\gamma` times
integration against the kernel
({forward (full := TauCeti.MDP.bellmanEval_apply_eq_meanReward_add_integral)}`MDP.bellmanEval_apply_eq_meanReward_add_integral`).
The real transition matrix of the kernel is the transition matrix $`\operatorname{transMatrix}_M` of
the weight table of $`\pi`
({forward (full := TauCeti.MDP.transMatrix_toReal_eq_transitionMatrix)}`MDP.transMatrix_toReal_eq_transitionMatrix`).

On a finite state space the evaluation operator is therefore the affine map
$`v \mapsto r^{\pi} + \gamma P^{\pi} v`
({forward (full := TauCeti.MDP.coe_bellmanEval_eq_meanReward_add_mulVec)}`MDP.coe_bellmanEval_eq_meanReward_add_mulVec`).
For $`\gamma < 1` the value of $`\pi` is $`(1 - \gamma P^{\pi})^{-1} r^{\pi}`, the value
$`\operatorname{policyValue}_M` of its weight table
({forward (full := TauCeti.MDP.coe_value_eq_policyValue)}`MDP.coe_value_eq_policyValue`), so the
matrix identities proved for weight tables, such as the performance difference identity, apply to
the values of stationary policies. Expanding the inverse as a Neumann series gives
$`V^{\pi} = \sum_k \gamma^k (P^{\pi})^k r^{\pi}`
({forward (full := TauCeti.MDP.hasSum_value)}`MDP.hasSum_value`).

## References

* M. L. Puterman, _Markov decision processes: discrete stochastic dynamic programming_, Wiley,
  1994, §6.1 and Theorem 6.1.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] (M : MDP S A)

section Countable

variable [Countable S] [MeasurableSingletonClass S]

/-- The state kernel of a randomized stationary policy {lean}`π`: from $`s`, an action is drawn from
$`\pi s` and the next state from $`\operatorname{trans}_M(s, a)`. -/
def stationaryKernel (π : S → PMF A) : Kernel S S :=
  Kernel.ofPMF fun s ↦ (π s).bind (M.trans s)

/-- The state kernel of {lean}`π` is the {name}`Kernel.ofPMF` of the binds
$`\operatorname{bind}(\pi(s), \operatorname{trans}_M(s))`.
-/
theorem stationaryKernel_def (π : S → PMF A) :
    M.stationaryKernel π = Kernel.ofPMF fun s ↦ (π s).bind (M.trans s) := (rfl)

instance (π : S → PMF A) : IsMarkovKernel (M.stationaryKernel π) := by
  rw [stationaryKernel_def]
  infer_instance

/-- The row of the state kernel at {lean}`s` is the measure of the bind
{lean}`(π s).bind (M.trans s)`. -/
theorem stationaryKernel_apply (π : S → PMF A) (s : S) :
    M.stationaryKernel π s = ((π s).bind (M.trans s)).toMeasure := by
  rw [stationaryKernel_def, Kernel.ofPMF_apply]

/-- The state kernel of a deterministic policy {lean}`d` follows the transition law of the action
$`d(s)`. -/
@[simp]
theorem stationaryKernel_ofDet (d : S → A) :
    M.stationaryKernel (ofDet d) = Kernel.ofPMF fun s ↦ M.trans s (d s) := by
  simp only [stationaryKernel_def, ofDet_apply, PMF.pure_bind]

variable [Fintype A]

/-- The state kernel moves from {lean}`s` to {lean}`s'` with probability
{lean}`∑ a, π s a * M.trans s a s'`. -/
@[simp]
theorem stationaryKernel_apply_singleton (π : S → PMF A) (s s' : S) :
    M.stationaryKernel π s {s'} = ∑ a, π s a * M.trans s a s' := by
  rw [stationaryKernel_def, Kernel.ofPMF_apply_singleton, PMF.bind_apply, tsum_fintype]

/-- Integrating a bounded function against the state kernel of {lean}`π` averages its expected next
values over the actions drawn from {lean}`π s`. -/
theorem integral_stationaryKernel (π : S → PMF A) (v : BoundedFn S) (s : S) :
    ∫ s', v s' ∂(M.stationaryKernel π s) = ∑ a, (π s a).toReal * M.expect v s a := by
  have hv : Integrable v (M.stationaryKernel π s) := v.integrable _
  rw [stationaryKernel_apply, PMF.toMeasure_bind_eq_sum] at hv ⊢
  rw [integral_sum_measure hv, tsum_fintype]
  simp only [integral_smul_measure, smul_eq_mul, expect_eq_integral]

/-- The Bellman evaluation operator of {lean}`π` is its mean reward plus {lean}`γ` times the
integral against its state kernel:
$`T^{\pi} v(s) = r^{\pi}(s) + \gamma \int v \, \partial(\kappa^{\pi}(s))`. -/
theorem bellmanEval_apply_eq_meanReward_add_integral (γ : ℝ≥0) (π : S → PMF A)
    (v : BoundedFn S) (s : S) :
    M.bellmanEval γ π v s =
      M.meanReward (fun s a ↦ (π s a).toReal) s + γ * ∫ s', v s' ∂(M.stationaryKernel π s) := by
  simp only [bellmanEval_apply, meanReward_apply, integral_stationaryKernel, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The transition matrix of the weight table of {lean}`π` is the real transition matrix of its
state kernel. -/
theorem transMatrix_toReal_eq_transitionMatrix (π : S → PMF A) :
    M.transMatrix (fun s a ↦ (π s a).toReal) = (M.stationaryKernel π).transitionMatrix := by
  ext s s'
  simp [transMatrix_apply, measureReal_def, ENNReal.toReal_sum, ENNReal.mul_ne_top,
    PMF.apply_ne_top]

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
/-- The transition matrix of a deterministic policy {lean}`d` has the transition probabilities of
the action {lean}`d s` in the row {lean}`s`. -/
theorem transMatrix_ofDet (d : S → A) (s s' : S) :
    M.transMatrix (fun s a ↦ (ofDet d s a).toReal) s s' = (M.trans s (d s) s').toReal := by
  classical
  simp [PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul]

end Countable

section Finite

variable [MeasurableSingletonClass S] [Fintype S] [Fintype A]

/-- On a finite state space, the Bellman evaluation operator of {lean}`π` is the affine map
$`v \mapsto r^{\pi} + \gamma P^{\pi} v`. -/
theorem coe_bellmanEval_eq_meanReward_add_mulVec (γ : ℝ≥0) (π : S → PMF A) (v : BoundedFn S) :
    ⇑(M.bellmanEval γ π v) = M.meanReward (fun s a ↦ (π s a).toReal) +
      (γ : ℝ) • (M.transMatrix (fun s a ↦ (π s a).toReal) *ᵥ ⇑v) := by
  ext s
  simp only [bellmanEval_apply, expect_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    meanReward_apply, mulVec, dotProduct, transMatrix_apply, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq S]

/-- On a finite state space, the probability that {lean}`n` steps of the state kernel of {lean}`π`
lead from {lean}`s` to {lean}`s'` is the entry at $`(s, s')` of the {lean}`n`-th power of the
transition matrix of the weight table of {lean}`π`. -/
theorem stationaryKernel_pow_real_singleton (π : S → PMF A) (n : ℕ) (s s' : S) :
    ((M.stationaryKernel π ^ n) s).real {s'} =
      (M.transMatrix (fun s a ↦ (π s a).toReal) ^ n) s s' := by
  rw [transMatrix_toReal_eq_transitionMatrix, ← Kernel.transitionMatrix_pow,
    Kernel.transitionMatrix_apply]

/-- *The value as a resolvent.* On a finite state space and for $`\gamma < 1`, the value of a
randomized stationary policy {lean}`π` is $`V^{\pi} = (1 - \gamma P^{\pi})^{-1} r^{\pi}`, the value
{lean}`M.policyValue` of the weight table of {lean}`π`. -/
theorem coe_value_eq_policyValue {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) :
    ⇑(M.value γ π) = M.policyValue γ (fun s a ↦ (π s a).toReal) := by
  set w : BoundedFn S := ⟨M.policyValue γ (fun s a ↦ (π s a).toReal), Memℓp.all (p := ∞) _⟩
  -- Mathlib has no simp lemma for the coercion of an `lp` element built with the constructor.
  have hw' : ⇑w = M.policyValue γ (fun s a ↦ (π s a).toReal) := rfl
  have hw : M.bellmanEval γ π w = w := by
    refine lp.ext ?_
    rw [coe_bellmanEval_eq_meanReward_add_mulVec, hw']
    exact (policyValue_eq_meanReward_add hγ (isChannel_toReal π)).symm
  rw [← (M.bellmanEval_eq_self_iff hγ π).1 hw, hw']

/-- On a finite state space and for $`\gamma < 1`, the value of {lean}`π` is the sum of its
discounted mean rewards after $`k` steps: $`V^{\pi} = \sum_k \gamma^k (P^{\pi})^k r^{\pi}`. -/
theorem hasSum_value {γ : ℝ≥0} (hγ : γ < 1) (π : S → PMF A) :
    HasSum (fun k ↦ (γ : ℝ) ^ k • (M.transMatrix (fun s a ↦ (π s a).toReal) ^ k *ᵥ
      M.meanReward (fun s a ↦ (π s a).toReal))) ⇑(M.value γ π) :=
  M.coe_value_eq_policyValue hγ π ▸ hasSum_policyValue hγ (isChannel_toReal π)

end Finite

end TauCeti.MDP
