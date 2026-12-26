/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Bellman
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Probability.MDP.Optimality
import scripts.DocRoles

set_option doc.verso true

/-!
# Q-functions of a discounted Markov decision process

A bounded Q-function is an element $`q` of {forward_lean (ns := TauCeti.MDP)}`BoundedFn (S × A)`: a
bounded value for each state and action. For a nonempty action space,
$`\operatorname{maxQ}(q)(s) = \sup_b q(s, b)` is the supremum of $`q` over the actions at the state
$`s`, and the *Q-Bellman operator*
$`\operatorname{qBellman}_M(\gamma, q)(s, a) = \operatorname{reward}_M(s, a) + \gamma \cdot \operatorname{expect}_M(\operatorname{maxQ}(q))(s, a)`
is the one-step lookahead of $`\operatorname{maxQ}(q)`. The *optimal Q-function*
$`\operatorname{optimalQ}_M(\gamma)` is the {name}`Filter.limUnder` of the iterates of the Q-Bellman
operator from $`0`. This definition is total: it has a value for every state space and every
$`\gamma`, and this value is a junk value when the iterates do not converge.

The convergence, contraction and optimality results are for a countable state space with
measurable singletons and $`\gamma < 1`. With these hypotheses the iterates converge.

For finitely many actions, the Q-Bellman operator and the Bellman optimality operator
{name (full := TauCeti.MDP.bellman)}`MDP.bellman` are related by
$`\operatorname{maxQ}(\operatorname{qBellman}_M(\gamma, q)) = \operatorname{bellman}_M(\gamma, \operatorname{maxQ}(q))`.
For a countable state space with measurable singletons and $`\gamma < 1`, this identity transports
the Bellman optimality equation to Q-functions: the optimal Q-function is the one-step lookahead of
the optimal value, and the optimal value is its maximum over the actions.

## Main results

The results on the contraction and on {forward (full := TauCeti.MDP.optimalQ)}`MDP.optimalQ` are for
a countable state space with measurable singletons. The last four also need finitely many actions.

* {forward (full := TauCeti.MDP.norm_maxQ_le)}`MDP.norm_maxQ_le`,
  {forward (full := TauCeti.MDP.lipschitzWith_maxQ)}`MDP.lipschitzWith_maxQ`:
  {forward (full := TauCeti.MDP.maxQ)}`maxQ` does not increase the sup norm and is $`1`-Lipschitz.
* {forward (full := TauCeti.MDP.maxQ_qBellman)}`MDP.maxQ_qBellman`:
  $`\operatorname{maxQ}(\operatorname{qBellman}_M(\gamma, q)) = \operatorname{bellman}_M(\gamma, \operatorname{maxQ}(q))`.
* {forward (full := TauCeti.MDP.contractingWith_qBellman)}`MDP.contractingWith_qBellman`: for a
  countable state space with measurable singletons and $`\gamma < 1`, the Q-Bellman operator is a
  $`\gamma`-contraction of {forward_lean (ns := TauCeti.MDP)}`BoundedFn (S × A)`.
* {forward (full := TauCeti.MDP.qBellman_optimalQ)}`MDP.qBellman_optimalQ`,
  {forward (full := TauCeti.MDP.qBellman_eq_self_iff)}`MDP.qBellman_eq_self_iff`: for $`\gamma < 1`
  the optimal Q-function is the unique fixed point of the Q-Bellman operator;
  {forward (full := TauCeti.MDP.tendsto_iterate_qBellman)}`MDP.tendsto_iterate_qBellman`: the
  iterates from any bounded Q-function converge to it.
* {forward (full := TauCeti.MDP.optimalQ_apply)}`MDP.optimalQ_apply`:
  $`\operatorname{optimalQ}_M(\gamma)(s, a) = \operatorname{reward}_M(s, a) + \gamma \cdot \operatorname{expect}_M(\operatorname{optimalValue}_M(\gamma))(s, a)`.
* {forward (full := TauCeti.MDP.maxQ_optimalQ)}`MDP.maxQ_optimalQ`:
  $`\operatorname{maxQ}(\operatorname{optimalQ}_M(\gamma)) = \operatorname{optimalValue}_M(\gamma)`.
* {forward (full := TauCeti.MDP.isGreedy_optimalValue_iff)}`MDP.isGreedy_optimalValue_iff`: a
  deterministic policy is greedy for the optimal value if and only if each of its actions maximizes
  the optimal Q-function.
* {forward (full := TauCeti.MDP.value_ofDet_eq_optimalValue_iff)}`MDP.value_ofDet_eq_optimalValue_iff`:
  a deterministic policy is optimal if and only if each of its actions maximizes the optimal
  Q-function.

## References

* C. J. C. H. Watkins and P. Dayan, _Q-learning_, Machine Learning *8* (1992), 279–292,
  Section 2.
* J. N. Tsitsiklis, _Asynchronous stochastic approximation and Q-learning_, Machine Learning
  *16* (1994), 185–202, Section 7.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*}

/-! ### The supremum over the actions -/

section Supremum

variable [Nonempty A]

private theorem abs_iSup_apply_le (q : BoundedFn (S × A)) (s : S) :
    |⨆ b, q (s, b)| ≤ ‖q‖ := by
  obtain ⟨b⟩ := ‹Nonempty A›
  refine abs_le.2 ⟨?_, ciSup_le fun b ↦ (le_abs_self _).trans (lp.infty_abs_apply_le_norm q (s, b))⟩
  exact (neg_le_of_abs_le (lp.infty_abs_apply_le_norm q (s, b))).trans
    (le_ciSup (lp.infty_bddAbove_range_comp q (Prod.mk s)) b)

/-- The state function {lean}`fun s ↦ ⨆ b, q (s, b)` of a bounded Q-function {lean}`q`: the supremum
of {lean}`q` over the actions at each state. -/
def maxQ (q : BoundedFn (S × A)) : BoundedFn S :=
  ⟨fun s ↦ ⨆ b, q (s, b),
    memℓp_infty ⟨‖q‖, by
      rintro _ ⟨s, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (abs_iSup_apply_le q s)⟩⟩

/-- The value of {lean}`maxQ q` at a state is the supremum of {lean}`q` over the actions. -/
theorem maxQ_apply (q : BoundedFn (S × A)) (s : S) : maxQ q s = ⨆ b, q (s, b) := (rfl)

/-- Every action value is below the supremum over the actions. -/
theorem le_maxQ (q : BoundedFn (S × A)) (s : S) (a : A) : q (s, a) ≤ maxQ q s :=
  le_ciSup (lp.infty_bddAbove_range_comp q (Prod.mk s)) a

/-- Bounding the supremum over the actions is equivalent to bounding every action value. -/
theorem maxQ_le_iff (q : BoundedFn (S × A)) (s : S) (c : ℝ) :
    maxQ q s ≤ c ↔ ∀ a, q (s, a) ≤ c :=
  ciSup_le_iff (lp.infty_bddAbove_range_comp q (Prod.mk s))

/-- If {lean}`∀ s a, q (s, a) = v s` for every state $`s` and action $`a`, then {lean}`maxQ q = v`.
-/
theorem maxQ_eq_of_forall_eq {q : BoundedFn (S × A)} {v : BoundedFn S}
    (h : ∀ s a, q (s, a) = v s) : maxQ q = v :=
  lp.ext (funext fun s ↦ by simp only [maxQ_apply, h, ciSup_const])

/-- The supremum over the actions of the zero Q-function is zero. -/
@[simp]
theorem maxQ_zero : maxQ (0 : BoundedFn (S × A)) = 0 :=
  maxQ_eq_of_forall_eq fun _ _ ↦ by simp only [FunLike.coe_zero, Pi.zero_apply]

/-- The supremum over the actions of the constant Q-function {lean}`c` is the constant {lean}`c`. -/
@[simp]
theorem maxQ_smul_one (c : ℝ) : maxQ (c • 1 : BoundedFn (S × A)) = c • 1 :=
  maxQ_eq_of_forall_eq fun _ _ ↦ by
    simp only [FunLike.coe_smul, FunLike.coe_one, Pi.smul_apply, Pi.one_apply]

/-- The supremum over the actions of the constant Q-function $`1` is the constant $`1`. -/
@[simp]
theorem maxQ_one : maxQ (1 : BoundedFn (S × A)) = 1 :=
  maxQ_eq_of_forall_eq fun _ _ ↦ by simp only [FunLike.coe_one, Pi.one_apply]

/-- The supremum over the actions does not increase the sup norm. -/
theorem norm_maxQ_le (q : BoundedFn (S × A)) : ‖maxQ q‖ ≤ ‖q‖ :=
  lp.norm_le_of_forall_le (norm_nonneg q) fun s ↦ by
    rw [Real.norm_eq_abs, maxQ_apply]
    exact abs_iSup_apply_le q s

/-- The supremum over the actions preserves pointwise inequalities. -/
theorem maxQ_mono {q q' : BoundedFn (S × A)} (h : ∀ sa, q sa ≤ q' sa) (s : S) :
    maxQ q s ≤ maxQ q' s :=
  (maxQ_le_iff q s _).2 fun a ↦ (h (s, a)).trans (le_maxQ q' s a)

/-- Raising a Q-function by a constant {lean}`c` raises its supremum over the actions by {lean}`c`.
-/
theorem maxQ_add_smul_one (q : BoundedFn (S × A)) (c : ℝ) :
    maxQ (q + c • 1) = maxQ q + c • 1 := by
  refine lp.ext (funext fun s ↦ ?_)
  simp only [lp.infty_coeFn_add_smul_one, maxQ_apply]
  exact ((OrderIso.addRight c).map_ciSup (lp.infty_bddAbove_range_comp q (Prod.mk s))).symm

private theorem maxQ_sub_le (q q' : BoundedFn (S × A)) (s : S) :
    maxQ q s - maxQ q' s ≤ ‖q - q'‖ := by
  refine sub_le_iff_le_add.2 ((maxQ_le_iff q s _).2 fun a ↦ ?_)
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero (q - q') (s, a)
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h
  linarith [le_abs_self (q (s, a) - q' (s, a)), le_maxQ q' s a]

/-- The supremum over the actions does not increase sup-norm distances. -/
theorem norm_maxQ_sub_le (q q' : BoundedFn (S × A)) : ‖maxQ q - maxQ q'‖ ≤ ‖q - q'‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun s ↦ ?_
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨maxQ_sub_le q q' s, norm_sub_rev q q' ▸ maxQ_sub_le q' q s⟩

/-- The supremum over the actions is $`1`-Lipschitz for the sup norms. -/
theorem lipschitzWith_maxQ : LipschitzWith 1 (maxQ : BoundedFn (S × A) → BoundedFn S) :=
  LipschitzWith.of_dist_le_mul fun q q' ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact norm_maxQ_sub_le q q'

/-! ### The Q-Bellman operator -/

variable [MeasurableSpace S] (M : MDP S A)

/-- The Q-Bellman operator
$`q \mapsto ((s, a) \mapsto \operatorname{reward}(s, a) + \gamma \cdot \operatorname{expect}(\operatorname{maxQ}(q))(s, a))`,
acting on bounded Q-functions. -/
def qBellman (γ : ℝ≥0) (q : BoundedFn (S × A)) : BoundedFn (S × A) :=
  ⟨fun sa ↦ M.reward sa.1 sa.2 + γ * M.expect (maxQ q) sa.1 sa.2,
    memℓp_infty ⟨M.rewardBound + γ * ‖maxQ q‖, by
      rintro _ ⟨sa, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (M.abs_reward_add_expect_le γ (maxQ q) sa.1 sa.2)⟩⟩

/-- The value of the Q-Bellman operator at a state and an action. -/
@[simp]
theorem qBellman_apply (γ : ℝ≥0) (q : BoundedFn (S × A)) (s : S) (a : A) :
    M.qBellman γ q (s, a) = M.reward s a + γ * M.expect (maxQ q) s a := (rfl)

/-- At discount zero the Q-Bellman operator returns the immediate reward. -/
theorem qBellman_zero_apply (q : BoundedFn (S × A)) (s : S) (a : A) :
    M.qBellman 0 q (s, a) = M.reward s a := by
  simp

/-- The one-step bound for the Q-Bellman operator:
{lean}`‖M.qBellman γ q‖ ≤ M.rewardBound + γ * ‖q‖`. -/
theorem norm_qBellman_le [Nonempty S] (γ : ℝ≥0) (q : BoundedFn (S × A)) :
    ‖M.qBellman γ q‖ ≤ M.rewardBound + γ * ‖q‖ := by
  refine lp.norm_le_of_forall_le' _ fun ⟨s, a⟩ ↦ ?_
  rw [Real.norm_eq_abs, qBellman_apply]
  refine (M.abs_reward_add_expect_le γ (maxQ q) s a).trans ?_
  gcongr
  exact norm_maxQ_le q

/-- For finitely many actions, the supremum over the actions of the Q-Bellman operator is the
Bellman optimality operator applied to the supremum over the actions. -/
theorem maxQ_qBellman [Finite A] (γ : ℝ≥0) (q : BoundedFn (S × A)) :
    maxQ (M.qBellman γ q) = M.bellman γ (maxQ q) :=
  lp.ext (funext fun s ↦ by simp only [maxQ_apply, qBellman_apply, bellman_apply])

/-- The optimal Q-function, defined as the {name}`limUnder` of the iterates of the Q-Bellman
operator from $`0`. The definition is total: when the iterates do not converge, its value is a junk
value. For a countable state space with measurable singletons and $`\gamma < 1`, the iterates
converge ({forward}`MDP.tendsto_iterate_qBellman`) and {name}`optimalQ` is the unique fixed point of
the Q-Bellman operator ({forward}`MDP.qBellman_optimalQ`, {forward}`MDP.qBellman_eq_self_iff`). -/
def optimalQ (γ : ℝ≥0) : BoundedFn (S × A) :=
  limUnder atTop fun k ↦ (M.qBellman γ)^[k] 0

section Countable

variable [Countable S] [MeasurableSingletonClass S]

/-- The Q-Bellman operator preserves pointwise inequalities. -/
theorem qBellman_mono (γ : ℝ≥0) {q q' : BoundedFn (S × A)} (h : ∀ sa, q sa ≤ q' sa) :
    ∀ sa, M.qBellman γ q sa ≤ M.qBellman γ q' sa := by
  rintro ⟨s, a⟩
  simp only [qBellman_apply]
  gcongr
  exact M.expect_mono (M.integrable_trans _ s a) (M.integrable_trans _ s a) (maxQ_mono h)

/-- Raising the argument of the Q-Bellman operator by a constant {lean}`c` raises its value by
$`\gamma \cdot c`. -/
theorem qBellman_add_smul_one (γ : ℝ≥0) (q : BoundedFn (S × A)) (c : ℝ) :
    M.qBellman γ (q + c • 1) = M.qBellman γ q + ((γ : ℝ) * c) • 1 := by
  refine lp.ext (funext fun ⟨s, a⟩ ↦ ?_)
  rw [lp.infty_coeFn_add_smul_one (M.qBellman γ q)]
  simp only [qBellman_apply, maxQ_add_smul_one, expect_add_smul_one, mul_add, add_assoc]

/-- The Q-Bellman operator is {lean}`γ`-Lipschitz for the sup norm, for every {lean}`γ`. -/
theorem lipschitzWith_qBellman (γ : ℝ≥0) : LipschitzWith γ (M.qBellman γ) :=
  lp.lipschitzWith_of_mono_of_le_add_const (fun _ _ h ↦ M.qBellman_mono γ h)
    fun q c _ sa ↦ by rw [qBellman_add_smul_one, lp.infty_coeFn_add_smul_one]

/-- For $`\gamma < 1` the Q-Bellman operator is a {lean}`γ`-contraction of the sup norm. -/
theorem contractingWith_qBellman {γ : ℝ≥0} (hγ : γ < 1) : ContractingWith γ (M.qBellman γ) :=
  ⟨hγ, M.lipschitzWith_qBellman γ⟩

variable {γ : ℝ≥0}

/-- The optimal Q-function is the fixed point of the contraction {lean}`M.qBellman γ`. -/
private theorem optimalQ_eq_fixedPoint (hγ : γ < 1) :
    M.optimalQ γ = ContractingWith.fixedPoint _ (M.contractingWith_qBellman hγ) :=
  ((M.contractingWith_qBellman hγ).tendsto_iterate_fixedPoint 0).limUnder_eq

/-- For $`\gamma < 1` the iterates of the Q-Bellman operator from any bounded Q-function converge to
the optimal Q-function. -/
theorem tendsto_iterate_qBellman (hγ : γ < 1) (q : BoundedFn (S × A)) :
    Tendsto (fun k ↦ (M.qBellman γ)^[k] q) atTop (𝓝 (M.optimalQ γ)) := by
  rw [M.optimalQ_eq_fixedPoint hγ]
  exact (M.contractingWith_qBellman hγ).tendsto_iterate_fixedPoint q

/-- *The Bellman optimality equation for Q-functions.* For $`\gamma < 1` the optimal Q-function is a
fixed point of the Q-Bellman operator. -/
theorem qBellman_optimalQ (hγ : γ < 1) : M.qBellman γ (M.optimalQ γ) = M.optimalQ γ := by
  rw [M.optimalQ_eq_fixedPoint hγ]
  exact ContractingWith.fixedPoint_isFixedPt _

/-- For $`\gamma < 1` the optimal Q-function is the unique fixed point of the Q-Bellman operator. -/
theorem qBellman_eq_self_iff (hγ : γ < 1) {q : BoundedFn (S × A)} :
    M.qBellman γ q = q ↔ q = M.optimalQ γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ M.qBellman_optimalQ hγ⟩
  rw [M.optimalQ_eq_fixedPoint hγ]
  exact ContractingWith.fixedPoint_unique _ h

/-- For $`\gamma < 1` the optimal Q-function is bounded by {forward_lean}`rewardBound / (1 - γ)`. -/
theorem norm_optimalQ_le [Nonempty S] (hγ : γ < 1) :
    ‖M.optimalQ γ‖ ≤ M.rewardBound / (1 - γ) :=
  norm_le_div_of_isFixedPt (NNReal.coe_lt_one.2 hγ) (M.norm_qBellman_le γ _)
    (M.qBellman_optimalQ hγ)

end Countable

end Supremum

/-! ### The optimal Q-function and the optimal value -/

section Finite

variable [Finite A] [Nonempty A] [MeasurableSpace S] (M : MDP S A) [Countable S]
  [MeasurableSingletonClass S] {γ : ℝ≥0}

/-- For $`\gamma < 1` the optimal value is the maximum of the optimal Q-function over the actions.
-/
theorem maxQ_optimalQ (hγ : γ < 1) : maxQ (M.optimalQ γ) = M.optimalValue γ :=
  (M.bellman_eq_self_iff hγ).1 (by rw [← maxQ_qBellman, M.qBellman_optimalQ hγ])

/-- For $`\gamma < 1` the optimal Q-function is the one-step lookahead of the optimal value. -/
theorem optimalQ_apply (hγ : γ < 1) (s : S) (a : A) :
    M.optimalQ γ (s, a) = M.reward s a + γ * M.expect (M.optimalValue γ) s a := by
  rw [← M.qBellman_optimalQ hγ, qBellman_apply, M.maxQ_optimalQ hγ]

/-- For $`\gamma < 1` a deterministic policy is greedy for the optimal value if and only if, at
every state, its action maximizes the optimal Q-function. -/
theorem isGreedy_optimalValue_iff (hγ : γ < 1) (π : S → A) :
    M.IsGreedy γ (M.optimalValue γ) π ↔ ∀ s a, M.optimalQ γ (s, a) ≤ M.optimalQ γ (s, π s) := by
  simp only [isGreedy_iff, M.optimalQ_apply hγ]

end Finite

section Fintype

variable [Fintype A] [Nonempty A] [MeasurableSpace S] (M : MDP S A) [Countable S]
  [MeasurableSingletonClass S] {γ : ℝ≥0}

/-- For $`\gamma < 1` a deterministic policy is optimal if and only if, at every state, its action
maximizes the optimal Q-function. -/
theorem value_ofDet_eq_optimalValue_iff (hγ : γ < 1) (π : S → A) :
    M.value γ (ofDet π) = M.optimalValue γ ↔
      ∀ s a, M.optimalQ γ (s, a) ≤ M.optimalQ γ (s, π s) :=
  (M.value_ofDet_eq_optimalValue_iff_isGreedy_optimalValue hγ π).trans
    (M.isGreedy_optimalValue_iff hγ π)

end Fintype

end TauCeti.MDP
