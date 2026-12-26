/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.Optimality
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Probability.MDP.ValueIteration
import scripts.DocRoles

set_option doc.verso true

/-!
# Policy improvement and policy iteration for a discounted Markov decision process

For a discount $`\gamma < 1`, the evaluation operator
$`T^{\pi} = \operatorname{bellmanEval}_M(\gamma, \pi)` of a randomized stationary policy is a
monotone contraction whose fixed point is the value $`V^{\pi}` (that is, {name}`TauCeti.MDP.value`
of $`M`, $`\gamma` and $`\pi`). Hence a bounded function $`v` with $`v \le T^{\pi} v` lies below
$`V^{\pi}`, strictly at every state where $`v < T^{\pi} v`
({name (full := TauCeti.MDP.le_value_of_le_bellmanEval)}`MDP.le_value_of_le_bellmanEval` and
{name (full := TauCeti.MDP.lt_value_of_lt_bellmanEval)}`MDP.lt_value_of_lt_bellmanEval`, in
{module}`TauCeti.Probability.MDP.Bellman`). Applied to $`v = V^{\sigma}` for another policy
$`\sigma`, this is the *policy improvement theorem*: if one step of $`\pi` followed by $`\sigma`
does at least as well as $`\sigma`, then $`\pi` does at least as well as $`\sigma`, and strictly
better wherever the one step is strictly better.

A deterministic policy $`\pi` greedy for $`V^{\sigma}` satisfies
$`T^{\pi} V^{\sigma} = T V^{\sigma} \ge T^{\sigma} V^{\sigma} = V^{\sigma}`, so it improves on
$`\sigma`, and in fact $`T V^{\sigma} \le V^{\pi} \le V^{\star}`. *Policy iteration*
({forward (full := TauCeti.MDP.IsPolicyIteration)}`MDP.IsPolicyIteration`) starts from a
deterministic stationary policy and replaces the current policy by one greedy for its value. Its
values increase, dominate the value-iteration iterates $`T^k V^{\pi 0}`, and so converge to the
optimal value $`V^{\star}` at least as fast as value iteration:
$`\|V^{\pi(k)} - V^{\star}\| \le \gamma^k \|V^{\pi(0)} - V^{\star}\|`.

On a finite state space, if the new policy keeps the current action at every state where that
action already maximizes the one-step value, then the values increase strictly at some state
until the policy stops changing, and a policy that no longer changes is greedy for its own value,
hence optimal. Distinct values force distinct policies, and there are $`|A|^{|S|}` deterministic
policies, so the sequence is constant and optimal from step $`|A|^{|S|} - 1` on.

## Main results

* {forward (full := TauCeti.MDP.bellman_value_le_value_ofDet_of_isGreedy)}`MDP.bellman_value_le_value_ofDet_of_isGreedy`,
  {forward (full := TauCeti.MDP.value_le_value_ofDet_of_isGreedy)}`MDP.value_le_value_ofDet_of_isGreedy`:
  a deterministic policy greedy for $`V^{\sigma}` has value at least $`T V^{\sigma} \ge V^{\sigma}`;
  {forward (full := TauCeti.MDP.value_lt_value_ofDet_of_isGreedy)}`MDP.value_lt_value_ofDet_of_isGreedy`:
  strictly more wherever $`V^{\sigma} < T V^{\sigma}`;
  {forward (full := TauCeti.MDP.norm_value_ofDet_sub_optimalValue_le_of_isGreedy_value)}`MDP.norm_value_ofDet_sub_optimalValue_le_of_isGreedy_value`:
  its distance to $`V^{\star}` is at most $`\gamma` times that of $`V^{\sigma}`.
* {forward (full := TauCeti.MDP.exists_isPolicyIteration)}`MDP.exists_isPolicyIteration`: policy
  iteration can be started from every deterministic policy.
* {forward (full := TauCeti.MDP.IsPolicyIteration.monotone_value)}`MDP.IsPolicyIteration.monotone_value`,
  {forward (full := TauCeti.MDP.IsPolicyIteration.iterate_bellman_le_value)}`MDP.IsPolicyIteration.iterate_bellman_le_value`,
  {forward (full := TauCeti.MDP.IsPolicyIteration.norm_value_sub_optimalValue_le)}`MDP.IsPolicyIteration.norm_value_sub_optimalValue_le`
  and
  {forward (full := TauCeti.MDP.IsPolicyIteration.tendsto_value)}`MDP.IsPolicyIteration.tendsto_value`:
  the values of policy iteration increase, dominate value iteration and converge to $`V^{\star}` at
  rate $`\gamma^k`.
* {forward (full := TauCeti.MDP.IsPolicyIteration.apply_succ_eq_of_card_pow_le)}`MDP.IsPolicyIteration.apply_succ_eq_of_card_pow_le`,
  {forward (full := TauCeti.MDP.IsPolicyIteration.value_eq_optimalValue_of_card_pow_le)}`MDP.IsPolicyIteration.value_eq_optimalValue_of_card_pow_le`:
  on a finite state space and with the tie-breaking rule above, the policies are constant and
  optimal once $`|A|^{|S|} \le k + 1`.

## References

* R. A. Howard, _Dynamic programming and Markov processes_, MIT Press, 1960, Chapter 7.
* M. L. Puterman, _Markov decision processes: discrete stochastic dynamic programming_, Wiley,
  1994, Proposition 6.4.1 and Theorems 6.4.2 and 6.4.6.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.MDP

variable {S A : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [Fintype A] (M : MDP S A) {γ : ℝ≥0}

/-! ### Greedy improvement -/

section Greedy

variable [Nonempty A]

/-- For $`\gamma < 1`, a deterministic policy greedy for the value $`V^{\sigma}` of a randomized
stationary policy {lean}`σ` has value at least $`T V^{\sigma}`, the Bellman update of $`V^{\sigma}`.
-/
theorem bellman_value_le_value_ofDet_of_isGreedy (hγ : γ < 1) (σ : S → PMF A) {π : S → A}
    (hπ : M.IsGreedy γ (M.value γ σ) π) (s : S) :
    M.bellman γ (M.value γ σ) s ≤ M.value γ (ofDet π) s := by
  have hT := (M.bellmanEval_ofDet_eq_bellman_iff γ π _).2 hπ
  -- `V^σ = T^σ V^σ ≤ T V^σ = T^π V^σ`, so `V^σ ≤ V^π` by policy improvement.
  have hle (s : S) : M.value γ σ s ≤ M.bellmanEval γ (ofDet π) (M.value γ σ) s := by
    rw [hT]
    exact M.value_le_bellman_value hγ σ s
  calc M.bellman γ (M.value γ σ) s = M.bellmanEval γ (ofDet π) (M.value γ σ) s := by rw [hT]
    _ ≤ M.bellmanEval γ (ofDet π) (M.value γ (ofDet π)) s :=
      M.bellmanEval_mono γ _ (M.le_value_of_le_bellmanEval hγ _ hle) s
    _ = M.value γ (ofDet π) s := by rw [M.bellmanEval_value hγ]

/-- For $`\gamma < 1`, a deterministic policy greedy for the value of a randomized stationary policy
{lean}`σ` does at least as well as {lean}`σ`. -/
theorem value_le_value_ofDet_of_isGreedy (hγ : γ < 1) (σ : S → PMF A) {π : S → A}
    (hπ : M.IsGreedy γ (M.value γ σ) π) (s : S) :
    M.value γ σ s ≤ M.value γ (ofDet π) s :=
  (M.value_le_bellman_value hγ σ s).trans (M.bellman_value_le_value_ofDet_of_isGreedy hγ σ hπ s)

/-- For $`\gamma < 1`, a deterministic policy greedy for the value $`V^{\sigma}` of a randomized
stationary policy {lean}`σ` does strictly better than {lean}`σ` at every state where the Bellman
update $`T V^{\sigma}` is strictly above $`V^{\sigma}`. -/
theorem value_lt_value_ofDet_of_isGreedy (hγ : γ < 1) (σ : S → PMF A) {π : S → A}
    (hπ : M.IsGreedy γ (M.value γ σ) π) {s : S}
    (hs : M.value γ σ s < M.bellman γ (M.value γ σ) s) :
    M.value γ σ s < M.value γ (ofDet π) s :=
  hs.trans_le (M.bellman_value_le_value_ofDet_of_isGreedy hγ σ hπ s)

/-- *One step of policy iteration.* For $`\gamma < 1`, a deterministic policy greedy for the value
of a randomized stationary policy {lean}`σ` is at least {lean}`γ` times closer to the optimal value
than {lean}`σ`. -/
theorem norm_value_ofDet_sub_optimalValue_le_of_isGreedy_value (hγ : γ < 1) (σ : S → PMF A)
    {π : S → A} (hπ : M.IsGreedy γ (M.value γ σ) π) :
    ‖M.value γ (ofDet π) - M.optimalValue γ‖ ≤ γ * ‖M.value γ σ - M.optimalValue γ‖ := by
  have hn : 0 ≤ (γ : ℝ) * ‖M.value γ σ - M.optimalValue γ‖ := by positivity
  refine lp.norm_le_of_forall_le hn fun s ↦ ?_
  -- `T V^σ ≤ V^π ≤ V⋆`, and one step of value iteration from `V^σ` is `γ` times closer to `V⋆`.
  have h₁ := M.bellman_value_le_value_ofDet_of_isGreedy hγ σ hπ s
  have h₂ := M.value_le_optimalValue hγ (ofDet π) s
  have h₃ := M.norm_iterate_bellman_sub_optimalValue_le hγ (M.value γ σ) 1
  rw [Function.iterate_one, pow_one] at h₃
  have h₄ := neg_le_of_abs_le <| (lp.infty_abs_apply_sub_le_norm _ _ s).trans h₃
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Policy iteration -/

omit [Nonempty A] in
/-- A sequence {lean}`π` of deterministic stationary policies is generated by *policy iteration*
with discount {lean}`γ` when each policy $`\pi (k + 1)` is greedy for the value of the previous one.
-/
def IsPolicyIteration (γ : ℝ≥0) (π : ℕ → S → A) : Prop :=
  ∀ k, M.IsGreedy γ (M.value γ (ofDet (π k))) (π (k + 1))

omit [Countable S] [MeasurableSingletonClass S] [Nonempty A] in
/-- The defining property of policy iteration. -/
theorem isPolicyIteration_iff (γ : ℝ≥0) (π : ℕ → S → A) :
    M.IsPolicyIteration γ π ↔ ∀ k, M.IsGreedy γ (M.value γ (ofDet (π k))) (π (k + 1)) :=
  Iff.rfl

omit [Countable S] [MeasurableSingletonClass S] in
/-- Policy iteration can be started from every deterministic stationary policy. -/
theorem exists_isPolicyIteration (γ : ℝ≥0) (π₀ : S → A) :
    ∃ π : ℕ → S → A, π 0 = π₀ ∧ M.IsPolicyIteration γ π := by
  choose g hg using fun v : S → ℝ ↦ M.exists_isGreedy γ v
  refine ⟨fun k ↦ (fun π ↦ g (M.value γ (ofDet π)))^[k] π₀, rfl, fun k ↦ ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hg _

namespace IsPolicyIteration

variable {M} {π : ℕ → S → A}

/-- For $`\gamma < 1` the values of policy iteration increase. -/
theorem monotone_value (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) :
    Monotone fun k ↦ ⇑(M.value γ (ofDet (π k))) :=
  monotone_nat_of_le_succ fun k s ↦ M.value_le_value_ofDet_of_isGreedy hγ _ (hπ k) s

/-- For $`\gamma < 1` the values of policy iteration dominate the iterates of value iteration
started from the value of the first policy. -/
theorem iterate_bellman_le_value (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) (k : ℕ) (s : S) :
    (M.bellman γ)^[k] (M.value γ (ofDet (π 0))) s ≤ M.value γ (ofDet (π k)) s := by
  induction k generalizing s with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (M.bellman_mono γ ih s).trans (M.bellman_value_le_value_ofDet_of_isGreedy hγ _ (hπ k) s)

/-- *The rate of policy iteration.* For $`\gamma < 1` the values of policy iteration approach the
optimal value at least as fast as value iteration:
$`\|V^{\pi(k)} - V^{\star}\| \le \gamma^k \|V^{\pi(0)} - V^{\star}\|`. -/
theorem norm_value_sub_optimalValue_le (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) (k : ℕ) :
    ‖M.value γ (ofDet (π k)) - M.optimalValue γ‖ ≤
      γ ^ k * ‖M.value γ (ofDet (π 0)) - M.optimalValue γ‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc _ ≤ γ * ‖M.value γ (ofDet (π k)) - M.optimalValue γ‖ :=
          M.norm_value_ofDet_sub_optimalValue_le_of_isGreedy_value hγ _ (hπ k)
      _ ≤ γ * (γ ^ k * ‖M.value γ (ofDet (π 0)) - M.optimalValue γ‖) := by gcongr
      _ = _ := by rw [pow_succ']; ring

/-- For $`\gamma < 1` the values of policy iteration converge to the optimal value. -/
theorem tendsto_value (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1) :
    Tendsto (fun k ↦ M.value γ (ofDet (π k))) atTop (𝓝 (M.optimalValue γ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (hπ.norm_value_sub_optimalValue_le hγ) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one γ.coe_nonneg
    (NNReal.coe_lt_one.2 hγ)).mul_const ‖M.value γ (ofDet (π 0)) - M.optimalValue γ‖

/-- For $`\gamma < 1`, a policy of policy iteration that is not changed by the next step is optimal.
-/
theorem value_eq_optimalValue_of_apply_succ_eq (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1)
    {k : ℕ} (hk : π (k + 1) = π k) : M.value γ (ofDet (π k)) = M.optimalValue γ := by
  have h := hπ k
  rw [hk] at h
  exact (M.value_ofDet_eq_optimalValue_iff_isGreedy_value hγ _).2 h

section Finite

omit [Countable S]
variable [Finite S]

/-- On a finite state space and for $`\gamma < 1`, let policy iteration keep the current action at
every state where it maximizes the one-step value of the current value. Then the policy no longer
changes at step {lean}`k` once $`|A|^{|S|} \le k + 1`: until it stops changing the values increase
strictly, so the policies are distinct, and there are only $`|A|^{|S|}` deterministic policies. -/
theorem apply_succ_eq_of_card_pow_le (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1)
    (htie : ∀ k s, (∀ a, M.reward s a + γ * M.expect (M.value γ (ofDet (π k))) s a ≤
      M.reward s (π k s) + γ * M.expect (M.value γ (ofDet (π k))) s (π k s)) →
        π (k + 1) s = π k s)
    {k : ℕ} (hk : Nat.card A ^ Nat.card S ≤ k + 1) : π (k + 1) = π k := by
  -- Once a policy repeats, it is greedy for its own value, so the tie-breaking rule keeps it.
  have hstep (j : ℕ) (hj : π (j + 1) = π j) : π (j + 2) = π (j + 1) := by
    funext s
    refine htie (j + 1) s fun a ↦ ?_
    have h := (M.isGreedy_iff γ _ _).1 (hπ j) s a
    rwa [← hj] at h
  have hconst (j : ℕ) (hj : π (j + 1) = π j) (i : ℕ) (hji : j ≤ i) : π (i + 1) = π i := by
    induction i, hji using Nat.le_induction with
    | base => exact hj
    | succ i _ ih => exact hstep i ih
  by_contra hne
  have hne' (j : ℕ) (hj : j ≤ k) : π (j + 1) ≠ π j := fun h ↦ hne (hconst j h k hj)
  -- Before that, the values increase strictly, so the policies `π 0, …, π (k + 1)` are distinct.
  set V : ℕ → S → ℝ := fun i ↦ ⇑(M.value γ (ofDet (π i)))
  have hlt (j : ℕ) (hj : j ≤ k) : V j < V (j + 1) := by
    refine Pi.lt_def.2 ⟨hπ.monotone_value hγ (Nat.le_succ j), ?_⟩
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (hne' j hj)
    have h : ¬∀ a, M.reward s a + γ * M.expect (M.value γ (ofDet (π j))) s a ≤
        M.reward s (π j s) + γ * M.expect (M.value γ (ofDet (π j))) s (π j s) :=
      fun h ↦ hs (htie j s h)
    simp only [not_forall, not_le] at h
    obtain ⟨a, ha⟩ := h
    -- `V^(π j) s = r s (π j s) + γ E (π j s) < r s a + γ E a ≤ T V^(π j) s`.
    have hV : M.value γ (ofDet (π j)) s =
        M.reward s (π j s) + γ * M.expect (M.value γ (ofDet (π j))) s (π j s) := by
      rw [← M.bellmanEval_ofDet_apply, M.bellmanEval_value hγ]
    refine ⟨s, M.value_lt_value_ofDet_of_isGreedy hγ _ (hπ j) ?_⟩
    rw [hV]
    exact ha.trans_le (M.le_bellman γ _ s a)
  have hsm : StrictMonoOn V (Set.Iic (k + 1)) :=
    strictMonoOn_Iic_of_lt_succ fun j hj ↦ hlt j (Nat.lt_succ_iff.1 hj)
  have hinj : Function.Injective fun i : Fin (k + 2) ↦ π i := fun i j hij ↦
    Fin.ext <| hsm.injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (congrArg (fun p ↦ ⇑(M.value γ (ofDet p))) hij)
  have hcard := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_fun] at hcard
  omega

/-- On a finite state space and for $`\gamma < 1`, policy iteration with the tie-breaking rule of
{name}`MDP.IsPolicyIteration.apply_succ_eq_of_card_pow_le` reaches the optimal value once
$`|A|^{|S|} \le k + 1`. -/
theorem value_eq_optimalValue_of_card_pow_le (hπ : M.IsPolicyIteration γ π) (hγ : γ < 1)
    (htie : ∀ k s, (∀ a, M.reward s a + γ * M.expect (M.value γ (ofDet (π k))) s a ≤
      M.reward s (π k s) + γ * M.expect (M.value γ (ofDet (π k))) s (π k s)) →
        π (k + 1) s = π k s)
    {k : ℕ} (hk : Nat.card A ^ Nat.card S ≤ k + 1) :
    M.value γ (ofDet (π k)) = M.optimalValue γ :=
  hπ.value_eq_optimalValue_of_apply_succ_eq hγ (hπ.apply_succ_eq_of_card_pow_le hγ htie hk)

end Finite

end IsPolicyIteration

end Greedy

end TauCeti.MDP
