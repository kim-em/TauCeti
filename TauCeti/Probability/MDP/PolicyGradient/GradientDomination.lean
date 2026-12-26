/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MDP.PolicyGradient.Direct
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradient domination for the direct parametrization

The averaged value $`V^{\pi}(\mu) = \sum_{s} \mu(s) V^{\pi}(s)` ({name}`TauCeti.MDP.objective`) of a
finite discounted Markov decision process is not concave in the policy $`\pi`, but it is _gradient
dominated_: the gap $`V^{\pi'}(\rho) - V^{\pi}(\rho)` to any policy $`\pi'` is controlled by the
largest directional derivative of $`\theta \mapsto V^{\theta}(\mu)` at $`\pi` towards another
policy, up to the factor $`C / (1 - \gamma)`, where $`C` bounds the distribution mismatch
$`d^{\pi'}_{\rho} \le C \mu` between the visitation vector of $`\pi'` and the weight vector $`\mu`.
In particular, if no direction towards another policy increases $`V^{\theta}(\mu)` to first order at
$`\pi`, then $`V^{\pi'}(\rho) \le V^{\pi}(\rho)` whenever $`\rho \ge 0` and
$`d^{\pi'}_{\rho} \le C \mu` for some $`C \ge 0`; when $`\mu` is positive at every state such a $`C`
exists for all $`\pi'` and $`\rho \ge 0`, so $`\pi` is then optimal.

The directional derivative of $`\theta \mapsto V^{\theta}(\mu)` at a policy $`\pi` towards a table
$`\bar{\pi}` with rows summing to one is
$`(1 - \gamma)^{-1} \sum_{s} d^{\pi}_{\mu}(s) \sum_{a} \bar{\pi}(s, a) A^{\pi}(s, a)`, by the policy
gradient theorem ({name}`TauCeti.MDP.fderiv_objective`). For $`\mu \ge 0`, its value towards a table
$`\bar{\pi}` that is greedy for the advantage $`A^{\pi}` is at least its value towards every policy,
and is the largest one towards a policy when $`\bar{\pi}` is itself a policy. The performance
difference identity ({name}`TauCeti.MDP.objective_sub_objective`) then bounds the gap by the same
greedy advantages weighted by $`d^{\pi'}_{\rho}`, and the comparison
$`d^{\pi}_{\nu} \ge (1 - \gamma) \nu` for $`\nu = C \mu \ge 0`
({name}`TauCeti.MDP.smul_le_visitation`) closes the bound.

## Main results

* {forward}`TauCeti.MDP.fderiv_objective_sub`: the directional derivative of
  $`\theta \mapsto V^{\theta}(\mu)` at a policy towards a table $`\bar{\pi}` with rows summing to
  one.
* {forward}`TauCeti.MDP.fderiv_objective_sub_le`: for $`\mu \ge 0`, the directional derivative
  towards a table greedy for the advantage of $`\pi` dominates the one towards every policy.
* {forward}`TauCeti.MDP.objective_sub_objective_le_fderiv`: *gradient domination*, for a greedy
  $`\bar{\pi}`: if $`d^{\pi'}_{\rho} \le C \mu` and $`\rho \ge 0`, then
  $`V^{\pi'}(\rho) - V^{\pi}(\rho) \le C / (1 - \gamma) \cdot \partial_{\bar{\pi} - \pi} V^{\pi}(\mu)`.
* {forward}`TauCeti.MDP.exists_isChannel_objective_sub_objective_le_fderiv`: the same bound towards
  some policy $`\bar{\pi}`, which can be taken deterministic and greedy.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. *22* (2021), no. 98,
  Lemma 4 (stated there for an optimal $`\pi'` and probability vectors $`\mu`, $`\rho`).
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A} {γ : ℝ≥0}
  {π π' πbar : S → A → ℝ}

/-- The directional derivative of the averaged value at a policy: at a policy {lean}`π` and for
$`\gamma < 1`, the derivative of $`\theta \mapsto V^{\theta}(\mu)` at {lean}`π` in the direction
{lean}`πbar - π`, for a table {lean}`πbar` whose rows sum to one, is
$`(1 - \gamma)^{-1} \sum_{s} d^{\pi}_{\mu}(s) \sum_{a} \bar{\pi}(s, a) A^{\pi}(s, a)`. -/
theorem fderiv_objective_sub (hγ : γ < 1) (hπ : IsChannel π) (hπbar : ∀ s, ∑ a, πbar s a = 1)
    (μ : S → ℝ) :
    fderiv ℝ (M.objective γ μ) π (πbar - π) =
      (1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ μ π s * ∑ a, πbar s a * M.advantage γ π s a := by
  rw [fderiv_objective (isUnit_one_sub_smul_transMatrix hγ hπ) hγ.ne μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- Since `∑ a, π s a * Q^π s a = V^π s` and the row `πbar s` sums to one, the
  -- `(πbar - π)`-weighted sum of `Q^π s` is the `πbar`-mean of `A^π s`.
  have key : ∑ a, (πbar - π) s a * M.policyQ γ π s a =
      ∑ a, πbar s a * M.advantage γ π s a := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      sum_mul_policyQ_eq_policyValue hγ hπ, advantage_apply, mul_sub, ← Finset.sum_mul, hπbar,
      one_mul]
  rw [← key, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Let $`\mu \ge 0` and let {lean}`πbar` be a table with rows summing to one that is greedy for the
advantage of a policy {lean}`π` (at every state, its mean of $`A^{\pi} s` dominates the advantage of
every action). Then the directional derivative of $`\theta \mapsto V^{\theta}(\mu)` at {lean}`π`
towards {lean}`πbar` is at least the one towards every policy {lean}`σ`. It is the largest one
towards a policy when {lean}`πbar` is itself a policy; in general {lean}`πbar` may have negative
entries, and the bound may be strict. -/
theorem fderiv_objective_sub_le (hγ : γ < 1) (hπ : IsChannel π) {μ : S → ℝ} (hμ : 0 ≤ μ)
    (hπbar : ∀ s, ∑ a, πbar s a = 1)
    (hgreedy : ∀ s a, M.advantage γ π s a ≤ ∑ b, πbar s b * M.advantage γ π s b)
    {σ : S → A → ℝ} (hσ : IsChannel σ) :
    fderiv ℝ (M.objective γ μ) π (σ - π) ≤ fderiv ℝ (M.objective γ μ) π (πbar - π) := by
  have hγ' : 0 ≤ (1 - (γ : ℝ))⁻¹ := inv_nonneg.2 (sub_nonneg.2 (by exact_mod_cast hγ.le))
  rw [fderiv_objective_sub hγ hπ hσ.sum_eq_one, fderiv_objective_sub hγ hπ hπbar]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (hσ.sum_mul_le s (hgreedy s)) (visitation_nonneg hγ hπ hμ s)) hγ'

/-- *Gradient domination* for the direct parametrization, towards a greedy table. Let {lean}`π` and
{lean}`π'` be policies, $`\gamma < 1`, $`\rho \ge 0`, and {lean}`C` a real with
$`d^{\pi'}_{\rho} \le C \mu` coordinatewise. For a table {lean}`πbar` with rows summing to one that
is greedy for the advantage of {lean}`π`,
$`V^{\pi'}(\rho) - V^{\pi}(\rho) \le C / (1 - \gamma) \cdot \partial_{\bar{\pi} - \pi} V^{\pi}(\mu)`.

For $`\mu \ge 0` the directional derivative towards {lean}`πbar` is at least the one towards every
policy ({name}`TauCeti.MDP.fderiv_objective_sub_le`), so it is the largest one when {lean}`πbar` is
a policy. The least admissible {lean}`C`, when {lean}`μ` has full support, is the distribution
mismatch coefficient $`\max_s d^{\pi'}_{\rho} s / \mu s`. -/
theorem objective_sub_objective_le_fderiv (hγ : γ < 1) {μ ρ : S → ℝ} (hρ : 0 ≤ ρ)
    (hπ : IsChannel π) (hπ' : IsChannel π') (hπbar : ∀ s, ∑ a, πbar s a = 1)
    (hgreedy : ∀ s a, M.advantage γ π s a ≤ ∑ b, πbar s b * M.advantage γ π s b) {C : ℝ}
    (hC : ∀ s, M.visitation γ ρ π' s ≤ C * μ s) :
    M.objective γ ρ π' - M.objective γ ρ π ≤
      C / (1 - (γ : ℝ)) * fderiv ℝ (M.objective γ μ) π (πbar - π) := by
  have hγ' : 0 < 1 - (γ : ℝ) := sub_pos.2 (by exact_mod_cast hγ)
  -- The greedy means `m s = ∑ b, πbar s b * A^π s b` are nonnegative: they dominate the `π`-mean
  -- of the advantage, which is zero.
  set m : S → ℝ := fun s ↦ ∑ b, πbar s b * M.advantage γ π s b
  have hm : ∀ s, 0 ≤ m s := fun s ↦
    (sum_mul_advantage_eq_zero hγ hπ s).symm.le.trans (hπ.sum_mul_le s (hgreedy s))
  have hd' := visitation_nonneg (M := M) hγ hπ' hρ
  -- The weight vector `C μ` dominates `d^{π'}_ρ ≥ 0`, so `(1 - γ) C μ ≤ d^π_{C μ} = C d^π_μ`.
  have hle := smul_le_visitation (M := M) (μ := C • μ) hγ hπ fun s ↦ (hd' s).trans (hC s)
  rw [visitation_smul] at hle
  have hpt : ∀ s, M.visitation γ ρ π' s ≤ (1 - (γ : ℝ))⁻¹ * (C * M.visitation γ μ π s) := by
    intro s
    rw [le_inv_mul_iff₀ hγ']
    have h := hle s
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_left (hC s) hγ'.le).trans h
  rw [objective_sub_objective hγ hπ' π ρ, fderiv_objective_sub hγ hπ hπbar μ]
  calc (1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ ρ π' s * ∑ a, π' s a * M.advantage γ π s a
      ≤ (1 - (γ : ℝ))⁻¹ * ∑ s, (1 - (γ : ℝ))⁻¹ * (C * M.visitation γ μ π s) * m s :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
          (mul_le_mul_of_nonneg_left (hπ'.sum_mul_le s (hgreedy s)) (hd' s)).trans
            (mul_le_mul_of_nonneg_right (hpt s) (hm s))) (inv_nonneg.2 hγ'.le)
    _ = C / (1 - (γ : ℝ)) * ((1 - (γ : ℝ))⁻¹ * ∑ s, M.visitation γ μ π s * m s) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- *Gradient domination* for the direct parametrization. Let {lean}`π` and {lean}`π'` be policies,
$`\gamma < 1`, $`\rho \ge 0`, and {lean}`C` a real with $`d^{\pi'}_{\rho} \le C \mu` coordinatewise.
Then there is a policy $`\bar{\pi}` with
$`V^{\pi'}(\rho) - V^{\pi}(\rho) \le C / (1 - \gamma) \cdot \partial_{\bar{\pi} - \pi} V^{\pi}(\mu)`.

The policy $`\bar{\pi}` plays at every state an action of largest advantage $`A^{\pi}`; for
$`\mu \ge 0` its directional derivative is the largest one towards a policy
({name}`TauCeti.MDP.fderiv_objective_sub_le`), so for $`C \ge 0` the gap is at most
$`C / (1 - \gamma)` times the largest directional derivative of $`\theta \mapsto V^{\theta}(\mu)` at
{lean}`π` towards a policy. -/
theorem exists_isChannel_objective_sub_objective_le_fderiv (hγ : γ < 1) {μ ρ : S → ℝ}
    (hρ : 0 ≤ ρ) (hπ : IsChannel π) (hπ' : IsChannel π') {C : ℝ}
    (hC : ∀ s, M.visitation γ ρ π' s ≤ C * μ s) :
    ∃ πbar : S → A → ℝ, IsChannel πbar ∧
      M.objective γ ρ π' - M.objective γ ρ π ≤
        C / (1 - (γ : ℝ)) * fderiv ℝ (M.objective γ μ) π (πbar - π) := by
  classical
  -- At every state the actions are nonempty, since the row `π s` sums to one, so the advantage
  -- has a maximiser `d s`.
  have hmax : ∀ s, ∃ a, ∀ b, M.advantage γ π s b ≤ M.advantage γ π s a := fun s ↦ by
    have : Nonempty A := by
      by_contra h
      rw [not_nonempty_iff] at h
      simpa using hπ.sum_eq_one s
    exact Finite.exists_max (M.advantage γ π s)
  choose d hd using hmax
  refine ⟨_, isChannel_single d, objective_sub_objective_le_fderiv hγ hρ hπ hπ'
    (isChannel_single d).sum_eq_one (fun s a ↦ ?_) hC⟩
  simpa [Pi.single_apply] using hd s a

end TauCeti.MDP
