/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.GameTheory.Hedge
import TauCeti.Analysis.MeanInequalities.LogSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Hedge is follow the regularized leader with the entropic regularizer

On the probability simplex {forward_lean}`TauCeti.simplex ι` of a finite type $`\iota`, follow the
regularized leader with the negative entropy $`q \mapsto \sum_a q(a) \log(q(a))` as regularizer, the
step $`\eta` and the linear losses $`q \mapsto g(s) \cdot q` plays at round $`t` a minimizer over
the simplex of

$`\operatorname{entropicObjective}(\eta, g, t, q) = \sum_a q(a) \log(q(a)) + \eta \sum_{s < t} g(s) \cdot q`.

This file shows that this minimizer is unique and is the strategy that Hedge,
{forward_lean}`TauCeti.hedge η`, plays at round $`t` against the payoffs $`-g`: the exponential
weights $`\exp(-(\eta \sum_{s < t} g(s, a)))` normalized by their sum $`Z`. The minimum value is
$`-\log Z`, the negative of the convex conjugate of the negative entropy on the simplex evaluated at
$`-\eta \sum_{s < t} g(s)`. So the iterates of follow the regularized leader with this regularizer
are the strategies of Hedge, which maximizes payoffs, run on the negated losses.

The lower bound is the Gibbs inequality on the simplex,
{name}`TauCeti.neg_log_sum_le_sum_mul_log_div`, for $`q` against the exponential weights, and its
equality case {name}`TauCeti.sum_mul_log_div_eq_neg_log_sum_iff` forces $`q` to be the normalized
exponential weights, which is the Hedge strategy.

## Main definitions

* {forward_lean}`TauCeti.OnlineConvexOptimization.entropicObjective η g t`: the objective of
  follow the regularized leader at round $`t` with the negative entropy as regularizer.

## Main results

* {forward}`TauCeti.OnlineConvexOptimization.neg_log_sum_exp_le_entropicObjective`: on the simplex
  the objective is at least $`-\log \sum_a \exp(-(\eta \sum_{s < t} g(s, a)))`.
* {forward}`TauCeti.OnlineConvexOptimization.entropicObjective_hedge_play_neg`: the Hedge strategy
  against the payoffs $`-g` attains this value.
* {forward}`TauCeti.OnlineConvexOptimization.hedge_play_neg_isMinOn_entropicObjective`: so it
  minimizes the objective over the simplex.
* {forward}`TauCeti.OnlineConvexOptimization.isMinOn_entropicObjective_iff`: it is the only
  minimizer.

## References

* F. Orabona, _A modern introduction to online learning_, arXiv:1912.13213, Section 6.6,
  equation (6.11) and the conjugate of the negative entropy on the simplex, and Section 7.5, for
  the exponential weights as follow the regularized leader.
* Y. Freund and R. E. Schapire, *A decision-theoretic generalization of on-line learning and an
  application to boosting*, Journal of Computer and System Sciences *55* (1997), 119–139.
-/

public section

open Finset Matrix Real

namespace TauCeti.OnlineConvexOptimization

variable {ι : Type*} [Fintype ι]

/-- The objective of follow the regularized leader on the simplex at round {lean}`t` with the
negative entropy as regularizer, the step {lean}`η` and the loss vectors {lean}`g`:
$`\sum_a q(a) \log(q(a)) + \eta \sum_{s < t} g(s) \cdot q`. -/
noncomputable def entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) : ℝ :=
  ∑ a, q a * log (q a) + η * ∑ s ∈ range t, g s ⬝ᵥ q

/-- The defining formula of {name}`entropicObjective`. -/
theorem entropicObjective_def (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) :
    entropicObjective η g t q = ∑ a, q a * log (q a) + η * ∑ s ∈ range t, g s ⬝ᵥ q :=
  (rfl)

/-- The objective as a single sum over the actions, with the scaled cumulative losses
$`\eta \sum_{s < t} g(s, a)`. -/
private theorem entropicObjective_eq_sum (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) :
    entropicObjective η g t q =
      ∑ a, q a * (log (q a) + η * ∑ s ∈ range t, g s a) := by
  simp only [entropicObjective_def, dotProduct, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := range t)]
  congr 1
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun s _ ↦ by ring

/-- The relative entropy of {lean}`q` against the exponential weights
$`\exp(-(\eta \sum_{s < t} g(s, a)))` is the objective. -/
private theorem sum_mul_log_div_exp_eq_entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ)
    (q : ι → ℝ) :
    ∑ a, q a * log (q a / exp (-(η * ∑ s ∈ range t, g s a))) = entropicObjective η g t q := by
  -- Termwise, `x * log (x / exp (-c)) = x * (log x + c)`; a zero weight gives `0` on both sides.
  have hterm (x c : ℝ) : x * log (x / exp (-c)) = x * (log x + c) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [log_div hx (exp_ne_zero _), log_exp, sub_neg_eq_add]
  simp only [hterm, entropicObjective_eq_sum]

/-- On the simplex, the objective of follow the regularized leader with the negative entropy is
at least $`-\log \sum_a \exp(-(\eta \sum_{s < t} g(s, a)))`. -/
theorem neg_log_sum_exp_le_entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ}
    (hq : q ∈ simplex ι) :
    -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a))) ≤ entropicObjective η g t q := by
  rw [← sum_mul_log_div_exp_eq_entropicObjective]
  exact neg_log_sum_le_sum_mul_log_div (fun _ ↦ exp_pos _) hq

/-- On the simplex, the objective takes the value $`-\log \sum_a \exp(-(\eta \sum_{s < t} g(s, a)))`
only at the strategy that Hedge plays at round {lean}`t` against the payoffs $`-g`. -/
theorem entropicObjective_eq_neg_log_sum_exp_iff (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ)
    {q : ι → ℝ} (hq : q ∈ simplex ι) :
    entropicObjective η g t q = -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a))) ↔
      q = (hedge η).play (fun s ↦ -g s) t := by
  rw [← sum_mul_log_div_exp_eq_entropicObjective,
    sum_mul_log_div_eq_neg_log_sum_iff (fun _ ↦ exp_pos _) hq, hedge_play_eq_normalizeWeights]
  simp only [Pi.neg_apply, sum_neg_distrib, mul_neg]

/-- The strategy that Hedge plays at round {lean}`t` against the payoffs $`-g` attains the value
$`-\log \sum_a \exp(-(\eta \sum_{s < t} g(s, a)))` of the objective. -/
theorem entropicObjective_hedge_play_neg (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    entropicObjective η g t ((hedge η).play (fun s ↦ -g s) t) =
      -log (∑ a, exp (-(η * ∑ s ∈ range t, g s a))) := by
  cases isEmpty_or_nonempty ι
  · simp [entropicObjective_def, dotProduct]
  exact (entropicObjective_eq_neg_log_sum_exp_iff η g t (hedge_play_mem_simplex η _ t)).2 rfl

/-- *Hedge is follow the regularized leader with the entropic regularizer.* The strategy that
Hedge with rate {lean}`η` plays at round {lean}`t` against the payoffs $`-g` minimizes
$`\sum_a q(a) \log(q(a)) + \eta \sum_{s < t} g(s) \cdot q` over the simplex. -/
theorem hedge_play_neg_isMinOn_entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    IsMinOn (entropicObjective η g t) (simplex ι) ((hedge η).play (fun s ↦ -g s) t) :=
  isMinOn_iff.2 fun _ hq ↦ (entropicObjective_hedge_play_neg η g t).trans_le
    (neg_log_sum_exp_le_entropicObjective η g t hq)

/-- The strategy that Hedge plays at round {lean}`t` against the payoffs $`-g` is the only minimizer
over the simplex of the objective of follow the regularized leader with the negative entropy. -/
theorem isMinOn_entropicObjective_iff (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ}
    (hq : q ∈ simplex ι) :
    IsMinOn (entropicObjective η g t) (simplex ι) q ↔ q = (hedge η).play (fun s ↦ -g s) t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hedge_play_neg_isMinOn_entropicObjective η g t⟩
  have := nonempty_of_mem_simplex hq
  refine (entropicObjective_eq_neg_log_sum_exp_iff η g t hq).1 (le_antisymm ?_
    (neg_log_sum_exp_le_entropicObjective η g t hq))
  rw [← entropicObjective_hedge_play_neg η g t]
  exact isMinOn_iff.1 h _ (hedge_play_mem_simplex η _ t)

end TauCeti.OnlineConvexOptimization
