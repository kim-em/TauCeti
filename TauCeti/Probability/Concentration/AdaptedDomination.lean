/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Distributions.Binomial
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Order.BigOperators.Sum.Filter
import TauCeti.Data.Fintype.Fin
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.Complement
import scripts.DocRoles

set_option doc.verso true

/-!
# Adapted indicators are dominated by a binomial law

Let $`\alpha` be a finite type and let $`\omega : \operatorname{Fin}(N) \to \alpha` be an outcome of
$`N` draws. Let $`S` be a set of times. For each $`t \in S` let $`Y t \omega` be an event that
depends only on the draws $`\omega s` with $`s \le t`, and let
$`C(\omega) = \#\{t \in S \mid Y(t, \omega)\}` count the times of $`S` at which the event occurs.
Let $`B \sim \operatorname{Bin}(\#S, p)`.

* If, for each $`t \in S` and each outcome, at most a proportion $`p` of the values of the draw $`t`
  (the other draws fixed) make $`Y(t)` occur, then for each $`k` the number of outcomes with
  $`k \le C` is at most $`P(B \ge k)` times the number of all outcomes, the {name}`Fintype.card`
  of {forward_lean}`Fin N → α`.
* If that proportion is always at least $`p`, then for each $`k` the number of outcomes with
  $`C \le k` is at most $`P(B \le k)` times the number of all outcomes.

The bounds are statements about counts, so they also hold for an empty $`\alpha`. When
{forward_lean}`Fin N → α` is nonempty and all outcomes are equally likely, they give
$`P(C \ge k) \le P(B \ge k)` and $`P(C \le k) \le P(B \le k)`.

## Main statements

* {forward}`Finset.card_card_filter_ge_le_binomial_of_adapted`: the upper tails.
* {forward}`Finset.card_card_filter_le_le_binomial_of_adapted`: the lower tails.

## Implementation notes

The upper tail is proved by induction on $`N` for the shifted count $`c + C`, for all $`c` and $`k`.
The step fixes the first draw $`a` and applies the induction hypothesis to the remaining draws, with
the shift $`c + 1` when time $`0` is in $`S` and $`Y(0)` occurs at $`a`, and $`c` otherwise. Only
the event at time $`0` must depend on the first draw alone for this split. Averaging over $`a`
({name}`Finset.sum_ite_le_card_mul_of_card_filter_le`) and Pascal's rule
{name}`TauCeti.Probability.binomial_add_one_real_apply` close the step, because the shifted tail of
the binomial law grows with the shift. The lower tail follows from the upper tail for the complement
events and the probability $`1 - p`.

## References

* Y. Azar, A. Z. Broder, A. R. Karlin, E. Upfal, _Balanced allocations_, SIAM J. Comput. 29
  (1999), 180-200, Lemma 3.1.
* M. Mitzenmacher, A. W. Richa, R. Sitaraman, *The power of two random choices: a survey of
  techniques and results*, in Handbook of Randomized Computing, Kluwer, 2001, 255-312, Lemma 2.
-/

public section

open Finset MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti.Probability

variable {α : Type*} [Fintype α]

/-- Split the outcome into its first draw $`a` and the remaining draws $`\omega'`: the number of
outcomes with $`k \le c + C` is the sum over $`a` of the number of $`\omega'` with $`k \le c' + C'`.
Here $`C'` counts the times $`t` with $`\operatorname{succ}(t) \in S` at which
$`Y(\operatorname{succ}(t), \operatorname{cons}(a, \omega'))` occurs, and $`c' = c + 1` when
$`0 \in S` and {lean}`Y 0` occurs on the constant outcome $`a`, $`c' = c` otherwise. Only the event
at time $`0` must depend on the first draw alone. -/
private lemma card_filter_le_add_eq_sum {N : ℕ} {S : Finset (Fin (N + 1))}
    {Y : Fin (N + 1) → (Fin (N + 1) → α) → Prop} [∀ t, DecidablePred (Y t)]
    (h0 : 0 ∈ S → ∀ ω, Y 0 ω ↔ Y 0 fun _ => ω 0) (c k : ℕ) :
    #{ω | k ≤ c + #{t ∈ S | Y t ω}} =
      ∑ a, #{ω' : Fin N → α | k ≤ (c + if 0 ∈ S ∧ Y 0 (fun _ => a) then 1 else 0) +
        #{t ∈ ({t | t.succ ∈ S} : Finset (Fin N)) | Y t.succ (Fin.cons a ω')}} := by
  have hZ (a : α) (ω' : Fin N → α) :
      (0 ∈ S ∧ Y 0 (Fin.cons a ω')) ↔ (0 ∈ S ∧ Y 0 fun _ => a) :=
    and_congr_right fun h => by rw [h0 h (Fin.cons a ω'), Fin.cons_zero]
  rw [Fin.card_filter_eq_sum_card_filter_cons]
  simp_rw [Finset.card_filter_eq_ite_add_card_filter_succ S, hZ, ← add_assoc]

/-- If at most a proportion {lean}`p` of the first draws $`a` make an event {lean}`Q` occur on
{forward_lean}`Function.update ω 0 a`, for each fixed $`\omega`, and {lean}`Q` depends only on the
first draw, then the same bound holds for the constant outcomes {forward_lean}`fun _ => a`. -/
private lemma card_filter_const_le {N : ℕ} {Q : (Fin (N + 1) → α) → Prop} [DecidablePred Q]
    {p : ℝ} (h0 : ∀ ω, Q ω ↔ Q fun _ => ω 0)
    (hp : ∀ ω, (#{a | Q (Function.update ω 0 a)} : ℝ) ≤ p * Fintype.card α) :
    (#{a | Q fun _ => a} : ℝ) ≤ p * #(univ : Finset α) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · simp
  refine le_of_eq_of_le ?_ ((hp fun _ => a₀).trans_eq (by rw [card_univ]))
  congr 2
  refine filter_congr fun a _ => ?_
  rw [h0 (Function.update _ 0 a), Function.update_self]

/-- The upper tail bound for the count shifted by {lean}`c`. The induction on {lean}`N` needs the
shift. -/
private theorem card_le_add_card_filter_le_binomial (p : unitInterval) : ∀ {N : ℕ}
    (S : Finset (Fin N)) (Y : Fin N → (Fin N → α) → Prop) [∀ t, DecidablePred (Y t)],
    (∀ t ∈ S, DependsOn (Y t) (Set.Iic t)) →
    (∀ t ∈ S, ∀ ω, (#{a | Y t (Function.update ω t a)} : ℝ) ≤ p * Fintype.card α) →
    ∀ c k : ℕ, (#{ω | k ≤ c + #{t ∈ S | Y t ω}} : ℝ) ≤
      Bin(#S, p).real {j | k ≤ c + j} * Fintype.card (Fin N → α)
  | 0, S, Y, _, _, _, c, k => by
    obtain rfl := Finset.eq_empty_of_isEmpty S
    by_cases hkc : k ≤ c <;> simp [hkc, binomial_zero, measureReal_def]
  | N + 1, S, Y, _, hY, hp, c, k => by
    -- the event at time `0` depends only on the first draw
    have h0 (h : 0 ∈ S) (ω : Fin (N + 1) → α) : Y 0 ω ↔ Y 0 fun _ => ω 0 :=
      (hY 0 h fun s hs => by rw [Fin.le_zero_iff.1 hs]).to_iff
    -- for each first draw `a`, the remaining draws carry an adapted family on `{t | t.succ ∈ S}`
    have ih (a : α) (c' : ℕ) :
        (#{ω' | k ≤ c' + #{t ∈ ({t | t.succ ∈ S} : Finset (Fin N)) |
          Y t.succ (Fin.cons a ω')}} : ℝ) ≤
        Bin(#({t | t.succ ∈ S} : Finset (Fin N)), p).real {j | k ≤ c' + j} *
          Fintype.card (Fin N → α) := by
      refine card_le_add_card_filter_le_binomial p _ (fun t ω' => Y t.succ (Fin.cons a ω'))
        (fun t ht ω₁ ω₂ h => hY _ (mem_filter.1 ht).2 fun s hs => ?_)
        (fun t ht ω' => by simpa only [Fin.cons_update] using hp _ (mem_filter.1 ht).2 _) c' k
      cases s using Fin.cases with
      | zero => simp
      | succ s => simpa using h s (Fin.succ_le_succ_iff.1 hs)
    rw [card_filter_le_add_eq_sum h0, Nat.cast_sum]
    refine (sum_le_sum fun a _ => ih a _).trans ?_
    have hcard : (Fintype.card (Fin (N + 1) → α) : ℝ) =
        Fintype.card α * Fintype.card (Fin N → α) := by
      simp only [Fintype.card_pi_const, pow_succ', Nat.cast_mul]
    have hS : #S = (if 0 ∈ S then 1 else 0) + #({t | t.succ ∈ S} : Finset (Fin N)) := by
      simpa using Finset.card_filter_eq_ite_add_card_filter_succ S fun _ => True
    rw [← sum_mul, hcard, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    by_cases h0S : 0 ∈ S
    · have hset : (· + 1) ⁻¹' {j | k ≤ c + j} = {j | k ≤ c + 1 + j} :=
        Set.ext fun j => by simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega
      have h (a : α) : Bin(#({t | t.succ ∈ S} : Finset (Fin N)), p).real
          {j | k ≤ (c + if 0 ∈ S ∧ Y 0 (fun _ => a) then 1 else 0) + j} =
          if 0 ∈ S ∧ Y 0 (fun _ => a)
          then Bin(#({t | t.succ ∈ S} : Finset (Fin N)), p).real {j | k ≤ c + 1 + j}
          else Bin(#({t | t.succ ∈ S} : Finset (Fin N)), p).real {j | k ≤ c + j} := by
        split_ifs <;> rfl
      simp only [h]
      rw [hS, ite_eq_left h0S, add_comm 1, binomial_add_one_real_apply, hset, ← card_univ]
      refine (sum_ite_le_card_mul_of_card_filter_le univ _ (measureReal_mono fun j hj => ?_)
        (by simpa only [h0S, true_and] using card_filter_const_le (h0 h0S) (hp 0 h0S))).trans_eq
        (by ring)
      simp only [Set.mem_ofPred_eq] at hj ⊢
      omega
    · rw [hS, ite_eq_right h0S, zero_add]
      simp [h0S, nsmul_eq_mul, mul_comm]

/-- *Domination of adapted indicators by a binomial law, upper tails.* Let $`Y(t)` depend only on
the draws up to time $`t`, for each $`t \in S`. If, for each $`t \in S` and each outcome $`\omega`,
at most a proportion {lean}`p` of the values $`a` of the draw $`t` make
$`Y(t, \operatorname{update}(\omega, t, a))` hold, then the number of outcomes with at least
{lean}`k` times $`t \in S` where $`Y(t)` holds is at most $`P(B \ge k)` times the number of
outcomes, for $`B \sim \operatorname{Bin}(\#S, p)`. -/
theorem _root_.Finset.card_card_filter_ge_le_binomial_of_adapted {N : ℕ} (S : Finset (Fin N))
    (Y : Fin N → (Fin N → α) → Prop) [∀ t, DecidablePred (Y t)]
    (hY : ∀ t ∈ S, DependsOn (Y t) (Set.Iic t)) (p : unitInterval)
    (hp : ∀ t ∈ S, ∀ ω, (#{a | Y t (Function.update ω t a)} : ℝ) ≤ p * Fintype.card α)
    (k : ℕ) :
    (#{ω | k ≤ #{t ∈ S | Y t ω}} : ℝ) ≤
      Bin(#S, p).real {j | k ≤ j} * Fintype.card (Fin N → α) := by
  simpa using card_le_add_card_filter_le_binomial p S Y hY hp 0 k

/-- *Domination of adapted indicators by a binomial law, lower tails.* Let $`Y(t)` depend only on
the draws up to time $`t`, for each $`t \in S`. If, for each $`t \in S` and each outcome $`\omega`,
at least a proportion {lean}`p` of the values $`a` of the draw $`t` make
$`Y(t, \operatorname{update}(\omega, t, a))` hold, then the number of outcomes with at most
{lean}`k` times $`t \in S` where $`Y(t)` holds is at most $`P(B \le k)` times the number of
outcomes, for $`B \sim \operatorname{Bin}(\#S, p)`. -/
theorem _root_.Finset.card_card_filter_le_le_binomial_of_adapted {N : ℕ} (S : Finset (Fin N))
    (Y : Fin N → (Fin N → α) → Prop) [∀ t, DecidablePred (Y t)]
    (hY : ∀ t ∈ S, DependsOn (Y t) (Set.Iic t)) (p : unitInterval)
    (hp : ∀ t ∈ S, ∀ ω, (p : ℝ) * Fintype.card α ≤ #{a | Y t (Function.update ω t a)})
    (k : ℕ) :
    (#{ω | #{t ∈ S | Y t ω} ≤ k} : ℝ) ≤
      Bin(#S, p).real {j | j ≤ k} * Fintype.card (Fin N → α) := by
  -- at most `k` times with the event means at least `#S - k` times with its complement
  have hset : #{ω | #{t ∈ S | Y t ω} ≤ k} = #{ω | #S - k ≤ #{t ∈ S | ¬Y t ω}} := by
    refine congrArg card (filter_congr fun ω _ => ?_)
    have := card_filter_add_card_filter_not (s := S) fun t => Y t ω
    omega
  rw [hset, Set.Iic_def, binomial_real_Iic_eq_binomial_symm_real_Ici]
  refine S.card_card_filter_ge_le_binomial_of_adapted (fun t ω => ¬Y t ω)
    (fun t ht _ _ h => congrArg Not (hY t ht h)) (σ p) (fun t ht ω => ?_) _
  have hc : (#{a | Y t (Function.update ω t a)} : ℝ) + #{a | ¬Y t (Function.update ω t a)} =
      Fintype.card α := by
    exact_mod_cast card_filter_add_card_filter_not (s := univ) fun a =>
      Y t (Function.update ω t a)
  rw [coe_symm_eq]
  linarith [hp t ht ω]

end TauCeti.Probability
