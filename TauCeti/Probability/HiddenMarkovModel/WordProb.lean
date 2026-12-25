/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.HiddenMarkovModel.Forward
public import Mathlib.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Word probabilities of a hidden Markov model and the rank of its Hankel matrix

For a hidden Markov model $`M : \operatorname{HMM}(S, Y)` and a finite word
{forward_lean}`(w : List Y)` of observations, {forward}`TauCeti.HMM.wordProb` of $`M` at $`w` is
$`1` for the empty word and the likelihood of the observations $`w` (padded after its end by its
first letter) for a nonempty word. For a model with emission mass functions it is the probability
that the first {forward_lean}`(w : List Y).length` observations spell $`w`.

A word probability splits at every cut of the word
({forward (full := TauCeti.HMM.wordProb_append)}`wordProb_append`):
$`\operatorname{wordProb}(u \mathbin{+\!\!+} v) = \sum_{s} \operatorname{prefixDensity}(u, s) \cdot \operatorname{suffixDensity}(v, s)`,
where

* $`\operatorname{prefixDensity}_M(u, s)` is the density of the word $`u` jointly with the state
  $`s` at the time after $`u`: $`\operatorname{prefixDensity}([]) = \operatorname{init}` and
  $`\operatorname{prefixDensity}(u \mathbin{+\!\!+} [a], s') = \sum_{s} \operatorname{prefixDensity}(u, s) \cdot \operatorname{dens}(s, a) \cdot \operatorname{trans}(s, s')`;
* $`\operatorname{suffixDensity}_M(v, s)` is the density of the word $`v` read from the state $`s`:
  $`\operatorname{suffixDensity}([], s) = 1` and
  $`\operatorname{suffixDensity}(a :: v, s) = \operatorname{dens}(s, a) \cdot \sum_{s'} \operatorname{trans}(s, s') \cdot \operatorname{suffixDensity}(v, s')`.

On a finite state space this writes every finite submatrix
$`(i, j) \mapsto \operatorname{wordProb}(u(i) \mathbin{+\!\!+} v(j))` of the Hankel matrix of word
probabilities as the product of a matrix with columns indexed by the states and a matrix with rows
indexed by the states, so its rank is at most the number of states
({forward (full := TauCeti.HMM.rank_hankel_le)}`rank_hankel_le`). The prefix densities are the state
vectors on which the letters act linearly
({forward (full := TauCeti.HMM.prefixDensity_concat)}`prefixDensity_concat`), which is what bounds
the length of the words needed to decide whether two models have the same law of observations.

## Main definitions

* {forward}`TauCeti.HMM.wordProb`: the probability of a finite word of observations.
* {forward}`TauCeti.HMM.prefixDensity`: the density of a word jointly with the state after it.
* {forward}`TauCeti.HMM.suffixDensity`: the density of a word read from a given state.

## Main statements

* {forward}`TauCeti.HMM.wordProb_ofFn`: the word probability of the first $`n + 1` observations of a
  sequence is its likelihood at horizon $`n`.
* {forward}`TauCeti.HMM.wordProb_append`: the word probability of $`u ++ v` is the sum over the
  states of the prefix density of $`u` times the suffix density of $`v`.
* {forward}`TauCeti.HMM.rank_hankel_le`: on a finite state space, every finite submatrix of the
  Hankel matrix of word probabilities has rank at most the number of states.

## References

* U. Faigle and A. Schönhuth, *Efficient tests for equivalence of hidden Markov processes and
  quantum random walks*, IEEE Trans. Inform. Theory *57* (2011), 1746–1753, Section 2,
  (10)–(12).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace TauCeti

namespace HMM

variable {S Y : Type*} [MeasurableSpace Y] (M : HMM S Y)

/-! ### Word probabilities -/

/-- The probability of the finite word $`w` of observations: $`1` for the empty word, and for
$`a :: w` the likelihood at horizon {forward_lean}`(w : List Y).length` of the sequence that lists
$`a :: w` and then repeats $`a`. For a model with emission mass functions it is the probability that
the first observations spell the word. -/
def wordProb : List Y → ℝ≥0∞
  | [] => 1
  | a :: w => M.likelihood (fun i ↦ (a :: w).getD i a) w.length

/-- The empty word has probability $`1`. -/
@[simp]
theorem wordProb_nil : M.wordProb [] = 1 :=
  (rfl)

/-- The probability of a nonempty word $`a :: w` is the likelihood at horizon {lean}`w.length` of
the sequence that lists $`a :: w` and then repeats {lean}`a`. -/
theorem wordProb_cons (a : Y) (w : List Y) :
    M.wordProb (a :: w) = M.likelihood (fun i ↦ (a :: w).getD i a) w.length :=
  (rfl)

/-- The probability of the word of the first $`n + 1` observations of a sequence {lean}`y` is the
likelihood of {lean}`y` at horizon {lean}`n`. -/
theorem wordProb_ofFn (y : ℕ → Y) (n : ℕ) :
    M.wordProb (List.ofFn fun i : Fin (n + 1) ↦ y i) = M.likelihood y n := by
  rw [List.ofFn_succ, wordProb_cons, List.length_ofFn]
  refine M.likelihood_congr fun u hu ↦ ?_
  cases u with
  | zero => simp
  | succ k => simp [show k < n by omega]

/-- On a finite state space every word probability is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem wordProb_ne_top [Finite S] (w : List Y) : M.wordProb w ≠ ∞ := by
  cases w with
  | nil => simp
  | cons a w => exact M.likelihood_ne_top _ _

/-! ### Prefix and suffix densities -/

/-- The density of the word {lean}`u` jointly with the state at the time after {lean}`u`:
$`\operatorname{prefixDensity}([]) = \operatorname{init}` and
$`\operatorname{prefixDensity}(u \mathbin{+\!\!+} [a], s') = \sum_{s} \operatorname{prefixDensity}(u, s) \cdot \operatorname{dens}(s, a) \cdot \operatorname{trans}(s, s')`.
-/
def prefixDensity (u : List Y) : S → ℝ≥0∞ :=
  u.foldl (fun g a s' ↦ ∑' s, g s * M.dens s a * M.trans s s') M.init

/-- The density of the word $`v` read from the state $`s`:
$`\operatorname{suffixDensity}([], s) = 1` and
$`\operatorname{suffixDensity}(a :: v, s) = \operatorname{dens}(s, a) \cdot \sum_{s'} \operatorname{trans}(s, s') \cdot \operatorname{suffixDensity}(v, s')`.
-/
def suffixDensity : List Y → S → ℝ≥0∞
  | [], _ => 1
  | a :: v, s => M.dens s a * ∑' s', M.trans s s' * suffixDensity v s'

/-- The prefix density of the empty word is the initial law. -/
@[simp]
theorem prefixDensity_nil : M.prefixDensity [] = M.init :=
  (rfl)

/-- Appending a letter {lean}`a` to a word moves its prefix density one step: the density of the
last state is weighted by the emission density at {lean}`a`, and the state then moves by the
transition law. -/
@[simp]
theorem prefixDensity_concat (u : List Y) (a : Y) (s' : S) :
    M.prefixDensity (u ++ [a]) s' = ∑' s, M.prefixDensity u s * M.dens s a * M.trans s s' := by
  simp [prefixDensity]

/-- The suffix density of the empty word is $`1`. -/
@[simp]
theorem suffixDensity_nil (s : S) : M.suffixDensity [] s = 1 :=
  (rfl)

/-- Reading a letter {lean}`a` from the state {lean}`s` weighs the emission density of {lean}`s` at
{lean}`a`; the rest of the word is read from the next state. -/
@[simp]
theorem suffixDensity_cons (a : Y) (v : List Y) (s : S) :
    M.suffixDensity (a :: v) s = M.dens s a * ∑' s', M.trans s s' * M.suffixDensity v s' :=
  (rfl)

/-- The forward variable at time {lean}`t` moved by the transition law and paired with the suffix
density of a word {lean}`w` that lists the observations after time {lean}`t` is the likelihood at
horizon {lean}`t + w.length`. -/
private theorem tsum_forward_mul_suffixDensity (y : ℕ → Y) (w : List Y) (t : ℕ)
    (hw : ∀ (i : ℕ) (hi : i < w.length), y (t + 1 + i) = w[i]) :
    ∑' s, M.forward y t s * ∑' s', M.trans s s' * M.suffixDensity w s' =
      M.likelihood y (t + w.length) := by
  induction w generalizing t with
  | nil => simp [likelihood_def]
  | cons a w ih =>
    have ha : y (t + 1) = a := hw 0 (by simp)
    have ih' := ih (t + 1) fun i hi ↦ by
      rw [show t + 1 + 1 + i = t + 1 + (i + 1) by omega]
      exact hw (i + 1) (by simpa using hi)
    rw [List.length_cons, show t + (w.length + 1) = t + 1 + w.length by omega, ← ih']
    simp only [suffixDensity_cons, forward_succ, ha, ← ENNReal.tsum_mul_left, ←
      ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun s' ↦ ?_
    rw [tsum_comm]
    refine tsum_congr fun s'' ↦ tsum_congr fun s ↦ ?_
    ring

/-- The probability of a word {lean}`v` is the sum over the states of the initial probability times
the suffix density of {lean}`v`. -/
theorem wordProb_eq_tsum_init_mul_suffixDensity (v : List Y) :
    M.wordProb v = ∑' s, M.init s * M.suffixDensity v s := by
  cases v with
  | nil => simp
  | cons a w =>
    rw [wordProb_cons, ← Nat.zero_add w.length,
      ← M.tsum_forward_mul_suffixDensity _ w 0 fun i hi ↦ by simp [Nat.add_comm 1 i, hi]]
    simp [mul_assoc]

/-- *The splitting of a word probability.* The probability of $`u ++ v` is the sum over the
states of the prefix density of {lean}`u` times the suffix density of {lean}`v`. -/
theorem wordProb_append (u v : List Y) :
    M.wordProb (u ++ v) = ∑' s, M.prefixDensity u s * M.suffixDensity v s := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp [wordProb_eq_tsum_init_mul_suffixDensity]
  | append_singleton u a ih =>
    rw [List.append_assoc, List.singleton_append, ih]
    simp only [suffixDensity_cons, prefixDensity_concat, ← ENNReal.tsum_mul_left, ←
      ENNReal.tsum_mul_right]
    rw [tsum_comm]
    refine tsum_congr fun s ↦ tsum_congr fun s' ↦ ?_
    ring

/-- The probability of a word is the total mass of its prefix density. -/
theorem wordProb_eq_tsum_prefixDensity (u : List Y) :
    M.wordProb u = ∑' s, M.prefixDensity u s := by
  simpa using M.wordProb_append u []

/-- The prefix density of a word at any state is at most the probability of the word. -/
theorem prefixDensity_le_wordProb (u : List Y) (s : S) : M.prefixDensity u s ≤ M.wordProb u :=
  M.wordProb_eq_tsum_prefixDensity u ▸ le_tsum _ s

/-- On a finite state space every prefix density is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem prefixDensity_ne_top [Finite S] (u : List Y) (s : S) : M.prefixDensity u s ≠ ∞ :=
  ne_top_of_le_ne_top (M.wordProb_ne_top u) (M.prefixDensity_le_wordProb u s)

/-- On a finite state space every suffix density is finite. -/
@[aesop (rule_sets := [finiteness]) safe apply]
theorem suffixDensity_ne_top [Finite S] (v : List Y) (s : S) : M.suffixDensity v s ≠ ∞ := by
  have := Fintype.ofFinite S
  induction v generalizing s with
  | nil => simp
  | cons a v ih =>
    rw [suffixDensity_cons, tsum_fintype]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.sum_ne_top.2 fun s' _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ih s'))

/-! ### The Hankel rank -/

/-- *The Hankel rank bound.* On a finite state space, for any families {lean}`u` and {lean}`v` of
words, the real matrix $`(i, j) \mapsto \operatorname{wordProb}(u(i) \mathbin{+\!\!+} v(j))` has
rank at most the number of states: it is the product of the matrix of prefix densities of the
$`u(i)` and the matrix of suffix densities of the $`v(j)`. -/
theorem rank_hankel_le [Fintype S] {I J : Type*} [Finite J] (u : I → List Y) (v : J → List Y) :
    (Matrix.of fun i j ↦ (M.wordProb (u i ++ v j)).toReal).rank ≤ Fintype.card S := by
  have h : (Matrix.of fun i j ↦ (M.wordProb (u i ++ v j)).toReal) =
      Matrix.of (fun i s ↦ (M.prefixDensity (u i) s).toReal) *
        Matrix.of (fun s j ↦ (M.suffixDensity (v j) s).toReal) := by
    ext i j
    rw [Matrix.of_apply, wordProb_append, tsum_fintype,
      ENNReal.toReal_sum fun s _ ↦ ENNReal.mul_ne_top (M.prefixDensity_ne_top _ s)
        (M.suffixDensity_ne_top _ s)]
    simp [Matrix.mul_apply]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end HMM

end TauCeti
