/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Real.Sqrt
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents
import scripts.DocRoles

set_option doc.verso true

/-!
# The continued fraction of $`\sqrt{2}`

Since $`(\sqrt{2} - 1)^{-1} = \sqrt{2} + 1 = 2 + (\sqrt{2} - 1)`, the continued fraction algorithm
applied to $`\sqrt{2}` returns the integer part $`1` and then the integer part $`2` forever: the
continued fraction of $`\sqrt{2}` is $`[1; 2, 2, \ldots]`.

Its convergents $`p_n / q_n` are $`1/1, 3/2, 7/5, 17/12, 41/29, \ldots`. Besides the second-order
recurrences $`q_{n+2} = 2 q_{n+1} + q_n` and $`p_{n+2} = 2 p_{n+1} + p_n` that every continued
fraction with partial quotients $`2` satisfies, the convergents of $`\sqrt{2}` obey the first-order
rule of Theon of Smyrna's side and diagonal numbers:

$`q_{n+1} = p_n + q_n` and $`p_{n+1} = p_n + 2 q_n`.

The rule shows that the signed error $`q_n \sqrt{2} - p_n` is multiplied by $`1 - \sqrt{2}` at each
step, which gives the exact error

$`q_n \sqrt{2} - p_n = -(1 - \sqrt{2})^{n + 1}`, so that
$`|q_n \sqrt{2} - p_n| = (\sqrt{2} - 1)^{n + 1}`.

Together with the golden ratio $`[1; 1, 1, \ldots]`, this is the simplest explicit continued
fraction of a quadratic irrational. It makes the general facts about convergents, best
approximations and the three-gap theorem computable at $`\sqrt{2}`.

## Main results

* {forward}`TauCeti.partDens_of_sqrt_two`, {forward}`Real.partQuot_sqrt_two`: every partial
  denominator of {lean}`GenContFract.of √2` is $`2`.
* {forward}`Real.convNum_sqrt_two_zero`, {forward}`Real.convDen_sqrt_two_succ`,
  {forward}`Real.convNum_sqrt_two_succ`: the first-order recurrences for the convergents of
  $`\sqrt{2}`.
* {forward}`Real.convErr_sqrt_two`, {forward}`Real.abs_convErr_sqrt_two`: the exact error of the
  $`n`-th convergent.

## References

* G. H. Hardy and E. M. Wright, _An Introduction to the Theory of Numbers_, 6th ed., ch. X,
  §§10.12–10.13 (periodic continued fractions and some special quadratic surds).
* T. L. Heath, _A History of Greek Mathematics_, vol. I, on the side and diagonal numbers of
  Theon of Smyrna.
-/

public section

open GenContFract (of IntFractPair)
open Real

namespace TauCeti

/-- After the first step, the continued fraction algorithm for $`\sqrt{2}` returns the integer part
$`2` and the fractional part $`\sqrt{2} - 1` at every step. -/
private theorem stream_sqrt_two (n : ℕ) : IntFractPair.stream √2 (n + 1) = some ⟨2, √2 - 1⟩ := by
  have hne : √2 - 1 ≠ 0 := by linarith [one_lt_sqrt_two]
  have hof : IntFractPair.of (√2 - 1)⁻¹ = ⟨2, √2 - 1⟩ := by
    have hfloor' : ⌊√2 + 1⌋ = 2 := by rw [Int.floor_add_one, Real.floor_sqrt_two]; norm_num
    simp [IntFractPair.of, inv_sqrt_two_sub_one, hfloor']
  induction n with
  | zero =>
    rw [IntFractPair.stream_succ_of_some (p := ⟨1, √2 - 1⟩) _ hne, hof]
    simp [IntFractPair.stream, IntFractPair.of]
  | succ n ih => rw [IntFractPair.stream_succ_of_some ih hne, hof]

/-- Every partial denominator of the continued fraction of $`\sqrt{2}` is $`2`: the continued
fraction is $`[1; 2, 2, \ldots]`. -/
@[simp]
theorem partDens_of_sqrt_two (n : ℕ) : (of √2).partDens.get? n = some 2 := by
  simpa using GenContFract.partDen_eq_s_b
    (GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (stream_sqrt_two n))

/-- Every natural partial quotient of $`\sqrt{2}` is two. -/
@[simp]
theorem _root_.Real.partQuot_sqrt_two (k : ℕ) : Real.partQuot √2 k = 2 := by
  simp [Real.partQuot_def]

/-- The numerator of the zeroth convergent of $`\sqrt{2}` is $`\lfloor\sqrt{2}\rfloor = 1`. -/
theorem _root_.Real.convNum_sqrt_two_zero : Real.convNum √2 0 = 1 := by
  rw [Real.convNum_zero, Real.floor_sqrt_two]

/-- The convergents of $`\sqrt{2}` satisfy the first-order rule $`q_{n+1} = p_n + q_n`,
$`p_{n+1} = p_n + 2 q_n` of the side and diagonal numbers. -/
private theorem convDen_sqrt_two_succ_and_convNum_sqrt_two_succ (n : ℕ) :
    (Real.convDen √2 (n + 1) : ℤ) = Real.convNum √2 n + Real.convDen √2 n ∧
      Real.convNum √2 (n + 1) = Real.convNum √2 n + 2 * Real.convDen √2 n := by
  have h2 (k : ℕ) : (of √2).partDens.get? k = some ((2 : ℕ) : ℝ) := by simp
  induction n with
  | zero =>
    rw [Real.convDen_one (h2 0), Real.convNum_one (h2 0), ← Real.convNum_zero,
      Real.convNum_sqrt_two_zero, Real.convDen_zero]
    norm_num
  | succ n ih =>
    rw [Real.convDen_add_two (h2 (n + 1)), Real.convNum_add_two (h2 (n + 1))]
    push_cast
    exact ⟨by linear_combination ih.1 - ih.2, by linear_combination ih.2 - 2 * ih.1⟩

/-- The denominators of the convergents of $`\sqrt{2}` satisfy $`q_{n+1} = p_n + q_n`. -/
theorem _root_.Real.convDen_sqrt_two_succ (n : ℕ) :
    (Real.convDen √2 (n + 1) : ℤ) = Real.convNum √2 n + Real.convDen √2 n :=
  (convDen_sqrt_two_succ_and_convNum_sqrt_two_succ n).1

/-- The numerators of the convergents of $`\sqrt{2}` satisfy $`p_{n+1} = p_n + 2 q_n`. -/
theorem _root_.Real.convNum_sqrt_two_succ (n : ℕ) :
    Real.convNum √2 (n + 1) = Real.convNum √2 n + 2 * Real.convDen √2 n :=
  (convDen_sqrt_two_succ_and_convNum_sqrt_two_succ n).2

/-- The signed error $`q_n \sqrt{2} - p_n` of the {lean}`n`-th convergent of $`\sqrt{2}` is
$`-(1 - \sqrt{2})^{n + 1}`. -/
@[simp]
theorem _root_.Real.convErr_sqrt_two (n : ℕ) : Real.convErr √2 n = -(1 - √2) ^ (n + 1) := by
  have hsq : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  induction n with
  | zero =>
    rw [Real.convErr_def, Real.convNum_sqrt_two_zero, Real.convDen_zero]
    push_cast
    ring
  | succ n ih =>
    have hq : (Real.convDen √2 (n + 1) : ℝ) = Real.convNum √2 n + Real.convDen √2 n := by
      exact_mod_cast Real.convDen_sqrt_two_succ n
    have hp : (Real.convNum √2 (n + 1) : ℝ) = Real.convNum √2 n + 2 * Real.convDen √2 n := by
      exact_mod_cast Real.convNum_sqrt_two_succ n
    rw [Real.convErr_def] at ih ⊢
    rw [hq, hp, pow_succ]
    linear_combination (1 - √2) * ih + (Real.convDen √2 n : ℝ) * hsq

/-- The absolute error $`|q_n \sqrt{2} - p_n|` of the {lean}`n`-th convergent of $`\sqrt{2}` is
$`(\sqrt{2} - 1)^{n + 1}`. -/
theorem _root_.Real.abs_convErr_sqrt_two (n : ℕ) :
    |Real.convErr √2 n| = (√2 - 1) ^ (n + 1) := by
  rw [Real.convErr_sqrt_two, abs_neg, abs_pow, abs_sub_comm,
    abs_of_pos (sub_pos.2 one_lt_sqrt_two)]

end TauCeti
