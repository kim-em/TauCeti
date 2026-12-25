/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents
public import TauCeti.NumberTheory.Real.GoldenRatio
import scripts.DocRoles

set_option doc.verso true

/-!
# Hurwitz's theorem for three consecutive convergents

Hurwitz's theorem
({name (scope := "Mathlib.NumberTheory.DiophantineApproximation.Hurwitz")}`Real.infinite_rat_abs_sub_lt_one_div_sqrt_five_mul_den_sq_of_irrational`)
gives every irrational $`\xi` infinitely many rationals $`r` with
$`|\xi - r| < 1 / (\sqrt{5} \cdot \operatorname{den}(r)^2)`. The approximations can be taken among
the convergents $`p_k / q_k`: of any three consecutive convergents, one satisfies
$`q_k |q_k \xi - p_k| < 1 / \sqrt{5}`.

If two consecutive convergents fail this, the identity
$`|\varepsilon_n| q_{n+1} + |\varepsilon_{n+1}| q_n = 1` for the errors
$`\varepsilon_k = q_k \xi - p_k` gives $`q_{n+1}^2 - \sqrt{5} q_n q_{n+1} + q_n^2 \le 0`, hence
$`q_{n+1} < \varphi q_n`; the inequality is strict because $`\varphi` is irrational. Two such ratios
contradict $`q_{n+2} \ge q_{n+1} + q_n`. This holds for every real $`\xi`: once the expansion has
terminated, the error vanishes.

The sharpness of the constant $`\sqrt{5}` at the golden ratio is
{name (scope := "TauCeti.NumberTheory.DiophantineApproximation.Hurwitz")}`TauCeti.finite_setOf_abs_goldenRatio_sub_lt_of_sqrt_five_lt`.

## Main results

* {forward}`Real.convDen_succ_lt_goldenRatio_mul_convDen`: if two consecutive convergents fail
  Hurwitz's bound, then $`q_{n+1} < \varphi q_n`.
* {forward}`Real.exists_convDen_mul_abs_convErr_lt_inv_sqrt_five`: one of three consecutive
  convergents satisfies $`q_k |q_k \xi - p_k| < 1 / \sqrt{5}`.

## References

* G. H. Hardy and E. M. Wright, _An Introduction to the Theory of Numbers_, ch. XI, §11.9.
-/

public section

open scoped goldenRatio

namespace Real

open GenContFract
open GenContFract (of)

variable {ξ : ℝ} {n : ℕ}

/-- If two consecutive convergents $`p_n / q_n` and $`p_{n+1} / q_{n+1}` both satisfy
$`q_k |q_k \xi - p_k| \ge 1 / \sqrt{5}`, then $`q_{n+1} < \varphi q_n`. -/
theorem convDen_succ_lt_goldenRatio_mul_convDen
    (hn : 1 / √5 ≤ ξ.convDen n * |ξ.convErr n|)
    (hn₁ : 1 / √5 ≤ ξ.convDen (n + 1) * |ξ.convErr (n + 1)|) :
    (ξ.convDen (n + 1) : ℝ) < φ * ξ.convDen n := by
  -- After termination the error vanishes, against `hn`.
  have h : ¬(of ξ).TerminatedAt n := fun ht ↦ by
    rw [convErr_eq_zero_of_terminatedAt ht, abs_zero, mul_zero] at hn
    exact (by positivity : (0 : ℝ) < 1 / √5).not_ge hn
  have key := abs_convErr_mul_convDen_succ_add_abs_convErr_succ_mul_convDen h
  have hx : (0 : ℝ) < ξ.convDen n := cast_convDen_pos ξ n
  set x : ℝ := (ξ.convDen n : ℝ)
  set y : ℝ := (ξ.convDen (n + 1) : ℝ)
  set e := |ξ.convErr n|
  set f := |ξ.convErr (n + 1)|
  rw [div_le_iff₀ (by positivity)] at hn hn₁
  -- `y ^ 2 + x ^ 2 ≤ √5 x y (e y + f x) = √5 x y`
  have hq : y ^ 2 - √5 * x * y + x ^ 2 ≤ 0 := by
    have heq : √5 * x * y = y ^ 2 * (x * e * √5) + x ^ 2 * (y * f * √5) := by
      linear_combination (-(√5 * x * y)) * key
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg y),
      mul_le_mul_of_nonneg_left hn₁ (sq_nonneg x)]
  refine (TauCeti.le_goldenRatio_mul_of_sq_sub_sqrt_five_mul_add_sq_nonpos hx.le hq).lt_of_ne
    fun heq ↦ goldenRatio_irrational ⟨(ξ.convDen (n + 1) : ℚ) / ξ.convDen n, ?_⟩
  push_cast
  rw [div_eq_iff hx.ne']
  exact heq

/-- *Hurwitz's theorem for three consecutive convergents.* For every real {lean}`ξ`, among the
convergents $`p_k / q_k` with $`k = n`, $`n + 1`, $`n + 2`, one satisfies
$`q_k |q_k \xi - p_k| < 1 / \sqrt{5}`.

See Hardy and Wright, ch. XI, §11.9. -/
theorem exists_convDen_mul_abs_convErr_lt_inv_sqrt_five (ξ : ℝ) (n : ℕ) :
    ∃ k, n ≤ k ∧ k ≤ n + 2 ∧ (ξ.convDen k : ℝ) * |ξ.convErr k| < 1 / √5 := by
  by_cases h₁ : (of ξ).TerminatedAt (n + 1)
  · refine ⟨n + 1, by omega, by omega, ?_⟩
    rw [convErr_eq_zero_of_terminatedAt h₁, abs_zero, mul_zero]
    positivity
  -- If all three fail, then `qₙ₊₁ < φ qₙ`, `qₙ₊₂ < φ qₙ₊₁` and `qₙ₊₂ ≥ qₙ₊₁ + qₙ`.
  by_contra hne
  push Not at hne
  have hA := convDen_succ_lt_goldenRatio_mul_convDen (hne n le_rfl (by omega))
    (hne (n + 1) (by omega) (by omega))
  have hB := convDen_succ_lt_goldenRatio_mul_convDen (hne (n + 1) (by omega) (by omega))
    (hne (n + 2) (by omega) (by omega))
  have hrec : (ξ.convDen (n + 1) : ℝ) + ξ.convDen n ≤ ξ.convDen (n + 2) := by
    rw [convDen_add_two_eq_partQuot_mul_add h₁]
    have : (1 : ℝ) ≤ ξ.partQuot (n + 1) := mod_cast one_le_partQuot h₁
    push_cast
    nlinarith [cast_convDen_pos ξ (n + 1)]
  -- `qₙ < (φ - 1) qₙ₊₁`, so `φ qₙ < φ (φ - 1) qₙ₊₁ = qₙ₊₁`.
  have h₃ : (ξ.convDen n : ℝ) < (φ - 1) * ξ.convDen (n + 1) := by linarith
  have hφ : φ * (φ - 1) = 1 := by linear_combination goldenRatio_sq
  nlinarith [mul_lt_mul_of_pos_left h₃ goldenRatio_pos]

end Real
