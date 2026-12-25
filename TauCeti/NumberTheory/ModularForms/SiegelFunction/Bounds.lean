/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Effective bounds for Siegel functions

Write $`A = |q| = e^{-2\pi \operatorname{Im} \tau}` for $`\tau` in the upper half-plane. Bounding
each factor of the product defining the Siegel function $`g_r(\tau)` by
$`|1 - x| \le 1 + |x| \le e^{|x|}` gives
$`|g_{(a, b)}(\tau)| \le A^{B_2(a)/2} |1 - w| \exp ((A^{1+a} + A^{1-a}) / (1 - A))` for every real
$`r = (a, b)`, where $`w = e^{2\pi i (a \tau + b)}` has $`|w| = A^a` and $`B_2(x) = x^2 - x + 1/6`.
Two consequences are $`|g_{(a, b)}(\tau)| \le A^{B_2(a)/2} \exp (2 A^a / (1 - A))` for $`a \le 1/2`
and $`|g_{(0, b)}(\tau)| \le A^{1/12} |1 - e^{2\pi i b}| \exp (2A / (1 - A))`.

These are the analytic estimates of the class number one problem; the numerical inequalities
derived from them at large imaginary part are in
{module -checked}`TauCeti.NumberTheory.ModularForms.SiegelFunction.ClassNumberOne`.

## Main results

* {forward}`TauCeti.ModularForm.norm_siegelFunction_le`: the bound with the exact factor $`|1 - w|`.
* {forward}`TauCeti.ModularForm.norm_siegelFunction_le_exp`: $`|g_{(a, b)}(\tau)|` is at most
  $`A^{B_2(a)/2} \exp ((A^a + A^{1-a}) / (1 - A))`.
* {forward}`TauCeti.ModularForm.norm_siegelFunction_le_of_le_half`: for $`a \le 1/2`, the bound
  $`A^{B_2(a)/2} \exp (2 A^a / (1 - A))`.
* {forward}`TauCeti.ModularForm.norm_siegelFunction_le_of_apply_zero_eq_zero`: for $`a = 0`, the
  bound $`A^{1/12} |1 - e^{2\pi i b}| \exp (2A / (1 - A))`.
* {forward}`TauCeti.ModularForm.norm_siegelFunction_zero_half_pow_twelve_le`,
  {forward}`TauCeti.ModularForm.le_norm_siegelFunction_zero_half_pow_twelve`: the two-sided
  enclosure $`4096 A (1 \mp A / (1 - 2A))^{24}` of $`|g_{(0, 1/2)}(\tau)^{12}|` near $`i\infty`.

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §5 (the product
  estimates for Siegel functions).
-/

public section

open Complex
open scoped Real

namespace TauCeti.ModularForm

/-- *The product bound for Siegel functions.* With $`A = |q| = e^{-2\pi \operatorname{Im} \tau}` and
$`w = e^{2\pi i (a \tau + b)}`, every Siegel function satisfies
$`|g_{(a, b)}(\tau)| \le A^{B_2(a)/2} |1 - w| \exp ((A^{1+a} + A^{1-a}) / (1 - A))` on the upper
half-plane, where $`B_2(x) = x^2 - x + 1/6`. -/
theorem norm_siegelFunction_le (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖siegelFunction r τ‖ ≤ ‖cexp (2 * π * I * τ)‖ ^ (bernoulliFun 2 (r 0) / 2) *
      ‖1 - cexp (2 * π * I * (r 0 * τ + r 1))‖ *
      Real.exp ((‖cexp (2 * π * I * τ)‖ ^ (1 + r 0) + ‖cexp (2 * π * I * τ)‖ ^ (1 - r 0)) /
        (1 - ‖cexp (2 * π * I * τ)‖)) := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hA : 0 < ‖cexp (2 * π * I * τ)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hB : ‖cexp (π * I * bernoulliFun 2 (r 0) * τ)‖ =
      ‖cexp (2 * π * I * τ)‖ ^ (bernoulliFun 2 (r 0) / 2) := by
    rw [Complex.norm_exp, Complex.norm_exp_two_pi_mul_I_mul, ← Real.exp_mul]
    generalize bernoulliFun 2 (r 0) = B
    congr 1
    simp
    ring
  have hph : ‖cexp (π * I * r 1 * (r 0 - 1))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [siegelFunction_eq_qTheta, norm_mul, norm_mul, norm_neg, hB, hph, mul_one]
  refine (mul_le_mul_of_nonneg_left ((norm_qTheta_le hq _).trans_eq ?_) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm
  rw [Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal, Real.rpow_add hA, Real.rpow_sub hA,
    Real.rpow_one]
  congr 2
  field_simp

/-- With $`A = |q|`, every Siegel function satisfies
$`|g_{(a, b)}(\tau)| \le A^{B_2(a)/2} \exp ((A^a + A^{1-a}) / (1 - A))` on the upper half-plane. -/
theorem norm_siegelFunction_le_exp (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖siegelFunction r τ‖ ≤ ‖cexp (2 * π * I * τ)‖ ^ (bernoulliFun 2 (r 0) / 2) *
      Real.exp ((‖cexp (2 * π * I * τ)‖ ^ r 0 + ‖cexp (2 * π * I * τ)‖ ^ (1 - r 0)) /
        (1 - ‖cexp (2 * π * I * τ)‖)) := by
  set A := ‖cexp (2 * π * I * τ)‖
  have hq : A < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hA : 0 < A := norm_pos_iff.2 (Complex.exp_ne_zero _)
  -- `|1 - w| ≤ 1 + |w| ≤ e^{|w|}`, and `A^a + (A^{1+a} + A^{1-a}) / (1 - A)` simplifies.
  have hw : ‖1 - cexp (2 * π * I * (r 0 * τ + r 1))‖ ≤ Real.exp (A ^ r 0) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal, add_comm]
    exact Real.add_one_le_exp _
  have hsum : A ^ r 0 + (A ^ (1 + r 0) + A ^ (1 - r 0)) / (1 - A) =
      (A ^ r 0 + A ^ (1 - r 0)) / (1 - A) := by
    rw [Real.rpow_add hA, Real.rpow_one]
    field_simp [(sub_pos.2 hq).ne']
    ring
  refine (norm_siegelFunction_le r hτ).trans ?_
  rw [mul_assoc, ← hsum, Real.exp_add]
  gcongr

/-- *The product bound for $`a \le 1/2`.* With $`A = |q|`, a Siegel function $`g_{(a, b)}` with
$`a \le 1/2` satisfies $`|g_{(a, b)}(\tau)| \le A^{B_2(a)/2} \exp (2 A^a / (1 - A))` on the upper
half-plane. -/
theorem norm_siegelFunction_le_of_le_half {r : Fin 2 → ℝ} (hr : r 0 ≤ 1 / 2) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ‖siegelFunction r τ‖ ≤ ‖cexp (2 * π * I * τ)‖ ^ (bernoulliFun 2 (r 0) / 2) *
      Real.exp (2 * ‖cexp (2 * π * I * τ)‖ ^ r 0 / (1 - ‖cexp (2 * π * I * τ)‖)) := by
  have hq := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hA : 0 < ‖cexp (2 * π * I * τ)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  refine (norm_siegelFunction_le_exp r hτ).trans ?_
  have : ‖cexp (2 * π * I * τ)‖ ^ (1 - r 0) ≤ ‖cexp (2 * π * I * τ)‖ ^ r 0 :=
    Real.rpow_le_rpow_of_exponent_ge hA hq.le (by linarith)
  gcongr
  linarith

/-- *The product bound for $`a = 0`.* With $`A = |q|`, a Siegel function $`g_{(0, b)}` satisfies
$`|g_{(0, b)}(\tau)| \le A^{1/12} |1 - e^{2\pi i b}| \exp (2A / (1 - A))` on the upper half-plane.
-/
theorem norm_siegelFunction_le_of_apply_zero_eq_zero {r : Fin 2 → ℝ} (hr : r 0 = 0) {τ : ℂ}
    (hτ : 0 < τ.im) :
    ‖siegelFunction r τ‖ ≤ ‖cexp (2 * π * I * τ)‖ ^ (1 / 12 : ℝ) *
      ‖1 - cexp (2 * π * I * r 1)‖ *
      Real.exp (2 * ‖cexp (2 * π * I * τ)‖ / (1 - ‖cexp (2 * π * I * τ)‖)) := by
  refine (norm_siegelFunction_le r hτ).trans_eq ?_
  rw [hr, bernoulliFun_two]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero, sub_zero, Real.rpow_one,
    ← two_mul]
  congr 2
  norm_num


/-- With $`A = |q|`, $`|g_{(0, 1/2)}(\tau)^{12}| = 4096 A |\prod_{n \ge 1} (1 + q^n)|^{24}` on the
upper half-plane. -/
theorem norm_siegelFunction_zero_half_pow_twelve {τ : ℂ} (hτ : 0 < τ.im) :
    ‖siegelFunction ![0, 1 / 2] τ ^ 12‖ = 4096 * ‖cexp (2 * π * I * τ)‖ *
      ‖∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))‖ ^ 24 := by
  rw [siegelFunction_zero_half_pow_twelve hτ, norm_mul, norm_mul, norm_pow]
  norm_num

/-- With $`A = |q| < 1/2`, $`|g_{(0, 1/2)}(\tau)^{12}| \le 4096 A (1 + A / (1 - 2A))^{24}` on the
upper half-plane. -/
theorem norm_siegelFunction_zero_half_pow_twelve_le {τ : ℂ}
    (hq : 2 * ‖cexp (2 * π * I * τ)‖ < 1) :
    ‖siegelFunction ![0, 1 / 2] τ ^ 12‖ ≤ 4096 * ‖cexp (2 * π * I * τ)‖ *
      (1 + ‖cexp (2 * π * I * τ)‖ / (1 - 2 * ‖cexp (2 * π * I * τ)‖)) ^ 24 := by
  have h := norm_tprod_one_add_pow_sub_one_le hq
  have := norm_le_norm_add_norm_sub' (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) 1
  rw [norm_one] at this
  have hτ : 0 < τ.im := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.mp (by linarith)
  rw [norm_siegelFunction_zero_half_pow_twelve hτ]
  gcongr
  linarith

/-- With $`A = |q| < 1/3`, $`4096 A (1 - A / (1 - 2A))^{24} \le |g_{(0, 1/2)}(\tau)^{12}|` on the
upper half-plane. -/
theorem le_norm_siegelFunction_zero_half_pow_twelve {τ : ℂ}
    (hq : 3 * ‖cexp (2 * π * I * τ)‖ < 1) :
    4096 * ‖cexp (2 * π * I * τ)‖ *
      (1 - ‖cexp (2 * π * I * τ)‖ / (1 - 2 * ‖cexp (2 * π * I * τ)‖)) ^ 24 ≤
      ‖siegelFunction ![0, 1 / 2] τ ^ 12‖ := by
  have h := norm_tprod_one_add_pow_sub_one_le (by linarith : 2 * ‖cexp (2 * π * I * τ)‖ < 1)
  have hε : 0 ≤ 1 - ‖cexp (2 * π * I * τ)‖ / (1 - 2 * ‖cexp (2 * π * I * τ)‖) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have := norm_sub_norm_le (1 : ℂ) (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1)))
  rw [norm_one, norm_sub_rev] at this
  have hτ : 0 < τ.im := TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff.mp (by linarith)
  rw [norm_siegelFunction_zero_half_pow_twelve hτ]
  gcongr
  linarith

end TauCeti.ModularForm
