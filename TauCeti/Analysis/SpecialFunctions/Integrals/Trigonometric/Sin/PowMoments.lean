/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Sin.Moment
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import scripts.DocRoles

set_option doc.verso true

/-!
# Sine-power moments of $`e^{i\nu\theta}`, $`\cos \nu\theta` and $`\sin \nu\theta` over $`[0, \pi]`

For every complex $`\nu` and natural $`n`,

$`\int_0^\pi \sin^n\theta \, e^{i\nu\theta} \, d\theta = \pi n! \, e^{i\pi\nu/2} / (2^n \Gamma(1 + (n + \nu)/2) \Gamma(1 + (n - \nu)/2))`,
$`\int_0^\pi \sin^n\theta \cos \nu\theta \, d\theta = \pi n! \cos(\pi\nu/2) / (2^n \Gamma(1 + (n + \nu)/2) \Gamma(1 + (n - \nu)/2))`,
$`\int_0^\pi \sin^n\theta \sin \nu\theta \, d\theta = \pi n! \sin(\pi\nu/2) / (2^n \Gamma(1 + (n + \nu)/2) \Gamma(1 + (n - \nu)/2))`,

with reciprocal Gamma factors, which vanish at the poles. At $`\nu = 0` the first is Wallis's
integral $`\int_0^\pi \sin^n\theta \, d\theta`. These moments turn a power series in $`\sin \theta`
into a series with reciprocal Gamma coefficients; they give, for example, the power series of the
Anger and Weber functions.

## Main results

* {forward}`Complex.integral_sin_pow_mul_exp_mul_I`,
  {forward}`Complex.integral_sin_pow_mul_cos_mul`, {forward}`Complex.integral_sin_pow_mul_sin_mul`:
  the three moments.

## Implementation notes

Two integrations by parts give
$`((n + 2)^2 - \nu^2) \int_0^\pi \sin^{n+2}\theta \, g(\theta) \, d\theta = (n + 2)(n + 1) \int_0^\pi \sin^n\theta \, g(\theta) \, d\theta`
for every solution of $`g'' = -\nu^2 g`, here $`g(\theta) = e^{i\nu\theta}`, and the closed form
satisfies the same recurrence. Off the integers the factor $`(n + 2)^2 - \nu^2` is nonzero, so the
moments follow by induction from the cases $`n = 0, 1`; both sides are continuous in $`\nu`, and the
integers have dense complement ({name}`Complex.dense_integerComplement`), so the identity holds for
all $`\nu`. The moments of $`\cos \nu\theta` and $`\sin \nu\theta` are the even and odd parts in
$`\nu`, since the closed form without $`e^{i\pi\nu/2}` is even in $`\nu`.

The proofs are adapted from the source's lemma on cosine moments and the source's lemma on sine
moments in the file on Anger and Weber integrals and series of B. Braams' lean-DLMF (Apache-2.0),
where the cosine and sine moments are proved separately.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Nat Real

namespace Complex

/-- The closed form of the sine-power moments without the trigonometric factor,
$`\pi n! / (2^n \Gamma(1 + (n + \nu)/2) \Gamma(1 + (n - \nu)/2))`. -/
private def sinPowMomentFactor (ν : ℂ) (n : ℕ) : ℂ :=
  π * n ! / 2 ^ n * ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹)

private theorem continuous_sinPowMomentFactor (n : ℕ) :
    Continuous fun ν => sinPowMomentFactor ν n := by
  have hG := differentiable_one_div_Gamma.continuous
  unfold sinPowMomentFactor
  exact continuous_const.mul ((hG.comp (by fun_prop)).mul (hG.comp (by fun_prop)))

/-- The closed form satisfies the moment recurrence. -/
private theorem sinPowMomentFactor_add_two (ν : ℂ) (m : ℕ) :
    (((m : ℂ) + 2) ^ 2 - ν ^ 2) * sinPowMomentFactor ν (m + 2) =
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * sinPowMomentFactor ν m := by
  have hA := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 + (m + ν) / 2)
  have hB := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 + (m - ν) / 2)
  have eA : 1 + (((m + 2 : ℕ) : ℂ) + ν) / 2 = 1 + (m + ν) / 2 + 1 := by push_cast; ring
  have eB : 1 + (((m + 2 : ℕ) : ℂ) - ν) / 2 = 1 + (m - ν) / 2 + 1 := by push_cast; ring
  have hf : ((m + 2)! : ℂ) = (m + 2) * (m + 1) * m ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [sinPowMomentFactor, sinPowMomentFactor, eA, eB, hA, hB, hf]
  ring

/-- The closed form at $`n = 0`:
$`\nu \pi / (\Gamma(1 + \nu/2) \Gamma(1 - \nu/2)) = 2 \sin(\pi\nu/2)`. -/
private theorem mul_sinPowMomentFactor_zero (ν : ℂ) :
    ν * sinPowMomentFactor ν 0 = 2 * sin (π * ν / 2) := by
  have h := mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (ν / 2)
  have e₁ : 1 + (((0 : ℕ) : ℂ) + ν) / 2 = 1 + ν / 2 := by push_cast; ring
  have e₂ : 1 + (((0 : ℕ) : ℂ) - ν) / 2 = 1 - ν / 2 := by push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [sinPowMomentFactor, e₁, e₂, mul_div_assoc (π : ℂ) ν]
  linear_combination (norm := (field_simp; ring)) (2 * π) * h

/-- The closed form at $`n = 1`:
$`(1 - \nu^2) \pi / (2 \Gamma(1 + (1 + \nu)/2) \Gamma(1 + (1 - \nu)/2)) = 2 \cos(\pi\nu/2)`.
-/
private theorem one_sub_sq_mul_sinPowMomentFactor_one (ν : ℂ) :
    (1 - ν ^ 2) * sinPowMomentFactor ν 1 = 2 * cos (π * ν / 2) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub ((1 + ν) / 2)
  rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one ((1 + ν) / 2),
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - (1 + ν) / 2)] at h
  have hs : sin (π * ((1 + ν) / 2)) = cos (π * ν / 2) := by
    have e : (π : ℂ) * ((1 + ν) / 2) = π * ν / 2 + π / 2 := by ring
    rw [e, sin_add_pi_div_two]
  have e₁ : 1 + (((1 : ℕ) : ℂ) + ν) / 2 = (1 + ν) / 2 + 1 := by push_cast; ring
  have e₂ : 1 + (((1 : ℕ) : ℂ) - ν) / 2 = 1 - (1 + ν) / 2 + 1 := by push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [sinPowMomentFactor, e₁, e₂, ← hs]
  linear_combination (norm := (field_simp; ring)) (2 * π) * h

/-- Two integrations by parts: for a solution of $`g'' = -\nu^2 g`,
$`((m + 2)^2 - \nu^2) \int_0^\pi \sin^{m+2}\theta \, g(\theta) \, d\theta = (m + 2)(m + 1) \int_0^\pi \sin^m\theta \, g(\theta) \, d\theta`.
-/
private theorem integral_sin_pow_add_two_mul {ν : ℂ} {g g₁ : ℝ → ℂ}
    (hg : ∀ θ, HasDerivAt g (g₁ θ) θ) (hg₁ : ∀ θ, HasDerivAt g₁ (-ν ^ 2 * g θ) θ) (m : ℕ) :
    (((m : ℂ) + 2) ^ 2 - ν ^ 2) * ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ (m + 2) * g θ =
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ m * g θ := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun θ => (hg θ).continuousAt
  -- The boundary term `sinᵐ⁺²θ g₁(θ) - (m + 2) sinᵐ⁺¹θ cos θ g(θ)` vanishes at `0` and `π`.
  have hd : ∀ θ, HasDerivAt (fun θ : ℝ => (Real.sin θ : ℂ) ^ (m + 2) * g₁ θ -
      ((m : ℂ) + 2) * (Real.sin θ : ℂ) ^ (m + 1) * (Real.cos θ : ℂ) * g θ)
      ((((m : ℂ) + 2) ^ 2 - ν ^ 2) * ((Real.sin θ : ℂ) ^ (m + 2) * g θ) -
        ((m : ℂ) + 2) * ((m : ℂ) + 1) * ((Real.sin θ : ℂ) ^ m * g θ)) θ := by
    intro θ
    have hs := (Real.hasDerivAt_sin θ).ofReal_comp
    have hc := (Real.hasDerivAt_cos θ).ofReal_comp
    convert ((hs.pow (m + 2)).mul (hg₁ θ)).sub
      ((((hs.pow (m + 1)).const_mul ((m : ℂ) + 2)).mul hc).mul (hg θ)) using 1
    have hpy : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    -- `HasDerivAt.pow` writes the derivative of `sinᵏ` with the exponent `k - 1`.
    have e₂ : m + 2 - 1 = m + 1 := rfl
    have e₁ : m + 1 - 1 = m := rfl
    simp only [Pi.mul_apply, Pi.pow_apply, ofReal_neg, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
      e₂, e₁]
    linear_combination ((m : ℂ) + 2) * ((m : ℂ) + 1) * (Real.sin θ : ℂ) ^ m * g θ * hpy
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    ((by fun_prop : Continuous fun θ : ℝ =>
      (((m : ℂ) + 2) ^ 2 - ν ^ 2) * ((Real.sin θ : ℂ) ^ (m + 2) * g θ) -
        ((m : ℂ) + 2) * ((m : ℂ) + 1) * ((Real.sin θ : ℂ) ^ m * g θ)).intervalIntegrable 0 π)
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun θ : ℝ =>
      (((m : ℂ) + 2) ^ 2 - ν ^ 2) * ((Real.sin θ : ℂ) ^ (m + 2) * g θ)).intervalIntegrable 0 π)
    ((by fun_prop : Continuous fun θ : ℝ =>
      ((m : ℂ) + 2) * ((m : ℂ) + 1) * ((Real.sin θ : ℂ) ^ m * g θ)).intervalIntegrable 0 π),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  simp only [Real.sin_pi, Real.sin_zero, ofReal_zero, ne_eq, add_eq_zero, OfNat.ofNat_ne_zero,
    and_false, not_false_eq_true, zero_pow, zero_mul] at hint
  linear_combination hint

/-- The zeroth moment: $`-\nu^2 \int_0^\pi g(\theta) \, d\theta = g_1(\pi) - g_1(0)` when
$`g_1' = -\nu^2 g`. -/
private theorem neg_sq_mul_integral {ν : ℂ} {g g₁ : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    (hg₁ : ∀ θ, HasDerivAt g₁ (-ν ^ 2 * g θ) θ) :
    -ν ^ 2 * ∫ θ in (0 : ℝ)..π, g θ = g₁ π - g₁ 0 := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg₁ θ) (hg.const_mul _)

/-- The sine-power moments of $`e^{i\nu\theta}`: for every complex {lean}`ν` and natural {lean}`n`,
$`\int_0^\pi \sin^n\theta \, e^{i\nu\theta} \, d\theta = \pi n! \, e^{i\pi\nu/2} / (2^n \Gamma(1 + (n + \nu)/2) \Gamma(1 + (n - \nu)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where $`(n \pm \nu)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_exp_mul_I (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * exp (ν * θ * I) =
      π * n ! / 2 ^ n * exp (π * ν / 2 * I) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  -- Off the integers, induction on `n` in steps of two from the cases `n = 0, 1`.
  have key (ν : ℂ) (hx : ν ∈ integerComplement) (n : ℕ) :
      ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * exp (ν * θ * I) =
        exp (π * ν / 2 * I) * sinPowMomentFactor ν n := by
    have hsq (k : ℕ) : (k : ℂ) ^ 2 - ν ^ 2 ≠ 0 := by
      simpa using sub_ne_zero.mpr (integerComplement_pow_two_ne_pow_two hx k).symm
    have hg (θ : ℝ) : HasDerivAt (fun t : ℝ => exp (ν * t * I)) (ν * I * exp (ν * θ * I)) θ := by
      simpa only [mul_right_comm ν I] using hasDerivAt_exp_mul_ofReal (ν * I) θ
    have hg₁ (θ : ℝ) : HasDerivAt (fun t : ℝ => ν * I * exp (ν * t * I))
        (-ν ^ 2 * exp (ν * θ * I)) θ :=
      ((hg θ).const_mul (ν * I)).congr_deriv (by linear_combination ν ^ 2 * exp (ν * θ * I) * I_sq)
    have hee : exp (π * ν / 2 * I) * exp (π * ν / 2 * I) = exp (ν * π * I) := by
      rw [← exp_add]; ring_nf
    have hee' : exp (π * ν / 2 * I) * exp (-(π * ν / 2) * I) = 1 := by
      rw [← exp_add, ← add_mul, add_neg_cancel, zero_mul, exp_zero]
    induction n using Nat.twoStepInduction with
    | zero =>
      have h := neg_sq_mul_integral (Continuous.intervalIntegrable (by fun_prop) _ _) hg₁
      simp only [pow_zero, one_mul, ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one] at h ⊢
      apply mul_left_cancel₀ (by simpa using hsq 0 : -ν ^ 2 ≠ 0)
      linear_combination h + (ν * exp (π * ν / 2 * I)) * mul_sinPowMomentFactor_zero ν +
        (ν * exp (π * ν / 2 * I)) * two_sin (π * ν / 2) + ν * I * hee' - ν * I * hee
    | one =>
      have h := ν.one_sub_sq_mul_integral_sin_mul hg hg₁
      simp only [pow_one, ofReal_zero, mul_zero, zero_mul, exp_zero] at h ⊢
      apply mul_left_cancel₀ (by simpa using hsq 1 : 1 - ν ^ 2 ≠ 0)
      linear_combination h - exp (π * ν / 2 * I) * one_sub_sq_mul_sinPowMomentFactor_one ν -
        exp (π * ν / 2 * I) * two_cos (π * ν / 2) - hee - hee'
    | more m ih _ =>
      apply mul_left_cancel₀ (by simpa using hsq (m + 2) :
        ((m : ℂ) + 2) ^ 2 - ν ^ 2 ≠ 0)
      rw [integral_sin_pow_add_two_mul hg hg₁ m, ih]
      linear_combination -exp (π * ν / 2 * I) * sinPowMomentFactor_add_two ν m
  -- Both sides are continuous in `ν`, and the integers have dense complement.
  have h := congrFun (eq_of_forall_ne_intCast
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _)
    ((by fun_prop : Continuous fun ν : ℂ => exp (π * ν / 2 * I)).mul
      (continuous_sinPowMomentFactor n)) fun ν hν =>
        key ν (fun ⟨k, hk⟩ => hν k hk.symm) n) ν
  simp only [Pi.mul_apply, sinPowMomentFactor] at h
  rw [h]
  ring

/-- The sine-power moments of $`e^{-i\nu\theta}`, the moments of $`e^{i\nu\theta}` at the order
$`-\nu`. -/
private theorem integral_sin_pow_mul_exp_neg_mul_I (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * exp (-ν * θ * I) =
      π * n ! / 2 ^ n * exp (-(π * ν / 2) * I) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  rw [integral_sin_pow_mul_exp_mul_I, ← sub_eq_add_neg, sub_neg_eq_add, mul_neg, neg_div,
    mul_comm (Gamma (1 + (n - ν) / 2))⁻¹]

/-- The sine-power moments of $`\cos \nu\theta`: for every complex {lean}`ν` and natural {lean}`n`,
$`\int_0^\pi \sin^n\theta \cos \nu\theta \, d\theta = \pi n! \cos(\pi\nu/2) / (2^n \Gamma(1 + (n + \nu)/2) \Gamma(1 + (n - \nu)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where $`(n \pm \nu)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_cos_mul (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * cos (ν * θ) =
      π * n ! / 2 ^ n * cos (π * ν / 2) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  have hc (θ : ℝ) : (Real.sin θ : ℂ) ^ n * cos (ν * θ) = 2⁻¹ * ((Real.sin θ : ℂ) ^ n *
      exp (ν * θ * I) + (Real.sin θ : ℂ) ^ n * exp (-ν * θ * I)) := by
    rw [neg_mul ν]
    linear_combination (2⁻¹ * (Real.sin θ : ℂ) ^ n) * two_cos (ν * θ)
  rw [intervalIntegral.integral_congr fun θ _ => hc θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sin_pow_mul_exp_mul_I,
    integral_sin_pow_mul_exp_neg_mul_I]
  linear_combination -(π * n ! / 2 ^ n / 2 *
    ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹)) * two_cos (π * ν / 2)

/-- The sine-power moments of $`\sin \nu\theta`: for every complex {lean}`ν` and natural {lean}`n`,
$`\int_0^\pi \sin^n\theta \sin \nu\theta \, d\theta = \pi n! \sin(\pi\nu/2) / (2^n \Gamma(1 + (n + \nu)/2) \Gamma(1 + (n - \nu)/2))`,
with reciprocal Gamma factors, so that the right side vanishes where $`(n \pm \nu)/2` is a negative
integer. -/
theorem integral_sin_pow_mul_sin_mul (ν : ℂ) (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ n * sin (ν * θ) =
      π * n ! / 2 ^ n * sin (π * ν / 2) *
        ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹) := by
  have hs (θ : ℝ) : (Real.sin θ : ℂ) ^ n * sin (ν * θ) = 2⁻¹ * I * ((Real.sin θ : ℂ) ^ n *
      exp (-ν * θ * I) - (Real.sin θ : ℂ) ^ n * exp (ν * θ * I)) := by
    rw [neg_mul ν]
    linear_combination (2⁻¹ * (Real.sin θ : ℂ) ^ n) * two_sin (ν * θ)
  rw [intervalIntegral.integral_congr fun θ _ => hs θ, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_sin_pow_mul_exp_neg_mul_I,
    integral_sin_pow_mul_exp_mul_I]
  linear_combination -(π * n ! / 2 ^ n / 2 *
    ((Gamma (1 + (n + ν) / 2))⁻¹ * (Gamma (1 + (n - ν) / 2))⁻¹)) * two_sin (π * ν / 2)

end Complex
