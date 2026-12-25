/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Basic
public import TauCeti.NumericalAnalysis.FloatingPoint.Spacing
import scripts.DocRoles

set_option doc.verso true

/-!
# The error of a rounded product and 2MultFMA

Let $`x_1, x_2` be numbers of a floating-point format, with exponents $`e_1, e_2` and integral
significands $`M_1, M_2`. Their product $`x = x_1 x_2 = M_1 M_2 \beta^{e_1 + e_2 - 2p + 2}` is an
integral multiple of $`\beta^{k - p + 1}`, where $`k = e_1 + e_2 - p + 1`. If $`|x| \le \Omega`,
every rounding function returns a number $`r` with $`|x - r| < \operatorname{quantum}(x)` and
{forward_lean (ns := TauCeti.FloatingPointFormat.IsRounding)}`exponent x ≤ exponent r`
({name}`TauCeti.FloatingPointFormat.IsRounding.exists_eq_coe_abs_sub_lt_quantum`). If $`x` is not a
number, its exponent is at least $`k`, so $`r` is a multiple of
{forward_lean (ns := TauCeti.FloatingPointFormat.IsRounding)}`quantum x` and hence of
$`\beta^{k - p + 1}`, and
{forward_lean (ns := TauCeti.FloatingPointFormat.IsRounding)}`quantum x ≤ β ^ (k + 1)` because
$`|x| < \beta^{2p} \beta^{k - p + 1}`. So the error $`x - r` is an integral multiple of
$`\beta^{k - p + 1}` of magnitude less than $`\beta^{k + 1}`: it is a number of the format with
exponent $`k` as soon as {forward_lean (ns := TauCeti.FloatingPointFormat.IsRounding)}`k ≥ emin`,
which is the exponent condition
{forward_lean (ns := TauCeti.FloatingPointFormat.IsRounding)}`e₁ + e₂ ≥ emin + p - 1`. This holds in
every rounding mode ({forward}`TauCeti.FloatingPointFormat.IsRounding.mul_sub_mem_numbers`).

2MultFMA computes $`r_1 = \operatorname{RN}(x_1 x_2)` and $`r_2 = \operatorname{RN}(x_1 x_2 - r_1)`
with one fused multiply-add ({forward}`TauCeti.twoMultFMA`). Under the same hypotheses the error
$`x_1 x_2 - r_1` is a number, so it is not rounded, and $`r_1 + r_2 = x_1 x_2`
({forward}`TauCeti.FloatingPointFormat.twoMultFMA_add`).

## Main definitions

* {forward}`TauCeti.twoMultFMA`: the 2MultFMA algorithm for a rounding function
  $`\operatorname{rnd} : \mathbb{R} \to \mathbb{R}`.

## Main results

* {forward}`TauCeti.FloatingPointFormat.IsRounding.mul_sub_mem_numbers`: the error of a rounded
  product is a number of the format, in every rounding mode, under the exponent condition.
* {forward}`TauCeti.FloatingPointFormat.twoMultFMA_add`: 2MultFMA is an error-free transformation.

## References

* J.-M. Muller et al., _Handbook of Floating-Point Arithmetic_, 2nd ed., Birkhäuser, 2018,
  (4.2), pp. 111–112, and Algorithm 4.8, p. 112.

The statements of the product-error lemma and of the exactness of 2MultFMA are adapted from
the source's product-error lemma and
{forward (full := TauCeti.FloatingPointFormat.twoMultFMA_add)}`twoMultFMA_add` in B. Braams,
lean-NASC, file NASC/FloatingPoint/ErrorFree.lean
({url}`https://github.com/bjbraams/lean-NASC`), which treats rounding to nearest; the proof here
covers every rounding mode.
-/

public section

namespace TauCeti

/-- 2MultFMA: $`r_1 = \circ(x_1 x_2)` and $`r_2 = \circ(x_1 x_2 - r_1)` by one fused multiply-add.
-/
def twoMultFMA (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ × ℝ :=
  let r := rnd (x₁ * x₂)
  (r, rnd (x₁ * x₂ - r))

/-- The first output of 2MultFMA is the rounded product. -/
@[simp]
theorem twoMultFMA_fst (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) : (twoMultFMA rnd x₁ x₂).1 = rnd (x₁ * x₂) :=
  (rfl)

/-- The second output of 2MultFMA is the rounded error of the rounded product. -/
@[simp]
theorem twoMultFMA_snd (rnd : ℝ → ℝ) (x₁ x₂ : ℝ) :
    (twoMultFMA rnd x₁ x₂).2 = rnd (x₁ * x₂ - rnd (x₁ * x₂)) :=
  (rfl)

namespace FloatingPointFormat

variable {F : FloatingPointFormat}

namespace IsRounding

variable {mode : RoundingMode} {rnd : ℝ → EReal}

/-- *The error of a rounded product is a number.* In every rounding mode, if {lean}`x₁` and
{lean}`x₂` are numbers of the format with
$`\operatorname{exponent}(x_1) + \operatorname{exponent}(x_2) \ge \operatorname{emin} + p - 1` and
$`|x_1 x_2| \le \Omega`, the rounded product $`r` is finite and $`x_1 x_2 - r` is a number of the
format. -/
theorem mul_sub_mem_numbers {x₁ x₂ : ℝ} (h : F.IsRounding mode rnd) (h₁ : x₁ ∈ F.numbers)
    (h₂ : x₂ ∈ F.numbers) (he : F.emin + (F.precision : ℤ) - 1 ≤ F.exponent x₁ + F.exponent x₂)
    (hΩ : |x₁ * x₂| ≤ F.maxFinite) :
    ∃ r : ℝ, rnd (x₁ * x₂) = r ∧ x₁ * x₂ - r ∈ F.numbers := by
  obtain ⟨r, hr, hrx, hq, hexp⟩ := h.exists_eq_coe_abs_sub_lt_quantum hΩ
  refine ⟨r, hrx, ?_⟩
  by_cases hxn : x₁ * x₂ ∈ F.numbers
  · have := h.eq_coe_of_mem hxn
    rw [hrx, EReal.coe_eq_coe_iff] at this
    rw [this, sub_self]
    exact F.zero_mem_numbers
  have hx0 : x₁ * x₂ ≠ 0 := fun h0 ↦ hxn (h0 ▸ F.zero_mem_numbers)
  have hE := exponent_le_emax_of_abs_le_maxFinite hx0 hΩ
  -- `x₁ x₂ = M β ^ (k - p + 1)` with `k = e₁ + e₂ - p + 1`, and `k ≤ exponent (x₁ x₂)`
  set k := F.exponent x₁ + F.exponent x₂ - F.precision + 1 with hk
  set M := F.integralSignificand x₁ * F.integralSignificand x₂
  have hxM : x₁ * x₂ = (M : ℝ) * (F.radix : ℝ) ^ (k - F.precision + 1) := by
    rw [mul_eq_intCast_mul_radix_zpow h₁ h₂, hk]
    congr 2
    ring
  have hkE := le_exponent_of_eq_intCast_mul_radix_zpow hΩ hxn hxM
  -- so `r` is a multiple of `quantum (x₁ x₂) = β ^ j β ^ (k - p + 1)`, and so is the error
  obtain ⟨N, hN⟩ := exists_int_mul_quantum hr hexp
  obtain ⟨j, hj⟩ : ∃ j : ℕ, F.exponent (x₁ * x₂) = k + j :=
    ⟨(F.exponent (x₁ * x₂) - k).toNat, by omega⟩
  have ht : x₁ * x₂ - r = F.value (M - N * (F.radix : ℤ) ^ j) k := by
    have hrN : r = F.value (N * (F.radix : ℤ) ^ j) k := by
      rw [value_mul_radix_pow, ← hj, value_exponent, hN]
    rw [hrN, hxM]
    simp only [value_def, Int.cast_sub, sub_mul]
  -- and `|x₁ x₂ - r| < quantum (x₁ x₂) ≤ β ^ (k + 1)`
  have hkp : F.exponent (x₁ * x₂) ≤ k + F.precision := by
    refine (exponent_mul_le hx0).trans (max_le (by omega) ?_)
    rw [hk]
    omega
  have hK : |F.value (M - N * (F.radix : ℤ) ^ j) k| <
      (F.radix : ℝ) ^ (k - F.precision + 1 + (F.precision : ℤ)) := by
    rw [← ht]
    refine hq.trans_le ?_
    rw [quantum_def]
    exact zpow_le_zpow_right₀ F.one_le_radix (by omega)
  rw [ht]
  exact F.value_mem_numbers (F.valid_iff.2 ⟨(F.abs_value_lt_radix_zpow_iff _ _ _).1 hK,
    by omega, hkE.trans hE⟩)

end IsRounding

/-- *2MultFMA is an error-free transformation.* With rounding to nearest, if {lean}`x₁` and
{lean}`x₂` are numbers of the format with
$`\operatorname{exponent}(x_1) + \operatorname{exponent}(x_2) \ge \operatorname{emin} + p - 1` and
$`|x_1 x_2| \le \Omega`, the two outputs of 2MultFMA add up to $`x_1 x_2`. -/
theorem twoMultFMA_add {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd) {x₁ x₂ : ℝ}
    (h₁ : x₁ ∈ F.numbers) (h₂ : x₂ ∈ F.numbers)
    (he : F.emin + (F.precision : ℤ) - 1 ≤ F.exponent x₁ + F.exponent x₂)
    (hΩ : |x₁ * x₂| ≤ F.maxFinite) :
    (twoMultFMA rnd x₁ x₂).1 + (twoMultFMA rnd x₁ x₂).2 = x₁ * x₂ := by
  obtain ⟨r, hr, hmem⟩ := (F.isRounding_nearest_coe h).mul_sub_mem_numbers h₁ h₂ he hΩ
  rw [EReal.coe_eq_coe_iff] at hr
  rw [twoMultFMA_fst, twoMultFMA_snd, hr, h.eq_of_mem hmem, add_sub_cancel]

end FloatingPointFormat

end TauCeti
