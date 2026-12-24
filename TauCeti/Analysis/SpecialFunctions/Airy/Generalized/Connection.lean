/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Generalized Airy functions: reflections and rotations

The argument $`p^2 z^{n+2}` of the defining series is invariant under $`z \mapsto \varepsilon z`
whenever $`\varepsilon^{n+2} = 1`, with $`p = 1/(n + 2)`. This gives the reflection formulas for
even $`n` ($`\varepsilon = -1`) and the rotation formulas ($`\varepsilon = \omega^{\pm1}`,
$`\omega = e^{2\pi i p}`).

## Main results

* {forward}`TauCeti.generalizedAiryA_mul_of_pow_eq_one`,
  {forward}`TauCeti.generalizedAiryB_mul_of_pow_eq_one`: $`A_n(\varepsilon z)` and
  $`B_n(\varepsilon z)` through $`A_n(z)` and $`B_n(z)` when $`\varepsilon^{n+2} = 1`.
* {forward}`TauCeti.generalizedAiryA_neg_of_even`, {forward}`TauCeti.generalizedAiryB_neg_of_even`:
  for even $`n`, $`A_n(-z) = p^{1/2} B_n(z)` and $`B_n(-z) = p^{-1/2} A_n(z)` (DLMF 9.13.6–9.13.7).
* {forward}`TauCeti.generalizedAiryA_ode_comp_mul_left`,
  {forward}`TauCeti.generalizedAiryB_ode_comp_mul_left`: $`z \mapsto A_n(\varepsilon z)` and
  $`z \mapsto B_n(\varepsilon z)` solve $`w'' = z^n w` when $`\varepsilon^{n+2} = 1`.
* {forward}`TauCeti.generalizedAiryA_eq_add_of_pow_eq_one`:
  $`A_n(z) = c_1 A_n(\varepsilon_1z) + c_2 A_n(\varepsilon_2z)` when
  $`\varepsilon_1^{n+2} = \varepsilon_2^{n+2} = 1`, $`c_1 + c_2 = 1` and
  $`c_1 \varepsilon_1 + c_2 \varepsilon_2 = 1`.
* {forward}`TauCeti.generalizedAiryA_add_rotations_eq_cos_mul`,
  {forward}`TauCeti.generalizedAiryA_sub_rotations_eq_sin_mul_generalizedAiryB`,
  {forward}`TauCeti.generalizedAiryA_eq_rotations`,
  {forward}`TauCeti.generalizedAiryB_eq_generalizedAiryA_rotations`:
  $`A_n(z) = \frac{e^{-\pi i p} A_n(\omega z) + e^{\pi i p} A_n(\omega^{-1} z)}{2 \cos p\pi}` for
  $`n \ne 0` and
  $`B_n(z) = \frac{i (e^{-\pi i p} A_n(\omega z) - e^{\pi i p} A_n(\omega^{-1} z))}{2 p^{1/2} \sin p\pi}`.

## References

* C. A. Swanson and V. B. Headley, _An extension of Airy's equation_, SIAM J. Appl. Math. 15
  (1967), 1400–1412.
* NIST Digital Library of Mathematical Functions, §9.13(i), {url}`https://dlmf.nist.gov/9.13`.
* B. Braams, [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF), file
  [DLMF/Airy/Generalized/Properties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Airy/Generalized/Properties.lean),
  {url}`https://github.com/bjbraams/lean-DLMF`:
  {forward (full := TauCeti.generalizedAiryA_neg_of_even)}`generalizedAiryA_neg_of_even` and
  {forward (full := TauCeti.generalizedAiryB_neg_of_even)}`generalizedAiryB_neg_of_even` there give
  the reflections; the rotation formulas are written here.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- For $`\varepsilon^{n+2} = 1`:
$`A_n(\varepsilon z) = ((1 + \varepsilon) A_n(z) + (1 - \varepsilon) p^{1/2} B_n(z))/2`. -/
theorem generalizedAiryA_mul_of_pow_eq_one {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    generalizedAiryA n (ε * z) = ((1 + ε) * generalizedAiryA n z +
      (1 - ε) * ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 := by
  have hp : (generalizedAiryOrder n : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (generalizedAiryOrder_pos n).ne'
  have hpow : (ε * z) ^ (n + 2) = z ^ (n + 2) := by rw [mul_pow, hε, one_mul]
  simp only [generalizedAiryA_def, generalizedAiryB_def, hpow, sub_eq_add_neg,
    cpow_add _ _ hp, cpow_one]
  set p := (generalizedAiryOrder n : ℂ)
  set F := regularizedHGFun 0 {1 + -p} (p ^ 2 * z ^ (n + 2))
  set G := regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2))
  have hhalf : p ^ (1 / 2 : ℂ) * p ^ (1 / 2 : ℂ) = p := by
    simpa only [one_div, sq] using cpow_ofNat_inv_pow p 2
  linear_combination (ε - 1) / 2 * (p ^ (-p) * F + p ^ p * z * G) * hhalf

/-- For $`\varepsilon^{n+2} = 1`:
$`B_n(\varepsilon z) = ((1 + \varepsilon) B_n(z) + (1 - \varepsilon) p^{-1/2} A_n(z))/2`. -/
theorem generalizedAiryB_mul_of_pow_eq_one {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    generalizedAiryB n (ε * z) = ((1 + ε) * generalizedAiryB n z +
      (1 - ε) * ((generalizedAiryOrder n : ℂ) ^ (-(1 / 2) : ℂ) * generalizedAiryA n z)) / 2 := by
  have hp : (generalizedAiryOrder n : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (generalizedAiryOrder_pos n).ne'
  have hpow : (ε * z) ^ (n + 2) = z ^ (n + 2) := by rw [mul_pow, hε, one_mul]
  simp only [generalizedAiryA_def, generalizedAiryB_def, hpow, sub_eq_add_neg,
    cpow_add _ _ hp, cpow_one]
  set p := (generalizedAiryOrder n : ℂ)
  set F := regularizedHGFun 0 {1 + -p} (p ^ 2 * z ^ (n + 2))
  set G := regularizedHGFun 0 {1 + p} (p ^ 2 * z ^ (n + 2))
  linear_combination -(1 - ε) / 2 * (p ^ (-p) * F - p ^ p * z * G) *
    cpow_neg_half_mul_eq_cpow_half p

/-- *DLMF 9.13.6*: for even {lean}`n`, $`A_n(-z) = p^{1/2} B_n(z)`. -/
theorem generalizedAiryA_neg_of_even {n : ℕ} (hn : Even n) (z : ℂ) :
    generalizedAiryA n (-z) =
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z := by
  rw [← neg_one_mul, generalizedAiryA_mul_of_pow_eq_one (hn.add even_two).neg_one_pow]
  ring

/-- *DLMF 9.13.7*: for even {lean}`n`, $`B_n(-z) = p^{-1/2} A_n(z)`. -/
theorem generalizedAiryB_neg_of_even {n : ℕ} (hn : Even n) (z : ℂ) :
    generalizedAiryB n (-z) =
      (generalizedAiryOrder n : ℂ) ^ (-(1 / 2) : ℂ) * generalizedAiryA n z := by
  rw [← neg_one_mul, generalizedAiryB_mul_of_pow_eq_one (hn.add even_two).neg_one_pow]
  ring

/-- For $`\varepsilon^{n+2} = 1`, the rotated function $`z \mapsto A_n(\varepsilon z)` solves
$`w'' = z^n w` (DLMF 9.13.1). -/
theorem generalizedAiryA_ode_comp_mul_left {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => generalizedAiryA n (ε * z)) z = z ^ n * generalizedAiryA n (ε * z) :=
  generalizedAiry_ode_comp_mul_left (generalizedAiryA_ode n) hε z

/-- For $`\varepsilon^{n+2} = 1`, the rotated function $`z \mapsto B_n(\varepsilon z)` solves
$`w'' = z^n w` (DLMF 9.13.1). -/
theorem generalizedAiryB_ode_comp_mul_left {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => generalizedAiryB n (ε * z)) z = z ^ n * generalizedAiryB n (ε * z) :=
  generalizedAiry_ode_comp_mul_left (generalizedAiryB_ode n) hε z

/-- The rotation $`\omega = e^{2\pi i p}` and its integer powers are $`(n + 2)`-th roots of unity.
-/
theorem exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow (n : ℕ) (j : ℤ) :
    (exp (2 * (generalizedAiryOrder n * π * I)) ^ j) ^ (n + 2) = 1 := by
  have hp := ofReal_generalizedAiryOrder_mul n
  rw [← exp_intCast_mul, ← exp_natCast_mul]
  refine exp_eq_one_iff.2 ⟨j, ?_⟩
  push_cast
  linear_combination (j * (2 * π * I)) * hp

/-- *Connection between rotated solutions*:
$`A_n(z) = c_1 A_n(\varepsilon_1z) + c_2 A_n(\varepsilon_2z)` whenever
$`\varepsilon_1^{n+2} = \varepsilon_2^{n+2} = 1`, $`c_1 + c_2 = 1` and
$`c_1 \varepsilon_1 + c_2 \varepsilon_2 = 1`. -/
theorem generalizedAiryA_eq_add_of_pow_eq_one {n : ℕ} {ε₁ ε₂ c₁ c₂ : ℂ} (h₁ : ε₁ ^ (n + 2) = 1)
    (h₂ : ε₂ ^ (n + 2) = 1) (hc : c₁ + c₂ = 1) (hcε : c₁ * ε₁ + c₂ * ε₂ = 1) (z : ℂ) :
    generalizedAiryA n z =
      c₁ * generalizedAiryA n (ε₁ * z) + c₂ * generalizedAiryA n (ε₂ * z) := by
  rw [generalizedAiryA_mul_of_pow_eq_one h₁, generalizedAiryA_mul_of_pow_eq_one h₂]
  linear_combination (-(generalizedAiryA n z +
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2) * hc -
    (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hcε

/-- The two rotated values $`A_n(\omega z)` and $`A_n(\omega^{-1}z)`, $`\omega = e^{2\pi i p}`, with
their weights $`e^{\mp \pi i p}`, in terms of $`u = e^{\pi i p}`, $`u^{-1} = e^{-\pi i p}`,
$`A_n(z)` and $`B_n(z)`. -/
private theorem generalizedAiryA_rotation_pair (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) =
      ((exp (-(generalizedAiryOrder n * π * I)) + exp (generalizedAiryOrder n * π * I)) *
          generalizedAiryA n z +
        (exp (-(generalizedAiryOrder n * π * I)) - exp (generalizedAiryOrder n * π * I)) *
          ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 ∧
    exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      ((exp (generalizedAiryOrder n * π * I) + exp (-(generalizedAiryOrder n * π * I))) *
          generalizedAiryA n z +
        (exp (generalizedAiryOrder n * π * I) - exp (-(generalizedAiryOrder n * π * I))) *
          ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 := by
  have h₁ := exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow n 1
  have h₂ := exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow n (-1)
  rw [zpow_one] at h₁
  rw [zpow_neg_one] at h₂
  have hu : exp (-(generalizedAiryOrder n * π * I)) *
      exp (2 * (generalizedAiryOrder n * π * I)) = exp (generalizedAiryOrder n * π * I) := by
    rw [← exp_add]
    congr 1
    ring
  have hv : exp (generalizedAiryOrder n * π * I) *
      (exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ =
        exp (-(generalizedAiryOrder n * π * I)) := by
    rw [← exp_neg, ← exp_add]
    congr 1
    ring
  rw [generalizedAiryA_mul_of_pow_eq_one h₁, generalizedAiryA_mul_of_pow_eq_one h₂]
  constructor
  · linear_combination (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hu
  · linear_combination (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hv

/-- With $`\omega = e^{2\pi i p}`:
$`e^{-\pi i p} A_n(\omega z) + e^{\pi i p} A_n(\omega^{-1} z) = 2 \cos(p\pi) A_n(z)`. -/
theorem generalizedAiryA_add_rotations_eq_cos_mul (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) +
      exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      2 * cos (generalizedAiryOrder n * π) * generalizedAiryA n z := by
  obtain ⟨h₁, h₂⟩ := generalizedAiryA_rotation_pair n z
  rw [h₁, h₂, two_cos, neg_mul]
  ring

/-- With $`\omega = e^{2\pi i p}`:
$`e^{-\pi i p} A_n(\omega z) - e^{\pi i p} A_n(\omega^{-1} z) = -2i \sin(p\pi) p^{1/2} B_n(z)`. -/
theorem generalizedAiryA_sub_rotations_eq_sin_mul_generalizedAiryB (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) -
      exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      -(2 * I * sin (generalizedAiryOrder n * π) *
        ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) := by
  obtain ⟨h₁, h₂⟩ := generalizedAiryA_rotation_pair n z
  rw [h₁, h₂, mul_comm 2 I, mul_assoc I 2, two_sin, neg_mul]
  linear_combination (exp (-(generalizedAiryOrder n * π * I)) -
    exp (generalizedAiryOrder n * π * I)) *
      ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) * I_sq

/-- *Rotation formula for $`A_n`*: for $`n \ne 0` and $`\omega = e^{2\pi i p}`,
$`A_n(z) = \frac{e^{-\pi i p} A_n(\omega z) + e^{\pi i p} A_n(\omega^{-1} z)}{2 \cos p\pi}`. -/
theorem generalizedAiryA_eq_rotations {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    generalizedAiryA n z =
      (exp (-(generalizedAiryOrder n * π * I)) *
          generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) +
        exp (generalizedAiryOrder n * π * I) *
          generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z)) /
        (2 * cos (generalizedAiryOrder n * π)) := by
  have hp : generalizedAiryOrder n * π < π / 2 := by
    have h2 : generalizedAiryOrder n < 1 / 2 := by
      rw [generalizedAiryOrder_def]
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      gcongr
      linarith
    nlinarith [Real.pi_pos]
  have hcos : cos (generalizedAiryOrder n * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_cos]
    exact ofReal_ne_zero.2 (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [generalizedAiryOrder_pos n, Real.pi_pos], hp⟩).ne'
  rw [generalizedAiryA_add_rotations_eq_cos_mul,
    mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hcos)]

/-- *Rotation formula for $`B_n`*: with $`\omega = e^{2\pi i p}`,
$`B_n(z) = \frac{i (e^{-\pi i p} A_n(\omega z) - e^{\pi i p} A_n(\omega^{-1} z))}{2 p^{1/2} \sin p\pi}`.
-/
theorem generalizedAiryB_eq_generalizedAiryA_rotations (n : ℕ) (z : ℂ) :
    generalizedAiryB n z =
      I * (exp (-(generalizedAiryOrder n * π * I)) *
          generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) -
        exp (generalizedAiryOrder n * π * I) *
          generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z)) /
        (2 * (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * sin (generalizedAiryOrder n * π)) := by
  have hp0 := generalizedAiryOrder_pos n
  have hsin : sin (generalizedAiryOrder n * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [generalizedAiryOrder_lt_one n, Real.pi_pos])).ne'
  have hq : (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (ofReal_ne_zero.2 hp0.ne')
  rw [generalizedAiryA_sub_rotations_eq_sin_mul_generalizedAiryB,
    eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hq) hsin)]
  linear_combination (2 * sin (generalizedAiryOrder n * π) *
    ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) * I_sq

end TauCeti
