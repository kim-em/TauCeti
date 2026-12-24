/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import scripts.DocRoles

set_option doc.verso true

/-!
# Small complex logarithms of $`1` and $`-1`

The solutions of $`\exp \nu = 1` are the points of $`2\pi i \mathbb{Z}`
({name}`Complex.exp_eq_one_iff`), and those of $`\exp \nu = -1` are the points of
$`\pi i (2 \mathbb{Z} + 1)`. Measuring them by their norm: the only solution of $`\exp \nu = 1` with
$`\|\nu\| < 2\pi` is $`\nu = 0`, and every solution of $`\exp \nu = -1` has $`\pi \le \|\nu\|`.
These are the bounds that keep the eigenvalues $`1` and $`-1` away from the exponential of a small
matrix. In the other direction, $`-1` has roots $`\exp (t \cdot I)` of some order $`k` with $`t`
arbitrarily small, namely $`t = \pi / k`.

## Main results

* {forward}`Complex.eq_zero_of_exp_eq_one_of_norm_lt`: $`\exp \nu = 1` and $`\|\nu\| < 2\pi` imply
  $`\nu = 0`.
* {forward}`Complex.pi_le_norm_of_exp_eq_neg_one`: $`\exp \nu = -1` implies $`\pi \le \|\nu\|`.
* {forward}`Complex.exists_abs_lt_and_exp_mul_I_pow_eq_neg_one`: for every $`\varepsilon > 0` there
  are $`|t| < \varepsilon` and $`k` with $`\exp (t \cdot I)^k = -1`.
* {forward}`TauCeti.exp_ofReal_mul_I_ne_one_of_mem_Ioo`: the small-norm result excludes $`1` for
  positive angles less than $`2\pi`.
-/

public section

namespace Complex

/-- A logarithm {lean}`ν` of $`1` with $`\|\nu\| < 2\pi` is $`0`, since
$`\nu \in 2\pi i \mathbb{Z}`. -/
theorem eq_zero_of_exp_eq_one_of_norm_lt {ν : ℂ} (hν : exp ν = 1)
    (hν2π : ‖ν‖ < 2 * Real.pi) : ν = 0 := by
  obtain ⟨k, rfl⟩ := exp_eq_one_iff.1 hν
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hnorm : ‖(k : ℂ) * (2 * Real.pi * I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- A logarithm {lean}`ν` of $`-1` has $`\pi \le \|\nu\|`, since
$`\nu \in \pi i (2 \mathbb{Z} + 1)`. -/
theorem pi_le_norm_of_exp_eq_neg_one {ν : ℂ} (hν : exp ν = -1) : Real.pi ≤ ‖ν‖ := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (show exp (ν - Real.pi * I) = 1 by
    rw [exp_sub, hν, exp_pi_mul_I, neg_div_neg_eq, div_one])
  have hν' : ν = ((2 * k + 1 : ℤ) : ℂ) * (Real.pi * I) := by
    rw [sub_eq_iff_eq_add] at hk
    rw [hk]
    push_cast
    ring
  have h1 : (1 : ℝ) ≤ |((2 * k + 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega)
  have hnorm : ‖ν‖ = |((2 * k + 1 : ℤ) : ℝ)| * Real.pi := by
    rw [hν', norm_mul, norm_intCast]
    simp [abs_of_pos Real.pi_pos]
  nlinarith [Real.pi_pos]

/-- *Small roots of $`-1` on the unit circle*: for every $`\varepsilon > 0` there are a real $`t`
with $`|t| < \varepsilon` and a natural number $`k` with $`\exp (t \cdot I)^k = -1`, namely
$`t = \pi / k` for $`k > \pi / \varepsilon`. -/
theorem exists_abs_lt_and_exp_mul_I_pow_eq_neg_one {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (t : ℝ), |t| < ε ∧ exp (t * I) ^ k = -1 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.pi / ε)
  have hk0 : (0 : ℝ) < k := (div_pos Real.pi_pos hε).trans hk
  refine ⟨k, Real.pi / k, ?_, ?_⟩
  · rw [abs_of_pos (div_pos Real.pi_pos hk0), div_lt_iff₀ hk0, mul_comm]
    exact (div_lt_iff₀ hε).1 hk
  · have h : (k : ℂ) * (↑(Real.pi / k) * I) = Real.pi * I := by
      have hk0' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      push_cast
      field_simp
    rw [← exp_natCast_mul, h, exp_pi_mul_I]

end Complex

namespace TauCeti

open Complex
open scoped Real

/-- For $`0 < \theta < 2\pi`, the point $`\exp(\theta(i))` is not $`1`. -/
theorem exp_ofReal_mul_I_ne_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * π)) :
    exp (θ * I) ≠ 1 := by
  obtain ⟨hθ₀, hθ₂π⟩ := Set.mem_Ioo.mp hθ
  intro hexp
  have hnorm : ‖(θ : ℂ) * I‖ < 2 * π := by
    simpa only [norm_mul, norm_real, Real.norm_of_nonneg hθ₀.le, norm_I, mul_one] using hθ₂π
  have him := congrArg im (eq_zero_of_exp_eq_one_of_norm_lt hexp hnorm)
  simp only [mul_I_im, ofReal_re, zero_im] at him
  exact hθ₀.ne' him

end TauCeti
