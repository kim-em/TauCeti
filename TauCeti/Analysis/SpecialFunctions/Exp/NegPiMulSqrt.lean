/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Certified bounds for $`e^{-\pi \sqrt{m}}`

The nome $`|q| = e^{-2\pi \operatorname{Im} \tau}` at a CM point with
$`\operatorname{Im} \tau = \sqrt{m} / 2` is $`e^{-\pi \sqrt{m}}`. This file turns rational bounds on
$`\sqrt{m}` into rational bounds on $`e^{-\pi \sqrt{m}}`, using the certified decimal enclosures of
$`\pi` and $`e` and a partial sum of the exponential series. The hypotheses are exact rational
inequalities, so {name}`norm_num` discharges them for concrete $`m`.

## Main results

* {forward}`TauCeti.exp_neg_pi_mul_sqrt_le`: an upper bound for $`e^{-\pi \sqrt{m}}` from a lower
  bound $`s \le \sqrt{m}`.
* {forward}`TauCeti.le_exp_neg_pi_mul_sqrt`: a lower bound for $`e^{-\pi \sqrt{m}}` from an upper
  bound $`\sqrt{m} \le s`.
-/

public section

open scoped Real

namespace TauCeti

/-- $`e^{-x} \le (e_-^k \sum_{i < 6} c^i / i!)^{-1}` for $`k + c \le x` and $`c \ge 0`, with
$`e_- = 2.7182818283`. -/
private theorem exp_neg_le_of_le {x c : ℝ} (k : ℕ) (hc : 0 ≤ c) (hx : k + c ≤ x) :
    Real.exp (-x) ≤ (2.7182818283 ^ k * ∑ i ∈ Finset.range 6, c ^ i / i.factorial)⁻¹ := by
  have hS : 0 < ∑ i ∈ Finset.range 6, c ^ i / i.factorial := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    positivity
  calc Real.exp (-x) ≤ Real.exp (-(k + c)) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 1 ^ k * Real.exp c)⁻¹ := by
      rw [Real.exp_neg, Real.exp_add, ← Real.exp_natCast_mul, mul_one]
    _ ≤ _ := inv_anti₀ (by positivity) (mul_le_mul (pow_le_pow_left₀ (by norm_num)
      Real.exp_one_gt_d9.le k) (Real.sum_le_exp_of_nonneg hc 6) hS.le (by positivity))

/-- $`(\sum_{i < 6} d^i / i!) / e_+^k \le e^{-x}` for $`x \le k - d` and $`d \ge 0`, with
$`e_+ = 2.7182818286`. -/
private theorem le_exp_neg_of_le {x d : ℝ} (k : ℕ) (hd : 0 ≤ d) (hx : x ≤ k - d) :
    (∑ i ∈ Finset.range 6, d ^ i / i.factorial) / 2.7182818286 ^ k ≤ Real.exp (-x) := by
  calc (∑ i ∈ Finset.range 6, d ^ i / i.factorial) / 2.7182818286 ^ k
      ≤ Real.exp d / Real.exp 1 ^ k := by
        gcongr
        · exact Real.sum_le_exp_of_nonneg hd 6
        · exact Real.exp_one_lt_d9.le
    _ = Real.exp (-(k - d)) := by
      rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_sub]
      ring_nf
    _ ≤ Real.exp (-x) := Real.exp_le_exp.2 (by linarith)

/-- An upper bound for $`e^{-\pi \sqrt{m}}` from a lower bound $`s \le \sqrt{m}`: if
$`k + c \le 3.141592 s`, then $`e^{-\pi \sqrt{m}} \le (e_-^k \sum_{i < 6} c^i / i!)^{-1}` with
$`e_- = 2.7182818283`. -/
theorem exp_neg_pi_mul_sqrt_le {m s c α : ℝ} (k : ℕ) (hs₀ : 0 ≤ s) (hs : s ^ 2 ≤ m)
    (hc : 0 ≤ c) (hk : k + c ≤ 3.141592 * s)
    (hα : (2.7182818283 ^ k * ∑ i ∈ Finset.range 6, c ^ i / i.factorial)⁻¹ ≤ α) :
    Real.exp (-(π * √m)) ≤ α := by
  have h₁ : s ≤ √m := by simpa [Real.sqrt_sq hs₀] using Real.sqrt_le_sqrt hs
  have h₂ : 3.141592 * s ≤ π * √m := mul_le_mul Real.pi_gt_d6.le h₁ hs₀ Real.pi_pos.le
  exact (exp_neg_le_of_le k hc (hk.trans h₂)).trans hα

/-- A lower bound for $`e^{-\pi \sqrt{m}}` from an upper bound $`\sqrt{m} \le s`: if
$`3.141593 s \le k - d`, then $`(\sum_{i < 6} d^i / i!) / e_+^k \le e^{-\pi \sqrt{m}}` with
$`e_+ = 2.7182818286`. -/
theorem le_exp_neg_pi_mul_sqrt {m s d β : ℝ} (k : ℕ) (hs₀ : 0 ≤ s) (hs : m ≤ s ^ 2)
    (hd : 0 ≤ d) (hk : 3.141593 * s ≤ k - d)
    (hβ : β ≤ (∑ i ∈ Finset.range 6, d ^ i / i.factorial) / 2.7182818286 ^ k) :
    β ≤ Real.exp (-(π * √m)) := by
  have h₁ : √m ≤ s := by simpa [Real.sqrt_sq hs₀] using Real.sqrt_le_sqrt hs
  have h₂ : π * √m ≤ 3.141593 * s :=
    mul_le_mul Real.pi_lt_d6.le h₁ (Real.sqrt_nonneg _) (by norm_num)
  exact hβ.trans (le_exp_neg_of_le k hd (h₂.trans hk))

end TauCeti
