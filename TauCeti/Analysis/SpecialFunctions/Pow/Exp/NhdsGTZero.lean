/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import scripts.DocRoles

set_option doc.verso true

/-!
# A real power against $`\exp (-b / t)` as $`t \to 0^+`

For $`b > 0` the factor $`\exp (-b / t)` beats every real power of $`t` as $`t \to 0^+`:
$`t^s \cdot \exp (-b / t) \to 0`. This is the image under $`t \mapsto t^{-1}` of Mathlib's
{name}`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`, $`x^s \cdot \exp(-b(x)) \to 0` as
$`x \to \infty`. It is how the off-diagonal decay $`\exp (-d^2 / (4t))` of the heat kernel absorbs
its normalizing factor $`(4\pi t)^{-1/2}` at small times.

## Main results

* {forward}`TauCeti.tendsto_rpow_mul_exp_neg_div_nhdsGT_zero`: $`t^s \cdot \exp (-b / t) \to 0` as
  $`t \to 0^+`, for any real $`s` and $`b > 0`.
* {forward}`TauCeti.tendsto_mul_rpow_mul_exp_neg_div_nhdsGT_zero`:
  $`(a t)^s \cdot \exp (-b / t) \to 0` as $`t \to 0^+`, for any real $`s`, $`a \ge 0` and $`b > 0`;
  with $`a = 4\pi` and $`s = -1/2` this is the heat kernel's normalizing factor $`(4\pi t)^{-1/2}`.
-/

public section

open Filter Topology Real

namespace TauCeti

/-- The function $`t^s \cdot \exp (-b / t)` tends to $`0` as $`t \to 0^+`, for any real {lean}`s`
and $`b > 0`. -/
theorem tendsto_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ t ^ s * exp (-b / t)) (𝓝[>] 0) (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) b hb).comp
    tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only [Function.comp_apply]
  rw [inv_rpow ht.le, ← rpow_neg ht.le, neg_neg, div_eq_mul_inv]

/-- The function {lean}`fun t : ℝ ↦ (a * t) ^ s * exp (-b / t)` tends to $`0` as $`t \to 0^+`, for
any real {lean}`s`, $`a \ge 0` and $`b > 0`. -/
theorem tendsto_mul_rpow_mul_exp_neg_div_nhdsGT_zero (s : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) : Tendsto (fun t : ℝ ↦ (a * t) ^ s * exp (-b / t)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_div_nhdsGT_zero s hb).const_mul (a ^ s)
  rw [mul_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  simp only
  rw [mul_rpow ha ht.le, mul_assoc]

end TauCeti
