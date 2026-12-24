/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The function $`(\exp t - 1)^{-1}`

The function $`g(t) = (\exp t - 1)^{-1}` is the factor of the Bernoulli kernel $`t / (\exp t - 1)`
that carries its behaviour away from $`0`. It satisfies the Riccati-type equation
$`g' = -(g + g^2)`, it decays like $`\exp (-t)` at $`+\infty`, and for $`t > 0` it is the geometric
series $`\sum_{k \ge 0} \exp (-((k + 1) t))`.

## Main results

* {forward}`Real.exp_sub_one_ne_zero`: $`\exp t - 1 \ne 0` for $`t \ne 0`, so $`g` is defined away
  from $`0`.
* {forward}`Real.exp_sub_one_eq_one_sub_exp_neg_mul`: $`\exp t - 1 = (1 - \exp (-t)) \cdot \exp t`.
* {forward}`Real.one_sub_exp_neg_mul_exp_le_exp_sub_one`:
  $`(1 - \exp (-s)) \cdot \exp t \le \exp t - 1` for $`s \le t`.
* {forward}`Real.hasDerivAt_inv_exp_sub_one`: $`g' = -(g + g^2)` away from $`0`.
* {forward}`Real.isBigO_inv_exp_sub_one`: $`g(t) = O(\exp (-t))` as $`t \to \infty`.
* {forward}`Real.hasSum_exp_neg_nat_succ_mul`: $`g(t) = \sum_{k \ge 0} \exp (-((k + 1) t))` for
  $`t > 0`.
* {forward}`Real.hasSum_mul_exp_neg_nat_succ_mul`:
  $`\frac{a}{\exp t - 1} = \sum_{k \ge 0} a \cdot \exp (-((k + 1) t))` for $`t > 0`.
-/

public section

open Filter Asymptotics

namespace Real

/-- {lean}`exp t - 1` vanishes only at $`t = 0`. -/
theorem exp_sub_one_ne_zero {t : ℝ} (ht : t ≠ 0) : exp t - 1 ≠ 0 :=
  sub_ne_zero.2 ((exp_eq_one_iff t).not.2 ht)

/-- Factorization {lean}`exp t - 1 = (1 - exp (-t)) * exp t`. -/
theorem exp_sub_one_eq_one_sub_exp_neg_mul (t : ℝ) :
    exp t - 1 = (1 - exp (-t)) * exp t := by
  rw [sub_mul, one_mul, ← exp_add, neg_add_cancel, exp_zero]

/-- For $`s \le t`, {lean}`(1 - exp (-s)) * exp t ≤ exp t - 1`. -/
theorem one_sub_exp_neg_mul_exp_le_exp_sub_one {s t : ℝ} (hst : s ≤ t) :
    (1 - exp (-s)) * exp t ≤ exp t - 1 := by
  rw [exp_sub_one_eq_one_sub_exp_neg_mul t]
  gcongr

/-- The derivative of $`g = (\exp t - 1)^{-1}` is $`-(g + g^2)`. -/
theorem hasDerivAt_inv_exp_sub_one {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s ↦ (exp s - 1)⁻¹) (-((exp t - 1)⁻¹ + (exp t - 1)⁻¹ ^ 2)) t := by
  convert ((hasDerivAt_exp t).sub_const 1).inv (exp_sub_one_ne_zero ht) using 1
  field_simp
  ring

/-- $`(\exp t - 1)^{-1} = O(\exp (-t))` as $`t \to \infty`. -/
theorem isBigO_inv_exp_sub_one : (fun t ↦ (exp t - 1)⁻¹) =O[atTop] fun t ↦ exp (-t) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (log 2)] with t ht
  have h2 : 2 ≤ exp t := (exp_log two_pos).symm.le.trans (exp_le_exp.2 ht)
  have hpos : 0 < exp t - 1 := by linarith
  rw [norm_of_nonneg (inv_pos.2 hpos).le, norm_of_nonneg (exp_pos _).le, exp_neg]
  calc (exp t - 1)⁻¹ ≤ (exp t / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    _ = 2 * (exp t)⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- For $`t > 0`, the geometric expansion $`(\exp t - 1)^{-1} = \sum_{k \ge 0} \exp (-((k + 1) t))`.
-/
theorem hasSum_exp_neg_nat_succ_mul {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ exp (-((k + 1) * t))) (exp t - 1)⁻¹ := by
  have h1 : 1 < exp t := one_lt_exp_iff.2 ht
  convert (hasSum_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.2 (neg_neg_of_pos ht))).mul_left (exp (-t)) using 1
  · funext k
    rw [← exp_natCast_mul, ← exp_add]
    ring_nf
  · have h2 : exp t - 1 ≠ 0 := by linarith
    rw [exp_neg]
    field_simp

/-- For $`t > 0` and any scalar $`a : \mathbb{R}`, the scaled geometric expansion
$`a / (\exp t - 1) = \sum_{k \ge 0} a \cdot \exp (-((k + 1) \cdot t))`. -/
theorem hasSum_mul_exp_neg_nat_succ_mul (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ ↦ a * exp (-((k + 1) * t))) (a / (exp t - 1)) := by
  simpa [div_eq_mul_inv] using (hasSum_exp_neg_nat_succ_mul ht).mul_left a

end Real
