/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonnegative real powers with nonnegative rational exponents

Writing a nonnegative rational $`q` as the reduced fraction
$`\operatorname{num}(q) / \operatorname{den}(q)`, the real power $`x^{1 / q}` of
$`x : \mathbb{R}\ge0` is $`(x^{\operatorname{den}(q)})^{1 / \operatorname{num}(q)}`. For $`q \ne 0`,
so that $`\operatorname{num}(q) > 0`, this turns an inequality against $`x^{1 / q}` into one between
natural-number powers, via {name}`NNReal.rpow_inv_le_iff` and {name}`NNReal.le_rpow_inv_iff`.

## Main results

* {forward}`NNReal.rpow_inv_nnratCast`:
  $`x^{1 / q} = (x^{\operatorname{den}(q)})^{1 / \operatorname{num}(q)}`.
* {forward}`NNReal.rpow_inv_nnratCast_pow_num`: for $`q \ne 0`,
  $`(x^{1 / q})^{\operatorname{num}(q)} = x^{\operatorname{den}(q)}`.
* {forward}`NNReal.rpow_inv_nnratCast_mem_Ioo`,
  {forward}`NNReal.rpow_inv_nnratCast_le_rpow_inv_nnratCast`: for $`0 < x < 1`, $`x^{1 / q}` lies in
  $`(0, 1)` and is monotone in $`q \ne 0`.
-/

public section

open scoped NNReal

namespace NNReal

/-- Writing $`q = a / b` in lowest terms, $`x^{1 / q} = (x^b)^{1 / a}`. -/
theorem rpow_inv_nnratCast (x : ℝ≥0) (q : ℚ≥0) :
    x ^ ((q : ℝ)⁻¹) = (x ^ q.den) ^ ((q.num : ℝ)⁻¹) := by
  rw [NNRat.cast_def, inv_div, div_eq_mul_inv, rpow_mul, rpow_natCast]

/-- Writing $`q = a / b \ne 0` in lowest terms, $`\rho = x^{1 / q}` solves $`\rho^a = x^b`. -/
theorem rpow_inv_nnratCast_pow_num (x : ℝ≥0) {q : ℚ≥0} (hq : q ≠ 0) :
    (x ^ ((q : ℝ)⁻¹)) ^ q.num = x ^ q.den := by
  rw [rpow_inv_nnratCast, rpow_inv_natCast_pow _ (NNRat.num_ne_zero.mpr hq)]

/-- For $`0 < x < 1` and $`q \ne 0`, the power $`x^{1 / q}` lies in $`(0, 1)`. -/
theorem rpow_inv_nnratCast_mem_Ioo {x : ℝ≥0} (hx : x ∈ Set.Ioo 0 1) {q : ℚ≥0} (hq : q ≠ 0) :
    x ^ ((q : ℝ)⁻¹) ∈ Set.Ioo 0 1 :=
  ⟨rpow_pos hx.1, rpow_lt_one hx.2 (inv_pos.mpr (by positivity))⟩

/-- For $`x \le 1`, the power $`x^{1 / q}` is monotone in $`q \ne 0`. -/
theorem rpow_inv_nnratCast_le_rpow_inv_nnratCast {x : ℝ≥0} (hx : x ≤ 1) {q q' : ℚ≥0}
    (hq : q ≠ 0) (hqq' : q ≤ q') : x ^ ((q : ℝ)⁻¹) ≤ x ^ ((q' : ℝ)⁻¹) := by
  rw [← coe_le_coe, coe_rpow, coe_rpow]
  exact Real.rpow_le_rpow_of_exponent_ge' x.val_nonneg hx (by positivity)
    (inv_anti₀ (by positivity) (by exact_mod_cast hqq'))

end NNReal
