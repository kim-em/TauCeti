/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import scripts.DocRoles

set_option doc.verso true

/-!
# The half-line integral $`\int_{x > 0} x^{-1/2} (a + x)^{-1} \, dx = \pi / \sqrt{a}`

For every positive real $`a`,

$`\int_{x > 0} (\sqrt{x})^{-1} \cdot (a + x)^{-1} \, dx = \pi / \sqrt{a}`.

Equivalently, $`a^{-1/2} = \pi^{-1} \int_{x > 0} x^{-1/2} (a + x)^{-1} \, dx`, which is the scalar
case of the Balakrishnan and Baaj–Julg integral formula for the inverse square root of a positive
operator. Integrability and the exact value follow from {name}`TauCeti.integrableOn_rpow_div_add`
and {name}`TauCeti.integral_rpow_div_add` at $`s = 1 / 2`.

## Main results

* {forward}`TauCeti.integrableOn_Ioi_inv_sqrt_mul_inv_add`: $`(\sqrt{x})^{-1} \cdot (a + x)^{-1}` is
  integrable on $`(0, \infty)` for $`a > 0`.
* {forward}`TauCeti.integral_Ioi_inv_sqrt_mul_inv_add`:
  $`\int_{x \in (0, \infty)} (\sqrt{x})^{-1} \cdot (a + x)^{-1} \, dx = \pi / \sqrt{a}` for
  $`a > 0`.
-/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- Convert $`x^{(1 / 2 : \mathbb{R}) - 1}` to $`(\sqrt{x})^{-1}` for nonnegative {lean}`x`. -/
private lemma rpow_one_div_two_sub_one {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((1 / 2 : ℝ) - 1) = (√x)⁻¹ := by
  have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  rw [hexp, rpow_neg hx, ← sqrt_eq_rpow]

/-- For $`a > 0`, $`x \mapsto (\sqrt{x})^{-1} \cdot (a + x)^{-1}` is integrable on $`(0, \infty)`.
-/
theorem integrableOn_Ioi_inv_sqrt_mul_inv_add {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ (√x)⁻¹ * (a + x)⁻¹) (Ioi 0) := by
  refine (integrableOn_rpow_div_add (1 / 2) a (by norm_num) (by norm_num) ha).congr_fun
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [rpow_one_div_two_sub_one hx.le, div_eq_mul_inv, add_comm]

/-- *The inverse-square-root integral formula.* For every $`a > 0`,
{lean}`∫ x in Ioi 0, (√x)⁻¹ * (a + x)⁻¹ = π / √a`. -/
theorem integral_Ioi_inv_sqrt_mul_inv_add {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), (√x)⁻¹ * (a + x)⁻¹ = π / √a := by
  calc
    ∫ x in Ioi (0 : ℝ), (√x)⁻¹ * (a + x)⁻¹
      = ∫ x in Ioi (0 : ℝ), x ^ ((1 / 2 : ℝ) - 1) / (x + a) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        rw [rpow_one_div_two_sub_one hx.le, div_eq_mul_inv, add_comm]
    _ = a ^ ((1 / 2 : ℝ) - 1) * (π / sin (π * (1 / 2))) :=
        integral_rpow_div_add (1 / 2) a (by norm_num) (by norm_num) ha
    _ = π / √a := by
        rw [rpow_one_div_two_sub_one ha.le, mul_one_div, sin_pi_div_two, div_one, mul_comm,
          div_eq_mul_inv]

end TauCeti
