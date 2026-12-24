/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral of $`\sqrt{1 - t^2} / (c + r t)`

For $`0 < r \le c`,

$`\int_{-1}^1 \sqrt{1 - t^2} / (c + r t) dt = \pi (c - \sqrt{c^2 - r^2}) / r^2`.

At $`r = c` the denominator vanishes at $`t = -1` and the integrand is unbounded there, but it
remains integrable. Both facts are transported along the substitution $`x = r t + c` from the
quadrature of $`\sqrt{(x - a)(b - x)} / x` with $`a = c - r` and $`b = c + r` in
{module}`TauCeti.Analysis.SpecialFunctions.Integrals.Sqrt.Quadratic`, which allows the lower root
$`a = 0`.

Integrals of this shape compute the inverse moment of a semicircle law.

## Main results

* {forward}`TauCeti.integrableOn_sqrt_one_sub_sq_mul_inv`: the integrand is integrable on
  $`(-1, 1]`;
* {forward}`TauCeti.integral_sqrt_one_sub_sq_mul_inv`: the value of the integral.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_,
  Cambridge University Press, 2010, §2.1.1.
-/

public section

open MeasureTheory Real Set

namespace TauCeti

/-- Under $`x = r t + c`, $`\sqrt{1 - t^2} / (c + r t)` is
$`r^{-1} \sqrt{(x - (c - r))(c + r - x)} / x`. -/
private theorem sqrt_one_sub_sq_mul_inv_eq {c r : ℝ} (hr : 0 < r) :
    (fun t ↦ √(1 - t ^ 2) * (c + r * t)⁻¹) =
      fun t ↦ r⁻¹ * (√((r * t + c - (c - r)) * (c + r - (r * t + c))) / (r * t + c)) := by
  ext t
  have hq : (r * t + c - (c - r)) * (c + r - (r * t + c)) = r ^ 2 * (1 - t ^ 2) := by ring
  rw [hq, sqrt_mul (sq_nonneg r), sqrt_sq hr.le, add_comm (r * t), mul_div_assoc,
    inv_mul_cancel_left₀ hr.ne', div_eq_mul_inv]

/-- The integrand $`\sqrt{1 - t^2} / (c + r t)` is integrable on $`(-1, 1]` when $`0 < r \le c`. -/
theorem integrableOn_sqrt_one_sub_sq_mul_inv {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c) :
    IntegrableOn (fun t ↦ √(1 - t ^ 2) * (c + r * t)⁻¹) (Ioc (-1) 1) := by
  have h := (((intervalIntegrable_sqrt_mul_sub_mul_sub_div (a := c - r) (b := c + r)
    (by linarith) (by linarith)).comp_add_right c).comp_mul_left (c := r)).const_mul r⁻¹
  have hlo : (c - r - c) / r = -1 := by field_simp; ring
  have hhi : (c + r - c) / r = 1 := by field_simp; ring
  rw [hlo, hhi, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
  rw [sqrt_one_sub_sq_mul_inv_eq hr]
  simpa only [add_sub_cancel_right, sub_add_cancel] using h

/-- For $`0 < r \le c`,
$`\int_{-1}^1 \sqrt{1 - t^2} / (c + r t) dt = \pi (c - \sqrt{c^2 - r^2}) / r^2`. -/
theorem integral_sqrt_one_sub_sq_mul_inv {c r : ℝ} (hr : 0 < r) (hrc : r ≤ c) :
    ∫ t in -1..1, √(1 - t ^ 2) * (c + r * t)⁻¹ = π * (c - √(c ^ 2 - r ^ 2)) / r ^ 2 := by
  have hlo : r * -1 + c = c - r := by ring
  have hhi : r * 1 + c = c + r := by ring
  have hab : (c - r) * (c + r) = c ^ 2 - r ^ 2 := by ring
  rw [sqrt_one_sub_sq_mul_inv_eq hr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add (fun x ↦ √((x - (c - r)) * (c + r - x)) / x) hr.ne',
    hlo, hhi, integral_sqrt_mul_sub_mul_sub_div (sub_nonneg.2 hrc) (by linarith), hab,
    smul_eq_mul]
  field_simp
  ring

end TauCeti
