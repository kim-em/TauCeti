/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds for $`\Gamma` on vertical lines

For real $`x` and $`y`, the modulus $`|\Gamma(x + iy)|` is compared with $`\Gamma(x)`.

## Main results

* {forward}`Complex.norm_Gamma_add_mul_I_le`: $`|\Gamma(x + iy)| \le |\Gamma(x)|` for real
  $`x \notin \{0, -1, -2, \ldots\}` (DLMF 5.6.6).
* {forward}`Complex.norm_Gamma_add_mul_I_ge`:
  $`(\operatorname{sech} \pi y)^{1/2} \Gamma(x) \le |\Gamma(x + iy)|` for $`x \ge 1/2` (DLMF 5.6.7).

The upper bound holds because every factor of the product
$`\Gamma(x)^2 / |\Gamma(x + iy)|^2 = \prod_{k \ge 0} (1 + y^2/(x + k)^2)` (DLMF 5.8.3,
{name}`TauCeti.hasProd_Gamma_norm_quotient`) is at least $`1`. The lower bound compares the modulus
at $`x` with the modulus at $`1/2` ({name}`TauCeti.norm_Gamma_add_mul_I_le`), where
$`|\Gamma(1/2 + iy)|^2 = \pi / \cosh(\pi y)` ({name}`Complex.norm_Gamma_sq_of_re_eq_one_half`).

The statements and the route for $`x > 0` follow B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`), the file DLMF/Gamma/Inequalities.lean
({forward (full := Complex.norm_Gamma_add_mul_I_le)}`norm_Gamma_add_mul_I_le`,
{forward (full := Complex.norm_Gamma_add_mul_I_ge)}`norm_Gamma_add_mul_I_ge`).

## References

* NIST Digital Library of Mathematical Functions, Release 1.2.8, §5.6(i), 5.6.6–5.6.7.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Ch. 2, Ex. 1.4,
  p. 38.
-/

public section

open scoped Real

namespace Complex

/-- *DLMF 5.6.6.* For real {lean}`x` that is not a nonpositive integer and real {lean}`y`,
$`|\Gamma(x + iy)| \le |\Gamma(x)|`. -/
theorem norm_Gamma_add_mul_I_le {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) (y : ℝ) :
    ‖Gamma (x + I * y)‖ ≤ |Real.Gamma x| := by
  have h : 1 ≤ Real.Gamma x ^ 2 / ‖Gamma ((x : ℂ) + y * I)‖ ^ 2 :=
    ge_of_tendsto' (TauCeti.hasProd_Gamma_norm_quotient hx y) fun s => by
      simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ))
        (g := fun k : ℕ => 1 + y ^ 2 / (x + k) ^ 2) (fun _ _ => zero_le_one)
        fun k _ => le_add_of_nonneg_right (by positivity)
  rw [mul_comm I]
  have hpos : 0 < ‖Gamma (x + y * I)‖ ^ 2 := by
    by_contra h0
    rw [le_antisymm (not_lt.1 h0) (by positivity), div_zero] at h
    exact absurd h (by norm_num)
  rw [one_le_div hpos] at h
  simpa using sq_le_sq.1 h

/-- *DLMF 5.6.7.* For real $`x \ge 1/2` and real {lean}`y`,
$`(\operatorname{sech} \pi y)^{1/2} \Gamma(x) \le |\Gamma(x + iy)|`. -/
theorem norm_Gamma_add_mul_I_ge {x : ℝ} (hx : 1 / 2 ≤ x) (y : ℝ) :
    Real.sqrt (1 / Real.cosh (π * y)) * Real.Gamma x ≤ ‖Gamma (x + I * y)‖ := by
  have hle := TauCeti.norm_Gamma_add_mul_I_le one_half_pos hx y
  have h2 : ‖Gamma (((1 / 2 : ℝ) : ℂ) + y * I)‖ ^ 2 = π / Real.cosh (π * y) := by
    rw [norm_Gamma_sq_of_re_eq_one_half (by simp)]
    simp
  have hhalf : ‖Gamma (((1 / 2 : ℝ) : ℂ) + y * I)‖ =
      Real.sqrt π * Real.sqrt (1 / Real.cosh (π * y)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le, mul_one_div, ← h2, Real.sqrt_sq (norm_nonneg _)]
  have hG := Real.Gamma_pos_of_pos (one_half_pos.trans_le hx)
  rw [hhalf, Real.Gamma_one_half_eq] at hle
  rw [mul_comm I]
  -- multiply the bound at `1/2` by `Γ(x)` and cancel the factor `√π`
  refine le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 Real.pi_pos)
  calc √π * (√(1 / Real.cosh (π * y)) * Real.Gamma x)
      = √π * √(1 / Real.cosh (π * y)) * Real.Gamma x := (mul_assoc _ _ _).symm
    _ ≤ √π / Real.Gamma x * ‖Gamma (x + y * I)‖ * Real.Gamma x :=
      mul_le_mul_of_nonneg_right hle hG.le
    _ = √π * ‖Gamma (x + y * I)‖ := by field_simp

end Complex
