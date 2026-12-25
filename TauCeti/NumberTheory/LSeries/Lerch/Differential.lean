/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Eulerian
public import TauCeti.NumberTheory.LSeries.Lerch.Series
public import TauCeti.RingTheory.Polynomial.Eulerian

import Mathlib.Analysis.Calculus.Deriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Lerch PDE and nonpositive-integer values for the Lerch series

For $`\|z\| < 1`, combining the lowering relation
$`(z \partial_z + c) \Phi(z, s, c) = \Phi(z, s - 1, c)` from
{module}`TauCeti.NumberTheory.LSeries.Lerch.Series` with
$`\partial_c \Phi(z, s, c) = -s \Phi(z, s + 1, c)` on {name}`Complex.slitPlane` gives the
second-order PDE $`(z \partial_z + c) \partial_c \Phi(z, s, c) = -s \Phi(z, s, c)`.

Iterating $`z \partial_z + c` on $`\Phi(z, 0, c) = (1 - z)^{-1}` yields rational values
$`\Phi(z, -m, c) = \frac{\operatorname{shiftedEulerianPolynomial}(c, m)(z)}{(1 - z)^{m + 1}}` at
nonpositive integers $`s = -m`, where
{forward_lean (ns := TauCeti)}`shiftedEulerianPolynomial (1 : ℤ) m = eulerianPolynomial m` and
{forward_lean (ns := TauCeti)}`(shiftedEulerianPolynomial c m).eval 1 = (Nat.factorial m : ℤ)`.

## Main declarations

* {forward}`TauCeti.iterate_shiftedEulerOp_lerchSeries`: the iterated lowering relation
  $`(z \partial_z + c)^M \Phi(z, s + M, c) = \Phi(z, s, c)`.
* {forward}`TauCeti.mul_deriv_deriv_lerchSeries_right_add_mul`: the Lerch PDE
  $`(z \partial_z + c) \partial_c \Phi(z, s, c) = -s \Phi(z, s, c)`.
* {forward}`TauCeti.lerchSeries_neg_nat_middle_eq_iterate`,
  {forward}`TauCeti.lerchSeries_neg_nat_middle_eq_div`,
  {forward}`TauCeti.lerchSeries_neg_one_middle`: rational nonpositive-integer formulas (using
  {name}`TauCeti.shiftedEulerianPolynomial` from {module}`TauCeti.RingTheory.Polynomial.Eulerian`
  and the shared shifted Euler-operator lemmas from
  {module}`TauCeti.Analysis.SpecialFunctions.Eulerian`).

## References

* A. Erdélyi, W. Magnus, F. Oberhettinger, and F. G. Tricomi, _Higher Transcendental Functions_,
  Vol. 1, McGraw-Hill, 1953, Chapter 1.11.
* J. C. Lagarias and W.-C. W. Li, _The Lerch zeta function III. Polylogarithms and special values_,
  arXiv:1506.06161, (1.8)–(1.9), Theorem 2.3 (2.3), (2.5), §4 Theorem 4.1, §5 Theorem 5.1
  (5.2)–(5.5).
-/

public section

open Filter Metric Polynomial Set Topology

namespace TauCeti

/-! ### Lerch partial differential equation -/

/-- Coupling the raising derivative in {lean}`c` with the lowering operator $`z \partial_z + c`
yields the second-order Lerch partial differential equation
$`(z \partial_z + c) \partial_c \Phi(z, s, c) = -s \Phi(z, s, c)` on $`\|z\| < 1` and
{lean}`c ∈ Complex.slitPlane`. -/
theorem mul_deriv_deriv_lerchSeries_right_add_mul {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) {c : ℂ}
    (hc : c ∈ Complex.slitPlane) :
    z * deriv (fun w => deriv (fun u => lerchSeries w s u) c) z +
        c * deriv (fun u => lerchSeries z s u) c =
      -s * lerchSeries z s c := by
  have hloc : (fun w => deriv (fun u => lerchSeries w s u) c) =ᶠ[𝓝 z]
      fun w => -s * lerchSeries w (s + 1) c := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact deriv_lerchSeries_right (mem_ball_zero_iff.mp hw) s hc
  rw [hloc.deriv_eq,
    deriv_const_mul _ (hasDerivAt_lerchSeries_left hz (s + 1) c).differentiableAt,
    deriv_lerchSeries_right hz s hc]
  have hlow := mul_deriv_lerchSeries_left_add_mul hz (s + 1)
    (natCast_add_ne_zero_of_mem_slitPlane hc)
  rw [add_sub_cancel_right] at hlow
  linear_combination -s * hlow

/-! ### Iterated lowering -/

/-- Iterated lowering relation on the unit disc:
$`(z \partial_z + c)^M \Phi(\cdot, s + M, c) = \Phi(\cdot, s, c)` whenever
$`(n : \mathbb{C}) + c \ne 0` for every $`n : \mathbb{N}`. -/
theorem iterate_shiftedEulerOp_lerchSeries (M : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (s : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, (n : ℂ) + c ≠ 0) :
    (shiftedEulerOp c)^[M] (fun w => lerchSeries w (s + M) c) z = lerchSeries z s c := by
  induction M generalizing s z with
  | zero => simp
  | succ M ih =>
    have hloc : (shiftedEulerOp c)^[M] (fun w => lerchSeries w (s + (M + 1 : ℕ)) c) =ᶠ[𝓝 z]
        fun w => lerchSeries w (s + 1) c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
      have h := ih (mem_ball_zero_iff.mp hw) (s + 1)
      rwa [show s + 1 + (M : ℂ) = s + ((M + 1 : ℕ) : ℂ) by push_cast; ring] at h
    rw [Function.iterate_succ_apply', shiftedEulerOp_apply, hloc.deriv_eq, hloc.eq_of_nhds,
      mul_deriv_lerchSeries_left_add_mul hz (s + 1) hc, add_sub_cancel_right]

/-! ### Nonpositive integer values and numerator polynomials -/

/-- At nonpositive integer orders $`s = -(m : \mathbb{C})`, $`\Phi(z, -m, c)` on $`\|z\| < 1` agrees
with {lean}`m`-fold iteration of the shifted Euler operator
{lean}`fun f : ℂ → ℂ => (fun w => w * deriv f w + c * f w)` applied to $`w \mapsto (1 - w)^{-1}`
whenever $`(n : \mathbb{C}) + c \ne 0` for all $`n : \mathbb{N}`. -/
theorem lerchSeries_neg_nat_middle_eq_iterate (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, (n : ℂ) + c ≠ 0) :
    lerchSeries z (-(m : ℂ)) c =
      ((shiftedEulerOp c)^[m]) (fun w => (1 - w)⁻¹) z := by
  have hloc : (fun w => lerchSeries w 0 c) =ᶠ[𝓝 z] fun w => (1 - w)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz)] with w hw
    exact lerchSeries_zero_middle (mem_ball_zero_iff.mp hw) c
  have h := iterate_shiftedEulerOp_lerchSeries m hz (-(m : ℂ)) hc
  rw [neg_add_cancel] at h
  rw [← h, (hloc.iterate_shiftedEulerOp c m).eq_of_nhds]

/-- Rational formula for $`\Phi(z, -m, c)` on $`\|z\| < 1` whenever $`(n : \mathbb{C}) + c \ne 0`
for all $`n : \mathbb{N}`. -/
theorem lerchSeries_neg_nat_middle_eq_div (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, (n : ℂ) + c ≠ 0) :
    lerchSeries z (-(m : ℂ)) c = (shiftedEulerianPolynomial c m).eval z / (1 - z) ^ (m + 1) := by
  rw [lerchSeries_neg_nat_middle_eq_iterate m hz hc, iterate_shiftedEulerOp_inv_one_sub]

/-- Explicit rational value $`\Phi(z, -1, c) = c / (1 - z) + z / (1 - z)^2` on $`\|z\| < 1` whenever
$`(n : \mathbb{C}) + c \ne 0` for all $`n : \mathbb{N}`. -/
theorem lerchSeries_neg_one_middle {z : ℂ} (hz : ‖z‖ < 1) {c : ℂ}
    (hc : ∀ n : ℕ, (n : ℂ) + c ≠ 0) :
    lerchSeries z (-1) c = c / (1 - z) + z / (1 - z) ^ 2 := by
  have : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 => by rw [← h1, norm_one] at hz; exact lt_irrefl 1 hz
  calc lerchSeries z (-1) c
      = (shiftedEulerianPolynomial c 1).eval z / (1 - z) ^ 2 := by
          simpa using lerchSeries_neg_nat_middle_eq_div 1 hz hc
    _ = (c * (1 - z) + z) / (1 - z) ^ 2 := by simp [shiftedEulerianPolynomial_one]
    _ = c / (1 - z) + z / (1 - z) ^ 2 := by field_simp

-- Normalization witness `Φ(1 / 2, 0, 1) = 2`, contrasting with `Li_0(1 / 2) = 1 = (1 / 2) * 2`.
example : lerchSeries (1 / 2) 0 1 = 2 := by
  rw [lerchSeries_zero_middle (by norm_num) 1]; norm_num

end TauCeti
