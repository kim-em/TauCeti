/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Pell
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# A bound for the negative Pell equation

Let $`a = a_x + a_y \sqrt{d}` be a solution of the Pell equation $`x^2 - d y^2 = 1`. Multiplying a
solution $`x + y \sqrt{d}` of the negative Pell equation $`x^2 - d y^2 = -1` by
$`a_x - a_y \sqrt{d}` gives another solution. If $`x \ge 0`, $`y > 0` and
$`a_y^2 < 2 (a_x - 1) y^2`, then (after replacing $`a_y` by $`|a_y|`) the new solution again has a
positive second coordinate, now strictly smaller than $`y`. Descent therefore shows that a soluble
negative Pell equation has a solution with $`y > 0` and $`2 (a_x - 1) y^2 \le a_y^2`, and that it
has no solution at all when $`a_y^2 < 2 (a_x - 1)`.

When $`a_x > 1` and $`d > 0`, the bound $`2 (a_x - 1) y^2 \le a_y^2` reads $`2 d y^2 \le a_x + 1`.
This is the bound for the second coordinate in Chebyshev's theorem on the generalised Pell equation
$`x^2 - d y^2 = n`, at $`n = -1`, here proved by integral descent rather than with logarithms. A
single explicit Pell solution thus decides the negative Pell equation: for $`d = 34` the solution
$`35 + 6 \sqrt{34}` has $`6^2 = 36 < 68 = 2 \cdot (35 - 1)`, so $`x^2 - 34 y^2 = -1` has no integer
solution.

## Main results

* {forward}`Pell.Solution₁.exists_sq_sub_mul_sq_eq_neg_one_and_two_mul_x_sub_one_mul_sq_le`: a
  soluble negative Pell equation has a solution with $`0 < y` and $`2 (a_x - 1) y^2 \le a_y^2`.
* {forward}`Pell.Solution₁.not_exists_sq_sub_mul_sq_eq_neg_one_of_y_sq_lt`: if
  $`a_y^2 < 2 (a_x - 1)`, the negative Pell equation has no integer solution.

## References

* K. Conrad, _Pell's equation, II_, §3, Theorem 3.3 (Chebyshev's bound).
-/

public section

namespace Pell.Solution₁

variable {d : ℤ}

/-- One descent step. If $`A^2 - d B^2 = 1` with $`B \ge 0`, and $`x^2 - d y^2 = -1` with
$`x \ge 0`, $`y > 0` and $`B^2 < 2 (A - 1) y^2`, then the second coordinate {lean}`A * y - B * x` of
$`(x + y \sqrt{d})(A - B \sqrt{d})` lies strictly between $`0` and {lean}`y`. -/
private theorem descent_step {A B x y : ℤ} (hAB : A ^ 2 - d * B ^ 2 = 1) (hB : 0 ≤ B)
    (h : x ^ 2 - d * y ^ 2 = -1) (hx : 0 ≤ x) (hy : 0 < y) (hlt : B ^ 2 < 2 * (A - 1) * y ^ 2) :
    0 < A * y - B * x ∧ A * y - B * x < y := by
  have hA : 1 < A := by
    by_contra hA
    nlinarith [sq_nonneg B, sq_nonneg y]
  -- Both inequalities compare nonnegative quantities through their squares, using
  -- `(B x)² = (A² - 1) y² - B²`.
  have hBx : (B * x) ^ 2 = (A ^ 2 - 1) * y ^ 2 - B ^ 2 := by
    linear_combination B ^ 2 * h - y ^ 2 * hAB
  have hy2 : 0 < y ^ 2 := pow_pos hy 2
  have hpos : B * x < A * y :=
    lt_of_pow_lt_pow_left₀ 2 (mul_pos (by omega) hy).le (by nlinarith)
  have hlt' : (A - 1) * y < B * x :=
    lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hB hx) (by nlinarith)
  constructor <;> linarith

/-- *A soluble negative Pell equation has a small solution.* If $`x^2 - d y^2 = -1` has an integer
solution and {lean}`a` is a solution of the Pell equation $`x^2 - d y^2 = 1`, then
$`x^2 - d y^2 = -1` has a solution with $`0 < y` and $`2 (a_x - 1) y^2 \le a_y^2`. For
{lean}`a.x > 1` and $`d > 0` this is the bound $`2 d y^2 \le a_x + 1` of Chebyshev's theorem at
$`n = -1`. -/
theorem exists_sq_sub_mul_sq_eq_neg_one_and_two_mul_x_sub_one_mul_sq_le (a : Solution₁ d)
    (h : ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1) :
    ∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 ∧ 0 < y ∧ 2 * (a.x - 1) * y ^ 2 ≤ a.y ^ 2 := by
  classical
  obtain ⟨x₀, y₀, h₀⟩ := h
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ, x ^ 2 - d * (n : ℤ) ^ 2 = -1 := by
    refine ⟨y₀.natAbs, Int.natAbs_pos.mpr fun hy => ?_, x₀, by rwa [Int.natCast_natAbs, sq_abs]⟩
    subst hy
    nlinarith [sq_nonneg x₀]
  -- Take the solution with least positive second coordinate `n`; it satisfies the bound, since
  -- otherwise one descent step would produce a smaller one.
  obtain ⟨hn, x, hx⟩ := Nat.find_spec hex
  refine ⟨|x|, Nat.find hex, by rwa [sq_abs], by exact_mod_cast hn, not_lt.mp fun hlt => ?_⟩
  have hAB : a.x ^ 2 - d * |a.y| ^ 2 = 1 := by rw [sq_abs]; exact a.prop
  have hx' : |x| ^ 2 - d * (Nat.find hex : ℤ) ^ 2 = -1 := by rwa [sq_abs]
  obtain ⟨hpos, hlt'⟩ := descent_step hAB (abs_nonneg _) hx' (abs_nonneg _)
    (by exact_mod_cast hn) (by rwa [sq_abs])
  refine Nat.find_min hex (m := (a.x * Nat.find hex - |a.y| * |x|).toNat) (by omega)
    ⟨by omega, a.x * |x| - d * |a.y| * Nat.find hex, ?_⟩
  rw [Int.toNat_of_nonneg hpos.le]
  linear_combination (|x| ^ 2 - d * (Nat.find hex : ℤ) ^ 2) * hAB + hx'

/-- *A criterion for the insolubility of the negative Pell equation.* If {lean}`a` is a solution of
the Pell equation $`x^2 - d y^2 = 1` with $`a_y^2 < 2 (a_x - 1)`, then $`x^2 - d y^2 = -1` has no
integer solution. For example, $`35 + 6 \sqrt{34}` shows that $`x^2 - 34 y^2 = -1` has none. -/
theorem not_exists_sq_sub_mul_sq_eq_neg_one_of_y_sq_lt (a : Solution₁ d)
    (ha : a.y ^ 2 < 2 * (a.x - 1)) : ¬∃ x y : ℤ, x ^ 2 - d * y ^ 2 = -1 := fun h => by
  obtain ⟨x, y, -, hy, hle⟩ := a.exists_sq_sub_mul_sq_eq_neg_one_and_two_mul_x_sub_one_mul_sq_le h
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  nlinarith [sq_nonneg a.y]

end Pell.Solution₁
