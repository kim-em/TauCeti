/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives, recurrence, and parity of the probabilists' Hermite polynomials

Mathlib's {module}`Mathlib.RingTheory.Polynomial.Hermite.Basic` defines {name}`Polynomial.hermite`
by the one-step recursion
{forward_lean (ns := Polynomial)}`hermite (n + 1) = X * hermite n - derivative (hermite n)`,
develops its coefficient API, and proves the lowering identity
{name}`Polynomial.derivative_hermite`,
{forward_lean (ns := Polynomial)}`derivative (hermite n) = n * hermite (n - 1)`, and the three-term
recurrence {name}`Polynomial.hermite_add_two`,
$`\operatorname{hermite}(n + 2) = X \cdot \operatorname{hermite}(n + 1) - (n + 1) \cdot \operatorname{hermite}(n)`.
This file adds the iterated lowering identity
{forward_lean (ns := Polynomial)}`derivative^[k] (hermite n) = n.descFactorial k • hermite (n - k)`
and the three-term recurrence evaluated at a point of any ring. The lowering identity is the
algebraic content behind the weighted-pairing integration-by-parts recursion
$`\int p \cdot H_{n+1} \cdot w = \int p' \cdot H_n \cdot w` and behind the Hermite generating
function, and the three-term recurrence is the standard form
$`H_{n+1} = X\cdot H_n - n\cdot H_{n-1}` that orthogonal-polynomial arguments consume. Combining the
lowering identity with the defining recursion gives the Hermite differential equation
$`H_n'' - X\cdot H_n' + n\cdot H_n = 0`, which makes $`H_n` an eigenfunction of the
Ornstein–Uhlenbeck operator. The recurrence gives the closed form $`H_2 = X^2 - 1`
({forward}`Polynomial.hermite_two`).
The parity theorem records $`H_n(-x) = (-1)^n H_n(x)` in any ring.

## References

* [Mathlib PR #42724](https://github.com/leanprover-community/mathlib4/pull/42724) (Kim Morrison),
  an adaptation of this file and of
  {module -checked}`TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction` for Mathlib.
-/

public section

namespace Polynomial

/-- Iterating the lowering identity: the {lean}`k`-th derivative of $`H_n` is the descending
factorial $`n (n-1) \cdots (n-k+1)` times $`H_{n-k}`. For $`k > n` the descending factorial is $`0`
and both sides vanish. -/
@[simp]
theorem iterate_derivative_hermite (n k : ℕ) :
    derivative^[k] (hermite n) = n.descFactorial k • hermite (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_smul, derivative_hermite, ← nsmul_eq_mul,
      smul_smul, Nat.descFactorial_succ, Nat.sub_sub, mul_comm]

/-- *The Hermite differential equation.* $`H_n'' - X\cdot H_n' + n\cdot H_n = 0`: the probabilists'
Hermite polynomial $`H_n` is an eigenvector of $`p \mapsto p'' - X\cdot p'` with eigenvalue $`-n`.
-/
theorem hermite_ode (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + n • hermite n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_hermite_add_one, derivative_mul, hermite_succ n, derivative_hermite]
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, derivative_add, derivative_natCast,
      derivative_one, add_zero, zero_mul, zero_add]
    ring

/-- The three-term recurrence {name}`hermite_add_two` evaluated at a point of any ring:
$`H_{n+2}(x) = x H_{n+1}(x) - (n+1) H_n(x)`. -/
theorem aeval_hermite_add_two {R : Type*} [Ring R] (x : R) (n : ℕ) :
    aeval x (hermite (n + 2)) =
      x * aeval x (hermite (n + 1)) - (n + 1) * aeval x (hermite n) := by
  rw [hermite_add_two]
  simp

/-- The second probabilists' Hermite polynomial is $`X^2 - 1`. -/
theorem hermite_two : hermite 2 = X ^ 2 - 1 := by
  rw [hermite_add_two 0, hermite_one, hermite_zero]
  simp [pow_two]

/-- The second probabilists' Hermite polynomial evaluated at a point of any ring:
$`H_2(x) = x^2 - 1`. -/
theorem aeval_hermite_two {R : Type*} [Ring R] (x : R) : aeval x (hermite 2) = x ^ 2 - 1 := by
  rw [hermite_two]
  simp

/-! ## Parity -/

/-- *Parity of the Hermite polynomials.* $`H_n(-x) = (-1)^n H_n(x)` in any ring. -/
@[simp]
theorem hermite_aeval_neg {R : Type*} [Ring R] (n : ℕ) (x : R) :
    aeval (-x) (hermite n) = (-1) ^ n * aeval x (hermite n) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- only monomials with `n + k` even survive, and on those `(-1) ^ k = (-1) ^ n`
  rcases Nat.even_or_odd (n + k) with h | h
  · rw [neg_pow, mul_smul_comm, neg_one_pow_congr (Nat.even_add.mp h).symm]
  · simp [coeff_hermite_of_odd_add h]

end Polynomial
