/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Data.Nat.Factorial.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Contiguous relations and the three-term recurrence of the Jacobi polynomials

For the Jacobi polynomials $`P_n^{(\alpha,\beta)}`, given by {name}`Polynomial.jacobi` applied to
$`\alpha`, $`\beta` and $`n` over a commutative $`\mathbb{Q}`-algebra, with arbitrary parameters
$`\alpha \beta`, this file proves the identities that relate neighbouring indices $`n` and
neighbouring parameters. The index $`n` bounds the degree of $`P_n^{(\alpha,\beta)}` but need not
equal it: for special parameters the leading coefficient vanishes. Each identity is stated with its
coefficients on the polynomial side, so that no division occurs. It is an identity between the
displayed weighted polynomials; it isolates an unweighted polynomial only when the coefficient in
front of that polynomial can be cancelled.

The two contiguous relations in $`\beta` are proved by induction on $`n`, comparing derivatives and
the values at $`1` ({name}`Polynomial.eq_of_derivative_eq_of_eval_eq`). The derivatives are computed
by {name}`Polynomial.derivative_jacobi`, which is proved in
{module}`TauCeti.RingTheory.Polynomial.Jacobi.Derivative`.

* {forward}`Polynomial.jacobi_succ_contiguous_right` and
  {forward}`Polynomial.jacobi_succ_contiguous_left` equate
  $`(2n + \alpha + \beta + 3) P_{n+1}^{(\alpha,\beta)}` with a combination of the polynomials of
  indices $`n + 1` and $`n` in which $`\beta`, respectively $`\alpha`, is raised by one.
* {forward}`Polynomial.C_mul_X_add_one_mul_jacobi_add_one_right` goes the other way in $`\beta`: it
  equates $`(2n + \alpha + \beta + 2) (X + 1) P_n^{(\alpha,\beta+1)}` with a combination of the
  polynomials of indices $`n + 1` and $`n` at the parameters $`(\alpha, \beta)`.
* {forward}`Polynomial.jacobi_succ_succ` keeps both parameters fixed and relates three consecutive
  indices.

The relations with $`\alpha` and $`\beta` exchanged follow by the reflection
{name}`Polynomial.jacobi_comp_neg_X`, as {forward}`Polynomial.jacobi_succ_contiguous_left` does from
{forward}`Polynomial.jacobi_succ_contiguous_right`.

The three-term recurrence holds for all parameters, whatever its leading coefficient
$`c = 2 (n + 2) (n + \alpha + \beta + 2) (2n + \alpha + \beta + 2)` is. How much it says about
$`P_{n+2}^{(\alpha,\beta)}` depends on $`c`. If $`c` is a unit of the base ring, the recurrence can
be solved for $`P_{n+2}^{(\alpha,\beta)}` by multiplying by the inverse of $`c`. If multiplication
by $`c` is only injective, that inverse is not available, but $`P_{n+2}^{(\alpha,\beta)}` is still
the unique polynomial satisfying the recurrence, by cancellation. If $`c` is a zero divisor, for
instance $`c = 0` for $`\alpha + \beta = -(n + 2)`, the recurrence is still a valid identity but no
longer determines $`P_{n+2}^{(\alpha,\beta)}`.

## Main results

* {forward}`Polynomial.jacobi_succ_contiguous_right`,
  {forward}`Polynomial.jacobi_succ_contiguous_left`: the contiguous relations equating
  $`(2n + \alpha + \beta + 3) P_{n+1}^{(\alpha,\beta)}` with a combination of the polynomials with
  $`\beta`, respectively $`\alpha`, raised by one (DLMF 18.9.5 and its reflection).
* {forward}`Polynomial.C_mul_X_add_one_mul_jacobi_add_one_right`: the contiguous relation equating
  $`(2n + \alpha + \beta + 2) (X + 1) P_n^{(\alpha,\beta+1)}` with a combination of
  $`P_{n+1}^{(\alpha,\beta)}` and $`P_n^{(\alpha,\beta)}` (DLMF 18.9.6).
* {forward}`Polynomial.jacobi_succ_succ`: the three-term recurrence (DLMF 18.9.1, 18.9.2).

## References

* DLMF, _NIST Digital Library of Mathematical Functions_, {url}`https://dlmf.nist.gov/18`: 18.9.1,
  18.9.2, 18.9.5, 18.9.6.
* G. Szegő, _Orthogonal Polynomials_, AMS Colloquium Publications 23, Chapter IV.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### Contiguous relations -/

/-- The two sides of {forward}`Polynomial.jacobi_succ_contiguous_right` have the same value at $`1`.
-/
private lemma eval_one_jacobi_succ_contiguous_right (α β : R) (n : ℕ) :
    eval 1 (C (2 * n + α + β + 3) * jacobi α β (n + 1)) =
      eval 1 (C (n + α + β + 2) * jacobi α (β + 1) (n + 1) +
        C (n + 1 + α) * jacobi α (β + 1) n) := by
  simp only [eval_mul, eval_add, eval_C, eval_one_jacobi, Algebra.smul_def, ← eval_eq_smeval,
    ascPochhammer_succ_eval, Nat.algebraMap_one_div_factorial_eq_mul (K := ℚ) (A := R) n]
  ring

/-- A contiguous relation of the Jacobi polynomials, raising {lean}`β` (DLMF 18.9.5):
$`(2n + \alpha + \beta + 3) P_{n+1}^{(\alpha,\beta)} = (n + \alpha + \beta + 2) P_{n+1}^{(\alpha,\beta+1)} + (n + 1 + \alpha) P_n^{(\alpha,\beta+1)}`.
-/
theorem jacobi_succ_contiguous_right (α β : R) (n : ℕ) :
    C (2 * n + α + β + 3) * jacobi α β (n + 1) =
      C (n + α + β + 2) * jacobi α (β + 1) (n + 1) + C (n + 1 + α) * jacobi α (β + 1) n := by
  have : HasUniqueDiv R := .of_module_rat R
  induction n generalizing α β with
  | zero =>
    refine eq_of_derivative_eq_of_eval_eq 1 ?_ (eval_one_jacobi_succ_contiguous_right α β 0)
    simp only [derivative_mul, derivative_add, derivative_C, derivative_one, derivative_jacobi,
      jacobi_zero, Algebra.smul_def]
    simp only [map_add, map_mul, map_ofNat, map_one, map_zero, Nat.cast_zero]
    ring
  | succ n ih =>
    refine eq_of_derivative_eq_of_eval_eq 1 ?_
      (eval_one_jacobi_succ_contiguous_right α β (n + 1))
    have ih' := ih (α + 1) (β + 1)
    simp only [derivative_mul, derivative_add, derivative_C, derivative_jacobi,
      Algebra.smul_def]
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add,
      Nat.cast_one] at ih' ⊢
    linear_combination (algebraMap ℚ R[X] (1 / 2) * (C α + C β + n + 3)) * ih'

/-- A contiguous relation of the Jacobi polynomials, raising {lean}`α` (the reflection of DLMF
18.9.5):
$`(2n + \alpha + \beta + 3) P_{n+1}^{(\alpha,\beta)} = (n + \alpha + \beta + 2) P_{n+1}^{(\alpha+1,\beta)} - (n + 1 + \beta) P_n^{(\alpha+1,\beta)}`.
It is {name}`Polynomial.jacobi_succ_contiguous_right` for the exchanged parameters, composed with
$`-X`: by {name}`Polynomial.jacobi_comp_neg_X` the two terms of index $`n + 1` acquire the sign
$`(-1)^{n + 1}` and the term of index {lean}`n` the opposite sign. -/
theorem jacobi_succ_contiguous_left (α β : R) (n : ℕ) :
    C (2 * n + α + β + 3) * jacobi α β (n + 1) =
      C (n + α + β + 2) * jacobi (α + 1) β (n + 1) - C (n + 1 + β) * jacobi (α + 1) β n := by
  have h := congrArg (fun p : R[X] => p.comp (-X)) (jacobi_succ_contiguous_right β α n)
  simp only [mul_comp, add_comp, C_comp, jacobi_comp_neg_X, pow_succ, smul_eq_C_mul] at h
  -- The common sign `(-1) ^ n` is `1` or `-1`, and cancels in either case.
  rcases neg_one_pow_eq_or R n with hs | hs <;>
    simp only [hs, map_add, map_mul, map_neg, map_natCast, map_ofNat, map_one] at h ⊢
  · linear_combination -h
  · linear_combination h

/-- The two sides of {forward}`Polynomial.C_mul_X_add_one_mul_jacobi_add_one_right` have the same
value at $`1`. -/
private lemma eval_one_C_mul_X_add_one_mul_jacobi_add_one_right (α β : R) (n : ℕ) :
    eval 1 (C (2 * n + α + β + 2) * (X + 1) * jacobi α (β + 1) n) =
      eval 1 (C (2 * ((n : R) + 1)) * jacobi α β (n + 1) + C (2 * (n + β + 1)) * jacobi α β n) := by
  simp only [eval_mul, eval_add, eval_C, eval_X, eval_one, eval_one_jacobi, Algebra.smul_def,
    ← eval_eq_smeval, ascPochhammer_succ_eval,
    Nat.algebraMap_one_div_factorial_eq_mul (K := ℚ) (A := R) n]
  ring

/-- A contiguous relation of the Jacobi polynomials, lowering {lean}`β` (DLMF 18.9.6):
$`(2n + \alpha + \beta + 2) (X + 1) P_n^{(\alpha,\beta+1)} = 2 (n + 1) P_{n+1}^{(\alpha,\beta)} + 2 (n + \beta + 1) P_n^{(\alpha,\beta)}`.
-/
theorem C_mul_X_add_one_mul_jacobi_add_one_right (α β : R) (n : ℕ) :
    C (2 * n + α + β + 2) * (X + 1) * jacobi α (β + 1) n =
      C (2 * ((n : R) + 1)) * jacobi α β (n + 1) + C (2 * (n + β + 1)) * jacobi α β n := by
  have : HasUniqueDiv R := .of_module_rat R
  have hH : (2 : R[X]) * algebraMap ℚ R[X] (1 / 2) = 1 := by
    rw [one_div]
    exact TauCeti.ofNat_mul_algebraMap_inv two_ne_zero
  induction n generalizing α β with
  | zero =>
    refine eq_of_derivative_eq_of_eval_eq 1 ?_
      (eval_one_C_mul_X_add_one_mul_jacobi_add_one_right α β 0)
    simp only [derivative_mul, derivative_add, derivative_C, derivative_X, derivative_one,
      derivative_jacobi, jacobi_zero, Algebra.smul_def]
    simp only [map_add, map_mul, map_ofNat, map_one, map_zero, Nat.cast_zero]
    linear_combination (-(C α + C β + 2)) * hH
  | succ n ih =>
    refine eq_of_derivative_eq_of_eval_eq 1 ?_
      (eval_one_C_mul_X_add_one_mul_jacobi_add_one_right α β (n + 1))
    have ih' := ih (α + 1) (β + 1)
    have hA := jacobi_succ_contiguous_left α (β + 1) n
    simp only [derivative_mul, derivative_add, derivative_C, derivative_X, derivative_one,
      derivative_jacobi, Algebra.smul_def]
    simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add,
      Nat.cast_one] at ih' hA ⊢
    linear_combination hA + (algebraMap ℚ R[X] (1 / 2) * (C α + C β + n + 3)) * ih' +
      (-(C α + C β + n + 3) * jacobi (α + 1) (β + 1) (n + 1) +
        ((n : R[X]) + C β + 2) * jacobi (α + 1) (β + 1) n) * hH

/-! ### The three-term recurrence -/

/-- The three-term recurrence of the Jacobi polynomials (DLMF 18.9.1, 18.9.2):
$`2 (n + 2) (n + \alpha + \beta + 2) (2n + \alpha + \beta + 2) P_{n+2}^{(\alpha,\beta)} = (2n + \alpha + \beta + 3) ((2n + \alpha + \beta + 4) (2n + \alpha + \beta + 2) X + \alpha^2 - \beta^2) P_{n+1}^{(\alpha,\beta)} - 2 (n + 1 + \alpha) (n + 1 + \beta) (2n + \alpha + \beta + 4) P_n^{(\alpha,\beta)}`.
As for the Laguerre polynomials in
{name (scope := "TauCeti.RingTheory.Polynomial.Laguerre.Recurrence")}`Polynomial.laguerre_succ_succ`,
the recurrence is a linear combination of contiguous relations in which the polynomials with a
shifted parameter cancel. -/
theorem jacobi_succ_succ (α β : R) (n : ℕ) :
    C (2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2)) * jacobi α β (n + 2) =
      C (2 * n + α + β + 3) *
          (C ((2 * n + α + β + 4) * (2 * n + α + β + 2)) * X + C (α ^ 2 - β ^ 2)) *
          jacobi α β (n + 1) -
        C (2 * (n + 1 + α) * (n + 1 + β) * (2 * n + α + β + 4)) * jacobi α β n := by
  have hA := jacobi_succ_contiguous_right α β n
  have hB₁ := C_mul_X_add_one_mul_jacobi_add_one_right α β (n + 1)
  have hB₀ := C_mul_X_add_one_mul_jacobi_add_one_right α β n
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_ofNat, map_one, Nat.cast_add,
    Nat.cast_one] at hA hB₁ hB₀ ⊢
  linear_combination
    (-(X + 1) * (2 * n + C α + C β + 4) * (2 * n + C α + C β + 2)) * hA -
      (n + C α + C β + 2) * (2 * n + C α + C β + 2) * hB₁ -
      (n + 1 + C α) * (2 * n + C α + C β + 4) * hB₀

end Polynomial
