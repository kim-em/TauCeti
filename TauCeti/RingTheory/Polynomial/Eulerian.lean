/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# Eulerian polynomials

The shifted Eulerian polynomials $`P_m(X; c)` $`=`
{forward_lean}`TauCeti.shiftedEulerianPolynomial c m` over any commutative ring $`R` satisfy
$`P_0(X; c) = 1`, $`P_{m+1}(X; c) = (c(1 - X) + (m + 1) X) P_m + X(1 - X) P_m'`, $`P_m(0; c) = c^m`,
$`P_m(1; c) = m!`, and give the rational numerators of nonpositive-integer Lerch transcendents
$`\Phi(z, -m, c) = P_m(z; c) / (1 - z)^{m+1}`.

The Eulerian polynomials {forward_lean}`Aᵣ = TauCeti.eulerianPolynomial r` are the specialization
{forward_lean (ns := TauCeti)}`shiftedEulerianPolynomial (1 : ℤ) r`, with $`A_0 = A_1 = 1`,
$`A_2 = 1 + X`, differential recurrence $`A_{r+1} = (1 + rX) A_r + X(1 - X) A_r'`, and normalization
$`A_r(1) = r!`. They are the reduced polynomial factors in the rational expression
$`\operatorname{Li}_{-r}(z) = z A_r(z) / (1 - z)^{r+1}` for nonpositive polylogarithms.

## References

* Joseph Oesterlé, _Polylogarithmes_, Séminaire Bourbaki, exposé 762,
  Astérisque 216 (1993), §1.1, (2)–(3), p. 50, for the Euler differential recursion
  from which the polynomial recurrence follows.
* J. C. Lagarias and W.-C. W. Li, _The Lerch zeta function III. Polylogarithms and special values_,
  arXiv:1506.06161, §5, Theorem 5.1, for the shifted Eulerian polynomials $`P_m(X; c)`.
-/

public section

open Polynomial

namespace TauCeti

/-- Shifted Eulerian numerator polynomial $`P_m(X; c)` over a commutative ring {lean}`R`, induced by
the shifted Euler operator $`X \partial_X + c` on $`(1 - X)^{-1}`. At $`c = 1` this specializes to
{forward_lean}`TauCeti.eulerianPolynomial m`. -/
noncomputable def shiftedEulerianPolynomial {R : Type*} [CommRing R] (c : R) : ℕ → R[X]
  | 0 => 1
  | m + 1 => (C c * (1 - X) + C (m + 1 : R) * X) * shiftedEulerianPolynomial c m +
      X * (1 - X) * (shiftedEulerianPolynomial c m).derivative

/-- Base case {lean}`shiftedEulerianPolynomial c 0 = 1`. -/
@[simp]
theorem shiftedEulerianPolynomial_zero {R : Type*} [CommRing R] (c : R) :
    shiftedEulerianPolynomial c 0 = 1 := by rfl

/-- Differential recurrence for {lean}`shiftedEulerianPolynomial c (m + 1)` induced by
$`X \partial_X + c`.
-/
theorem shiftedEulerianPolynomial_succ {R : Type*} [CommRing R] (c : R) (m : ℕ) :
    shiftedEulerianPolynomial c (m + 1) =
      (C c * (1 - X) + C (m + 1 : R) * X) * shiftedEulerianPolynomial c m +
        X * (1 - X) * (shiftedEulerianPolynomial c m).derivative := by rfl

/-- First shifted Eulerian polynomial {lean}`shiftedEulerianPolynomial c 1` $`= c(1 - X) + X`. -/
@[simp]
theorem shiftedEulerianPolynomial_one {R : Type*} [CommRing R] (c : R) :
    shiftedEulerianPolynomial c 1 = C c * (1 - X) + X := by
  simp [shiftedEulerianPolynomial_succ]

/-- Evaluating {lean}`shiftedEulerianPolynomial c m` at $`0` gives $`c^m`. -/
@[simp]
theorem shiftedEulerianPolynomial_eval_zero {R : Type*} [CommRing R] (c : R) (m : ℕ) :
    (shiftedEulerianPolynomial c m).eval 0 = c ^ m := by
  induction m with
  | zero => simp
  | succ m ih => simp [shiftedEulerianPolynomial_succ, ih, pow_succ']

/-- Evaluating {lean}`shiftedEulerianPolynomial c m` at $`1` gives $`m!` independently of the shift
{lean}`c`.
-/
@[simp]
theorem shiftedEulerianPolynomial_eval_one {R : Type*} [CommRing R] (c : R) (m : ℕ) :
    (shiftedEulerianPolynomial c m).eval 1 = (m.factorial : R) := by
  induction m with
  | zero => simp
  | succ m ih => simp [shiftedEulerianPolynomial_succ, ih, Nat.factorial_succ]

/-- Ring-homomorphism naturality of {name}`shiftedEulerianPolynomial`: mapping coefficients along
{lean}`f : R →+* S` sends {lean}`shiftedEulerianPolynomial c m` to
{lean}`shiftedEulerianPolynomial (f c) m`. -/
@[simp]
theorem _root_.RingHom.map_shiftedEulerianPolynomial {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (c : R) (m : ℕ) :
    (shiftedEulerianPolynomial c m).map f = shiftedEulerianPolynomial (f c) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp [shiftedEulerianPolynomial_succ, ← Polynomial.derivative_map, ih]

/-- The Eulerian polynomial {forward_lean}`Aᵣ = eulerianPolynomial r`, defined as the $`c = 1`
specialization {lean}`shiftedEulerianPolynomial (1 : ℤ) r` with $`A_0 = 1`. It is the reduced factor
after factoring out $`z` in $`\operatorname{Li}_{-r}(z) = z A_r(z) / (1 - z)^{r+1}`. -/
noncomputable def eulerianPolynomial (r : ℕ) : ℤ[X] :=
  shiftedEulerianPolynomial (1 : ℤ) r

/-- The zeroth Eulerian polynomial is 1. -/
@[simp] theorem eulerianPolynomial_zero : eulerianPolynomial 0 = 1 := by
  simpa only [eulerianPolynomial] using shiftedEulerianPolynomial_zero (1 : ℤ)

/-- The Eulerian polynomial recurrence induced by Euler differentiation. -/
theorem eulerianPolynomial_succ (r : ℕ) :
    eulerianPolynomial (r + 1) = (1 + C (r : ℤ) * X) * eulerianPolynomial r +
      X * (1 - X) * (eulerianPolynomial r).derivative := by
  rw [eulerianPolynomial, shiftedEulerianPolynomial_succ]
  simp only [eulerianPolynomial, map_one, one_mul, map_add, map_natCast]
  ring

/-- The first Eulerian polynomial is also 1. -/
@[simp] theorem eulerianPolynomial_one : eulerianPolynomial 1 = 1 := by
  simp [eulerianPolynomial]

/-- The second Eulerian polynomial is $`1 + X`. -/
@[simp] theorem eulerianPolynomial_two : eulerianPolynomial 2 = 1 + X := by
  simp [eulerianPolynomial_succ]

/-- Evaluating {lean}`eulerianPolynomial r` at $`0` gives $`1`. -/
@[simp] theorem eulerianPolynomial_eval_zero (r : ℕ) :
    (eulerianPolynomial r).eval 0 = 1 := by
  simp [eulerianPolynomial]

/-- Evaluating {lean}`eulerianPolynomial r` at $`1` gives $`r!`. -/
@[simp] theorem eulerianPolynomial_eval_one (r : ℕ) :
    (eulerianPolynomial r).eval 1 = (r.factorial : ℤ) := by
  simpa only [eulerianPolynomial] using shiftedEulerianPolynomial_eval_one (1 : ℤ) r

/-- No Eulerian polynomial vanishes at 1. -/
theorem eulerianPolynomial_eval_one_ne_zero (r : ℕ) :
    (eulerianPolynomial r).eval 1 ≠ 0 := by
  rw [eulerianPolynomial_eval_one]
  exact_mod_cast Nat.factorial_ne_zero r

/-- At shift $`c = 1` in any commutative ring {lean}`R`, {lean}`shiftedEulerianPolynomial (1 : R) m`
is the image of {lean}`TauCeti.eulerianPolynomial m` under {lean}`Int.castRingHom R`. -/
theorem shiftedEulerianPolynomial_one_left {R : Type*} [CommRing R] (m : ℕ) :
    shiftedEulerianPolynomial (1 : R) m = (eulerianPolynomial m).map (Int.castRingHom R) := by
  rw [eulerianPolynomial, RingHom.map_shiftedEulerianPolynomial, map_one]

/-- Evaluating {lean}`shiftedEulerianPolynomial (1 : R) m` at $`z : R` coincides with
{lean}`aeval z (eulerianPolynomial m)`. -/
theorem shiftedEulerianPolynomial_one_left_eval_eq_aeval {R : Type*} [CommRing R] (m : ℕ) (z : R) :
    (shiftedEulerianPolynomial (1 : R) m).eval z = aeval z (eulerianPolynomial m) := by
  have hmap : Int.castRingHom R = algebraMap ℤ R := Subsingleton.elim _ _
  rw [shiftedEulerianPolynomial_one_left, Polynomial.eval_map, Polynomial.aeval_def, hmap]

end TauCeti
