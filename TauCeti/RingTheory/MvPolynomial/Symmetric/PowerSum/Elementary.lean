/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.RingTheory.PowerSeries.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The elementary symmetric polynomials through the power sums

Newton's identities $`(n + 1) e_{n + 1} = \sum_{i + j = n} (-1)^j e_i p_{j + 1}` can be solved for
$`e_{n + 1}` once $`n + 1` is invertible. Over a commutative ring $`R` in which $`n!` is a unit this
expresses $`e_n` as a polynomial in the power sums, by the polynomials $`E_n` in the variables
$`X_r`, which stand for $`p_{r + 1}`, determined by $`E_0 = 1` and Newton's recursion
$`E_{n + 1} = (1 / (n + 1)) \sum_{i + j = n} (-1)^j E_i X_j`. Here $`1 / (n + 1)` is
{name}`Ring.inverse`, which is $`0` when $`n + 1` is not a unit of $`R`, so $`E_n` is defined over
every commutative ring but has its meaning only when $`n!` is a unit, for instance for every $`n`
over a $`\mathbb{Q}`-algebra. The polynomial $`E_n` is homogeneous of degree $`n` for the weight
$`X r \mapsto r + 1`. When $`n!` is a unit it does not depend on the coefficient ring, and it
specialises in every finite alphabet to Newton's expression of $`e_n` through the power sums. Over
$`\mathbb{Z}` no such polynomial exists for $`n = 2`: $`p_1^2 - p_2 = 2 e_2`.

## Main definitions

* {forward}`TauCeti.esymmPsumPoly` $`R` $`n`: the polynomial $`E_n` expressing $`e_n` through the
  power sums when $`n!` is a unit of $`R`.

## Main results

* {forward}`TauCeti.mul_esymm_succ_eq_sum`: *Newton's identities* in the form
  $`(n + 1) e_{n + 1} = \sum_{i + j = n} (-1)^j e_i p_{j + 1}`.
* {forward}`TauCeti.X_mul_derivative_mk_esymm`: the same identities as the logarithmic derivative
  $`t E'(t) = E(t) \sum_{k \ge 1} (-1)^{k-1} p_k t^k` of the generating function
  $`E(t) = \sum_n e_n t^n`.
* {forward}`TauCeti.X_mul_derivative_mk_neg_one_pow_mul_esymm`: the signed version
  $`t E'(t) = -E(t) \sum_{k \ge 1} p_k t^k` for $`E(t) = \sum_n (-1)^n e_n t^n`.
* {forward}`TauCeti.esymmPsumPoly_succ`: Newton's recursion for $`E_n`.
* {forward}`TauCeti.mul_esymmPsumPoly_succ`: when $`n + 1` is a unit of $`R`, Newton's recursion
  with the denominator cleared, $`(n + 1) E_{n + 1} = \sum_{i + j = n} (-1)^j E_i X_j`.
* {forward}`TauCeti.aeval_psum_esymmPsumPoly`: in a finite alphabet, when $`n!` is a unit of $`R`,
  $`E_n` evaluated at the power sums is the elementary symmetric polynomial $`e_n`.
* {forward}`TauCeti.map_esymmPsumPoly`: $`E_n` is natural in ring homomorphisms out of a ring in
  which $`n!` is a unit.
* {forward}`TauCeti.isWeightedHomogeneous_esymmPsumPoly`: $`E_n` has weighted degree $`n`
  for the weight $`X r \mapsto r + 1`.
* {forward}`TauCeti.lt_of_mem_vars_esymmPsumPoly`: $`E_n` involves only $`X 0, \ldots, X (n - 1)`.
* {forward}`TauCeti.two_mul_esymmPsumPoly_two`: when $`2` is a unit of $`R`, $`2 E_2 = X_0^2 - X_1`,
  representing $`2 e_2 = p_1^2 - p_2`.
* {forward}`TauCeti.six_mul_esymmPsumPoly_three`: when $`2` and $`3` are units of $`R`,
  $`6 E_3 = X_0^3 - 3 X_0 X_1 + 2 X_2`, representing $`6 e_3 = p_1^3 - 3 p_1 p_2 + 2 p_3`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2: Newton's identities (2.11′) and the expression of $`e_n` through the power sums
  (2.14′).
-/

public section

namespace TauCeti

open MvPolynomial Finset

/-- *Newton's identities* in a finite alphabet, indexed by the antidiagonal of {lean}`n`:
$`(n + 1) e_{n + 1} = \sum_{i + j = n} (-1)^j e_i p_{j + 1}`. This is
{name}`MvPolynomial.mul_esymm_eq_sum` with the term $`i = n + 1` removed and the signs collected. -/
theorem mul_esymm_succ_eq_sum (σ : Type*) [Fintype σ] (R : Type*) [CommRing R] (n : ℕ) :
    ((n : MvPolynomial σ R) + 1) * esymm σ R (n + 1) =
      ∑ x ∈ antidiagonal n, (-1) ^ x.2 * esymm σ R x.1 * psum σ R (x.2 + 1) := by
  have h := MvPolynomial.mul_esymm_eq_sum σ R (n + 1)
  rw [sum_filter, Nat.sum_antidiagonal_succ', mul_add, mul_sum] at h
  simp only [lt_irrefl, ↓reduceIte, mul_zero, zero_add, Nat.cast_add, Nat.cast_one] at h
  rw [h]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_antidiagonal] at hx
  subst hx
  have hlt : x.1 < x.1 + x.2 + 1 := by omega
  have hexp : x.1 + x.2 + 1 + 1 + x.1 = x.2 + 2 * (x.1 + 1) := by ring
  simp only [hlt, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, hexp, pow_add, pow_mul]
  simp

open PowerSeries in
/-- *The logarithmic derivative of the generating function of the elementary symmetric polynomials*:
$`t E'(t) = E(t) \sum_{k \ge 1} (-1)^{k-1} p_k t^k`, where
$`E(t) = \sum_n e_n t^n = \prod_i (1 + x_i t)` and $`p_k` is the $`k`-th power sum. Comparing
coefficients gives back Newton's identities {name}`TauCeti.mul_esymm_succ_eq_sum`. -/
theorem X_mul_derivative_mk_esymm (σ : Type*) [Fintype σ] (R : Type*) [CommRing R] :
    PowerSeries.X * d⁄dX (mk fun n => esymm σ R n) =
      (mk fun n => esymm σ R n) * mk fun n => if n = 0 then 0 else (-1) ^ (n + 1) * psum σ R n := by
  refine PowerSeries.ext fun k => ?_
  rcases k with _ | k
  · simp [coeff_X_mul_derivative]
  rw [coeff_X_mul_derivative, coeff_mk, PowerSeries.coeff_mul, Nat.sum_antidiagonal_succ',
    Nat.cast_succ, mul_esymm_succ_eq_sum]
  simp only [coeff_mk, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_zero,
    zero_add]
  refine sum_congr rfl fun x _ => ?_
  ring

open PowerSeries in
/-- *The logarithmic derivative of the signed generating function of the elementary symmetric
polynomials*: $`t E'(t) = -E(t) P(t)`, where $`E(t) = \sum_n (-1)^n e_n t^n = \prod_i (1 - x_i t)`
and $`P(t) = \sum_{k \ge 1} p_k t^k` is the generating function of the power sums. This is
{name}`TauCeti.X_mul_derivative_mk_esymm` at $`-t`. -/
theorem X_mul_derivative_mk_neg_one_pow_mul_esymm (σ : Type*) [Fintype σ] (R : Type*)
    [CommRing R] :
    PowerSeries.X * d⁄dX (mk fun n => (-1) ^ n * esymm σ R n) =
      -((mk fun n => (-1) ^ n * esymm σ R n) * mk fun n => if n = 0 then 0 else psum σ R n) := by
  have h := congrArg (rescale (-1 : MvPolynomial σ R)) (X_mul_derivative_mk_esymm σ R)
  rw [rescale_X_mul_derivative, map_mul, rescale_mk, rescale_mk] at h
  rw [h, ← mul_neg]
  congr 1
  ext n
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, pow_succ, ← mul_assoc, ← pow_add]

section

variable (R : Type*) [CommRing R]

/-- The polynomial $`E_n` in the variables $`X_r`, standing for the power sums $`p_{r + 1}`, which
expresses the elementary symmetric function $`e_n` when $`n!` is a unit of {lean}`R`, for instance
over a $`\mathbb{Q}`-algebra: $`E_0 = 1` and
$`E_{n + 1} = (1 / (n + 1)) \sum_{i + j = n} (-1)^j E_i X_j`, Newton's recursion. The inverse is
{name}`Ring.inverse`, which is $`0` at a non-unit. -/
noncomputable def esymmPsumPoly : ℕ → MvPolynomial ℕ R
  | 0 => 1
  | n + 1 => Ring.inverse ((n + 1 : ℕ) : R) •
      ∑ x ∈ (antidiagonal n).attach, (-1) ^ x.val.2 * esymmPsumPoly x.val.1 * X x.val.2
decreasing_by
  have := Nat.antidiagonal.fst_lt x.property
  omega

@[simp]
theorem esymmPsumPoly_zero : esymmPsumPoly R 0 = 1 := by
  rw [esymmPsumPoly]

/-- *Newton's recursion* for {name}`TauCeti.esymmPsumPoly`. -/
theorem esymmPsumPoly_succ (n : ℕ) :
    esymmPsumPoly R (n + 1) = Ring.inverse ((n + 1 : ℕ) : R) •
      ∑ x ∈ antidiagonal n, (-1) ^ x.2 * esymmPsumPoly R x.1 * X x.2 := by
  rw [esymmPsumPoly]
  congr 1
  exact sum_attach (antidiagonal n) fun x => (-1) ^ x.2 * esymmPsumPoly R x.1 * X x.2

variable {R} in
/-- Newton's recursion for {name}`TauCeti.esymmPsumPoly` with the denominator cleared, when $`n + 1`
is a unit: $`(n + 1) E_{n + 1} = \sum_{i + j = n} (-1)^j E_i X_j`. -/
theorem mul_esymmPsumPoly_succ {n : ℕ} (hn : IsUnit ((n + 1 : ℕ) : R)) :
    (n + 1 : MvPolynomial ℕ R) * esymmPsumPoly R (n + 1) =
      ∑ x ∈ antidiagonal n, (-1) ^ x.2 * esymmPsumPoly R x.1 * X x.2 := by
  have hC : (n + 1 : MvPolynomial ℕ R) * C (Ring.inverse ((n + 1 : ℕ) : R)) = 1 := by
    simpa using congrArg (C (σ := ℕ)) (Ring.mul_inverse_cancel _ hn)
  rw [esymmPsumPoly_succ, smul_eq_C_mul, ← mul_assoc, hC, one_mul]

@[simp]
theorem esymmPsumPoly_one : esymmPsumPoly R 1 = X 0 := by
  simp [esymmPsumPoly_succ]

variable {R} in
/-- $`2 E_2 = X_0^2 - X_1` when $`2` is a unit, representing $`2 e_2 = p_1^2 - p_2` under
$`X r \mapsto p_{r + 1}`. -/
theorem two_mul_esymmPsumPoly_two (h2 : IsUnit (2 : R)) :
    2 * esymmPsumPoly R 2 = X 0 ^ 2 - X 1 := by
  have h := mul_esymmPsumPoly_succ (R := R) (n := 1) (by simpa using h2)
  norm_num [Nat.antidiagonal_succ] at h
  linear_combination h

variable {R} in
/-- $`6 E_3 = X_0^3 - 3 X_0 X_1 + 2 X_2` when $`2` and $`3` are units, representing
$`6 e_3 = p_1^3 - 3 p_1 p_2 + 2 p_3` under $`X r \mapsto p_{r + 1}`. -/
theorem six_mul_esymmPsumPoly_three (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    6 * esymmPsumPoly R 3 = X 0 ^ 3 - 3 * X 0 * X 1 + 2 * X 2 := by
  have h := mul_esymmPsumPoly_succ (R := R) (n := 2) (by simpa using h3)
  norm_num [Nat.antidiagonal_succ] at h
  linear_combination 2 * h + X 0 * two_mul_esymmPsumPoly_two h2

variable {R} in
/-- In a finite alphabet, $`E_n` evaluated at the power sums $`p_1, p_2, \ldots` is the elementary
symmetric polynomial $`e_n`, when $`n!` is a unit. -/
theorem aeval_psum_esymmPsumPoly (σ : Type*) [Fintype σ] {n : ℕ}
    (hn : IsUnit (n.factorial : R)) :
    aeval (fun r => psum σ R (r + 1)) (esymmPsumPoly R n) = esymm σ R n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain _ | n := n
    · simp
    have hn1 := hn.natCast_of_natCast_factorial n.succ_pos le_rfl
    have hu : IsUnit ((n : MvPolynomial σ R) + 1) := by
      simpa using hn1.map (algebraMap R (MvPolynomial σ R))
    refine hu.mul_left_cancel ?_
    have h := congrArg (aeval fun r => psum σ R (r + 1)) (mul_esymmPsumPoly_succ hn1)
    rw [map_mul, map_add, map_natCast, map_one, map_sum] at h
    rw [h, mul_esymm_succ_eq_sum]
    refine sum_congr rfl fun x hx => ?_
    have hx' := Nat.antidiagonal.fst_lt hx
    rw [map_mul, map_mul, map_pow, map_neg, map_one, aeval_X,
      ih x.1 hx' (hn.natCast_factorial_of_le hx'.le)]

variable {R} in
/-- *$`E_n` does not depend on the coefficient ring*: it is natural in ring homomorphisms out of
a ring in which $`n!` is a unit. -/
@[simp]
theorem map_esymmPsumPoly {S : Type*} [CommRing S] (f : R →+* S) {n : ℕ}
    (hn : IsUnit (n.factorial : R)) :
    map f (esymmPsumPoly R n) = esymmPsumPoly S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain _ | n := n
    · simp
    rw [esymmPsumPoly_succ, esymmPsumPoly_succ, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C,
      (hn.natCast_of_natCast_factorial n.succ_pos le_rfl).map_ringInverse f, map_natCast, map_sum]
    congr 1
    refine sum_congr rfl fun x hx => ?_
    have hx' := Nat.antidiagonal.fst_lt hx
    rw [map_mul, map_mul, map_pow, map_neg, map_one, map_X,
      ih x.1 hx' (hn.natCast_factorial_of_le hx'.le)]

/-- $`E_n` is homogeneous of degree {lean}`n` for the weight $`X r \mapsto r + 1`. -/
theorem isWeightedHomogeneous_esymmPsumPoly (n : ℕ) :
    IsWeightedHomogeneous (· + 1) (esymmPsumPoly R n) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain _ | n := n
    · simpa using isWeightedHomogeneous_one R (· + 1)
    rw [esymmPsumPoly_succ, smul_eq_C_mul]
    refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_) _
    have hx' := mem_antidiagonal.mp hx
    have h := (((isWeightedHomogeneous_one R (· + 1)).neg.pow x.2).mul
      (ih x.1 (Nat.antidiagonal.fst_lt hx))).mul (isWeightedHomogeneous_X R (· + 1) x.2)
    convert h using 1
    simp only [smul_zero, zero_add]
    omega

variable {R} in
/-- Only the variables $`X 0, \ldots, X (n - 1)`, standing for $`p_1, \ldots, p_n`, occur in $`E_n`.
-/
theorem lt_of_mem_vars_esymmPsumPoly {n r : ℕ} (hr : r ∈ (esymmPsumPoly R n).vars) : r < n := by
  obtain ⟨d, hd, hrd⟩ := (mem_vars_iff_mem_support r).mp hr
  rw [← isWeightedHomogeneous_esymmPsumPoly R n (mem_support_iff.mp hd)]
  exact Finsupp.le_weight_of_ne_zero' (M := ℕ) (· + 1) (Finsupp.mem_support_iff.mp hrd)

end

end TauCeti
