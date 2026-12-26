/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.NoncommSymmetricFunction.Grading
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.Ring.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# The noncommutative elementary symmetric functions

Over a commutative ring $`R`, the noncommutative elementary symmetric functions $`E_n` in the ring
$`\operatorname{NSym}` of noncommutative symmetric functions are defined by $`E(-t) = H(t)^{-1}`,
where $`H(t) = \sum_n H_n t^n` and $`E(t) = \sum_n E_n t^n` are power series with coefficients in
$`\operatorname{NSym}`. Since $`H(t)` has constant coefficient $`1` it is invertible, and its
inverse is two-sided although $`\operatorname{NSym}` is not commutative. Comparing coefficients
gives the two relations

* $`\sum_{i + j = n} (-1)^i E_i H_j = 0` for $`n \ge 1`, which determine the $`E_n` recursively from
  $`E_0 = 1`, and
* $`\sum_{i + j = n} H_i (-1)^j E_j = 0` for $`n \ge 1`, the same relation with the factors in the
  other order.

The elementary functions are the values of the antipode on the complete homogeneous functions,
$`S(H_n) = (-1)^n E_n` ({module -checked}`TauCeti.RingTheory.NoncommSymmetricFunction.HopfAlgebra`),
and they map to the elementary symmetric functions $`e_n` under the projection onto the commutative
symmetric functions
({module -checked}`TauCeti.RingTheory.NoncommSymmetricFunction.SymmetricFunction`).

## Main definitions

* {forward}`TauCeti.NoncommSymmetricFunction.esymm` applied to $`R` and $`n`: the noncommutative
  elementary symmetric function $`E_n`.

## Main results

* {forward}`TauCeti.NoncommSymmetricFunction.coeff_invOfUnit_mk_hsymm`: $`E(-t) = H(t)^{-1}`,
  coefficientwise.
* {forward}`TauCeti.NoncommSymmetricFunction.sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm`:
  $`\sum_{i + j = n} (-1)^i E_i H_j = \delta_{n_0}`.
* {forward}`TauCeti.NoncommSymmetricFunction.sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm`:
  $`\sum_{i + j = n} H_i (-1)^j E_j = \delta_{n_0}`.
* {forward}`TauCeti.NoncommSymmetricFunction.esymm_eq_neg_sum`: the recursion expressing $`E_n`
  through the $`E_i` with $`i < n`.
* {forward}`TauCeti.NoncommSymmetricFunction.esymm_mem_homogeneousSubmodule`: $`E_n` lies in degree
  $`n`.
* {forward}`TauCeti.NoncommSymmetricFunction.esymm_two`: $`E_2 = H_1 H_1 - H_2`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  _Noncommutative symmetric functions_, Adv. Math. 112 (1995), 218–348, Definition 3.1.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, arXiv:1409.8356, §5.4.
-/

public section

open Finset PowerSeries

namespace TauCeti

namespace NoncommSymmetricFunction

variable (R : Type*) [CommRing R]

/-- The *noncommutative elementary symmetric function* $`E_n`, defined by $`E(-t) = H(t)^{-1}`: the
coefficient of $`t^n` in the inverse of the power series $`H(t) = \sum_n H_n t^n` is $`(-1)^n E_n`.
The $`E_n` are characterized by $`E_0 = 1` and $`\sum_{i + j = n} (-1)^i E_i H_j = 0` for $`n \ge 1`
({forward}`TauCeti.NoncommSymmetricFunction.sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm`). -/
noncomputable def esymm (n : ℕ) : NoncommSymmetricFunction R :=
  (-1) ^ n * coeff n (invOfUnit (mk (hsymm R)) 1)

/-- *$`E(-t) = H(t)^{-1}`*: the coefficient of $`t^n` in the inverse of $`H(t) = \sum_n H_n t^n` is
$`(-1)^n E_n`. -/
theorem coeff_invOfUnit_mk_hsymm (n : ℕ) :
    coeff n (invOfUnit (mk (hsymm R)) 1) = (-1) ^ n * esymm R n := by
  rw [esymm, neg_one_pow_mul_neg_one_pow_mul]

private theorem constantCoeff_mk_hsymm :
    constantCoeff (mk (hsymm R)) = ((1 : (NoncommSymmetricFunction R)ˣ) : _) := by
  simp [← coeff_zero_eq_constantCoeff_apply]

/-- *The defining relation of the $`E_n`*: $`\sum_{i + j = n} (-1)^i E_i H_j` is $`1` for $`n = 0`
and $`0` otherwise. This is the coefficient of $`t^n` in $`E(-t) H(t) = 1`. -/
theorem sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm (n : ℕ) :
    ∑ p ∈ antidiagonal n, (-1) ^ p.1 * esymm R p.1 * hsymm R p.2 = if n = 0 then 1 else 0 := by
  have h := congrArg (coeff n) (invOfUnit_mul _ _ (constantCoeff_mk_hsymm R))
  rw [coeff_mul, coeff_one] at h
  simpa only [coeff_invOfUnit_mk_hsymm, coeff_mk] using h

/-- *The relation $`H(t) E(-t) = 1`*: $`\sum_{i + j = n} H_i (-1)^j E_j` is $`1` for $`n = 0` and
$`0` otherwise. Although $`\operatorname{NSym}` is not commutative, the inverse of $`H(t)` is
two-sided, so this holds with the factors in this order too. -/
theorem sum_antidiagonal_hsymm_mul_neg_one_pow_mul_esymm (n : ℕ) :
    ∑ p ∈ antidiagonal n, hsymm R p.1 * ((-1) ^ p.2 * esymm R p.2) =
      if n = 0 then 1 else 0 := by
  have h := congrArg (coeff n) (mul_invOfUnit _ _ (constantCoeff_mk_hsymm R))
  rw [coeff_mul, coeff_one] at h
  simpa only [coeff_invOfUnit_mk_hsymm, coeff_mk] using h

/-- $`E_0 = 1`. -/
@[simp]
theorem esymm_zero : esymm R 0 = 1 := by
  simpa using sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm R 0

/-- *The recursion for the $`E_n`*: for $`n \ge 1`,
$`E_n = -\sum_{i < n} (-1)^{n + i} E_i H_{n - i}`. -/
theorem esymm_eq_neg_sum {n : ℕ} (hn : n ≠ 0) :
    esymm R n = -∑ i ∈ range n, (-1) ^ (n + i) * esymm R i * hsymm R (n - i) := by
  have h := sum_antidiagonal_neg_one_pow_mul_esymm_mul_hsymm R n
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (-1) ^ i * esymm R i * hsymm R j),
    sum_range_succ, Nat.sub_self, hsymm_zero, mul_one, ite_eq_right hn, add_eq_zero_iff_eq_neg] at h
  rw [← neg_one_pow_mul_neg_one_pow_mul n (esymm R n), neg_eq_iff_eq_neg.mp h.symm, mul_neg,
    mul_sum]
  simp only [← mul_assoc, ← pow_add]

/-- $`E_1 = H_1`. -/
@[simp]
theorem esymm_one : esymm R 1 = hsymm R 1 := by
  simp [esymm_eq_neg_sum R one_ne_zero]

/-- $`E_2 = H_1 H_1 - H_2`. -/
theorem esymm_two : esymm R 2 = hsymm R 1 * hsymm R 1 - hsymm R 2 := by
  rw [esymm_eq_neg_sum R two_ne_zero]
  simp only [sum_range_succ, range_one, sum_singleton, pow_succ, pow_zero, mul_neg, mul_one,
    neg_neg, esymm_zero, tsub_zero, one_mul, Nat.reduceAdd, esymm_one, neg_mul,
    Nat.add_one_sub_one, neg_add_rev]
  abel

/-- *$`E_n` lies in degree {lean}`n`.* -/
@[simp]
theorem esymm_mem_homogeneousSubmodule (n : ℕ) : esymm R n ∈ homogeneousSubmodule R n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | hn := eq_or_ne n 0
    · simpa using SetLike.GradedOne.one_mem (A := homogeneousSubmodule R)
    rw [esymm_eq_neg_sum R hn]
    refine neg_mem (sum_mem fun i hi => ?_)
    have hi : i < n := mem_range.mp hi
    have hE : (-1) ^ (n + i) * esymm R i ∈ homogeneousSubmodule R i :=
      neg_one_pow_smul_mem (R := NoncommSymmetricFunction R) (ih i hi) (n + i)
    have h := SetLike.GradedMul.mul_mem hE (hsymm_mem_homogeneousSubmodule R (n - i))
    rwa [Nat.add_sub_cancel' hi.le] at h

end NoncommSymmetricFunction

end TauCeti
