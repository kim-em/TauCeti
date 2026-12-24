/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
import TauCeti.Combinatorics.Enumerative.Partition.DivisorSum
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithmic derivative of the Euler product

Write $`E = \prod_{k \ge 1} (1 - X^k)` for the Euler product, which is Mathlib's
{name}`PowerSeries.pentagonalSeries`, and $`\sigma(k)` for the sum of the divisors of $`k`. Over
every commutative ring, $`X E' = -E \cdot \sum_{k \ge 1} \sigma(k) X^k`. Coefficientwise, the
coefficients $`e_k` of $`E` satisfy $`k e_k = -\sum_{j=1}^k \sigma(j) e_{k-j}` for every $`k`.

The partition series $`\Pi = \sum p(n) X^n` is {lean}`Nat.Partition.partCountGenFun 1`. It satisfies
$`\Pi E = 1`, and the divisor-sum recurrence for all partitions gives
$`X \Pi' = \Pi \cdot \sum \sigma(k) X^k`. Applying the derivation $`\frac{d}{dX}` to $`\Pi E = 1`
gives $`\Pi' E + \Pi E' = 0`, and multiplying by $`X E` gives the identity for $`E`. The coefficient
form of the identity for $`\Pi` is the recurrence $`n p(n) = \sum_{k=1}^n \sigma(k) p(n - k)` for
the partition numbers, which is DLMF 27.14.7.

## Main results

* {forward}`Nat.Partition.X_mul_derivative_partCountGenFun_one`:
  $`X \Pi' = \Pi \cdot \sum \sigma(k) X^k` over every commutative semiring.
* {forward}`PowerSeries.X_mul_derivative_pentagonalSeries`: $`X E' = -E \cdot \sum \sigma(k) X^k`.
* {forward}`PowerSeries.natCast_mul_coeff_pentagonalSeries`:
  $`k e_k = -\sum_{j=1}^k \sigma(j) e_{k-j}`.

## References

* F. W. J. Olver, D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of
  Mathematical Functions*, Cambridge University Press, 2010, 27.14.7, p. 646 (the recurrence
  for the partition numbers).
-/

public section

open Finset PowerSeries

namespace Nat.Partition

/-- *The formal divisor-sum recurrence for all partitions.* Over every commutative semiring,
the partition series $`\Pi = \sum p(n) X^n` satisfies $`X \Pi' = \Pi \cdot \sum \sigma(k) X^k`. -/
theorem X_mul_derivative_partCountGenFun_one (R : Type*) [CommSemiring R] :
    X * d⁄dX (partCountGenFun (1 : R)) =
      partCountGenFun (1 : R) * PowerSeries.mk fun k => (ArithmeticFunction.sigma 1 k : R) := by
  have hP : partCountGenFun (1 : R) =
      PowerSeries.mk fun n => (#(restricted n fun _ => True) : R) := by
    ext n
    simp [restricted]
  rw [hP]
  simpa only [filter_true, ← ArithmeticFunction.sigma_one_apply] using
    X_mul_derivative_powerSeriesMk_card_restricted R fun _ => True

end Nat.Partition

namespace PowerSeries

/-- *The logarithmic derivative of the Euler product.* Over every commutative ring, the Euler
product $`E = \prod_{k \ge 1} (1 - X^k)` satisfies $`X E' = -E \cdot \sum_{k \ge 1} \sigma(k) X^k`.
-/
theorem X_mul_derivative_pentagonalSeries (R : Type*) [CommRing R] :
    X * d⁄dX (pentagonalSeries R) =
      -(pentagonalSeries R * PowerSeries.mk fun k => (ArithmeticFunction.sigma 1 k : R)) := by
  have hPE := Nat.Partition.partCountGenFun_one_mul_pentagonalSeries R
  have hP := Nat.Partition.X_mul_derivative_partCountGenFun_one R
  -- Differentiate `Π E = 1`: `Π E' + E Π' = 0`.
  have hD := X_mul_derivative_mul (Nat.Partition.partCountGenFun (1 : R)) (pentagonalSeries R)
  rw [hPE, derivative_one, mul_zero] at hD
  set E := pentagonalSeries R
  set S := PowerSeries.mk fun k => (ArithmeticFunction.sigma 1 k : R)
  linear_combination (-(X * d⁄dX E + E * S)) * hPE - E * hD - (E * E) * hP

/-- *The divisor-sum recurrence for the coefficients of the Euler product.* The coefficients $`e_k`
of $`E = \prod_{k \ge 1} (1 - X^k)` satisfy $`k e_k = -\sum_{j=1}^k \sigma(j) e_{k-j}` for every
{lean}`k` (both sides vanish at $`k = 0`). -/
theorem natCast_mul_coeff_pentagonalSeries (R : Type*) [CommRing R] (k : ℕ) :
    (k : R) * coeff k (pentagonalSeries R) =
      -∑ j ∈ Icc 1 k,
        (ArithmeticFunction.sigma 1 j : R) * coeff (k - j) (pentagonalSeries R) := by
  -- Index the convolution by the exponent `j` of the divisor-sum series; its `j = 0` term
  -- vanishes since `σ(0) = 0`.
  rw [← coeff_X_mul_derivative, X_mul_derivative_pentagonalSeries, map_neg,
    coeff_mul_mk_of_apply_zero]
  · exact congrArg Neg.neg (sum_congr rfl fun j _ => mul_comm _ _)
  · simp

end PowerSeries
