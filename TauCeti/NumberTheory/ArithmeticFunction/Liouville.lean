/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import TauCeti.NumberTheory.ArithmeticFunction.DilateSq
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Data.Nat.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# The Liouville function, the squares and the Möbius function

Write $`\lambda` for the Liouville function, $`1_\square = \zeta_\square` for the indicator of the
positive squares and $`\mu_\square` for the dilation of the Möbius function by squares
({name}`ArithmeticFunction.dilateSq`). This file proves the three convolution identities

* $`\lambda * \zeta = 1_\square`, that is $`\sum_{d \mid n} \lambda(d) = 1` if $`n \ge 1` is a
  square and $`0` otherwise;
* $`\lambda = \mu * 1_\square`, that is $`\lambda(n) = \sum_{d^2 \mid n} \mu(n / d^2)`;
* $`\mu = \lambda * \mu_\square`, that is $`\mu(n) = \sum_{d^2 \mid n} \mu(d) \lambda(n / d^2)`.

The first holds because both sides are multiplicative and at $`p^a` the left side is
$`\sum_{j \le a} (-1)^j`, which is $`1` for even $`a` and $`0` for odd $`a`. The other two follow
from it, from $`\mu \cdot \zeta = 1` and from its dilation $`1_\square * \mu_\square = 1`.

The first and second identities, with the proof of the first through the factorization of $`n` and
the reindexing of the square divisors, are adapted from
[PrimeNumberTheoremAnd/Consequences.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/2e6b7fe/PrimeNumberTheoremAnd/Consequences.lean)
({forward (full := ArithmeticFunction.sum_divisors_liouville)}`sum_divisors_liouville`, the source's
lemma expressing $`\lambda` as a sum of $`\mu` over the square divisors) in the
PrimeNumberTheoremAnd project (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, revision
[2e6b7fe](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/commit/2e6b7fe)).

## Main declarations

* {forward}`ArithmeticFunction.sum_divisors_liouville`,
  {forward}`ArithmeticFunction.liouville_mul_coe_zeta`: $`\lambda * \zeta = 1_\square`.
* {forward}`ArithmeticFunction.liouville_eq_moebius_mul_dilateSq`,
  {forward}`ArithmeticFunction.liouville_apply_eq_sum`: $`\lambda = \mu * 1_\square`.
* {forward}`ArithmeticFunction.liouville_mul_dilateSq_moebius`,
  {forward}`ArithmeticFunction.moebius_apply_eq_sum`: $`\mu = \lambda * \mu_\square`.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.Omega

namespace ArithmeticFunction

/-- The sum of the Liouville function over the divisors of $`n \ne 0` is $`1` if {lean}`n` is a
square and $`0` otherwise. -/
theorem sum_divisors_liouville {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, liouville d = if IsSquare n then 1 else 0 := by
  have hmul : (liouville * (ζ : ArithmeticFunction ℤ)).IsMultiplicative :=
    isMultiplicative_liouville.mul isMultiplicative_zeta.natCast
  have hpow (p k : ℕ) (hp : p.Prime) :
      (liouville * (ζ : ArithmeticFunction ℤ)) (p ^ k) = if Even k then 1 else 0 := by
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp,
      neg_one_geom_sum, Nat.even_add_one, ite_not]
  rw [← coe_mul_zeta_apply, hmul.multiplicative_factorization _ hn,
    Finsupp.prod, Nat.support_factorization,
    prod_congr rfl fun p hp ↦ hpow p _ (Nat.prime_of_mem_primeFactors hp), prod_boole]
  refine if_congr ?_ rfl rfl
  rw [Nat.isSquare_iff_even_factorization]
  refine ⟨fun h p _ ↦ ?_, fun h p hp ↦ h p (Nat.prime_of_mem_primeFactors hp)⟩
  by_cases hp : p ∈ n.primeFactors
  · exact h p hp
  · rw [Finsupp.notMem_support_iff.1 hp]
    exact ⟨0, rfl⟩

/-- $`\lambda * \zeta = 1_\square`: the convolution of the Liouville function with $`\zeta` is the
indicator of the positive squares. -/
theorem liouville_mul_coe_zeta :
    (liouville * ζ : ArithmeticFunction ℤ) = (ζ : ArithmeticFunction ℤ).dilateSq := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [coe_mul_zeta_apply, sum_divisors_liouville hn, dilateSq_apply]
  refine if_congr Iff.rfl ?_ rfl
  rw [natCoe_apply, zeta_apply_ne (Nat.sqrt_pos.2 (Nat.pos_of_ne_zero hn)).ne', Nat.cast_one]

/-- $`\lambda = \mu * 1_\square`. -/
theorem liouville_eq_moebius_mul_dilateSq :
    (liouville : ArithmeticFunction ℤ) = μ * (ζ : ArithmeticFunction ℤ).dilateSq := by
  rw [← liouville_mul_coe_zeta, mul_comm, mul_assoc, coe_zeta_mul_moebius, mul_one]

/-- $`\lambda(n) = \sum_{d^2 \mid n} \mu(n / d^2)`. -/
theorem liouville_apply_eq_sum (n : ℕ) :
    liouville n = ∑ d ∈ n.divisors with d ^ 2 ∣ n, μ (n / d ^ 2) := by
  rw [liouville_eq_moebius_mul_dilateSq, mul_dilateSq_apply]
  refine sum_congr rfl fun d hd ↦ ?_
  rw [natCoe_apply, zeta_apply_ne (Nat.pos_of_mem_divisors (mem_filter.1 hd).1).ne',
    Nat.cast_one, mul_one]

/-- $`\mu = \lambda * \mu_\square`. -/
theorem liouville_mul_dilateSq_moebius : liouville * (μ : ArithmeticFunction ℤ).dilateSq = μ := by
  rw [liouville_eq_moebius_mul_dilateSq, mul_assoc, ← dilateSq_mul, coe_zeta_mul_moebius,
    dilateSq_one, mul_one]

/-- $`\mu(n) = \sum_{d^2 \mid n} \mu(d) \lambda(n / d^2)`. -/
theorem moebius_apply_eq_sum (n : ℕ) :
    μ n = ∑ d ∈ n.divisors with d ^ 2 ∣ n, μ d * liouville (n / d ^ 2) := by
  have h := mul_dilateSq_apply liouville (μ : ArithmeticFunction ℤ) n
  rw [liouville_mul_dilateSq_moebius] at h
  exact h.trans (sum_congr rfl fun d _ ↦ mul_comm _ _)

/-- *The Liouville sum over the multiples of {lean}`d`.* For all {lean}`d` and {lean}`N`,
$`\sum_{1 \le n \le N,\ d \mid n} \lambda(n) = \lambda(d) \sum_{1 \le m \le N / d} \lambda(m)`, by
complete multiplicativity. For $`d = 0` both sides are $`0`. -/
theorem sum_Icc_filter_dvd_liouville (d N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N with d ∣ n, liouville n =
      liouville d * ∑ m ∈ Finset.Icc 1 (N / d), liouville m := by
  rw [Nat.sum_Icc_filter_dvd_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ liouville_apply_mul d m

end ArithmeticFunction
