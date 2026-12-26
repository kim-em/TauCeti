/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.RingTheory.Ideal.Operations
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Truncated Cauchy products modulo powers of an ideal

Let $`I` be an ideal of a commutative ring and $`a`, $`b` sequences with $`a_n` and $`b_n` in
$`I^n`. Then the Cauchy product $`c_n = \Sigma_{i + j = n} a_i b_j` satisfies

$`(\Sigma_{i < N}(a_i))(\Sigma_{j < N}(b_j)) \equiv \Sigma_{n < N}(c_n, \operatorname{mod}(I)^N)`

({forward}`Ideal.sum_range_mul_sum_range_sub_mem_pow`): the two sides differ by the products
$`a_i b_j` with $`i, j < N \le i + j`, each of which lies in $`I^{i + j} \subseteq I^N`. So, in an
$`I`-adically complete ring, the sum of a sequence with $`a_n \in I^n` turns Cauchy products into
products, one truncation at a time; the plethystic exponential
$`\Omega[g + h] = \Omega[g] \Omega[h]` of the symmetric functions is an instance.

The double sum is rearranged by {name}`Finset.Nat.sum_range_sum_antidiagonal` and
{name}`Finset.Nat.sum_range_sum_range_eq_add`, which rest on Mathlib's
{name}`Finset.sum_range_diag_flip`, as does Mathlib's Cauchy product formula for series
({name (scope := "Mathlib.Algebra.Order.CauSeq.BigOperators")}`cauchy_product`).
-/

public section

open Finset

namespace Ideal

/-- *Truncated Cauchy products modulo powers of an ideal*: if $`a_n` and $`b_n` lie in $`I^n` for
every $`n`, then $`(\Sigma_{i < N} a_i) (\Sigma_{j < N} b_j)` and
$`\Sigma_{n < N} \Sigma_{i + j = n} a_i b_j` are congruent modulo $`I^N`. -/
theorem sum_range_mul_sum_range_sub_mem_pow {R : Type*} [CommRing R] {I : Ideal R} {a b : ℕ → R}
    (ha : ∀ n, a n ∈ I ^ n) (hb : ∀ n, b n ∈ I ^ n) (N : ℕ) :
    (∑ i ∈ range N, a i) * (∑ j ∈ range N, b j) -
      ∑ n ∈ range N, ∑ p ∈ antidiagonal n, a p.1 * b p.2 ∈ I ^ N := by
  rw [sum_mul_sum, Nat.sum_range_sum_range_eq_add (fun i j => a i * b j) le_rfl le_rfl,
    Nat.sum_range_sum_antidiagonal (fun i j => a i * b j), add_sub_cancel_left]
  exact sum_mem fun i _ => sum_mem fun l _ =>
    pow_le_pow_right (by omega : N ≤ i + (N - i + l)) (pow_add I _ _ ▸ mul_mem_mul (ha i) (hb _))

end Ideal
