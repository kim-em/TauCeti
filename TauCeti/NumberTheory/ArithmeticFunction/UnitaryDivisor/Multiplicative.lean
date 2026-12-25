/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.UnitaryDivisor.Basic
import TauCeti.NumberTheory.ArithmeticFunction.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicativity of the unitary divisor sum

The unitary divisor sum $`\sigma\cdot(n) = \sum_{d \mid n, \gcd(d, n / d) = 1} d`
({name}`TauCeti.unitaryDivisorSum`) is, for $`n \ne 0`, a product over the prime factors of $`n`:
each maximal prime power $`p^a` of $`n` contributes the factor $`p^a + 1`. So $`\sigma^*` is
multiplicative.

## Main statements

* {forward}`TauCeti.unitaryDivisorSum_eq_prod`: for $`n \ne 0`,
  $`\sigma^*(n) = \prod_{p \in \operatorname{primeFactors}(n)} (p^{v_p(n)} + 1)`.
* {forward}`TauCeti.isMultiplicative_unitaryDivisorSum`: $`\sigma^*` is a multiplicative arithmetic
  function.
-/

public section

namespace TauCeti

/-- *The product formula for the unitary divisor sum*: for $`n \ne 0`,
$`\sigma^*(n) = \prod_{p \in \operatorname{primeFactors}(n)} (p^{v_p(n)} + 1)`. -/
theorem unitaryDivisorSum_eq_prod {n : ℕ} (hn : n ≠ 0) :
    unitaryDivisorSum n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  rw [unitaryDivisorSum_eq_sum_isExactDivisor, Nat.sum_divisors_filter_isExactDivisor hn,
    Finset.prod_add_one]
  simp only [Nat.prodPrimePow_def]

/-- *The unitary divisor sum is multiplicative*:
$`\sigma\cdot(m(n)) = \sigma\cdot(m)(\sigma)\cdot(n)` for coprime $`m` and $`n`. -/
@[arith_mult]
theorem isMultiplicative_unitaryDivisorSum : unitaryDivisorSum.IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.of_factorization_prod (fun p a ↦ p ^ a + 1) fun n hn ↦ by
    rw [unitaryDivisorSum_eq_prod hn, Nat.prod_factorization_eq_prod_primeFactors]

end TauCeti
