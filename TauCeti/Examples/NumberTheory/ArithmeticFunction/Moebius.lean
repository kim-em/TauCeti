/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import TauCeti.NumberTheory.ArithmeticFunction.Misc
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks for the Dirichlet inverse of the divisor count

The dimension formula for newforms of level $`N` weights the dimensions of the spaces of cusp forms
at the levels $`M \mid N` by $`\beta (N / M)`, where $`\beta = \mu \cdot \mu` is the Dirichlet
inverse of the divisor count $`\sigma_0`
({name}`ArithmeticFunction.moebius_mul_moebius_mul_coe_sigma_zero`). At a prime power it takes the
values $`\beta(1) = 1`, $`\beta(p) = -2`, $`\beta(p^2) = 1` and $`\beta(p^r) = 0` for $`r \ge 3`
({name}`ArithmeticFunction.moebius_mul_moebius_apply_prime_pow`), while $`\sigma_0(p^j) = j + 1`.

The convolution $`(\beta \cdot \sigma_0)(p^k)` is the sum of the terms
$`\beta(p^i) \sigma_0(p^{k - i})` for $`i \le k` ({name}`ArithmeticFunction.mul_apply_prime_pow`).
These terms are
* $`2, -2` at $`p`
  ({forward (full := TauCeti.Examples.MoebiusMulMoebius.terms_prime)}`terms_prime`),
* $`3, -4, 1` at $`p^2`
  ({forward (full := TauCeti.Examples.MoebiusMulMoebius.terms_prime_sq)}`terms_prime_sq`),
* $`4, -6, 2, 0` at $`p^3`
  ({forward (full := TauCeti.Examples.MoebiusMulMoebius.terms_prime_pow_three)}`terms_prime_pow_three`),
  the last because $`\beta(p^3) = 0`.

Each list sums to $`0`, the value of $`\beta \cdot \sigma_0 = 1` at $`p^k` for $`k \ge 1`. This
tests the signs of $`\beta` and the vanishing of its values beyond $`p^2`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.8.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

namespace TauCeti.Examples.MoebiusMulMoebius

/-- At {lean}`p` the terms $`\beta(p^i) \sigma_0(p^{1 - i})` are $`1 \cdot 2` and $`-2 \cdot 1`. -/
theorem terms_prime {p : ℕ} (hp : p.Prime) :
    (fun i : Fin 2 ↦ (μ * μ : ArithmeticFunction ℤ) (p ^ (i : ℕ)) * σ 0 (p ^ (1 - (i : ℕ)))) =
      ![2, -2] := by
  simp only [moebius_mul_moebius_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
  ext i
  fin_cases i <;> simp

/-- At $`p^2` the terms $`\beta(p^i) \sigma_0(p^{2 - i})` are $`1 \cdot 3`, $`-2 \cdot 2` and
$`1 \cdot 1`. -/
theorem terms_prime_sq {p : ℕ} (hp : p.Prime) :
    (fun i : Fin 3 ↦ (μ * μ : ArithmeticFunction ℤ) (p ^ (i : ℕ)) * σ 0 (p ^ (2 - (i : ℕ)))) =
      ![3, -4, 1] := by
  simp only [moebius_mul_moebius_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
  ext i
  fin_cases i <;> simp

/-- At $`p^3` the terms $`\beta(p^i) \sigma_0(p^{3 - i})` are $`1 \cdot 4`, $`-2 \cdot 3`,
$`1 \cdot 2` and $`0 \cdot 1`: the last vanishes because $`\beta(p^3) = 0`. -/
theorem terms_prime_pow_three {p : ℕ} (hp : p.Prime) :
    (fun i : Fin 4 ↦ (μ * μ : ArithmeticFunction ℤ) (p ^ (i : ℕ)) * σ 0 (p ^ (3 - (i : ℕ)))) =
      ![4, -6, 2, 0] := by
  simp only [moebius_mul_moebius_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
  ext i
  fin_cases i <;> simp

-- With these terms, the convolution at `p`, `p ^ 2` and `p ^ 3` is `2 - 2`, `3 - 4 + 1` and
-- `4 - 6 + 2 + 0`.
example {p : ℕ} (hp : p.Prime) :
    (μ * μ * σ 0 : ArithmeticFunction ℤ) p = 2 - 2 ∧
      (μ * μ * σ 0 : ArithmeticFunction ℤ) (p ^ 2) = 3 - 4 + 1 ∧
      (μ * μ * σ 0 : ArithmeticFunction ℤ) (p ^ 3) = 4 - 6 + 2 + 0 := by
  have h (k : ℕ) : (μ * μ * σ 0 : ArithmeticFunction ℤ) (p ^ k) =
      ∑ i : Fin (k + 1),
        (μ * μ : ArithmeticFunction ℤ) (p ^ (i : ℕ)) * σ 0 (p ^ (k - (i : ℕ))) := by
    rw [mul_apply_prime_pow _ _ hp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j ↦ (μ * μ : ArithmeticFunction ℤ) (p ^ i) * (σ 0 : ArithmeticFunction ℤ) (p ^ j),
      Finset.sum_range]
    simp only [natCoe_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_one p, h, terms_prime hp]
    simp [Fin.sum_univ_two]
  · rw [h, terms_prime_sq hp]
    simp [Fin.sum_univ_three]
  · rw [h, terms_prime_pow_three hp]
    simp [Fin.sum_univ_four]

end TauCeti.Examples.MoebiusMulMoebius
