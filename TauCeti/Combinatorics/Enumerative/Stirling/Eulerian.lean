/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Eulerian.Worpitzky
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eulerian numbers and Stirling numbers of the second kind

The expression of the Stirling numbers of the second kind through the Eulerian numbers.

## Main results

* {forward}`TauCeti.factorial_mul_stirlingSecond_eq_sum_eulerianNumber` — for $`m \le n`,
  $`m!\, S(n, m) = \sum_k A(n, k)\, C(k, n - m)`.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, _Concrete Mathematics_, 2nd ed., Addison-Wesley, 1994,
  §6.2, (6.39).

The same identity was formalized earlier by B. Braams in
[lean-COMB](https://github.com/bjbraams/lean-COMB) ({url}`https://github.com/bjbraams/lean-COMB`),
file COMB/Stirling/Eulerian.lean (the source's corresponding theorem), by the same route:
Worpitzky's identity, Vandermonde's convolution and the uniqueness of the falling-factorial
coordinates.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- *Eulerian to Stirling*: for $`m \le n`, $`m!\, S(n, m) = \sum_k A(n, k)\, C(k, n - m)`
(Graham–Knuth–Patashnik, (6.39)). Equivalently, the {lean}`m`-th coordinate $`S(n, m)` of $`X^n` in
the falling-factorial basis is $`\left(\sum_k A(n, k)\, C(k, n - m)\right) / m!`. -/
theorem factorial_mul_stirlingSecond_eq_sum_eulerianNumber {n m : ℕ} (hmn : m ≤ n) :
    m.factorial * Nat.stirlingSecond n m =
      ∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - m) := by
  have h1 := eq_sum_coeff_mul_stirlingSecond (N := n) (c := fun j => (Nat.stirlingSecond n j : ℚ))
    (f := X ^ n) (by simpa using X_pow_eq_sum_stirlingSecond_mul_descPochhammer (R := ℚ) n) hmn
  have h2 := eq_sum_coeff_mul_stirlingSecond (N := n)
    (c := fun j => ((∑ k ∈ range (n + 1), eulerianNumber n k * k.choose (n - j) : ℕ) : ℚ) /
      (j.factorial : ℚ)) (f := X ^ n)
    (X_pow_eq_sum_sum_eulerianNumber_mul_choose_div_factorial_mul_descPochhammer n) hmn
  have h3 := h1.trans h2.symm
  have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  rw [eq_div_iff hf] at h3
  exact_mod_cast (mul_comm _ _).trans h3

end TauCeti
