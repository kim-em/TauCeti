/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemann zeta function at positive even integers

Mathlib's {name}`riemannZeta_two_mul_nat` gives $`\zeta(2m)` through the Bernoulli number $`B_{2m}`.
This file records it in the normalization of Eisenstein series: for even $`k \ge 2`,
$`(-1)^k (k-1)! (2\pi i)^{-k} \cdot 2 \zeta(k) = -B_k / k`, the value $`\zeta(1 - k)`. This is the
factor that turns the lattice sum $`\sum'_{m,n} (m \tau + n)^{-k}` into an Eisenstein series with
constant term $`\zeta(1 - k)`.

## Main results

* {forward}`TauCeti.neg_one_pow_mul_factorial_div_mul_riemannZeta`:
  $`(-1)^k (k-1)! (2\pi i)^{-k} \cdot 2 \zeta(k) = -B_k / k` for even $`k \ne 0`.

## References

* The computation follows the private
  {name (scope := "Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion")}`eisensteinSeries_coeff_identity`
  in Mathlib's {module -checked}`Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion`.
-/

public section

open Complex Real

open scoped Nat

namespace TauCeti

/-- For even $`k \ne 0`, $`(-1)^k (k-1)! (2\pi i)^{-k} \cdot 2 \zeta(k) = -B_k / k`, that is,
$`\zeta(1 - k)`. The computation follows the private
{name (scope := "Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion")}`eisensteinSeries_coeff_identity`
in Mathlib's {module -checked}`Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion`. -/
theorem neg_one_pow_mul_factorial_div_mul_riemannZeta {k : ℕ} (hk2 : Even k) (hk0 : k ≠ 0) :
    (-1) ^ k * (k - 1)! / (2 * π * I) ^ k * (2 * riemannZeta k) = -(bernoulli k / k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * (m + 1) := ⟨k / 2 - 1, by grind⟩
  rw [Nat.cast_mul 2 (m + 1), Nat.cast_two, riemannZeta_two_mul_nat (by omega),
    show (2 * (m + 1))! = 2 * (m + 1) * (2 * m + 1)! by grind [Nat.factorial_succ],
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, mul_pow, mul_pow, pow_mul I, I_sq]
  norm_cast
  simp [field]
  grind

end TauCeti
