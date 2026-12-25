/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Zigzag
public import TauCeti.NumberTheory.EulerPolynomials.Basic
import TauCeti.NumberTheory.EulerPolynomials.Difference
import scripts.DocRoles

set_option doc.verso true

/-!
# The signed Euler numbers as values of the Euler polynomials

The signed Euler numbers $`\mathbf{E}_n` ({name}`TauCeti.eulerNumber`) are the values of the Euler
polynomials at $`1/2`, scaled by $`2^n`: $`\mathbf{E}_n = 2^n E_n(1/2)`. Consequently the Euler
polynomials expand at $`1/2` as
$`E_n(x) = \sum_k \binom{n}{k} \frac{\mathbf{E}_k}{2^k} (x - 1/2)^{n-k}`.

The generating function $`\left(\sum E_n(t) \frac{X^n}{n!}\right) (e^X + 1) = 2 e^{tX}` of the Euler
polynomials, at $`t = 1/2` and with $`X` replaced by $`2X`, says that
$`\sum 2^n E_n(1/2) \frac{X^n}{n!}` times $`e^{2X} + 1` is $`2 e^x`. The signed Euler numbers
satisfy the same identity ({name}`TauCeti.egf_eulerNumber_mul_rescale_two_exp_add_one`), and
$`e^{2X} + 1` is not a zero divisor in $`\mathbb{Q}[[X]]`, so the two series agree. The expansion is
the translation formula {name}`Polynomial.aeval_add_euler` at $`x = 1/2`.

## Main results

* {forward}`TauCeti.eulerNumber_eq_two_pow_mul_euler_eval`: $`\mathbf{E}_n = 2^n E_n(1/2)`.
* {forward}`TauCeti.euler_eq_sum_eulerNumber`: the expansion of $`E_n` at $`1/2`.

## References

* \[DLMF\] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.2.9 and 24.2.10, p. 588, and 24.4.28, p. 590.
* S. Roman, _The Umbral Calculus_, Academic Press, 1984, §4.2.3, p. 102.
-/

public section

namespace TauCeti

open Finset Polynomial
open scoped Nat

/-- *Euler numbers at the midpoint* (DLMF 24.2.9): $`\mathbf{E}_n = 2^n E_n(1/2)`. -/
theorem eulerNumber_eq_two_pow_mul_euler_eval (n : ℕ) :
    (eulerNumber n : ℚ) = 2 ^ n * (euler n).eval 2⁻¹ := by
  -- The generating function of the Euler polynomials at `t = 1/2`, with `X` replaced by `2X`.
  have h := congrArg (PowerSeries.rescale (2 : ℚ)) (euler_generating_function (A := ℚ) 2⁻¹)
  simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.rescale_rescale,
    PowerSeries.rescale_mk, inv_mul_cancel₀ (two_ne_zero' ℚ), PowerSeries.rescale_one,
    RingHom.id_apply] at h
  have hS : PowerSeries.mk (fun n ↦ 2 ^ n * aeval (2⁻¹ : ℚ) ((1 / n ! : ℚ) • euler n)) =
      egf fun n ↦ 2 ^ n * (euler n).eval 2⁻¹ := by
    ext n
    simp only [PowerSeries.coeff_mk, coeff_egf, coe_aeval_eq_eval, eval_smul, smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [hS, ← egf_eulerNumber_mul_rescale_two_exp_add_one] at h
  -- `e^{2X} + 1` has constant coefficient `2`, so it is not zero.
  have hne : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) + 1 ≠ 0 := fun h0 ↦ by
    have h0 := congrArg (PowerSeries.coeff 0) h0
    simp only [map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_zero_one, map_zero] at h0
    norm_num at h0
  exact (congrFun (egf_injective (mul_right_cancel₀ hne h)) n).symm

/-- *Expansion of the Euler polynomials at $`1/2`* (DLMF 24.2.10):
$`E_n = \sum_{k \le n} \binom{n}{k} \frac{\mathbf{E}_k}{2^k} (X - 1/2)^{n-k}`. -/
theorem euler_eq_sum_eulerNumber (n : ℕ) :
    euler n = ∑ k ∈ range (n + 1),
      C ((n.choose k : ℚ) * eulerNumber k / 2 ^ k) * (X - C 2⁻¹) ^ (n - k) := by
  have h := aeval_add_euler (C (2⁻¹ : ℚ)) (X - C 2⁻¹) n
  rw [add_sub_cancel, aeval_X_left_apply] at h
  refine h.trans (sum_congr rfl fun k _ ↦ ?_)
  -- `Eₖ(1/2) = 𝐄ₖ / 2ᵏ`, as a constant polynomial
  have hv : aeval (C (2⁻¹ : ℚ)) (euler k) = C ((eulerNumber k : ℚ) / 2 ^ k) := by
    rw [← algebraMap_eq, aeval_algebraMap_apply_eq_algebraMap_eval,
      eulerNumber_eq_two_pow_mul_euler_eval, mul_div_cancel_left₀ _ (by positivity)]
  simp [hv, mul_div_assoc]

end TauCeti
