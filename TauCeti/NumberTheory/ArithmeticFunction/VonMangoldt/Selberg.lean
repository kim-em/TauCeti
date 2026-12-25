/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticFunction.CompletelyAdditive
import scripts.DocRoles

set_option doc.verso true

/-!
# Selberg's identity for $`\mu \cdot \log^2`

Multiplying an arithmetic function pointwise by $`\log` is a derivation of the Dirichlet ring,
$`(f \cdot g) \cdot \log = (f \cdot \log) \cdot g + f \cdot (g \cdot \log)`, because $`\log` is
completely additive ({forward}`ArithmeticFunction.isCompletelyAdditive_log`). Applied to
$`\mu \cdot \zeta = 1` and $`\Lambda = \mu \cdot \log` it gives
$`\mu \cdot \log = -(\mu \cdot \Lambda)`, and applied once more,

$`\mu \cdot \log^2 = \mu \cdot (\Lambda \cdot \Lambda - \Lambda \cdot \log)`.

This is Selberg's identity in the form used by Ramaré to transfer explicit estimates for the primes
to explicit bounds for the Mertens function: summed over $`n \le D` it writes
$`\sum_{d \le D} \mu(d) \log^2 d` through the summatory function of
$`\Lambda \cdot \Lambda - \Lambda \cdot \log`, whose main term is $`-2\gamma D`.

## Main results

* {forward}`ArithmeticFunction.isCompletelyAdditive_log`: $`\log` is completely additive.
* {forward}`ArithmeticFunction.coe_moebius_pmul_log`: $`\mu \cdot \log = -(\mu \cdot \Lambda)`.
* {forward}`ArithmeticFunction.coe_moebius_pmul_log_ppow_two`: Selberg's identity
  $`\mu \cdot \log^2 = \mu \cdot (\Lambda \cdot \Lambda - \Lambda \cdot \log)`.

## References

* O. Ramaré, *From explicit estimates for the primes to explicit estimates for the Möbius
  function*, Acta Arith. 157 (2013), 365–379, equation (3.3).
-/

public section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ArithmeticFunction

/-- The arithmetic function {name}`log` is completely additive. -/
theorem isCompletelyAdditive_log : IsCompletelyAdditive log where
  map_one := by simp [log_apply]
  map_mul hm hn := by
    simp only [log_apply, Nat.cast_mul]
    exact Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)

/-- $`\mu \cdot \log = -(\mu \cdot \Lambda)`: the pointwise product of the Möbius function with
{name}`log` is minus the Dirichlet convolution of $`\mu` with the von Mangoldt function. -/
theorem coe_moebius_pmul_log : (μ : ArithmeticFunction ℝ).pmul log = -(μ * Λ) := by
  have hzeta : (μ : ArithmeticFunction ℝ).pmul log * ζ = -Λ := by
    ext n
    rw [coe_mul_zeta_apply]
    simp_rw [pmul_apply, intCoe_apply]
    exact sum_moebius_mul_log_eq
  rw [← mul_neg, ← hzeta, mul_comm, mul_assoc, coe_zeta_mul_coe_moebius, mul_one]

/-- *Selberg's identity*
$`\mu \cdot \log^2 = \mu \cdot (\Lambda \cdot \Lambda - \Lambda \cdot \log)`: at every $`n`,
$`\mu(n) \log^2 n = \sum_{d \mid n} \mu(d) \left((\Lambda * \Lambda)(n / d) - \Lambda(n / d) \log(n / d)\right)`.
-/
theorem coe_moebius_pmul_log_ppow_two :
    (μ : ArithmeticFunction ℝ).pmul (log.ppow 2) = μ * (Λ * Λ - pmul Λ log) := by
  have h : (μ : ArithmeticFunction ℝ).pmul (log.ppow 2) =
      ((μ : ArithmeticFunction ℝ).pmul log).pmul log := by
    ext n
    simp only [pmul_apply, ppow_apply two_pos]
    ring
  have hneg : (-(μ * Λ : ArithmeticFunction ℝ)).pmul log =
      -((μ * Λ : ArithmeticFunction ℝ).pmul log) := by
    ext n
    simp only [pmul_apply, neg_apply, neg_mul]
  rw [h, coe_moebius_pmul_log, hneg, isCompletelyAdditive_log.mul_pmul, coe_moebius_pmul_log]
  ring

end ArithmeticFunction
