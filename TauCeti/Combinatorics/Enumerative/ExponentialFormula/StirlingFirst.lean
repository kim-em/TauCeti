/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.Combinatorics.Enumerative.Stirling.Basic
import TauCeti.RingTheory.PowerSeries.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential generating functions of the Stirling numbers of the first kind

Over a commutative $`\mathbb{Q}`-algebra, the columns of the two Stirling triangles of the first
kind have the exponential generating functions

$`k! \sum_n {n \brack k} X^n / n! = (\log (1 / (1 - X)))^k` and
$`k! \sum_n s(n, k) X^n / n! = (\log (1 + X))^k`,

where $`{n \brack k}` is Mathlib's {forward_lean}`Nat.stirlingFirst n k` and
$`s(n, k) = (-1)^{n - k} [n k]` is {forward_lean}`TauCeti.signedStirlingFirst n k`. The series
$`\log (1 / (1 - X)) = \sum_{n \ge 1} X^n / n` is written
{lean}`PowerSeries.logOf (PowerSeries.mk 1 : PowerSeries ℚ)`, since
$`\operatorname{mk}(1) = \sum X^n = 1 / (1 - X)`.

Both identities are instances of {name}`TauCeti.factorial_smul_egf_eq_pow` for a triangle $`a` with
the recurrence $`a(n + 1, k + 1) = a(n, k) + c \, n \, a(n, k + 1)`, for $`c = \pm 1`: the
recurrence says that the column series $`F_k` satisfy $`(1 - c X) F_{k+1}' = F_k`, and the series
$`L^k / k!` satisfy the same equations when $`(1 - c X) L' = 1`.

For $`c = 1` the series $`L = \log (1 / (1 - X))` satisfies $`(1 - X) L' = 1` by
{name}`PowerSeries.derivative_logOf_mk_one_mul_one_sub_X`; for $`c = -1`, $`L = \log (1 + X)`
satisfies $`(1 + X) L' = 1` by Mathlib's {name}`PowerSeries.derivative_log_mul_one_add_X`. The
general passage from column series to the generating function of the rows,
{name}`TauCeti.egf_sum_mul_pow_eq_exp`, then gives the series of the row polynomials.

## Main results

* {forward}`TauCeti.factorial_smul_egf_stirlingFirst`,
  {forward}`TauCeti.factorial_smul_egf_signedStirlingFirst`: the column series of the unsigned and
  of the signed numbers; {forward}`TauCeti.egf_stirlingFirst` states both.
* {forward}`TauCeti.egf_sum_stirlingFirst_mul_pow`,
  {forward}`TauCeti.egf_sum_signedStirlingFirst_mul_pow`: the series of the row polynomials,
  $`\exp (y \log (1 / (1 - X)))` and $`\exp (y \log (1 + X))`.

## References

* R. L. Graham, D. E. Knuth and O. Patashnik, _Concrete Mathematics_, second edition,
  Addison-Wesley, 1994, (7.50) and (7.55), p. 352.
* Ch. A. Charalambides, _Enumerative Combinatorics_, Chapman & Hall/CRC, 2002, Theorem 8.3, (8.16),
  p. 282, and Corollary 8.1, (8.18), p. 283.
* B. Braams, [bjbraams/lean-COMB](https://github.com/bjbraams/lean-COMB), file
  COMB/Stirling/GeneratingFunction.lean, {url}`https://github.com/bjbraams/lean-COMB`, from which
  the unsigned case is adapted.
-/

public section

open Finset PowerSeries

open scoped Nat

namespace TauCeti

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- *Exponential generating function of the unsigned Stirling numbers of the first kind*
(Graham–Knuth–Patashnik, (7.50); Charalambides, (8.18)). For every {lean}`k`,
$`k! \sum_n {n \brack k} X^n / n! = (\log (1 / (1 - X)))^k`. -/
theorem factorial_smul_egf_stirlingFirst (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ (Nat.stirlingFirst n k : A)) = logOf (mk 1 : A⟦X⟧) ^ k :=
  factorial_smul_egf_eq_pow (fun n k ↦ (Nat.stirlingFirst n k : A)) 1 _
    (constantCoeff_logOf (by simp)) (by simpa using derivative_logOf_mk_one_mul_one_sub_X)
    (by simp) (by simp [Nat.stirlingFirst_succ_zero]) (by simp [Nat.stirlingFirst_zero_succ])
    (fun n k ↦ by simp [Nat.stirlingFirst_succ_succ, add_comm]) k

/-- *Exponential generating function of the signed Stirling numbers of the first kind*
(Charalambides, (8.16)). For every {lean}`k`, $`k! \sum_n s(n, k) X^n / n! = (\log (1 + X))^k`. -/
theorem factorial_smul_egf_signedStirlingFirst (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ (signedStirlingFirst n k : A)) = log A ^ k :=
  factorial_smul_egf_eq_pow (fun n k ↦ (signedStirlingFirst n k : A)) (-1) _
    constantCoeff_log (by simpa using derivative_log_mul_one_add_X (A := A))
    (by simp) (by simp) (by simp)
    (fun n k ↦ by simp [signedStirlingFirst_succ_succ, sub_eq_add_neg]) k

/-- The exponential generating functions of the Stirling numbers of the first kind:
$`k! \sum_n {n \brack k} X^n / n! = (\log (1 / (1 - X)))^k` and
$`k! \sum_n s(n, k) X^n / n! = (\log (1 + X))^k`. -/
theorem egf_stirlingFirst (k : ℕ) :
    (k ! : ℚ) • egf (fun n ↦ (Nat.stirlingFirst n k : A)) = logOf (mk 1 : A⟦X⟧) ^ k ∧
      (k ! : ℚ) • egf (fun n ↦ (signedStirlingFirst n k : A)) = log A ^ k :=
  ⟨factorial_smul_egf_stirlingFirst k, factorial_smul_egf_signedStirlingFirst k⟩

/-- *Bivariate generating function of the unsigned Stirling numbers of the first kind*
(Graham–Knuth–Patashnik, (7.55)):
$`\sum_n \left(\sum_k {n \brack k} y^k\right) X^n / n! = \exp (y \log (1 / (1 - X)))`, the series
$`(1 - X)^{-y}`. -/
theorem egf_sum_stirlingFirst_mul_pow (y : A) :
    egf (fun n ↦ ∑ k ∈ range (n + 1), (Nat.stirlingFirst n k : A) * y ^ k) =
      (exp A).subst (y • logOf (mk 1 : A⟦X⟧)) :=
  egf_sum_mul_pow_eq_exp (fun n k ↦ (Nat.stirlingFirst n k : A)) _
    (constantCoeff_logOf (by simp)) factorial_smul_egf_stirlingFirst y

/-- *Bivariate generating function of the signed Stirling numbers of the first kind*:
$`\sum_n \left(\sum_k s(n, k) y^k\right) X^n / n! = \exp (y \log (1 + X))`, the series $`(1 + X)^y`.
-/
theorem egf_sum_signedStirlingFirst_mul_pow (y : A) :
    egf (fun n ↦ ∑ k ∈ range (n + 1), (signedStirlingFirst n k : A) * y ^ k) =
      (exp A).subst (y • log A) :=
  egf_sum_mul_pow_eq_exp (fun n k ↦ (signedStirlingFirst n k : A)) _ constantCoeff_log
    factorial_smul_egf_signedStirlingFirst y

end TauCeti
