/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.SiegelWalfisz
public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
public import TauCeti.NumberTheory.CircleMethod.RamanujanSum
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.PrimeFactors.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The Siegel–Walfisz proposition and exponential sums at rationals

The major arcs of the circle method evaluate the exponential sum over primes
$`\sum_{n \le x} \Lambda(n) e(an/q)` at a reduced fraction $`a/q` through the distribution of primes
in the residue classes modulo $`q`. This file records that passage.

* {name}`TauCeti.SiegelWalfiszBound` is the Siegel–Walfisz theorem with a logarithmic saving, stated
  as a proposition: for all $`A, B > 0` there is $`C` such that
  $`|\psi(x; q, a) - x / \varphi(q)| \le C x / (\log x)^A` for every $`x \ge 2`, every
  $`1 \le q \le (\log x)^B` and every unit $`a` of {forward_lean}`ZMod q`. The constant is chosen
  before $`x`, $`q` and $`a`: a bound with a constant depending on $`q` would not control the major
  arcs, where $`q` grows with $`x`. The classical proof goes through Siegel's theorem and gives no
  way to compute $`C`; the results that need the bound take it as a hypothesis.
* {forward}`TauCeti.norm_sum_vonMangoldt_mul_expTwoPiI_sub_sum_psiAP_le`: for every integer $`a`,
  $`q \ge 1` and $`x \ge 1`, the exponential sum $`\sum_{n \le x} \Lambda(n) e(an/q)` differs from
  $`\sum_{b \in (\mathbb{Z}/q\mathbb{Z})^\times} e(ab/q) \psi(x; q, b)` by at most
  $`\log q \cdot \log x / \log 2`. The difference comes from the prime powers $`n \le x` with
  $`\gcd(n, q) > 1`, which are powers of the at most $`\log q / \log 2` primes dividing $`q`, and
  each of these primes contributes at most $`\log x`.
* {forward}`TauCeti.norm_sum_vonMangoldt_mul_expTwoPiI_sub_le_of_abs_psiAP_sub_le`: if every reduced
  class satisfies $`|\psi(x; q, b) - x / \varphi(q)| \le E`, then for $`\gcd(a, q) = 1`,
  $`|\sum_{n \le x} \Lambda(n) e(an/q) - (\mu(q) / \varphi(q)) x| \le \log q \cdot \log x / \log 2 + \varphi(q) E`.
  The main term is $`x / \varphi(q)` times the Ramanujan sum
  $`c_q(a) = \sum_{b \in (\mathbb{Z}/q\mathbb{Z})^\times} e(ab/q) = \mu(q)`.
* {forward}`TauCeti.SiegelWalfiszBound.exists_norm_sum_vonMangoldt_mul_expTwoPiI_sub_le`: under the
  Siegel–Walfisz bound, for $`\gcd(a, q) = 1`,
  $`\sum_{n \le x} \Lambda(n) e(an/q) = (\mu(q) / \varphi(q)) x + O(x / (\log x)^A)` uniformly in
  $`1 \le q \le (\log x)^B`. Partial summation in a further frequency $`\beta` turns this into the
  approximation of the exponential sum over primes on a major arc around $`a/q`.

For a residue $`b` of {forward_lean}`ZMod q`, the phase $`e(ab/q)` is Mathlib's standard additive
character {name}`ZMod.toCircle` at $`ab`, which agrees with $`e(m/q)` at the residue of an integer
$`m` ({name}`TauCeti.expTwoPiI_intCast_div`).

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., GTM 74, Springer, 2000, Chapters 22
  (the Siegel–Walfisz theorem) and 26 (its use on the major arcs).
-/

public section

noncomputable section

open Finset ArithmeticFunction Chebyshev
open scoped Real ArithmeticFunction.Moebius

namespace TauCeti

/-- *Exponential sums over primes at a rational.* For every integer {lean}`a`, modulus $`q \ge 1`
and $`x \ge 1`, the sum $`\sum_{n \le x} \Lambda(n) e(an/q)` differs from
$`\sum_{b \in (\mathbb{Z}/q\mathbb{Z})^\times} \psi(x; q, b) e(ab/q)` by at most
$`\log q \cdot \log x / \log 2`: only the prime powers $`n \le x` sharing a prime factor with
{lean}`q` are lost, and each of the at most {lean}`log q / log 2` primes dividing {lean}`q`
contributes at most $`\log x`. -/
theorem norm_sum_vonMangoldt_mul_expTwoPiI_sub_sum_psiAP_le (q : ℕ) [NeZero q] (a : ℤ) {x : ℝ}
    (hx : 1 ≤ x) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) -
        ∑ b : ZMod q with IsUnit b, (psiAP q b x : ℂ) * ZMod.toCircle ((a : ZMod q) * b)‖ ≤
      Real.log q * Real.log x / Real.log 2 := by
  have hw (n : ℕ) :
      (ZMod.toCircle ((a : ZMod q) * (n : ZMod q)) : ℂ) = expTwoPiI (a * n / q) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using (expTwoPiI_intCast_div q (a * n)).symm
  have h := norm_sum_vonMangoldt_smul_sub_sum_psiAP_smul_le
    (f := fun b : ZMod q ↦ (ZMod.toCircle ((a : ZMod q) * b) : ℂ))
    (fun b _ ↦ (Circle.norm_coe _).le) hx
  simp only [Complex.real_smul, hw] at h
  refine h.trans ?_
  rw [le_div_iff₀ (Real.log_pos one_lt_two), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (Nat.card_primeFactors_mul_log_two_le q)
    (Real.log_nonneg hx)

/-- *From residue classes to exponential sums.* If $`|\psi(x; q, b) - x / \varphi(q)| \le E` for
every unit $`b` modulo $`q \ge 1`, then for every integer {lean}`a` coprime to {lean}`q` and every
$`x \ge 1`,
$`|\sum_{n \le x} \Lambda(n) e(an/q) - (\mu(q) / \varphi(q)) x| \le \log q \cdot \log x / \log 2 + \varphi(q) E`.
The main term is $`x / \varphi(q)` times the Ramanujan sum
$`c_q(a) = \sum_{b \in (\mathbb{Z}/q\mathbb{Z})^\times} e(ab/q) = \mu(q)`. -/
theorem norm_sum_vonMangoldt_mul_expTwoPiI_sub_le_of_abs_psiAP_sub_le (q : ℕ) [NeZero q] {a : ℤ}
    (ha : Int.gcd a q = 1) {x E : ℝ} (hx : 1 ≤ x)
    (hE : ∀ b : ZMod q, IsUnit b → |psiAP q b x - x / q.totient| ≤ E) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x‖ ≤
      Real.log q * Real.log x / Real.log 2 + q.totient * E := by
  set e : ZMod q → ℂ := fun b ↦ ZMod.toCircle ((a : ZMod q) * b) with he
  have hmain : ∑ b : ZMod q with IsUnit b, ((x / q.totient : ℝ) : ℂ) * e b =
      μ q / q.totient * x := by
    rw [← mul_sum, he, ← ramanujanSum_eq_sum_isUnit, ramanujanSum_of_gcd_eq_one ha]
    push_cast
    ring
  have hcard : (#{b : ZMod q | IsUnit b} : ℝ) = q.totient := by
    exact_mod_cast ZMod.card_filter_isUnit q
  have hunits : ‖∑ b : ZMod q with IsUnit b,
      ((psiAP q b x - x / q.totient : ℝ) : ℂ) * e b‖ ≤ q.totient * E := by
    refine (norm_sum_le _ _).trans <| (sum_le_sum fun b hb ↦ ?_).trans_eq
      (by rw [sum_const, nsmul_eq_mul, hcard])
    rw [norm_mul, he, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hE b (mem_filter.1 hb).2
  have hsplit : ∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x =
      (∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) -
        ∑ b : ZMod q with IsUnit b, (psiAP q b x : ℂ) * e b) +
      ∑ b : ZMod q with IsUnit b, ((psiAP q b x - x / q.totient : ℝ) : ℂ) * e b := by
    rw [← hmain]
    push_cast
    simp only [sub_mul, sum_sub_distrib]
    ring
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sum_vonMangoldt_mul_expTwoPiI_sub_sum_psiAP_le q a hx) hunits)

/-- *The Siegel–Walfisz theorem twisted by $`e(an/q)`.* Assume {name}`SiegelWalfiszBound`. For all
$`A, B > 0` there is $`C` such that for every $`x \ge 2`, every $`1 \le q \le (\log x)^B` and every
integer $`a` with $`\gcd(a, q) = 1`,
$`|\sum_{n \le x} \Lambda(n) e(an/q) - (\mu(q) / \varphi(q)) x| \le C x / (\log x)^A`. -/
theorem SiegelWalfiszBound.exists_norm_sum_vonMangoldt_mul_expTwoPiI_sub_le
    (hSW : SiegelWalfiszBound) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, ∀ (x : ℝ) (q : ℕ) (a : ℤ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      Int.gcd a q = 1 →
        ‖∑ n ∈ Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * expTwoPiI (a * n / q) - μ q / q.totient * x‖ ≤
          C * x / Real.log x ^ A := by
  obtain ⟨C₀, hC₀⟩ := siegelWalfiszBound_def.mp hSW (A + B) B (by linarith) hB
  set K : ℝ := (A + B + 1) ^ (A + B + 1)
  refine ⟨C₀ + K / Real.log 2, fun x q a hx hq hqB ha ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
  set E : ℝ := C₀ * x / Real.log x ^ (A + B) with hE
  -- The class `1` is reduced, so the Siegel–Walfisz error `E` is nonnegative.
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hC₀ x q 1 hx hq hqB isUnit_one)
  -- `log q ≤ q ≤ (log x)^B`, `φ(q) ≤ q`, and `(log x)^(A + B + 1) ≤ K x`.
  have hlogq : Real.log q ≤ Real.log x ^ B := (Real.log_le_self (Nat.cast_nonneg q)).trans hqB
  have hφ : (q.totient : ℝ) ≤ Real.log x ^ B := (Nat.cast_le.2 q.totient_le).trans hqB
  have hpow : Real.log x ^ A * (Real.log x ^ B * Real.log x) ≤ K * x := by
    have := log_rpow_le_div_rpow_mul_rpow (by linarith : (1 : ℝ) ≤ x) one_pos
      (by linarith : 0 ≤ A + B + 1)
    rwa [div_one, Real.rpow_one, Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one,
      mul_assoc] at this
  calc _ ≤ Real.log q * Real.log x / Real.log 2 + q.totient * E :=
        norm_sum_vonMangoldt_mul_expTwoPiI_sub_le_of_abs_psiAP_sub_le q ha (by linarith)
          fun b hb ↦ hC₀ x q b hx hq hqB hb
    _ ≤ Real.log x ^ B * Real.log x / Real.log 2 + Real.log x ^ B * E := by
        gcongr
    _ ≤ K / Real.log 2 * x / Real.log x ^ A + C₀ * x / Real.log x ^ A := by
        gcongr ?_ + ?_
        · rw [le_div_iff₀ hLA]
          calc Real.log x ^ B * Real.log x / Real.log 2 * Real.log x ^ A
              = Real.log x ^ A * (Real.log x ^ B * Real.log x) / Real.log 2 := by ring
            _ ≤ K * x / Real.log 2 := by gcongr
            _ = K / Real.log 2 * x := by ring
        · rw [hE, Real.rpow_add hL]
          exact (by field_simp : _ = C₀ * x / Real.log x ^ A).le
    _ = (C₀ + K / Real.log 2) * x / Real.log x ^ A := by ring

end TauCeti
