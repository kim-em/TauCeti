/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Szpiro
public import TauCeti.NumberTheory.AsymptoticFermat
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Abc
import scripts.DocRoles

set_option doc.verso true

/-!
# Szpiro's conjecture for Frey curves, and asymptotic Fermat

Szpiro's conjecture implies Fermat's Last Theorem for all sufficiently large exponents. This file
proves that implication, {name}`TauCeti.AsymptoticFermat`, for the form of Szpiro's conjecture
stated against the algorithmic conductor, {name}`TauCeti.AlgorithmicSzpiroConjecture`.

The link is the Frey curve $`y^2 = x (x - A) (x + B)`. By
{name}`TauCeti.AlgorithmicSzpiroConjecture.exists_sq_le`, Szpiro's conjecture bounds
$`(A B (A + B))^2` by a constant times $`\operatorname{rad} (A B (A + B))^{6 + \varepsilon}`, for
each $`\varepsilon > 0` and with the constant depending on $`\varepsilon`, uniformly over coprime
integers $`A` and $`B` with $`A B (A + B) \ne 0`.

A solution of $`a^n + b^n = c^n` in nonzero coprime integers with $`n \ge 5` gives such a pair with
$`A B (A + B) = (a b c)^n`: of the three $`n`-th powers, the even one, or its negative, is $`B`, and
one of the two odd ones, or its negative, is $`A`; this is
{name}`TauCeti.exists_isCoprime_and_mul_mul_add_eq_pow`. Its radical is
$`\operatorname{rad} (a b c) \le |a b c|`, so Szpiro's bound with $`\varepsilon = 1` reads
$`|a b c|^{2 n} \le C |a b c|^7`, while $`|a b c| \ge 2` because one of $`a`, $`b`, $`c` is even.
This fails once $`2^{2 n - 7} > C`. The argument works for every exponent $`n \ge 5`, prime or not,
and for both parities of $`n`.

The bound on the exponent is ineffective: it depends on the unknown constant in Szpiro's conjecture
for $`\varepsilon = 1`. So the conclusion is *asymptotic* Fermat, which says nothing about any
particular exponent.

## Main results

* {forward}`TauCeti.AlgorithmicSzpiroConjecture.asymptoticFermat`: Szpiro's conjecture implies
  asymptotic Fermat.

## References

* G. Frey, _Links between stable elliptic curves and certain Diophantine equations_, Ann. Univ.
  Sarav. Ser. Math. 1 (1986), 1–40.
* J. Oesterlé, _Nouvelles approches du « théorème » de Fermat_, Séminaire Bourbaki 694 (1988),
  Astérisque 161–162 (1988), 165–186.
* H. Darmon, F. Diamond, R. Taylor, _Fermat's Last Theorem_, in *Current Developments in
  Mathematics 1995*, International Press (1995), 1–154.
-/

public section

namespace TauCeti

open WeierstrassCurve UniqueFactorizationMonoid

/-- *Szpiro's conjecture implies asymptotic Fermat.* If {name}`TauCeti.AlgorithmicSzpiroConjecture`
holds, there is an $`N` such that $`a^n + b^n = c^n` has no solution in positive integers for any
exponent $`n \ge N`. The bound $`N` depends on the constant of Szpiro's conjecture for
$`\varepsilon = 1`, so it is ineffective. -/
theorem AlgorithmicSzpiroConjecture.asymptoticFermat (h : AlgorithmicSzpiroConjecture) :
    AsymptoticFermat := by
  obtain ⟨C, hC⟩ := h.exists_sq_le one_pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  refine asymptoticFermat_iff.2 ⟨k + 5, fun n hn ↦ ?_⟩
  rw [fermatLastTheoremFor_iff_int]
  refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime
    fun a b c ha hb hc hgcd habc ↦ ?_
  obtain ⟨A, B, hAB, -, hB, hprod⟩ := exists_isCoprime_and_mul_mul_add_eq_pow (by omega)
    (isCoprime_of_gcd_eq_one_of_add_pow_eq_pow hgcd habc) habc
  set m := a * b * c
  have hm₀ : m ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  -- `m = a b c` is even, as `2 ∣ B ∣ mⁿ`, so `|m| ≥ 2`; and `rad m ≤ |m|`
  have h2m : (2 : ℤ) ∣ m := Int.prime_two.dvd_of_dvd_pow (n := n)
    (hprod ▸ ((dvd_trans ⟨16, by norm_num⟩ hB).mul_left A).mul_right (A + B))
  have hm₂ : (2 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.2 hm₀) ((dvd_abs _ _).2 h2m)
  have hrad : ((radical m.natAbs : ℕ) : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.radical_le_self_iff.mpr (Int.natAbs_ne_zero.mpr hm₀)
  have hrad₀ : (0 : ℝ) ≤ ((radical m.natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
  -- Szpiro's bound reads `|m| ^ (2 n) ≤ C rad (m) ^ 7 ≤ C |m| ^ 7`
  have key := hC A B hAB (hprod ▸ pow_ne_zero n hm₀)
  have h7 : (6 : ℝ) + 1 = ((7 : ℕ) : ℝ) := by norm_num
  rw [hprod, Int.natAbs_pow, radical_pow _ (by omega), h7, Real.rpow_natCast] at key
  have hpow : |(m : ℝ)| ^ (2 * n) = (((m ^ n : ℤ) : ℝ)) ^ 2 := by
    rw [(even_two_mul n).pow_abs, Int.cast_pow, ← pow_mul, mul_comm]
  have hpos : 0 < |(m : ℝ)| := by linarith
  have hC₀ : 0 ≤ C := by
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 hneg).le (pow_nonneg hrad₀ 7)
    nlinarith [pow_pos hpos (2 * n), hpow]
  have h₁ : |(m : ℝ)| ^ 7 * |(m : ℝ)| ^ (2 * n - 7) ≤ |(m : ℝ)| ^ 7 * C := by
    rw [← pow_add, show 7 + (2 * n - 7) = 2 * n by omega, hpow, mul_comm]
    exact key.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrad₀ hrad 7) hC₀)
  have h₂ := le_of_mul_le_mul_left h₁ (pow_pos hpos 7)
  -- but `C < 2 ^ k ≤ 2 ^ (2 n - 7) ≤ |m| ^ (2 n - 7)`
  have h₃ : (2 : ℝ) ^ k ≤ |(m : ℝ)| ^ (2 * n - 7) :=
    (pow_le_pow_right₀ one_le_two (by omega)).trans (pow_le_pow_left₀ zero_le_two hm₂ _)
  linarith

end TauCeti

end
