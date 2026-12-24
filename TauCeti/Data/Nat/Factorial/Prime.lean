/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Multiplicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Prime divisibility and multiplicities of factorials

## Main results

* {forward}`Nat.Prime.sq_dvd_factorial_iff`: the square of a prime $`p` divides $`n!` if and only if
  $`2 \cdot p \le n`.
* {forward}`Nat.Prime.factorial_mul_eq_pow_of_ordCompl_mul_eq_pow`: in a semiring,
  $`n! \cdot y = p^n` as soon as
  {forward_lean}`ordCompl[p] (Nat.factorial n) * y = p ^ (n - (Nat.factorial n).factorization p)`;
  so the prime-to-$`p` part of $`n!` determines $`p^n / n!`.

This is the square analogue of Mathlib's
{name (scope := "Mathlib.Data.Nat.Prime.Factorial")}`Nat.Prime.dvd_factorial`. In particular $`p^2`
does not divide $`p!`, the order of the permutation group on $`p` points, so it does not divide the
order of any of its subgroups.

## Factorial multiplicity bounds

* {forward}`TauCeti.div_le_multiplicity_factorial`:
  {forward_lean}`n / p ≤ multiplicity p (Nat.factorial n)` for $`p \ne 1`.
* {forward}`Nat.multiplicity_factorial_le_ascFactorial`: the multiplicity in a positive rising
  factorial is at least that in the factorial of its length.
* {forward}`Nat.multiplicity_factorial_le_add_ascFactorial`: the bound for the multiplicity lost
  when truncating a factorial by a fixed length.
* {forward}`Nat.multiplicity_factorial_add_le` and {forward}`Nat.multiplicity_factorial_add_add_le`:
  the prime multiplicity lost when splitting a factorial into two or three factorials is bounded by
  one or two copies, respectively, of the base-prime logarithm of the total.

The three-summand bound follows the source's auxiliary lemma on three-summand factorials in
[grh/src/New/Derivatives/Sharpness/NearPairs.lean][NearPairs] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at revision [72fead1][grhlean-72fead1].

[NearPairs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/NearPairs.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Nat.Prime

/-- The square of a prime {lean}`p` divides $`n!` if and only if $`2 \cdot p \le n`. -/
theorem sq_dvd_factorial_iff {p n : ℕ} (hp : p.Prime) : p ^ 2 ∣ n ! ↔ 2 * p ≤ n := by
  have h2p : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hp.two_le
  rcases lt_or_ge n (p ^ 2) with hn | hn
  · rw [hp.pow_dvd_factorial_iff (Nat.log_lt_of_lt_pow' two_ne_zero hn)]
    simp [Nat.le_div_iff_mul_le hp.pos]
  · exact iff_of_true (Nat.dvd_factorial (pow_pos hp.pos 2) hn) (h2p.trans hn)

/-- In a semiring, {lean}`n ! * y = p ^ n` as soon as {forward_lean}`ordCompl[p] n ! * y` is
{lean}`p ^ (n - (n !).factorization p)`, since
{lean}`n ! = p ^ (n !).factorization p * ordCompl[p] n !` and {lean}`(n !).factorization p ≤ n`. -/
theorem factorial_mul_eq_pow_of_ordCompl_mul_eq_pow {R : Type*} [Semiring R] {p n : ℕ}
    (hp : p.Prime) {y : R} (hy : (ordCompl[p] n ! : R) * y = p ^ (n - (n !).factorization p)) :
    (n ! : R) * y = p ^ n := by
  have hle : (n !).factorization p ≤ n :=
    (factorization_factorial_le_div_pred hp n).trans (div_le_self _ _)
  have hfac : (p : R) ^ (n !).factorization p * (ordCompl[p] n ! : R) = n ! := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → R) (ordProj_mul_ordCompl_eq_self (n !) p)
  rw [← hfac, mul_assoc, hy, ← pow_add, Nat.add_sub_cancel' hle]

end Nat.Prime

namespace TauCeti

/-- The factorial of {lean}`n` contains at least $`n / p` factors of every natural base $`p \ne 1`,
including composite bases and the zero base. -/
theorem div_le_multiplicity_factorial {p n : ℕ} (hp : p ≠ 1) :
    n / p ≤ multiplicity p n.factorial := by
  rcases p.eq_zero_or_pos with rfl | hp0
  · simp
  have hpow (k : ℕ) : p ^ k ∣ (p * k).factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_dvd_mul ih (Nat.dvd_factorial hp0 le_rfl)).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  apply (Nat.pow_dvd_iff_le_multiplicity hp (Nat.factorial_ne_zero n)).mp
  exact (hpow (n / p)).trans (Nat.factorial_dvd_factorial (by
    simpa only [Nat.mul_comm] using Nat.div_mul_le_self n p))

end TauCeti

namespace Nat

/-- A rising factorial starting at $`m + 1` has at least the multiplicity of the factorial of
its length, at any natural base {lean}`p`. -/
theorem multiplicity_factorial_le_ascFactorial {p : ℕ} (m n : ℕ) :
    multiplicity p n.factorial ≤ multiplicity p ((m + 1).ascFactorial n) := by
  by_cases hp : p = 1
  · simp [hp]
  exact (Nat.pow_dvd_iff_le_multiplicity hp (Nat.ascFactorial_pos m n).ne').mp
    ((pow_multiplicity_dvd ..).trans (Nat.factorial_dvd_ascFactorial _ _))

/-- The prime multiplicity lost by truncating {lean}`l` by {lean}`n` is at most that of the rising
factorial of length {lean}`n` starting at $`l - n + 1`, including when $`l < n`. -/
theorem multiplicity_factorial_le_add_ascFactorial {p : ℕ} [hp : Fact p.Prime] (l n : ℕ) :
    multiplicity p l.factorial ≤ multiplicity p (l - n).factorial +
      multiplicity p ((l - n + 1).ascFactorial n) := by
  have hfin : FiniteMultiplicity p ((l - n).factorial * (l - n + 1).ascFactorial n) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one,
      Nat.mul_pos (Nat.factorial_pos _) (Nat.ascFactorial_pos (l - n) n)⟩
  rw [← _root_.multiplicity_mul hp.out.prime hfin, Nat.factorial_mul_ascFactorial,
    Nat.sub_add_eq_max]
  exact (Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Nat.factorial_ne_zero _)).mp
    ((pow_multiplicity_dvd ..).trans (Nat.factorial_dvd_factorial (le_max_left _ _)))

/-- The multiplicity of a prime in the factorial of a sum is bounded by the two factorial
multiplicities plus the logarithm of the sum. -/
theorem multiplicity_factorial_add_le {p : ℕ} [hp : Fact p.Prime] (i j : ℕ) :
    multiplicity p (i + j).factorial ≤
    multiplicity p i.factorial + multiplicity p j.factorial + Nat.log p (i + j) := by
  have hchoose := Nat.factorization_choose_le_log (p := p) (n := i + j) (k := j)
  have hc := (Nat.choose_pos (Nat.le_add_left j i)).ne'
  simp only [Nat.multiplicity_eq_factorization hp.out]
  rw [← Nat.add_choose_mul_factorial_mul_factorial i j,
    Nat.factorization_mul (Nat.mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul hc (Nat.factorial_ne_zero _), add_apply, add_apply]
  omega

/-- Splitting a factorial into three summands loses at most twice the base-prime logarithm
of their total from its prime multiplicity. -/
theorem multiplicity_factorial_add_add_le {p : ℕ} [Fact p.Prime] (u v w : ℕ) :
    multiplicity p (u + v + w)! ≤
      multiplicity p u.factorial + multiplicity p v.factorial + multiplicity p w.factorial +
        2 * Nat.log p (u + v + w) := by
  have hlog := Nat.log_mono_right (b := p) (Nat.le_add_right (u + v) w)
  have huv := multiplicity_factorial_add_le (p := p) u v
  have huvw := multiplicity_factorial_add_le (p := p) (u + v) w
  omega

end Nat
