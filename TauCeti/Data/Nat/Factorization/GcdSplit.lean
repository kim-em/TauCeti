/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Data.Nat.GCD
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a gcd at a prime

For a base $`p` coprime to $`m'` and $`n'`, {name}`Nat.gcd_pow_mul_pow_mul` (in
{module}`TauCeti.Data.Nat.GCD`) splits the gcd as
$`\gcd(p^a \cdot m', p^b \cdot n') = \gcd(m', n') \cdot p^{\min(a, b)}`.
{forward}`Nat.gcd_eq_gcd_ordCompl_mul_pow_min` is its canonical factorization instance, where the
splitting is the one {forward_lean (ns := Nat)}`ordProj[p] m` and
{forward_lean (ns := Nat)}`ordCompl[p] m` perform. The canonical form is stated for every $`p`: when
$`p` is not prime, both factorization exponents are zero and both complements are the numbers
themselves, so it holds trivially. Passing to $`p`-free parts commutes with the gcd
({forward}`Nat.ordCompl_gcd`). Together with
{name (scope := "TauCeti.Data.Nat.Factorization.Basic")}`TauCeti.ordCompl_lt_self_iff`, this shows
that passing to the $`p`-free parts strictly shrinks the gcd exactly when
{forward_lean}`p ∈ (Nat.gcd m n).primeFactors`, which lets an induction on the gcd terminate. Prime
divisibility alone does not suffice: every prime divides {lean}`Nat.gcd 0 0 = 0`, but
{forward_lean}`ordCompl[p] 0 = 0`, so the gcd does not shrink when $`m = n = 0`.

## Main results

* {forward}`Nat.gcd_eq_gcd_ordCompl_mul_pow_min`: the gcd splits at $`p` via
  {forward_lean (ns := Nat)}`ordProj[p] n`/{forward_lean (ns := Nat)}`ordCompl[p] n`, for any $`p`
  (trivially when $`p` is not prime).
* {forward}`Nat.ordCompl_gcd`: removing the $`p`-part commutes with the gcd.
* {forward}`Nat.coprime_iff_coprime_ordCompl`: coprimality to $`n` splits into a condition at $`p`
  and coprimality to the $`p`-free part of $`n`, for any $`p`.
* {forward}`Nat.gcd_mul_eq_of_factorization_le`: multiplying $`c` by $`d` does not change
  {forward_lean (ns := Nat)}`gcd n c` when every prime dividing $`d` already divides $`c` at least
  as often as it divides $`n`.
* {forward}`Nat.gcd_mul_prime_eq_of_factorization_le`: the specialization to multiplying $`c` by a
  prime $`p`.
-/

public section

namespace Nat

/-- *The gcd splits at a prime, canonically*: for nonzero {lean}`m` and {lean}`n` and any {lean}`p`,

{lean}`gcd m n = gcd (ordCompl[p] m) (ordCompl[p] n) * p ^ min (m.factorization p) (n.factorization p)`.

For a prime {lean}`p` the exponents are the {lean}`p`-adic valuations and the complements the
{lean}`p`-free parts, so this is the gcd of the {lean}`p`-free parts times {lean}`p` to the smaller
valuation. For {lean}`p` not prime both exponents are zero and the complements are {lean}`m` and
{lean}`n` themselves, so the identity is trivial. -/
theorem gcd_eq_gcd_ordCompl_mul_pow_min {p m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Nat.gcd m n = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) *
      p ^ min (m.factorization p) (n.factorization p) := by
  by_cases hp : p.Prime
  · conv_lhs =>
      rw [← Nat.ordProj_mul_ordCompl_eq_self m p, ← Nat.ordProj_mul_ordCompl_eq_self n p]
    exact gcd_pow_mul_pow_mul (Nat.coprime_ordCompl hp hm) (Nat.coprime_ordCompl hp hn)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- *Removing the {lean}`p`-part commutes with the gcd*: for any {lean}`p`, {lean}`m` and {lean}`n`,

{lean}`ordCompl[p] (gcd m n) = gcd (ordCompl[p] m) (ordCompl[p] n)`.

For {lean}`p` not prime every {lean}`(ordCompl[p] ·)` is the identity, and if {lean}`m` or {lean}`n`
is $`0` both sides are the {lean}`p`-free part of the other argument ({lean}`ordCompl[p] 0 = 0`). -/
theorem ordCompl_gcd (m n p : ℕ) :
    ordCompl[p] (Nat.gcd m n) = Nat.gcd (ordCompl[p] m) (ordCompl[p] n) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hp : p.Prime
  · rw [gcd_eq_gcd_ordCompl_mul_pow_min (p := p) hm hn, mul_comm,
      Nat.ordCompl_pow_mul_of_not_dvd _ hp]
    exact fun h ↦ Nat.not_dvd_ordCompl hp hm (h.trans (Nat.gcd_dvd_left _ _))
  · simp [Nat.ordCompl_of_not_prime _ _ hp]

/-- *Coprimality splits at a prime.* Writing $`n = p^e \cdot n'` with $`p \nmid n'`, the number
{lean}`m` is coprime to {lean}`n` exactly when $`p \mid m` forces $`e = 0` and {lean}`m` is coprime
to $`n'`. For {lean}`p` not prime the exponent is $`0` and $`n' = n`, so the statement holds
trivially. -/
theorem coprime_iff_coprime_ordCompl {p m n : ℕ} :
    m.Coprime n ↔ (p ∣ m → n.factorization p = 0) ∧ m.Coprime (ordCompl[p] n) := by
  by_cases hp : p.Prime
  · conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    rw [Nat.coprime_mul_iff_right]
    refine and_congr_left' ?_
    rcases eq_or_ne (n.factorization p) 0 with he | he
    · simp [he]
    · rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he), Nat.coprime_comm,
        hp.coprime_iff_not_dvd]
      simp [he]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Multiplying {lean}`c` by {lean}`d` does not change its gcd with a nonzero {lean}`n` when every
prime dividing {lean}`d` already divides {lean}`c` at least as often as it divides {lean}`n`. Holds
for $`c = 0` ($`0 \cdot d = 0`) and for $`d = 0` (every prime divides $`0`, so $`n \mid c` and both
gcds equal {lean}`n`). -/
theorem gcd_mul_eq_of_factorization_le {n c d : ℕ} (hn : n ≠ 0)
    (h : ∀ p, p.Prime → p ∣ d → n.factorization p ≤ c.factorization p) :
    n.gcd (c * d) = n.gcd c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne d 0 with rfl | hd
  · rw [mul_zero, Nat.gcd_zero_right,
      Nat.gcd_eq_left ((Nat.factorization_prime_le_iff_dvd hn hc).1 fun p hp ↦ h p hp (dvd_zero p))]
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hn) (Nat.gcd_ne_zero_left hn)
  intro q
  rw [Nat.factorization_gcd hn (mul_ne_zero hc hd), Nat.factorization_gcd hn hc,
    Nat.factorization_mul hc hd]
  simp only [Finsupp.inf_apply, add_apply]
  by_cases hq : q.Prime ∧ q ∣ d
  · have := h q hq.1 hq.2
    omega
  · rw [(Nat.factorization_eq_zero_iff d q).2 (by tauto), add_zero]

/-- Multiplying {lean}`c` by a prime {lean}`p` does not change its gcd with a nonzero {lean}`n` when
{lean}`p` divides {lean}`c` at least as often as it divides {lean}`n`: the exponent of {lean}`p` in
the gcd is already that of {lean}`n`. -/
theorem gcd_mul_prime_eq_of_factorization_le {n c p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : n.factorization p ≤ c.factorization p) : n.gcd (c * p) = n.gcd c :=
  gcd_mul_eq_of_factorization_le hn fun _ hq hqp ↦
    (Nat.prime_dvd_prime_iff_eq hq hp).1 hqp ▸ h

end Nat

end
