/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Fintype
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.PrimitivePrimeDivisors.Zsigmondy
import scripts.DocRoles

set_option doc.verso true

/-!
# Moduli with prescribed order of a residue and without $`-1` among its powers

Let $`l \ge 2` and $`s \ge 1` be natural numbers. There is a modulus $`N`, all of whose prime
factors exceed any given bound, such that the multiplicative order $`r` of $`l` modulo $`N` is
divisible by $`s` and $`-1` is not a power of $`l` modulo $`N`. In particular, when $`r` is even,
$`N \nmid l^{r / 2} + 1`. Taking the bound large makes $`N` odd, larger than any given number, and
prime to $`l` and to any given nonzero integer.

Such moduli are the auxiliary moduli of the Dwork switching argument. For a prime $`l`, the field
$`\mathbb{F}_l(\zeta_N)` has degree $`r` over $`\mathbb{F}_l`, so every finite field of
characteristic $`l` whose degree divides $`s` embeds in it; the condition on $`-1` selects the
special linear rather than the unitary case for the residual monodromy.

A prime modulus never has both properties once $`r` is even: modulo a prime, an element of order
$`2 \cdot m` has $`m`-th power $`-1` ({name}`TauCeti.pow_eq_neg_one_of_orderOf_eq_two_mul`).

## Main results

* {forward}`TauCeti.exists_dvd_orderOf_natCast_and_pow_ne_neg_one`: for $`l \ne 1`, $`s \ne 0` and a
  bound $`B`, there is a modulus $`N` whose prime factors all exceed $`B`, with $`s` dividing the
  order of $`l` modulo $`N` and no power of $`l` equal to $`-1` modulo $`N`.
* {forward}`TauCeti.exists_odd_coprime_dvd_orderOf_natCast_and_pow_ne_neg_one`: for $`l \ge 2`, the
  modulus can moreover be taken odd, larger than $`B`, and prime to $`l \cdot m` for any $`m \ne 0`.

## Implementation notes

The modulus is a product $`p_1 \cdot p_2` of two primes, given by the Bang–Zsigmondy theorem in its
multiplicative-order form ({name}`TauCeti.exists_prime_orderOf_eq_iff`). The order of $`l` modulo
$`p_1` is a multiple of $`4 \cdot s`, which gives the divisibility, and its order modulo $`p_2` is
odd, so no power of $`l` is $`-1` modulo $`p_2` ({name}`TauCeti.pow_ne_neg_one_of_odd_orderOf`).
Both orders are chosen larger than the bound, and each prime exceeds the order of $`l` modulo it.

## References

* \[L. Qian, _Potential automorphy for $`\operatorname{GL}_n`_, Invent. Math. 231 (2023),
  1239–1275\], Lemma 2.3; pp. 8–9 of arXiv:2104.09761v1.
* \[T. Barnet-Lamb, D. Geraghty, M. Harris and R. Taylor, *A family of Calabi–Yau varieties and
  potential automorphy II*, Publ. Res. Inst. Math. Sci. 47 (2011), 29–98\], Lemma 6.1, p. 40 of
  the author's copy.
-/

public section

namespace TauCeti

/-- For $`l \ne 1`, $`s \ne 0` and any bound {lean}`B`, there is a modulus $`N` whose prime factors
all exceed {lean}`B`, such that {lean}`s` divides the multiplicative order of {lean}`l` modulo $`N`
and no power of {lean}`l` is $`-1` modulo $`N`. In particular, when that order $`r` is even,
$`N \nmid l^{r / 2} + 1`.

Both hypotheses are needed: $`l = 1` has order $`1`, which $`s = 2` does not divide, and for
$`s = 0`, $`l = 2` and $`B = 2` the residue of {lean}`l` would have to be a non-unit, impossible
when every prime factor of $`N` exceeds {lean}`l`. For $`l = 0` the order is $`0` (the residue is
not a unit), so the statement says nothing about orders there. -/
theorem exists_dvd_orderOf_natCast_and_pow_ne_neg_one {l s : ℕ} (hl : l ≠ 1) (hs : s ≠ 0)
    (B : ℕ) :
    ∃ N : ℕ, (∀ p : ℕ, p.Prime → p ∣ N → B < p) ∧ s ∣ orderOf (l : ZMod N) ∧
      ∀ j : ℕ, (l : ZMod N) ^ j ≠ -1 := by
  obtain rfl | hl₂ : l = 0 ∨ 2 ≤ l := by omega
  · -- For `l = 0`, any prime `N > max B 2` works, as `0` has order `0` modulo `N`.
    obtain ⟨N, hNB, hN⟩ := Nat.exists_infinite_primes (B + 3)
    have : Fact (1 < N) := ⟨by omega⟩
    have : Fact (2 < N) := ⟨by omega⟩
    refine ⟨N, fun p hp hpN => ?_, by rw [Nat.cast_zero, orderOf_zero]; exact dvd_zero s,
      fun j => ?_⟩
    · rw [(Nat.prime_dvd_prime_iff_eq hp hN).1 hpN]
      omega
    · rcases j with _ | j
      · simpa using ZMod.neg_one_ne_one.symm
      · simp
  -- Primes at which `l` has order `4 * s * (B + 1)` and the odd order `2 * B + 3`.
  have hsB : B + 1 ≤ s * (B + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hs)
  obtain ⟨p₁, hp₁, ho₁⟩ := (exists_prime_orderOf_eq_iff (n := 4 * (s * (B + 1))) hl₂
    (by omega)).2 ⟨fun h => absurd h.1 (by omega), fun h => absurd h.2 (by omega)⟩
  obtain ⟨p₂, hp₂, ho₂⟩ := (exists_prime_orderOf_eq_iff (n := 2 * B + 3) hl₂
    (by omega)).2 ⟨fun h => absurd h.1 (by omega), fun h => absurd h.2 (by omega)⟩
  -- Each prime exceeds the order of `l` modulo it.
  have hB₁ : 4 * (s * (B + 1)) < p₁ := ho₁ ▸ ZMod.orderOf_lt hp₁.one_lt _
  have hB₂ : 2 * B + 3 < p₂ := ho₂ ▸ ZMod.orderOf_lt hp₂.one_lt _
  refine ⟨p₁ * p₂, fun p hp hpN => ?_, ?_, fun j hj => ?_⟩
  · rcases (Nat.Prime.dvd_mul hp).1 hpN with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp₁).1 h]
      omega
    · rw [(Nat.prime_dvd_prime_iff_eq hp hp₂).1 h]
      omega
  · -- The order modulo `p₁` is a multiple of `s` and divides the order modulo `p₁ * p₂`.
    have h₁ := ZMod.orderOf_natCast_dvd_orderOf_natCast (dvd_mul_right p₁ p₂) l
    rw [ho₁] at h₁
    exact (Dvd.intro (4 * (B + 1)) (by ring)).trans h₁
  · -- Reducing modulo `p₂`, a power of `l` would be `-1` although `l` has odd order there.
    have : Fact (2 < p₂) := ⟨by omega⟩
    have hj₂ : (l : ZMod p₂) ^ j = -1 := by
      simpa using congrArg (ZMod.castHom (dvd_mul_left p₂ p₁) (ZMod p₂)) hj
    exact pow_ne_neg_one_of_odd_orderOf ZMod.neg_one_ne_one (by rw [ho₂]; exact ⟨B + 1, by ring⟩)
      j hj₂

/-- For $`l \ge 2`, $`s \ne 0`, $`m \ne 0` and any bound {lean}`B`, there is an odd modulus
$`N > B`, prime to $`l \cdot m`, such that {lean}`s` divides the multiplicative order of {lean}`l`
modulo $`N` and no power of {lean}`l` is $`-1` modulo $`N`. In particular, when that order $`r` is
even, $`N \nmid l^{r / 2} + 1`.

Taking {lean}`m` to be the product of a finite set $`S` of primes makes $`N` divisible by no prime
of $`S` and, as $`N` is prime to {lean}`l`, by {lean}`l` neither.

The hypotheses on {lean}`l` and {lean}`m` are needed: for $`l = 0` or $`m = 0`, only $`N = 1` is
prime to $`l \cdot m`, and modulo $`1` the power $`l^0` is $`-1`; for $`l = 1`, the order is $`1`,
which $`s = 2` does not divide. For $`s = 0`, the order of {lean}`l` would have to be $`0`,
impossible for $`N` prime to {lean}`l`. -/
theorem exists_odd_coprime_dvd_orderOf_natCast_and_pow_ne_neg_one {l s m : ℕ} (hl : 2 ≤ l)
    (hs : s ≠ 0) (hm : m ≠ 0) (B : ℕ) :
    ∃ N : ℕ, Odd N ∧ B < N ∧ N.Coprime (l * m) ∧ s ∣ orderOf (l : ZMod N) ∧
      ∀ j : ℕ, (l : ZMod N) ^ j ≠ -1 := by
  obtain ⟨N, hN, hdvd, hneg⟩ :=
    exists_dvd_orderOf_natCast_and_pow_ne_neg_one (by omega : l ≠ 1) hs (B + l + m + 2)
  -- No prime factor of `N` is at most `B + l + m + 2`, in particular `2` is not one.
  have h2 : ¬2 ∣ N := fun h => by have := hN 2 Nat.prime_two h; omega
  have hN0 : N ≠ 0 := by rintro rfl; exact h2 (dvd_zero 2)
  -- `N ≠ 1`, since modulo `1` the power `l ^ 0` is `-1`.
  have hN1 : N ≠ 1 := by
    rintro rfl
    exact hneg 0 (Subsingleton.elim _ _)
  refine ⟨N, Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h2), ?_,
    Nat.coprime_of_dvd fun p hp hpN hplm => ?_, hdvd, hneg⟩
  · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN1
    have := hN p hp hpN
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hpN
    omega
  · have := hN p hp hpN
    rcases (Nat.Prime.dvd_mul hp).1 hplm with h | h
    · have := Nat.le_of_dvd (by omega) h
      omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h
      omega

end TauCeti
