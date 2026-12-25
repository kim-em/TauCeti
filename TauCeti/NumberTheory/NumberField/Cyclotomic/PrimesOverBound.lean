/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.RingTheory.Ideal.CountingOver
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower bounds on primes above a rational prime from roots of unity

Let $`E` be a number field containing a primitive $`m`-th root of unity $`\zeta`, and let $`p` be a
rational prime not dividing $`m`. In $`K = \mathbb{Q}(\zeta) \subseteq E`, the cyclotomic splitting
law ({name}`TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient`) relates the number of
primes above $`p` to the multiplicative order of $`p` modulo $`m`, bounded above by the Carmichael
function $`\lambda(m)`. Since every prime of $`\mathcal{O} K` above $`p` extends to a prime of
$`\mathcal{O} E` above $`p`, we obtain
$`\varphi(m) \le \#(\operatorname{primesOver}(p\mathbb{Z}, \mathcal{O} E)) \cdot \lambda(m)`.

In particular, if $`E` contains primitive $`m_1`-th and $`m_2`-th roots of unity for coprime
$`m_1, m_2` both satisfying $`k \cdot \lambda(m_i) < \varphi(m_i)`, then *every* rational prime $`p`
(ramified or not) has strictly more than $`k` primes of $`\mathcal{O} E` lying over it, and
therefore avoids any finite set of at most $`k` prime ideals. Taking $`m_1 = 80` and $`m_2 = 63`
shows that in any number field containing a primitive $`5040`-th root of unity, every rational prime
has at least five primes lying over it.

## Main results

* {forward}`IsPrimitiveRoot.totient_le_ncard_primesOver_mul_carmichael`: for $`p \nmid m`,
  $`\varphi(m) \le \#(\operatorname{primesOver}(p\mathbb{Z}, \mathcal{O} E)) \cdot \lambda(m)`.
* {forward}`IsPrimitiveRoot.dvd_of_ncard_primesOver_mul_carmichael_lt_totient`: contrapositive —
  $`\#(\operatorname{primesOver}(p\mathbb{Z}, \mathcal{O} E)) \cdot \lambda(m) < \varphi(m)` forces
  $`p \mid m`.
* {forward}`IsPrimitiveRoot.lt_ncard_primesOver_of_coprime_carmichael_lt_totient`: coprime levels
  $`m_1`, $`m_2` with $`k \cdot \lambda(m_i) < \varphi(m_i)` force
  $`k < \#(\operatorname{primesOver}(p\mathbb{Z}, \mathcal{O} E))` for every prime $`p`.
* {forward}`IsPrimitiveRoot.exists_mem_primesOver_notMem_of_coprime_carmichael_lt_totient`: under
  the same hypotheses, every prime $`p` has a prime of $`\mathcal{O} E` lying over it outside any
  finite set of size at most $`k`.
* {forward}`IsPrimitiveRoot.four_lt_ncard_primesOver_of_5040`: when $`E` contains a primitive
  $`5040`-th root of unity, every rational prime has strictly more than $`4` primes of
  $`\mathcal{O} E` lying over it.

## Provenance

Adapted and generalized from the source's divisibility lemma under a Carmichael–totient bound and
the source's lemma on the existence of a place above a split prime avoiding a given one in
[src/Lib/GaloisRep/Main/QuadraticStep.lean][QuadraticStep] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[QuadraticStep]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/QuadraticStep.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal NumberField
open scoped NumberField

namespace IsPrimitiveRoot

variable {E : Type*} [Field E] [NumberField E]

/-- If a number field {lean}`E` contains a primitive {lean}`m`-th root of unity and {lean}`p` is a
rational prime not dividing {lean}`m`, then
$`\varphi(m) \le \#(\operatorname{primesOver}(p\mathbb{Z}, \mathcal{O} E)) \cdot \lambda(m)`, where
$`\lambda` is the Carmichael function. -/
theorem totient_le_ncard_primesOver_mul_carmichael {m p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) (hpm : ¬ p ∣ m) :
    m.totient ≤ (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard * ArithmeticFunction.carmichael m := by
  have : NeZero m := ⟨by rintro rfl; exact hpm (dvd_zero p)⟩
  have hp : p.Prime := Fact.out
  let K : IntermediateField ℚ E := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {m} ℚ K := hζ.intermediateField_adjoin_isCyclotomicExtension _
  obtain ⟨x, hx⟩ := ZMod.isUnit_prime_of_not_dvd hp hpm
  have h_order : orderOf (p : ZMod m) ≤ ArithmeticFunction.carmichael m := by
    rw [← hx, orderOf_units, ArithmeticFunction.carmichael_eq_exponent']
    exact Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite x
  have h_sum := TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient (K := K) p hpm
  have h_ncard : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard ≤
      (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard :=
    Ideal.ncard_primesOver_le_ncard_primesOver_of_tower (S := 𝓞 K) (T := 𝓞 E)
      (span {(p : ℤ)}) (Set.toFinite _)
  rw [← h_sum]
  exact Nat.mul_le_mul h_ncard h_order

/-- If a number field {lean}`E` contains a primitive {lean}`m`-th root of unity and a rational prime
{lean}`p` has
$`\#(\operatorname{primesOver}(p\mathbb{Z}, \mathcal{O} E)) \cdot \lambda(m) < \varphi(m)`, then
$`p \mid m`. -/
theorem dvd_of_ncard_primesOver_mul_carmichael_lt_totient {m p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m)
    (hlt : (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard * ArithmeticFunction.carmichael m <
      m.totient) :
    p ∣ m := by
  by_contra hpm
  exact not_le_of_gt hlt (hζ.totient_le_ncard_primesOver_mul_carmichael hpm)

/-- If a number field {lean}`E` contains primitive {lean}`m₁`-th and {lean}`m₂`-th roots of unity
for coprime $`m_1, m_2` with $`k \cdot \lambda(m_i) < \varphi(m_i)` for $`i = 1, 2`, then every
rational prime {lean}`p` has strictly more than {lean}`k` primes of {lean}`𝓞 E` lying over it. -/
theorem lt_ncard_primesOver_of_coprime_carmichael_lt_totient {m₁ m₂ k p : ℕ} [Fact p.Prime]
    {ζ₁ ζ₂ : E} (hζ₁ : IsPrimitiveRoot ζ₁ m₁) (hζ₂ : IsPrimitiveRoot ζ₂ m₂)
    (hcop : m₁.Coprime m₂)
    (hk₁ : k * ArithmeticFunction.carmichael m₁ < m₁.totient)
    (hk₂ : k * ArithmeticFunction.carmichael m₂ < m₂.totient) :
    k < (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard := by
  by_contra hle
  push Not at hle
  have h₁ : p ∣ m₁ := hζ₁.dvd_of_ncard_primesOver_mul_carmichael_lt_totient
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hk₁)
  have h₂ : p ∣ m₂ := hζ₂.dvd_of_ncard_primesOver_mul_carmichael_lt_totient
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) hk₂)
  exact Nat.not_coprime_of_dvd_of_dvd (Fact.out : p.Prime).one_lt h₁ h₂ hcop

/-- Under the coprime Carmichael–totient hypothesis of
{name}`IsPrimitiveRoot.lt_ncard_primesOver_of_coprime_carmichael_lt_totient`, every rational prime
{lean}`p` has a prime ideal of {lean}`𝓞 E` lying over it that avoids any given finite set {lean}`S`
of ideals whose cardinality satisfies $`\operatorname{card}(S) \cdot \lambda(m_i) < \varphi(m_i)`.
-/
theorem exists_mem_primesOver_notMem_of_coprime_carmichael_lt_totient {m₁ m₂ p : ℕ} [Fact p.Prime]
    {ζ₁ ζ₂ : E} (hζ₁ : IsPrimitiveRoot ζ₁ m₁) (hζ₂ : IsPrimitiveRoot ζ₂ m₂)
    (hcop : m₁.Coprime m₂) (S : Finset (Ideal (𝓞 E)))
    (hS₁ : S.card * ArithmeticFunction.carmichael m₁ < m₁.totient)
    (hS₂ : S.card * ArithmeticFunction.carmichael m₂ < m₂.totient) :
    ∃ P ∈ primesOver (span {(p : ℤ)}) (𝓞 E), P ∉ S :=
  Set.exists_mem_notMem_of_ncard_lt_ncard (s := (S : Set (Ideal (𝓞 E))))
    (by
      simpa only [Set.ncard_coe_finset] using
        hζ₁.lt_ncard_primesOver_of_coprime_carmichael_lt_totient hζ₂ hcop hS₁ hS₂)
    S.finite_toSet

/-- If a number field {lean}`E` contains a primitive $`5040`-th root of unity, then every rational
prime {lean}`p` has strictly more than $`4` primes of {lean}`𝓞 E` lying over it. -/
theorem four_lt_ncard_primesOver_of_5040 {p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ 5040) :
    4 < (primesOver (span {(p : ℤ)}) (𝓞 E)).ncard := by
  have hc80 : ArithmeticFunction.carmichael 80 = 4 := by
    have h80 : (80 : ℕ) = 2 ^ 4 * 5 := by norm_num
    rw [h80, ArithmeticFunction.carmichael_mul (by norm_num),
      ArithmeticFunction.carmichael_two_pow_of_ne_two (by norm_num),
      ArithmeticFunction.carmichael_of_prime (by decide)]
    decide
  have hc63 : ArithmeticFunction.carmichael 63 = 6 := by
    have h63 : (63 : ℕ) = 3 ^ 2 * 7 := by norm_num
    rw [h63, ArithmeticFunction.carmichael_mul (by norm_num),
      ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 (by decide) (by norm_num),
      ArithmeticFunction.carmichael_of_prime (by decide)]
    decide
  exact (hζ.pow (by norm_num) (by norm_num : 5040 = 63 * 80))
    |>.lt_ncard_primesOver_of_coprime_carmichael_lt_totient
      (hζ.pow (by norm_num) (by norm_num : 5040 = 80 * 63)) (by norm_num)
      (by rw [hc80]; decide) (by rw [hc63]; decide)

end IsPrimitiveRoot
