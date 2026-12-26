/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Localization.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Minimal primes and localization

This file collects three facts about the localization of a commutative semiring $`A` at a prime $`m`
and the minimal primes below $`m`.

If the localization $`A_m` is a domain, as it is when $`A_m` is a regular local ring, then the
kernel of $`A \to A_m` is a prime contained in every prime $`q \le m`, so it is the only minimal
prime of $`A` contained in $`m`. Consequently every prime $`q \le m` contains every minimal prime
$`P \le m`: the primes below $`m` all lie on the single irreducible component $`V(P)` of
$`\operatorname{Spec} A` through $`m`. This is what makes the height of $`m` a lower bound for the
dimension of that component.

If $`m` is minimal over a radical ideal $`I`, then $`I` generates the maximal ideal of $`A_m`. For a
principal ideal $`I = (f)` with $`A / (f)` reduced, this says that $`f` generates the maximal ideal
of the localization at every prime minimal over $`f`.

If $`p` is minimal over an ideal $`I`, then every element $`x \in p` becomes nilpotent modulo $`I`
in the localization at $`p`: some $`s \notin p` carries a power of $`x` into $`I`. This is how a
property of $`I` preserved under such multipliers passes to the minimal primes over $`I`.

## Main results

* {forward}`TauCeti.le_of_mem_minimalPrimes_of_isDomain_localization`: if $`A_m` is a domain, a
  minimal prime $`P \le m` lies below every prime $`q \le m`.
* {forward}`TauCeti.isCoprime_of_mem_minimalPrimes_of_isDomain_localization`: distinct minimal
  primes are coprime when all maximal localizations are domains.
* {forward}`IsLocalization.AtPrime.map_eq_maximalIdeal_of_mem_minimalPrimes`: if $`m` is minimal
  over a radical ideal $`I`, then $`I` generates the maximal ideal of $`A_m`.
* {forward}`IsLocalization.comap_mem_minimalPrimes_of_krullDimLE_zero`: in a localization at
  non-zero-divisors of Krull dimension zero, such as an Artinian total ring of fractions, every
  prime contracts to a minimal prime.
* {forward}`Ideal.exists_mul_pow_mem_of_mem_minimalPrimes`: if $`p` is minimal over $`I` and
  $`x \in p`, then $`s \cdot x^n \in I` for some $`s \notin p` and some $`n`.
-/

public section

namespace TauCeti

/-- If a localization {lean}`S` of {lean}`A` at a prime {lean}`m` is a domain, then a minimal prime
$`P \le m` of {lean}`A` lies below every prime $`q \le m`. -/
theorem le_of_mem_minimalPrimes_of_isDomain_localization {A : Type*} [CommSemiring A]
    {m P q : Ideal A} [m.IsPrime] [q.IsPrime] (S : Type*) [CommSemiring S] [Algebra A S]
    [IsLocalization.AtPrime S m] [IsDomain S]
    (hP : P ∈ minimalPrimes A) (hPm : P ≤ m) (hqm : q ≤ m) : P ≤ q := by
  have := hP.1.1
  exact (hP.2 ⟨RingHom.ker_isPrime _, bot_le⟩
    (IsLocalization.AtPrime.ker_algebraMap_le S hPm)).trans
    (IsLocalization.AtPrime.ker_algebraMap_le S hqm)

/-- Over a semiring whose localizations at maximal ideals are domains, distinct minimal primes are
coprime: a maximal ideal containing both would contain two minimal primes of a local domain. -/
theorem isCoprime_of_mem_minimalPrimes_of_isDomain_localization {A : Type*} [CommSemiring A]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDomain (Localization.AtPrime m)) {P Q : Ideal A}
    (hP : P ∈ minimalPrimes A) (hQ : Q ∈ minimalPrimes A) (hPQ : P ≠ Q) : IsCoprime P Q := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have := h m
  have := hP.1.1
  have := hQ.1.1
  exact hPQ (le_antisymm
    (le_of_mem_minimalPrimes_of_isDomain_localization (Localization.AtPrime m)
      hP (le_sup_left.trans hle) (le_sup_right.trans hle))
    (le_of_mem_minimalPrimes_of_isDomain_localization (Localization.AtPrime m)
      hQ (le_sup_right.trans hle) (le_sup_left.trans hle)))

end TauCeti

namespace IsLocalization.AtPrime

/-- If a prime {lean}`q` is minimal over a radical ideal {lean}`I`, then {lean}`I` generates the
maximal ideal of the localization of {lean}`R` at {lean}`q`. -/
theorem map_eq_maximalIdeal_of_mem_minimalPrimes {R : Type*} [CommSemiring R] {I q : Ideal R}
    [q.IsPrime] (A : Type*) [CommSemiring A] [Algebra R A] [IsLocalization.AtPrime A q]
    [IsLocalRing A] (hI : I.IsRadical) (hIq : q ∈ I.minimalPrimes) :
    I.map (algebraMap R A) = IsLocalRing.maximalIdeal A := by
  rw [← map_eq_maximalIdeal q A, ← radical_map_of_mem_minimalPrimes (A := A) q I hIq,
    ← IsLocalization.map_radical q.primeCompl A, hI.radical]

end IsLocalization.AtPrime

namespace IsLocalization

/-- In a localization at non-zero-divisors of Krull dimension zero, such as an Artinian total ring
of fractions, every prime contracts to a minimal prime of the original ring. -/
theorem comap_mem_minimalPrimes_of_krullDimLE_zero {R : Type*} [CommRing R] {M : Submonoid R}
    (hM : M ≤ nonZeroDivisors R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    [Ring.KrullDimLE 0 S] (p : Ideal S) [p.IsPrime] :
    p.comap (algebraMap R S) ∈ minimalPrimes R := by
  have h := minimalPrimes_comap M S (⊥ : Ideal S)
  rw [Ideal.comap_bot_of_injective _ (IsLocalization.injective S hM)] at h
  exact (h ▸ ⟨p, Ideal.mem_minimalPrimes_of_krullDimLE_zero p, rfl⟩ :
    p.comap (algebraMap R S) ∈ (⊥ : Ideal R).minimalPrimes)

end IsLocalization

namespace Ideal

/-- Every element {lean}`x` of a prime {lean}`p` minimal over an ideal {lean}`I` has a power that a
multiplier outside {lean}`p` carries into {lean}`I`: some $`s \notin p` and $`n` have
$`s \cdot x^n \in I`. Equivalently, the image of {lean}`x` in the localization at {lean}`p` is
nilpotent modulo {lean}`I`. -/
theorem exists_mul_pow_mem_of_mem_minimalPrimes {R : Type*} [CommSemiring R] {I p : Ideal R}
    (hp : p ∈ I.minimalPrimes) {x : R} (hx : x ∈ p) : ∃ s ∉ p, ∃ n : ℕ, s * x ^ n ∈ I := by
  have := hp.isPrime
  obtain ⟨n, hn⟩ : algebraMap R (Localization.AtPrime p) x ∈
      (I.map (algebraMap R (Localization.AtPrime p))).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ p I hp]
    exact mem_map_of_mem _ hx
  rw [← map_pow, IsLocalization.mem_map_algebraMap_iff p.primeCompl] at hn
  obtain ⟨⟨⟨a, ha⟩, t⟩, h⟩ := hn
  rw [← map_mul, IsLocalization.eq_iff_exists p.primeCompl] at h
  obtain ⟨u, hu⟩ := h
  refine ⟨u * t, (u * t).property, n, ?_⟩
  have h : ((u * t : p.primeCompl) : R) * x ^ n = u * a := by
    rw [Submonoid.coe_mul, ← hu]
    ring
  exact h ▸ I.mul_mem_left _ ha

end Ideal
