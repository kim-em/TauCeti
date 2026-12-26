/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.RingTheory.Perfect.Localization
import TauCeti.RingTheory.Valuation.ValuationRing.AdicComplete
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Localizations of integral perfectoid valuation rings

Let $`V` be a valuation ring which is integral perfectoid, and let $`\mathfrak{q}` be a prime of
$`V`, nonzero when $`p \ne 0` in $`V`. Then the localization $`V_{\mathfrak{q}}` is integral
perfectoid; it is a valuation ring by {name}`TauCeti.ValuationRing.of_isLocalization`.

If $`p = 0` in $`V`, then $`V` is a perfect ring, and so is every localization of it. Otherwise $`V`
is complete for some nonzero $`\pi` with $`\pi^p \mid p`, and $`\pi \in \mathfrak{q}` because
$`\mathfrak{q} \ne 0` and $`V` is $`\pi`-adically separated. Then $`V_{\mathfrak{q}}` is
$`\pi`-adically complete, $`\pi` is a nonzerodivisor of the domain $`V_{\mathfrak{q}}`, and relative
Frobenius $`V_{\mathfrak{q}} / \pi \to V_{\mathfrak{q}} / \pi^p` is bijective:

* it is surjective because it is on $`V` and $`\pi \in \mathfrak{q}`
  ({name}`TauCeti.frobeniusModPow_surjective_of_isLocalization_atPrime`);
* it is injective because the valuation ring $`V_{\mathfrak{q}}` is integrally closed, so that
  $`\pi^p \mid y^p` forces $`\pi \mid y`.

Bhatt–Morrow–Scholze's criterion
({name (full := TauCeti.Perfectoid.IsIntegralPerfectoid.of_bijective_frobeniusModPow)}`IsIntegralPerfectoid.of_bijective_frobeniusModPow`)
concludes.

The zero prime must be excluded when $`p \ne 0`: then $`V_0` is the fraction field of $`V`, in which
$`p` is a unit, and a nonzero ring in which $`p` is a unit is not $`p`-adically separated. In an
integral perfectoid valuation ring $`V` with $`p \ne 0`, which is $`\pi`-adically separated with
$`\pi^p \mid p`, the nonzero primes are those containing $`p`, and the smallest of them,
$`\sqrt{pV}`, gives the rank-one localization of $`V`.

## Main results

* {forward}`TauCeti.Perfectoid.IsIntegralPerfectoid.of_isLocalization_atPrime`: the localization of
  an integral perfectoid valuation ring at a prime, nonzero unless $`p = 0`, is integral perfectoid.

## References

* K. Česnavičius, P. Scholze, _Purity for flat cohomology_, proof of Proposition 2.1.9, third
  paragraph.
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.10.
-/

public section

open Ideal

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

variable {p : ℕ} [Fact p.Prime] {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [IsIntegralPerfectoid p V]

/-- *Localizations of integral perfectoid valuation rings.* Let {lean}`V` be an integral perfectoid
valuation ring and $`\mathfrak{q}` a prime of {lean}`V` which is nonzero unless $`p = 0` in
{lean}`V`. Then the localization of {lean}`V` at $`\mathfrak{q}` is integral perfectoid. -/
theorem of_isLocalization_atPrime (q : Ideal V) [q.IsPrime] (hq : (p : V) = 0 ∨ q ≠ ⊥)
    (S : Type*) [CommRing S] [Algebra V S] [IsLocalization.AtPrime S q] :
    IsIntegralPerfectoid p S := by
  have hp := (Fact.out : p.Prime)
  have : IsDomain S := IsLocalization.isDomain_of_atPrime S q
  by_cases hp0 : (p : V) = 0
  · -- In characteristic `p`, `V` is perfect, hence so is its localization.
    have := (CharP.charP_iff_prime_eq_zero hp).mpr hp0
    have := (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast (algebraMap V S), hp0, map_zero] : (p : S) = 0)
    have := perfectRing (p := p) (A := V)
    have := IsLocalization.perfectRing p q.primeCompl S
    exact of_perfectRing p S
  obtain ⟨π, hπp, hπc⟩ := exists_adic_element (p := p) (A := V)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, zero_dvd_iff] at hπp
    exact hp0 hπp
  have hπq : π ∈ q := PreValuationRing.mem_of_isHausdorff_of_ne_bot (hq.resolve_left hp0)
  have := ValuationRing.isAdicComplete_of_isLocalization_atPrime hπq S
  have : _root_.ValuationRing S := ValuationRing.of_isLocalization q.primeCompl S
  have hdvd : algebraMap V S π ^ p ∣ (p : S) := by
    simpa only [map_pow, map_natCast] using map_dvd (algebraMap V S) hπp
  refine of_bijective_frobeniusModPow (hdvd := hdvd) (mem_nonZeroDivisors_of_ne_zero
    ((map_ne_zero_iff _ (IsLocalization.injective S q.primeCompl_le_nonZeroDivisors)).mpr hπ0))
    ⟨(frobeniusModPow_injective_iff hdvd).mpr fun _ ↦
      (IsIntegrallyClosed.pow_dvd_pow_iff hp.ne_zero).mp,
      frobeniusModPow_surjective_of_isLocalization_atPrime hπp (frobeniusModPow_surjective hπp)
        hπq hdvd⟩

end TauCeti.Perfectoid.IsIntegralPerfectoid
