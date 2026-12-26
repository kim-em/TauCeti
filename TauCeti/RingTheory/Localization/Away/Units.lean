/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Multiplicity
import TauCeti.GroupTheory.MonoidLocalization.Away
import TauCeti.RingTheory.Ideal.GoingUp
import scripts.DocRoles

set_option doc.verso true

/-!
# Units of localizations away from primes and products of primes

In a commutative semiring, the units of the localization away from a regular prime element $`p` are
precisely the products $`u \cdot p^k` with $`u \in R^x` and $`k \in \mathbb{Z}`. More generally,
when $`f` is regular and associated to a finite product $`\prod_{i \in s} p(i)` of primes (not
necessarily distinct), an element $`x` of {name}`Localization.Away` $`f` is a unit if and only if
clearing a power $`f^n` yields $`u \cdot \prod_{i \in s} p(i)^{k(i)}` for some unit $`u \in R^x`
and exponents $`k : \iota \to \mathbb{N}`.

In particular, for a regular prime $`p`, an element not divisible by $`p` is already a unit if it
becomes a unit after inverting $`p`, allowing invertibility off a regular prime divisor to descend
to the original ring. In a domain, two elements with the same finite multiplicity of a prime $`p`
are associated as soon as they become associated after inverting $`p`: the only new units are
powers of $`p`, which comparing multiplicities rules out.

A prime element becomes a unit in the localization away from any element $`x` exactly when it
divides $`x`. The same criterion holds for a prime element of a ring $`B` in a localization of an
integral extension of $`B` away from an element of $`B`.

## Main results

* {forward}`Prime.isUnit_of_isUnit_away_of_not_dvd`: inverting a regular prime only turns its
  multiples into new units.
* {forward}`IsLocalization.Away.isUnit_iff_exists_mul_pow_eq_finsetProd`: unit criterion in a
  localization away from a regular element associated to a finite product of primes.
* {forward}`IsLocalization.Away.algebraMap_isUnit_iff_dvd_of_prime`: a prime becomes a unit in the
  localization away from $`x` exactly when it divides $`x`.
* {forward}`IsLocalization.Away.algebraMap_isUnit_iff_dvd_of_prime_of_isIntegral`: the criterion for
  a prime of $`B` in a localization of an integral extension of $`B`.
* {forward}`IsLocalization.Away.exists_unit_mul_zpow_of_prime` and
  {forward}`IsLocalization.Away.isUnit_iff_exists_unit_mul_zpow_of_prime`: the units of a
  localization away from a regular prime $`p` are the $`u \cdot p^k` with $`u \in R^x` and
  $`k \in \mathbb{Z}`.
* {forward}`Prime.associated_iff_associated_algebraMap_and_emultiplicity_eq`: in a domain, $`f` and
  $`g` are associated exactly when they are associated after inverting a prime $`p` and have the
  same multiplicity of $`p`, provided that multiplicity is finite.
-/

public section

namespace Prime

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  {p x : R} [IsLocalization.Away p S]

/-- Inverting a regular prime element can only make its multiples into new units. -/
theorem isUnit_of_isUnit_away_of_not_dvd (hp : Prime p) (hreg : IsLeftRegular p)
    (hx : IsUnit (algebraMap R S x)) (hpx : ¬p ∣ x) : IsUnit x :=
  hp.isUnit_of_isUnit_awayMap_of_not_dvd hreg
    (IsLocalization.toLocalizationMap (Submonoid.powers p) S) hx hpx

end Prime

namespace IsLocalization.Away

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

/-- In a localization away from a regular element {lean}`f` associated to a finite product
{lean}`∏ i ∈ s, p i` of primes, an element {lean}`x` is a unit if and only if multiplying by some
power $`f^n` produces $`u \cdot \prod_{i \in s} p(i)^{k(i)}` for a unit $`u \in R^x` and exponents
$`k : \iota \to \mathbb{N}`. -/
theorem isUnit_iff_exists_mul_pow_eq_finsetProd (f : R) [IsLocalization.Away f S]
    {s : Finset ι} {p : ι → R} (hp : ∀ i ∈ s, Prime (p i))
    (hf : Associated f (∏ i ∈ s, p i)) (hreg : IsLeftRegular f) {x : S} :
    IsUnit x ↔ ∃ (u : Rˣ) (k : ι → ℕ) (n : ℕ),
      x * algebraMap R S (f ^ n) = algebraMap R S (u * ∏ i ∈ s, p i ^ k i) :=
  Submonoid.LocalizationMap.AwayMap.isUnit_iff_exists_mul_pow_eq_finsetProd
    (IsLocalization.toLocalizationMap (Submonoid.powers f) S) hp hf hreg

/-- Every unit of a localization away from a regular prime element {lean}`p` is the image of a unit
of {lean}`R` multiplied by an integer power of {lean}`p`. -/
theorem exists_unit_mul_zpow_of_prime (p : R) [IsLocalization.Away p S] (hp : Prime p)
    (hreg : IsLeftRegular p) (x : Sˣ) :
    ∃ (u : Rˣ) (k : ℤ),
      x = Units.map (algebraMap R S).toMonoidHom u *
        (algebraMap_isUnit (S := S) p).unit ^ k :=
  Submonoid.LocalizationMap.AwayMap.exists_unit_mul_zpow_of_prime
    (IsLocalization.toLocalizationMap (Submonoid.powers p) S) hp hreg x

/-- An element of a localization away from a regular prime {lean}`p` is a unit if and only if it is
the image of a unit of {lean}`R` multiplied by an integer power of {lean}`p`. -/
theorem isUnit_iff_exists_unit_mul_zpow_of_prime (p : R) [IsLocalization.Away p S] (hp : Prime p)
    (hreg : IsLeftRegular p) {x : S} :
    IsUnit x ↔ ∃ (u : Rˣ) (k : ℤ),
      x = algebraMap R S u * ((algebraMap_isUnit (S := S) p).unit ^ k : Sˣ) :=
  Submonoid.LocalizationMap.AwayMap.isUnit_iff_exists_unit_mul_zpow_of_prime
    (IsLocalization.toLocalizationMap (Submonoid.powers p) S) hp hreg

/-- In a localization away from {lean}`x`, a prime {lean}`p` becomes a unit exactly when it divides
{lean}`x`. -/
theorem algebraMap_isUnit_iff_dvd_of_prime (x : R) [IsLocalization.Away x S] {p : R}
    (hp : Prime p) : IsUnit (algebraMap R S p) ↔ p ∣ x := by
  rw [algebraMap_isUnit_iff x]
  exact ⟨fun ⟨_, h⟩ ↦ hp.dvd_of_dvd_pow h, fun h ↦ ⟨1, by rwa [pow_one]⟩⟩

/-- Let {lean}`R` be the localization of an integral extension {lean}`A` of {lean}`B` away from
$`d \in B`. A prime element {lean}`p` of {lean}`B` is a unit in {lean}`R` exactly when it divides
{lean}`d`. -/
theorem algebraMap_isUnit_iff_dvd_of_prime_of_isIntegral {B A : Type*} [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] [FaithfulSMul B A] {p : B} (d : B) (R : Type*)
    [CommRing R] [Algebra A R] [IsLocalization.Away (algebraMap B A d) R] (hp : Prime p) :
    IsUnit (algebraMap A R (algebraMap B A p)) ↔ p ∣ d := by
  rw [algebraMap_isUnit_iff (algebraMap B A d)]
  exact ⟨fun ⟨_, hn⟩ ↦ hp.dvd_of_algebraMap_dvd_algebraMap_pow hn,
    fun h ↦ ⟨1, by simpa only [pow_one] using map_dvd (algebraMap B A) h⟩⟩

end IsLocalization.Away

namespace Prime

variable {R : Type*} [CommSemiring R] [IsDomain R] {p : R}

/-- In a domain, two elements are associated exactly when they become associated after inverting a
prime {lean}`p` and have the same multiplicity of {lean}`p`, provided that multiplicity is finite.
The finiteness is needed: in a domain where some nonzero {lean}`f` is divisible by every power of
{lean}`p`, the elements {lean}`f` and $`p \cdot f` have the same infinite multiplicity and are
associated after inverting {lean}`p`, but {lean}`p` is not a unit. -/
theorem associated_iff_associated_algebraMap_and_emultiplicity_eq (hp : Prime p)
    (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization.Away p S] {f g : R}
    (hf : FiniteMultiplicity p f) :
    Associated f g ↔ Associated (algebraMap R S f) (algebraMap R S g) ∧
      emultiplicity p f = emultiplicity p g := by
  refine ⟨fun h ↦ ⟨h.map (algebraMap R S), emultiplicity_eq_of_associated_right h⟩,
    fun ⟨⟨x, hx⟩, hfg⟩ ↦ ?_⟩
  obtain ⟨u, k, rfl⟩ := IsLocalization.Away.exists_unit_mul_zpow_of_prime p hp
    (IsRegular.of_ne_zero hp.ne_zero).left x
  -- Write `k = a - b` and clear the denominator `p ^ b`, which gives `f * u * p ^ a = g * p ^ b`.
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, k = a - b := ⟨k.toNat, (-k).toNat, by omega⟩
  set q := (IsLocalization.Away.algebraMap_isUnit (S := S) p).unit
  have hq : (q ^ ((a : ℤ) - b) : Sˣ) * q ^ b = q ^ a := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, inv_mul_cancel_right]
  have hq' := congrArg Units.val hq
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, q, IsUnit.unit_spec] at hq'
  have key : f * u * p ^ a = g * p ^ b := by
    have heq : algebraMap R S (f * u * p ^ a) = algebraMap R S (g * p ^ b) := by
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, ← hq', ← hx]
      simp [q, mul_assoc, mul_comm, mul_left_comm]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq p heq
    exact mul_left_cancel₀ (pow_ne_zero n hp.ne_zero) hn
  -- Comparing multiplicities of `p` on both sides forces `a = b`.
  have hab : a = b := by
    have := congrArg (emultiplicity p) key
    rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_mul hp,
      emultiplicity_of_unit_right hp.not_isUnit, emultiplicity_pow_self_of_prime hp,
      emultiplicity_pow_self_of_prime hp, add_zero, ← hfg, hf.emultiplicity_eq_multiplicity] at this
    exact_mod_cast ENat.add_right_injective_of_ne_top (ENat.natCast_ne_top _) this
  subst hab
  exact ⟨u, mul_right_cancel₀ (pow_ne_zero a hp.ne_zero) key⟩

end Prime
