/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.IntegralClosure
public import TauCeti.RingTheory.DedekindDomain.SInteger.Spectrum
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
public import TauCeti.RingTheory.Localization.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Enlarging the set of inverted primes

Let $`R` be a Dedekind domain with fraction field $`K`, and let $`S \subseteq S'` be arbitrary sets
of height-one primes of $`R`. The $`S`-integers are contained in the $`S'`-integers
({name}`Set.integer_mono`), and this file studies the inclusion
$`\mathcal{O}_S \to \mathcal{O}_{S'}`, Mathlib's {name}`Subalgebra.inclusion` applied to
{name}`Set.integer_mono` for $`K` and $`h : S \subseteq S'`. It is the identity for $`S = S'` and
the inclusions compose in towers $`S \subseteq S' \subseteq S''`, by Mathlib's
{name}`Subalgebra.inclusion_self` and {name}`Subalgebra.inclusion_inclusion`.

* *Uniqueness.* Every $`R`-algebra map $`\mathcal{O}_S \to \mathcal{O}_{S'}` is the inclusion inside
  $`K` ({forward}`IsDedekindDomain.coe_algebraMap_integer`), hence injective
  ({forward}`IsDedekindDomain.algebraMap_integer_injective`), so the algebra structure in the
  localization statement below is no extra datum.
* *Localization.* Whenever $`\mathcal{O}_{S'}` is the localization of $`R` at a submonoid $`M`, it
  is the localization of $`\mathcal{O}_S` at the image of $`M`
  ({forward}`IsDedekindDomain.integer_isLocalization_algebraMapSubmonoid`, an instance of the
  general {name}`IsLocalization.isLocalization_algebraMapSubmonoid_of_injective`). When the class
  group of $`R` is torsion, Mathlib's instance {name}`IsDedekindDomain.isLocalizationSInteger`
  supplies this for the candidate denominators $`M` given by {name}`Localization.submonoid` of
  $`S'`, for every $`S'`; then $`\mathcal{O}_S \to \mathcal{O}_{S'}` is the localization of
  $`\mathcal{O}_S` at the images of the candidate denominators for $`S'`. Given denominator
  presentations of both rings, the induced map of localizations is the inclusion
  ({forward}`IsDedekindDomain.coe_isLocalization_map_integer`).
* *Primes.* Exactly the newly inverted primes disappear: a height-one prime of $`\mathcal{O}_S`
  extends to the unit ideal of $`\mathcal{O}_{S'}` exactly when the prime of $`R` below it lies in
  $`S'` ({forward}`IsDedekindDomain.map_inclusion_asIdeal_eq_top_iff`); a prime over $`v \notin S'`
  extends to the prime of $`\mathcal{O}_{S'}` above $`v`. Contraction along the inclusion
  ({forward}`IsDedekindDomain.integerPrimeUnderOfSubset`) is injective on height-one primes,
  preserves the prime of $`R` below, and its image consists of the primes of $`\mathcal{O}_S` lying
  over no prime of $`S'`.
* *Units.* Under Mathlib's identification {name}`Set.unitEquivUnitsInteger` of $`S`-units with units
  of $`\mathcal{O}_S`, the inclusion on units is the inclusion of $`S`-units into $`S'`-units,
  {name}`Set.unit` $`K` of $`S` inside {name}`Set.unit` $`K` of $`S'`
  ({forward}`IsDedekindDomain.units_map_inclusion_unitEquivUnitsInteger`).
* *Extensions.* For an integral extension $`R \subseteq B` of Dedekind domains with fraction fields
  $`K \subseteq L`, the passage from $`\mathcal{O}_{K,S}` to its integral closure
  $`\mathcal{O}_{L,T}`, for $`T` the primes of $`B` above $`S`, commutes with enlarging $`S`
  ({forward}`IsDedekindDomain.algebraMap_integer_primesAbove_comp_inclusion`).

Without a torsion hypothesis $`\mathcal{O}_{S'}` need not be a localization of $`R` at all (see the
module docstring of {module -checked}`TauCeti.RingTheory.DedekindDomain.SInteger.Localization`), but
the statements on primes, units and extensions hold for arbitrary $`R`, $`S` and $`S'`.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter I, Section 3,
  pp. 21–22, and Chapter V, 6.1, p. 406.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace IsDedekindDomain

variable {S S' : Set (HeightOneSpectrum R)}

section Localization

/-- *Every {lean}`R`-algebra map between rings of {lean}`S`-integers is the inclusion inside
{lean}`K`.* Hence an {name}`Algebra` structure on $`\mathcal{O}_{S'}` over $`\mathcal{O}_S`
compatible with {lean}`R` is unique: it is {name}`Subalgebra.inclusion`. -/
@[simp]
theorem coe_algebraMap_integer [Algebra (S.integer K) (S'.integer K)]
    [IsScalarTower R (S.integer K) (S'.integer K)] (x : S.integer K) :
    (algebraMap (S.integer K) (S'.integer K) x : K) = x := by
  -- Write `x = a / b` with `a, b ∈ R`; the equation `x * b = a` is preserved by the map.
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj R⁰ (x : K)
  have hb : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  have hx : x * algebraMap R (S.integer K) b = algebraMap R (S.integer K) a :=
    Subtype.ext (by simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using hab)
  have hy := congrArg (fun y : S'.integer K ↦ (y : K))
    (congrArg (algebraMap (S.integer K) (S'.integer K)) hx)
  simp only [map_mul, ← IsScalarTower.algebraMap_apply, Subalgebra.coe_mul,
    Subalgebra.coe_algebraMap] at hy
  exact mul_right_cancel₀ hb (hy.trans hab.symm)

/-- Every {lean}`R`-algebra map between rings of {lean}`S`-integers is injective. -/
theorem algebraMap_integer_injective [Algebra (S.integer K) (S'.integer K)]
    [IsScalarTower R (S.integer K) (S'.integer K)] :
    Function.Injective (algebraMap (S.integer K) (S'.integer K)) := fun x y h ↦
  Subtype.ext (by simpa only [coe_algebraMap_integer] using congrArg Subtype.val h)

/-- *Enlarging the inverted primes is a localization.* If the {lean}`S'`-integers are the
localization of {lean}`R` at a submonoid {lean}`M`, they are the localization of the
{lean}`S`-integers at the image of {lean}`M`, for any {lean}`R`-algebra structure on
$`\mathcal{O}_{S'}` over $`\mathcal{O}_S` (which is necessarily the inclusion, by
{name}`coe_algebraMap_integer`). When the class group of {lean}`R` is torsion, Mathlib's instance
{name}`IsDedekindDomain.isLocalizationSInteger` provides {lean}`M = Localization.submonoid S'`, the
candidate denominators for {lean}`S'`. -/
theorem integer_isLocalization_algebraMapSubmonoid [Algebra (S.integer K) (S'.integer K)]
    [IsScalarTower R (S.integer K) (S'.integer K)] (M : Submonoid R)
    [IsLocalization M (S'.integer K)] :
    IsLocalization (Algebra.algebraMapSubmonoid (S.integer K) M) (S'.integer K) :=
  IsLocalization.isLocalization_algebraMapSubmonoid_of_injective M (algebraMap_integer_injective K)

/-- *The inclusion is the map of denominator presentations.* Given presentations
$`\mathcal{O}_S = M^{-1}R` and $`\mathcal{O}_{S'} = M'^{-1}R` with $`M \le M'`, the map of
localizations induced by the identity of {lean}`R` is the inclusion inside {lean}`K`. -/
@[simp]
theorem coe_isLocalization_map_integer {M M' : Submonoid R} [IsLocalization M (S.integer K)]
    [IsLocalization M' (S'.integer K)] (hM : M ≤ M') (x : S.integer K) :
    (IsLocalization.map (S'.integer K) (RingHom.id R) hM x : K) = x := by
  let : Algebra (S.integer K) (S'.integer K) :=
    (IsLocalization.map (S'.integer K) (RingHom.id R) hM : S.integer K →+* S'.integer K).toAlgebra
  have : IsScalarTower R (S.integer K) (S'.integer K) :=
    .of_algebraMap_eq fun r ↦
      (IsLocalization.map_eq (S := S.integer K) (Q := S'.integer K) (g := RingHom.id R) hM r).symm
  exact coe_algebraMap_integer K x

end Localization

section Primes

/-- Extending a height-one prime of $`\mathcal{O}_S` to $`\mathcal{O}_{S'}` gives the extension to
$`\mathcal{O}_{S'}` of the prime of {lean}`R` below it. -/
theorem map_inclusion_asIdeal (h : S ⊆ S') (P : HeightOneSpectrum (S.integer K)) :
    P.asIdeal.map (Subalgebra.inclusion (Set.integer_mono K h)) =
      (integerPrimeUnder K S P).asIdeal.map (algebraMap R (S'.integer K)) := by
  conv_lhs => rw [← integer_map_comap_eq K S P.asIdeal, ← integerPrimeUnder_asIdeal]
  rw [Ideal.map_map, AlgHom.comp_algebraMap]

/-- *Exactly the newly inverted primes disappear.* A height-one prime of $`\mathcal{O}_S` extends to
the unit ideal of $`\mathcal{O}_{S'}` exactly when the prime of {lean}`R` below it lies in
{lean}`S'`. -/
theorem map_inclusion_asIdeal_eq_top_iff (h : S ⊆ S') (P : HeightOneSpectrum (S.integer K)) :
    P.asIdeal.map
        (Subalgebra.inclusion (Set.integer_mono K h) : S.integer K →+* S'.integer K) = ⊤ ↔
      integerPrimeUnder K S P ∈ S' := by
  rw [map_inclusion_asIdeal K h]
  exact ⟨fun htop ↦ by_contra fun hv ↦ integer_map_asIdeal_ne_top K S' hv htop,
    integer_map_asIdeal_eq_top K S'⟩

/-- A height-one prime of $`\mathcal{O}_S` lying over a prime $`v \notin S'` of {lean}`R` extends to
the prime of $`\mathcal{O}_{S'}` above $`v`. -/
theorem map_inclusion_asIdeal_eq_integerPrimeOverOfNotMem (h : S ⊆ S')
    {P : HeightOneSpectrum (S.integer K)} (hP : integerPrimeUnder K S P ∉ S') :
    P.asIdeal.map (Subalgebra.inclusion (Set.integer_mono K h)) =
      (integerPrimeOverOfNotMem K S' hP).asIdeal := by
  rw [map_inclusion_asIdeal K h, integerPrimeOverOfNotMem_asIdeal]

/-- The height-one prime of $`\mathcal{O}_S` below a height-one prime of $`\mathcal{O}_{S'}`, for
$`S \subseteq S'`: its contraction along the inclusion $`\mathcal{O}_S \to \mathcal{O}_{S'}`. -/
noncomputable def integerPrimeUnderOfSubset (h : S ⊆ S') (P : HeightOneSpectrum (S'.integer K)) :
    HeightOneSpectrum (S.integer K) :=
  comapOfNeBot (Subalgebra.inclusion (Set.integer_mono K h)) P fun hbot ↦
    integer_comap_ne_bot K S' P.ne_bot <| by
      rw [← AlgHom.comp_algebraMap (Subalgebra.inclusion (Set.integer_mono K h)),
        ← Ideal.comap_comap, hbot]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective R (S.integer K))

@[simp]
lemma integerPrimeUnderOfSubset_asIdeal (h : S ⊆ S') (P : HeightOneSpectrum (S'.integer K)) :
    (integerPrimeUnderOfSubset K h P).asIdeal =
      P.asIdeal.comap (Subalgebra.inclusion (Set.integer_mono K h)) :=
  comapOfNeBot_asIdeal _ _ _

/-- Contracting a prime of $`\mathcal{O}_{S'}` to $`\mathcal{O}_S` and then to {lean}`R` is
contracting it to {lean}`R`. -/
@[simp]
lemma integerPrimeUnder_integerPrimeUnderOfSubset (h : S ⊆ S')
    (P : HeightOneSpectrum (S'.integer K)) :
    integerPrimeUnder K S (integerPrimeUnderOfSubset K h P) = integerPrimeUnder K S' P :=
  HeightOneSpectrum.ext <| by
    rw [integerPrimeUnder_asIdeal, integerPrimeUnderOfSubset_asIdeal, integerPrimeUnder_asIdeal,
      Ideal.comap_comap, AlgHom.comp_algebraMap]

/-- The prime of $`\mathcal{O}_{S'}` above $`v \notin S'` contracts to the prime of $`\mathcal{O}_S`
above {lean}`v`. -/
@[simp]
lemma integerPrimeUnderOfSubset_integerPrimeOverOfNotMem (h : S ⊆ S') {v : HeightOneSpectrum R}
    (hv : v ∉ S') :
    integerPrimeUnderOfSubset K h (integerPrimeOverOfNotMem K S' hv) =
      integerPrimeOverOfNotMem K S fun hvS ↦ hv (h hvS) := by
  rw [← integerPrimeOverOfNotMem_integerPrimeUnder K S (integerPrimeUnderOfSubset K h _)]
  simp

/-- Distinct height-one primes of $`\mathcal{O}_{S'}` contract to distinct primes of
$`\mathcal{O}_S`. -/
theorem integerPrimeUnderOfSubset_injective (h : S ⊆ S') :
    Function.Injective (integerPrimeUnderOfSubset K h) := fun P Q hPQ ↦
  (integerHeightOneSpectrumEquiv K S').symm.injective <| Subtype.ext <| by
    simpa using congrArg (integerPrimeUnder K S) hPQ

/-- The height-one primes of $`\mathcal{O}_S` below a prime of $`\mathcal{O}_{S'}` are exactly those
lying over no prime of {lean}`S'`. -/
theorem range_integerPrimeUnderOfSubset (h : S ⊆ S') :
    Set.range (integerPrimeUnderOfSubset K h) = {P | integerPrimeUnder K S P ∉ S'} := by
  ext P
  refine ⟨?_, fun hP ↦ ⟨integerPrimeOverOfNotMem K S' hP, by simp⟩⟩
  rintro ⟨Q, rfl⟩
  simpa using integerPrimeUnder_notMem K S' Q

end Primes

section Units

/-- Under Mathlib's identification of {lean}`S`-units with the units of the {lean}`S`-integers, the
inclusion $`\mathcal{O}_S \to \mathcal{O}_{S'}` acts on units as the inclusion of {lean}`S`-units
into {lean}`S'`-units. -/
@[simp]
theorem units_map_inclusion_unitEquivUnitsInteger (h : S ⊆ S') (u : S.unit K) :
    Units.map (Subalgebra.inclusion (Set.integer_mono K h) : S.integer K →* S'.integer K)
        (S.unitEquivUnitsInteger K u) =
      S'.unitEquivUnitsInteger K (Subgroup.inclusion (Set.unit_mono K h) u) :=
  Units.ext <| Subtype.ext <| by simp

end Units

section Extension

variable {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  (L : Type*) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra R L]
  [IsScalarTower R K L] [IsScalarTower R B L]

/-- *The {lean}`S`-integers of an extension are compatible with enlarging {lean}`S`.* For
$`S \subseteq S'` with $`T` and $`T'` the primes of {lean}`B` above them, the square formed by the
inclusions $`\mathcal{O}_{K,S} \to \mathcal{O}_{K,S'}` and
$`\mathcal{O}_{L,T} \to \mathcal{O}_{L,T'}` and the integral-closure maps
$`\mathcal{O}_{K,S} \to \mathcal{O}_{L,T}` and $`\mathcal{O}_{K,S'} \to \mathcal{O}_{L,T'}`
commutes. -/
theorem algebraMap_integer_primesAbove_comp_inclusion (h : S ⊆ S') :
    (algebraMap (S'.integer K) ((primesAbove R B S').integer L)).comp
        (Subalgebra.inclusion (Set.integer_mono K h) : S.integer K →+* S'.integer K) =
      (Subalgebra.inclusion (Set.integer_mono L (primesAbove_mono R B h)) :
        (primesAbove R B S).integer L →+* (primesAbove R B S').integer L).comp
        (algebraMap (S.integer K) ((primesAbove R B S).integer L)) :=
  RingHom.ext fun _ ↦ Subtype.ext <| by simp

end Extension

end IsDedekindDomain
