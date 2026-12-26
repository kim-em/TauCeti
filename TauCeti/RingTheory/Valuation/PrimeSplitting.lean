/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The prime-splitting square of a valuation ring

Let $`V` be a valuation domain and $`p` a prime ideal of $`V`. Then $`V / p` and the localization
$`V_p` are again valuation domains, the map $`p \to p V_p` is an isomorphism of $`V`-modules, and
the square of rings
```
V   ⟶ V ⧸ p
↓       ↓
V_p ⟶ κ(p)
```
is cartesian. The square glues $`V` from the two valuation rings $`V / p` and $`V_p`, whose spectra
are the two halves of $`\operatorname{Spec} V` cut at $`p`, along their common point $`\kappa(p)`;
since $`p \cong p V_p`, the map $`V \to V_p` together with the ideal $`p` is a Milnor square. This
is the basic step for decomposing a valuation ring along a chain of primes, as in the theory of
arc-descent.

The underlying fact is elementary: if $`x \in p` and $`s \notin p`, then $`s` divides $`x`, and the
quotient $`x / s` again lies in $`p`. Most of this holds for any {name}`PreValuationRing`, with no
domain hypothesis. That $`V / p` and $`V_p` are valuation domains is the general fact that quotients
and localizations of valuation rings are valuation rings when they are domains, see
{name}`TauCeti.ValuationRing.of_isLocalization` and the instances next to it.

## Main results

* {forward}`TauCeti.PreValuationRing.exists_mem_algebraMap_eq_of_mem_map`: every element of $`p S`,
  for a localization $`S` at a submonoid avoiding $`p`, is the image of an element of $`p`.
* {forward}`TauCeti.PreValuationRing.exists_mk_eq_and_algebraMap_eq`: elements of $`V / p` and
  $`V_p` with the same image in $`\kappa(p)` come from a common element of $`V`.
* {forward}`TauCeti.ValuationRing.primeEquivMap`: the $`V`-linear isomorphism $`p \simeq p V_p`.
* {forward}`TauCeti.ValuationRing.isPullback_quotient_localizationAtPrime`: the square
  $`V, V / p, V_p, \kappa(p)` is a pullback square of commutative rings.

## References

* B. Bhatt, A. Mathew, _The arc-topology_, Cambridge J. Math. 9 (2021), Proposition 2.8.
-/

public section

open CategoryTheory

namespace TauCeti

namespace PreValuationRing

section CommSemiring

variable {R : Type*} [CommSemiring R] [PreValuationRing R]

/-- In a ring with total divisibility, an element {lean}`x` of a prime ideal {lean}`p` is divisible
by every $`s \notin p`, with quotient again in {lean}`p`. -/
theorem exists_mem_mul_eq_of_mem_of_notMem {p : Ideal R} [p.IsPrime] {x s : R} (hx : x ∈ p)
    (hs : s ∉ p) : ∃ y ∈ p, s * y = x := by
  obtain ⟨y, rfl⟩ := dvd_of_mem_of_notMem hx hs
  exact ⟨y, (Ideal.IsPrime.mem_or_mem ‹_› hx).resolve_left hs, rfl⟩

/-- Let {lean}`S` be a localization of a ring with total divisibility at a submonoid {lean}`M`
avoiding a prime ideal {lean}`p`. Then every element of the extended ideal $`p S` is the image of an
element of {lean}`p`. -/
theorem exists_mem_algebraMap_eq_of_mem_map {p : Ideal R} [p.IsPrime] {M : Submonoid R}
    (hM : M ≤ p.primeCompl) {S : Type*} [CommSemiring S] [Algebra R S] [IsLocalization M S]
    {z : S} (hz : z ∈ p.map (algebraMap R S)) : ∃ x ∈ p, algebraMap R S x = z := by
  obtain ⟨⟨⟨x, hx⟩, s⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hz
  obtain ⟨y, hy, rfl⟩ := exists_mem_mul_eq_of_mem_of_notMem hx (hM s.property)
  refine ⟨y, hy, ?_⟩
  rw [map_mul, mul_comm] at h
  exact ((IsLocalization.map_units S s).mul_right_injective h).symm

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [PreValuationRing R] {p : Ideal R} [p.IsPrime]

/-- In a ring with total divisibility, elements of $`R / p` and of $`R_p` with the same image in
the residue field $`\kappa(p)` come from a common element of {lean}`R`. -/
theorem exists_mk_eq_and_algebraMap_eq {a : R ⧸ p} {b : Localization.AtPrime p}
    (h : algebraMap (R ⧸ p) p.ResidueField a = algebraMap _ p.ResidueField b) :
    ∃ x : R, Ideal.Quotient.mk p x = a ∧ algebraMap R (Localization.AtPrime p) x = b := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
  -- The two maps `R → κ(p)`, through `R ⧸ p` and through `R_p`, agree.
  have hu : algebraMap (R ⧸ p) p.ResidueField (Ideal.Quotient.mk p u) =
      algebraMap (Localization.AtPrime p) p.ResidueField (algebraMap R _ u) := by
    simp [IsScalarTower.algebraMap_apply R (Localization.AtPrime p) p.ResidueField]
  have hmem : b - algebraMap R _ u ∈ p.map (algebraMap R (Localization.AtPrime p)) := by
    rw [Localization.AtPrime.map_eq_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
      ← IsLocalRing.ResidueField.algebraMap_eq, map_sub, sub_eq_zero, ← h, hu]
  obtain ⟨y, hy, hyb⟩ := exists_mem_algebraMap_eq_of_mem_map le_rfl hmem
  refine ⟨u + y, ?_, ?_⟩
  · rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hy, add_zero]
  · rw [map_add, hyb, add_sub_cancel]

end CommRing

end PreValuationRing

namespace ValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

section primeEquivMap

variable (p : Ideal R) [p.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
  [IsLocalization.AtPrime S p]

/-- For a prime {lean}`p` of a valuation domain {lean}`R` and the localization $`S = R_p`, the map
$`p \to p S` is an isomorphism of {lean}`R`-modules. -/
noncomputable def primeEquivMap : p ≃ₗ[R] (p.map (algebraMap R S)).restrictScalars R :=
  LinearEquiv.ofBijective
    ((Algebra.linearMap R S).restrict fun _ hx ↦ Ideal.mem_map_of_mem _ hx)
    ⟨fun _ _ h ↦ Subtype.ext <|
        IsLocalization.injective S p.primeCompl_le_nonZeroDivisors congr(($h : S)),
      fun ⟨_, hz⟩ ↦
        have ⟨x, hx, hxz⟩ := PreValuationRing.exists_mem_algebraMap_eq_of_mem_map le_rfl hz
        ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩

/-- {name}`primeEquivMap` is the restriction of {lean}`algebraMap R S`. -/
@[simp]
theorem coe_primeEquivMap_apply (x : p) : (primeEquivMap p S x : S) = algebraMap R S x :=
  (rfl)

/-- The inverse of {name}`primeEquivMap` picks the preimage under {lean}`algebraMap R S`. -/
@[simp]
theorem algebraMap_primeEquivMap_symm_apply (z : (p.map (algebraMap R S)).restrictScalars R) :
    algebraMap R S ((primeEquivMap p S).symm z : R) = z := by
  rw [← coe_primeEquivMap_apply, LinearEquiv.apply_symm_apply]

end primeEquivMap

variable {p : Ideal R} [p.IsPrime]

/-- *The prime-splitting square.* For a prime {lean}`p` of a valuation domain {lean}`R`, the square
$`R \to R / p \to \kappa(p)`, $`R \to R_p \to \kappa(p)` is a pullback square of commutative rings.
-/
theorem isPullback_quotient_localizationAtPrime :
    IsPullback (CommRingCat.ofHom (Ideal.Quotient.mk p))
      (CommRingCat.ofHom (algebraMap R (Localization.AtPrime p)))
      (CommRingCat.ofHom (algebraMap (R ⧸ p) p.ResidueField))
      (CommRingCat.ofHom (algebraMap (Localization.AtPrime p) p.ResidueField)) := by
  refine IsPullback.of_map_of_faithful (forget CommRingCat) ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, fun x y ⟨_, h⟩ ↦ ?_, fun a b h ↦ ?_⟩
  · ext x
    simpa using IsScalarTower.algebraMap_apply R (Localization.AtPrime p) p.ResidueField x
  · -- Uniqueness: `R → R_p` is injective since `R` is a domain.
    exact IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
      (by simpa using h)
  · simpa using PreValuationRing.exists_mk_eq_and_algebraMap_eq (by simpa using h)

end ValuationRing

end TauCeti
