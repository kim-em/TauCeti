/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.Power
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.OfUnits
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion of the $`S`-units

Let $`R` be a Dedekind domain with fraction field $`K` and $`S` any set of height-one primes of
$`R`. An element of finite order of $`K^x` has a power equal to $`1`, so it is an $`S`-unit for
every $`S` by {name}`Set.pow_mem_unit_iff`; in particular it is a unit of $`R`. Consequently
inverting the primes of $`S` creates no new torsion: the torsion subgroup of the $`S`-units,
equivalently of the units of the ring of $`S`-integers {name}`Set.integer` applied to $`S` and $`K`,
is the torsion subgroup of $`R^x`, through the canonical map {name}`TauCeti.SUnit.unitOfUnits`.

For the ring of integers of a number field, the torsion of $`R^x` is the group of roots of unity of
the field, so the units of every ring of $`S`-integers have that same torsion subgroup. Only the
free part of the unit group grows with $`S`.

## Main results

* {forward}`Set.mem_unit_of_isOfFinOrder`: an element of finite order of $`K^x` is an $`S`-unit for
  every $`S`, in particular an $`\emptyset`-unit.
* {forward}`Set.unitTorsionEquiv`: the torsion of the $`S`-units is the torsion of $`R^x`.
* {forward}`Set.unitsIntegerTorsionEquiv`: the torsion of the units of the $`S`-integers is the
  torsion of $`R^x`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, Proposition 11.6 (the $`S`-units and their
  torsion).
-/

public section

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  (S : Set (HeightOneSpectrum R)) (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- An element of finite order of $`K^x` is an {lean}`S`-unit for every set {lean}`S` of primes, by
{name}`Set.pow_mem_unit_iff` applied to a nonzero power equal to $`1`; for $`S = \emptyset` this
says that it is the image of a unit of {lean}`R`. -/
theorem mem_unit_of_isOfFinOrder {x : Kˣ} (hx : IsOfFinOrder x) : x ∈ S.unit K := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  exact (pow_mem_unit_iff S K hn.ne').1 (hxn ▸ one_mem _)

/-- *The torsion of the {lean}`S`-units is the torsion of $`R^x`.* A torsion {lean}`S`-unit is an
$`\emptyset`-unit ({name}`Set.mem_unit_of_isOfFinOrder`), hence comes from a unit of {lean}`R`, and
the inverse map is {name}`TauCeti.SUnit.unitOfUnits`. -/
noncomputable def unitTorsionEquiv : CommGroup.torsion (S.unit K) ≃* CommGroup.torsion Rˣ where
  toFun x := ⟨unitEmptyEquivUnits K ⟨x, mem_unit_of_isOfFinOrder ∅ K
      ((S.unit K).subtype.isOfFinOrder x.property)⟩,
    (unitEmptyEquivUnits K).toMonoidHom.isOfFinOrder
      ((Subgroup.inclusion_injective (unit_mono K (empty_subset S))).isOfFinOrder_iff.1
        x.property)⟩
  invFun u := ⟨TauCeti.SUnit.unitOfUnits S K u,
    (TauCeti.SUnit.unitOfUnits S K).isOfFinOrder u.property⟩
  left_inv x := by
    ext
    simp
  right_inv u := by
    ext
    apply IsFractionRing.injective R K
    simp
  map_mul' x y := by
    ext
    apply IsFractionRing.injective R K
    simp

/-- The unit of {lean}`R` attached to a torsion {lean}`S`-unit {lean}`x` maps to {lean}`x` in
{lean}`K`. -/
@[simp]
theorem algebraMap_unitTorsionEquiv_apply (x : CommGroup.torsion (S.unit K)) :
    algebraMap R K ((unitTorsionEquiv S K x : Rˣ) : R) = (((x : S.unit K) : Kˣ) : K) :=
  algebraMap_unitEmptyEquivUnits_apply K _

/-- The torsion {lean}`S`-unit attached to a torsion unit {lean}`u` of {lean}`R` is the image of
{lean}`u` in $`K^x`. -/
@[simp]
theorem coe_unitTorsionEquiv_symm_apply (u : CommGroup.torsion Rˣ) :
    (((unitTorsionEquiv S K).symm u : S.unit K) : Kˣ) = Units.map (algebraMap R K) (u : Rˣ) :=
  TauCeti.SUnit.coe_unitOfUnits S K u

/-- *The torsion of the units of the {lean}`S`-integers is the torsion of $`R^x`.* -/
noncomputable def unitsIntegerTorsionEquiv :
    CommGroup.torsion (S.integer K)ˣ ≃* CommGroup.torsion Rˣ :=
  ((unitEquivUnitsInteger S K).symm.subgroupMap (CommGroup.torsion (S.integer K)ˣ)).trans
    ((MulEquiv.subgroupCongr ((unitEquivUnitsInteger S K).symm.map_torsion)).trans
      (unitTorsionEquiv S K))

/-- The unit of {lean}`R` attached to a torsion unit {lean}`x` of the {lean}`S`-integers maps to
{lean}`x` in {lean}`K`. -/
@[simp]
theorem algebraMap_unitsIntegerTorsionEquiv_apply (x : CommGroup.torsion (S.integer K)ˣ) :
    algebraMap R K ((unitsIntegerTorsionEquiv S K x : Rˣ) : R) =
      (((x : (S.integer K)ˣ) : S.integer K) : K) := by
  simp [unitsIntegerTorsionEquiv]

/-- The torsion unit of the {lean}`S`-integers attached to a torsion unit {lean}`u` of {lean}`R` is
the image of {lean}`u` in {lean}`K`. -/
@[simp]
theorem coe_unitsIntegerTorsionEquiv_symm_apply (u : CommGroup.torsion Rˣ) :
    ((((unitsIntegerTorsionEquiv S K).symm u : (S.integer K)ˣ) : S.integer K) : K) =
      algebraMap R K (u : Rˣ) := by
  simp [unitsIntegerTorsionEquiv]

end Set
