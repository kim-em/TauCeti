/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselization.Lift
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselization.Henselian
import scripts.DocRoles

set_option doc.verso true

/-!
# The henselization of a local ring

The henselization of a pair $`(R, \mathfrak{m})` with $`\mathfrak{m}` a maximal ideal is a henselian
local ring whose maximal ideal is the extended ideal $`\mathfrak{m} R^h`. When $`R` is local with
maximal ideal $`\mathfrak{m}`, the structure map $`R \to R^h` is a local homomorphism inducing an
isomorphism of residue fields, and $`R^h` is universal among local homomorphisms from $`R` to
henselian local rings. So the henselization of the pair $`(R, \mathfrak{m})` is the henselization of
the local ring $`R`.

## Main results

* {forward}`TauCeti.Henselization.henselianLocalRing`: the henselization along a maximal ideal is a
  henselian local ring, with maximal ideal $`\operatorname{extended}(I)`
  ({forward (full := TauCeti.Henselization.maximalIdeal_eq_extended)}`maximalIdeal_eq_extended`).
* {forward}`TauCeti.Henselization.isLocalHom_algebraMap`: for a local ring $`R`, the structure map
  to the henselization along the maximal ideal is local.
* {forward}`TauCeti.Henselization.residueField_map_bijective`,
  {forward}`TauCeti.Henselization.residueFieldEquiv`,
  {forward}`TauCeti.Henselization.toResidueField`: it induces an isomorphism of residue fields and a
  canonical surjective $`R`-algebra map onto {name}`IsLocalRing.ResidueField` of $`R`.
* {forward}`TauCeti.Henselization.existsUnique_isLocalHom`: every local homomorphism from $`R` to a
  henselian local ring factors through a unique local homomorphism out of the henselization.

## References

* [Stacks Project, Lemma 15.12.3](https://stacks.math.columbia.edu/tag/0A03), the henselization
  of the pair $`(R, \mathfrak{m})` is the henselization of the local ring $`R`.
* Stacks Project, Definition 10.155.3, the henselization of a local ring.
-/

public section

open IsLocalRing

universe u v

namespace TauCeti.Henselization

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The henselization along a maximal ideal is a local ring. -/
instance isLocalRing [I.IsMaximal] : IsLocalRing (algebra I) :=
  have hI : (extended I).IsMaximal := inferInstance
  .of_unique_max_ideal ⟨extended I, hI, fun _ hM ↦ (hI.eq_of_le hM.ne_top <|
    (extended_le_jacobson I).trans <| (Ring.jacobson_eq_sInf_isMaximal _).trans_le <|
      sInf_le hM).symm⟩

/-- The maximal ideal of the henselization along a maximal ideal {lean}`I` is the extended ideal. -/
theorem maximalIdeal_eq_extended [I.IsMaximal] : maximalIdeal (algebra I) = extended I :=
  (eq_maximalIdeal inferInstance).symm

/-- The henselization along a maximal ideal is a henselian local ring. -/
instance henselianLocalRing [I.IsMaximal] : HenselianLocalRing (algebra I) :=
  have : HenselianRing (algebra I) (maximalIdeal (algebra I)) :=
    maximalIdeal_eq_extended I ▸ inferInstance
  HenselianRing.henselianLocalRing _

/-- The map from the henselization along a maximal ideal {lean}`I` to a henselian local ring in
which {lean}`I` generates a proper ideal is a local homomorphism. -/
theorem isLocalHom_lift [I.IsMaximal] {S : Type v} [CommRing S] [HenselianLocalRing S]
    [Algebra R S] (hI : I.map (algebraMap R S) ≤ maximalIdeal S) : IsLocalHom (lift hI) := by
  have : IsLocalHom (lift hI : algebra I →+* S) := ((local_hom_tfae _).out 1 3).mpr <| by
    rwa [maximalIdeal_eq_extended, map_extended]
  exact ⟨this.map_nonunit⟩

section IsLocalRing

variable (R) [IsLocalRing R]

/-- The structure map from a local ring to its henselization along the maximal ideal is a local
homomorphism. -/
instance isLocalHom_algebraMap : IsLocalHom (algebraMap R (algebra (maximalIdeal R))) :=
  ((local_hom_tfae _).out 1 5).mpr <| by
    rw [maximalIdeal_eq_extended, comap_extended]

/-- The structure map from a local ring to its henselization along the maximal ideal induces an
isomorphism of residue fields. -/
theorem residueField_map_bijective :
    Function.Bijective (ResidueField.map (algebraMap R (algebra (maximalIdeal R)))) := by
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map_of_reducedMap_surjective _
    (quotient_bijective (maximalIdeal R)).2 x
  refine ⟨residue R r, ?_⟩
  rw [ResidueField.map_residue, eq_comm]
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    (maximalIdeal_eq_extended (maximalIdeal R) ▸ hr)

/-- For a local ring {lean}`R`, the structure map of the henselization along {lean}`maximalIdeal R`
induces an {lean}`R`-algebra isomorphism between {lean}`ResidueField R` and
{lean}`ResidueField (algebra (maximalIdeal R))`. -/
noncomputable def residueFieldEquiv :
    ResidueField R ≃ₐ[R] ResidueField (algebra (maximalIdeal R)) :=
  have he : ⇑(IsScalarTower.toAlgHom R (ResidueField R)
      (ResidueField (algebra (maximalIdeal R)))) =
      ResidueField.map (algebraMap R (algebra (maximalIdeal R))) := by
    ext x
    obtain ⟨r, rfl⟩ := residue_surjective x
    simp
  AlgEquiv.ofBijective
    (IsScalarTower.toAlgHom R (ResidueField R) (ResidueField (algebra (maximalIdeal R))))
    (he ▸ residueField_map_bijective R)

/-- {lean}`residueFieldEquiv R` sends {lean}`residue R r` to the residue of
$`\operatorname{algebraMap}(R, \_, r)`. -/
@[simp]
theorem residueFieldEquiv_residue (r : R) :
    residueFieldEquiv R (residue R r) =
      residue (algebra (maximalIdeal R)) (algebraMap R (algebra (maximalIdeal R)) r) := by
  simp [← ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- The canonical {lean}`R`-algebra map from the henselization of a local ring {lean}`R` onto
{lean}`ResidueField R`, obtained by composing the residue map of {lean}`algebra (maximalIdeal R)`
with {lean}`(residueFieldEquiv R).symm`. -/
noncomputable def toResidueField : algebra (maximalIdeal R) →ₐ[R] ResidueField R :=
  (residueFieldEquiv R).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom R (algebra (maximalIdeal R))
      (ResidueField (algebra (maximalIdeal R))))

/-- The inverse of {lean}`residueFieldEquiv R` sends the residue of {lean}`x` to
{lean}`toResidueField R x`. -/
@[simp]
theorem residueFieldEquiv_symm_residue (x : algebra (maximalIdeal R)) :
    (residueFieldEquiv R).symm (residue (algebra (maximalIdeal R)) x) = toResidueField R x := by
  simp [toResidueField]

/-- Applying {lean}`residueFieldEquiv R` after {lean}`toResidueField R` recovers the residue map of
{lean}`algebra (maximalIdeal R)`. -/
@[simp]
theorem residueFieldEquiv_toResidueField (x : algebra (maximalIdeal R)) :
    residueFieldEquiv R (toResidueField R x) = residue (algebra (maximalIdeal R)) x :=
  (residueFieldEquiv R).apply_symm_apply _

/-- {lean}`toResidueField R` is surjective. -/
theorem toResidueField_surjective : Function.Surjective (toResidueField R) :=
  (residueFieldEquiv R).symm.surjective.comp residue_surjective

/-- The kernel of {lean}`toResidueField R` is the maximal ideal of {lean}`algebra (maximalIdeal R)`.
-/
@[simp]
theorem ker_toResidueField :
    RingHom.ker (toResidueField R : algebra (maximalIdeal R) →+* ResidueField R) =
      maximalIdeal (algebra (maximalIdeal R)) :=
  IsLocalRing.ker_eq_maximalIdeal (toResidueField R).toRingHom (toResidueField_surjective R)

/-- {lean}`toResidueField R` is the unique {lean}`R`-algebra map
{lean}`algebra (maximalIdeal R) →ₐ[R] ResidueField R`. -/
theorem eq_toResidueField (f : algebra (maximalIdeal R) →ₐ[R] ResidueField R) :
    f = toResidueField R :=
  algHom_ext_of_map_le_jacobson <| Ideal.map_le_iff_le_comap.mpr fun _ hr ↦ by
    simp [ResidueField.algebraMap_eq, (residue_eq_zero_iff _).mpr hr]

variable {R} {S : Type v} [CommRing S] [HenselianLocalRing S] [Algebra R S]
  [IsLocalHom (algebraMap R S)]

/-- *The universal property of the henselization of a local ring.* Every local homomorphism from a
local ring {lean}`R` to a henselian local ring {lean}`S` factors through a unique local
{lean}`R`-algebra map from the henselization of {lean}`R` along its maximal ideal. Every
{lean}`R`-algebra map from the henselization to {lean}`S` is in fact local and equal to this one
({name}`eq_lift`). -/
@[stacks 0A03]
theorem existsUnique_isLocalHom :
    ∃! f : algebra (maximalIdeal R) →ₐ[R] S, IsLocalHom f :=
  have hR := map_maximalIdeal_le (algebraMap R S)
  ⟨lift hR, isLocalHom_lift _ hR, fun f _ ↦ eq_lift hR f⟩

end IsLocalRing

-- The henselization of a local ring along its maximal ideal is a henselian local ring.
example [IsLocalRing R] : HenselianLocalRing (algebra (maximalIdeal R)) := inferInstance

end TauCeti.Henselization
