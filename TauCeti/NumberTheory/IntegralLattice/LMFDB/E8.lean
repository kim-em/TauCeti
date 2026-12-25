/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.LMFDB.StoredClassNumberCertificate
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.WeylGroup
import TauCeti.NumberTheory.IntegralLattice.E8Genus
import scripts.DocRoles

set_option doc.verso true

/-!
# The stored columns of the LMFDB record of $`E_8`

The LMFDB lattice record {lean}`8.1.1.1.1` is the root lattice $`E_8`, with determinant $`1`, level
$`1`, minimum $`2`, kissing number $`240`, automorphism group order $`696729600`, and a single genus
representative. This file certifies these columns as a
{name}`TauCeti.IntegralLattice.StoredGenusCertificate` whose Gram matrix, and whose one genus
representative, is the Cartan matrix of type $`E_8`, with the theta series prefix $`1, 0, 240`. That
certificate does not assert that the genus has a single class.

The genus of $`E_8` does have a single class, because $`E_8` is the only positive definite even
unimodular lattice of rank eight. So the mass of the genus is $`1 / 696729600`
({name}`TauCeti.IntegralLattice.mass_typeE₈RootLattice`), and the record extends to a
{name}`TauCeti.IntegralLattice.StoredClassNumberCertificate` with class number $`1`.

## Main definitions

* {forward}`TauCeti.IntegralLattice.typeE₈StoredGenusCertificate`: the certificate of the stored
  columns of the LMFDB record of $`E_8`.
* {forward}`TauCeti.IntegralLattice.typeE₈StoredClassNumberCertificate`: the certificate of its
  class number column.

## References

* The LMFDB Collaboration, _The L-functions and modular forms database_, lattice {lean}`8.1.1.1.1`,
  https://www.lmfdb.org/Lattice/8.1.1.1.1.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 4, §8.1.
-/

public section

namespace TauCeti.IntegralLattice

/-- *The certificate of the stored columns of the LMFDB record of $`E_8`.* The stored Gram matrix is
the Cartan matrix of type $`E_8`, with determinant $`1`, level $`1`, minimum $`2`, kissing number
$`240`, automorphism group order $`696729600`, theta series prefix $`1, 0, 240`, and the single
genus representative given by the same Cartan matrix. -/
noncomputable def typeE₈StoredGenusCertificate : StoredGenusCertificate 8 where
  gram := CartanMatrix.E 8
  gram_isSymm := CartanMatrix.E_isSymm 8
  isPosDef := typeE₈RootLattice_def ▸ isPosDef_typeE₈RootLattice
  determinant := 1
  determinant_eq := by rw [← typeE₈RootLattice_def, determinant_typeE₈RootLattice]
  level := 1
  level_eq := by rw [← typeE₈RootLattice_def, level_typeE₈RootLattice]
  minimum := 2
  minimum_eq := by rw [← typeE₈RootLattice_def, minimum_typeE₈RootLattice]
  kissingNumber := 240
  kissingNumber_eq := by rw [← typeE₈RootLattice_def, kissingNumber_typeE₈RootLattice]
  autOrder := 696729600
  autOrder_eq := by rw [← typeE₈RootLattice_def, card_isometry_typeE₈RootLattice]
  thetaSeries := [1, 0, 240]
  thetaSeries_eq := by
    rw [← typeE₈RootLattice_def]
    intro k hk
    match k, hk with
    | 0, _ =>
      exact (representationNumber_zero_of_anisotropic
        (by rw [norm_def]; exact isPosDef_typeE₈RootLattice.anisotropic)).symm
    | 1, _ =>
      rw [representationNumber_def, Nat.cast_one, ← Int.cast_one,
        IsEven.vectorsOfNorm_eq_empty_of_not_even _ isEven_typeE₈RootLattice (by decide),
        Set.ncard_empty]
      rfl
    | 2, _ => exact representationNumber_typeE₈RootLattice_two.symm
  reps := [⟨CartanMatrix.E 8, CartanMatrix.E_isSymm 8⟩]
  sameGenus_reps H hH := by
    obtain rfl := List.mem_singleton.mp hH
    exact SameGenus.refl _
  pairwise_isEmpty_isometry_reps := List.pairwise_singleton _ _

/-- The lattice of the stored Gram matrix of the $`E_8` record is the root lattice $`E_8`. -/
@[simp]
theorem lattice_typeE₈StoredGenusCertificate :
    typeE₈StoredGenusCertificate.lattice = typeE₈RootLattice :=
  typeE₈RootLattice_def.symm

/-- The stored Gram matrix of the $`E_8` record is the Cartan matrix of type $`E_8`. -/
@[simp]
theorem gram_typeE₈StoredGenusCertificate :
    typeE₈StoredGenusCertificate.gram = CartanMatrix.E 8 :=
  (rfl)

/-- The stored theta series prefix of the $`E_8` record is $`1, 0, 240`. -/
@[simp]
theorem thetaSeries_typeE₈StoredGenusCertificate :
    typeE₈StoredGenusCertificate.thetaSeries = [1, 0, 240] :=
  (rfl)

/-- The stored genus representatives of the $`E_8` record are the single Cartan matrix of
type $`E_8`. -/
@[simp]
theorem reps_typeE₈StoredGenusCertificate :
    typeE₈StoredGenusCertificate.reps = [⟨CartanMatrix.E 8, CartanMatrix.E_isSymm 8⟩] :=
  (rfl)

/-- *The certificate of the class number column of the LMFDB record of $`E_8`.* It extends
{name}`TauCeti.IntegralLattice.typeE₈StoredGenusCertificate` by the mass $`1 / 696729600` of the
genus and the class number $`1`. -/
noncomputable def typeE₈StoredClassNumberCertificate : StoredClassNumberCertificate 8 where
  toStoredGenusCertificate := typeE₈StoredGenusCertificate
  mass := 696729600⁻¹
  mass_eq :=
    (congrArg mass lattice_typeE₈StoredGenusCertificate).trans mass_typeE₈RootLattice |>.symm
  sum_inv_natCard_isometry_reps_eq_mass := by
    rw [reps_typeE₈StoredGenusCertificate, List.map_singleton, List.sum_singleton,
      ← typeE₈RootLattice_def, card_isometry_typeE₈RootLattice, Nat.cast_ofNat]
  classNumber := 1
  classNumber_eq_length_reps := by rw [reps_typeE₈StoredGenusCertificate, List.length_singleton]

/-- The certificate of the class number column of the $`E_8` record extends the certificate of its
stored columns. -/
@[simp]
theorem toStoredGenusCertificate_typeE₈StoredClassNumberCertificate :
    typeE₈StoredClassNumberCertificate.toStoredGenusCertificate = typeE₈StoredGenusCertificate :=
  (rfl)

/-- The mass stored in the certificate of the $`E_8` record is $`1 / 696729600`. -/
@[simp]
theorem mass_typeE₈StoredClassNumberCertificate :
    typeE₈StoredClassNumberCertificate.mass = 696729600⁻¹ :=
  (rfl)

/-- The stored class number of the $`E_8` record is $`1`. -/
@[simp]
theorem classNumber_typeE₈StoredClassNumberCertificate :
    typeE₈StoredClassNumberCertificate.classNumber = 1 :=
  (rfl)

end TauCeti.IntegralLattice
