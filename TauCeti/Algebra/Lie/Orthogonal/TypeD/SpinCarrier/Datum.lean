/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Basic
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Pinned
import TauCeti.RepresentationTheory.Spin.Polarization.Faithful
import scripts.DocRoles

set_option doc.verso true

/-!
# The full spin Chevalley datum of type $`D_n`

For $`4 \le n`, the pinned rational Lie algebra of type $`D_n` acts on the full spin module
{forward_lean}`ExteriorAlgebra ℚ (TauCeti.TypeDSpinCarrier.polarization n).W` of the split
polarization through {name}`TauCeti.TypeDSpinCarrier.pinnedRep`.
The exterior coordinate lattice {forward_lean}`TauCeti.TypeDSpinCarrier.lattice n` is stable under
its Kostant form, its basis {forward_lean}`TauCeti.TypeDSpinCarrier.latticeBasis n` consists of
weight vectors, and their weights {forward_lean}`TauCeti.TypeDSpinCarrier.basisWeight n`, the
vectors $`(\pm1/2, \ldots, \pm1/2)` written in fundamental-weight coordinates, span the whole
lattice {forward_lean}`Fin n → ℤ`.

This file proves that the action is faithful and assembles these data into a Chevalley datum
{forward}`TauCeti.TypeDSpinCarrier.chevalleyDatum` applied to $`n` and $`hn` of type $`D_n`. Because
the weights of both half-spin summands occur, its weight lattice is the full weight lattice, and the
chosen basis of that lattice is the basis of fundamental weights. Hence the torus parameters, the
coordinate weights and the coordinate roots of the datum are the fundamental-weight coordinates used
by {name}`TauCeti.TypeDSpinCarrier.weightTorus` and by
{name}`TauCeti.DynkinType.simplyConnectedRootDatum`, with no change of basis.

Nothing here compares the group scheme of this datum with that of another datum of the same
type; the file only records the datum and the rewriting equations for its fields.

## Main definitions

* {forward}`TauCeti.TypeDSpinCarrier.chevalleyDatum`: the Chevalley datum of type $`D_n` on the full
  spin module, with the exterior coordinate lattice and fundamental-weight coordinates.

## Main results

* {forward}`TauCeti.TypeDSpinCarrier.pinnedRep_ι_injective`: the pinned spin action is faithful on
  the rational Lie algebra of type $`D_n`.
* {forward}`TauCeti.TypeDSpinCarrier.chevalleyDatum_weightLattice`: the datum has the full weight
  lattice.
* {forward}`TauCeti.TypeDSpinCarrier.chevalleyDatum_coordinateWeight`,
  {forward}`TauCeti.TypeDSpinCarrier.chevalleyDatum_fullWeightTorusRestriction` and
  {forward}`TauCeti.TypeDSpinCarrier.chevalleyDatum_coordinateRoot`: weights, torus parameters and
  roots are read in fundamental-weight coordinates.

## References

* C. Chevalley, _The Algebraic Theory of Spinors_, Chapter II.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Plate IV.
* R. Steinberg, _Lectures on Chevalley Groups_, Chapters 2 and 3.
* J. C. Jantzen, _Representations of Algebraic Groups_, II.1.

The datum assembly follows {module -checked}`TauCeti.Algebra.Lie.Symplectic.StandardCarrier.Datum`.
-/

public section

namespace TauCeti.TypeDSpinCarrier

open TauCeti.UniversalEnvelopingAlgebra

universe v

noncomputable section

variable (n : ℕ) (hn : 4 ≤ n)

/-! ## Faithfulness of the pinned spin action -/

/-- *The pinned spin action of type $`D_n` is faithful on the rational Lie algebra*: it is the
faithful full spin representation of the split even orthogonal Lie algebra, read through the
isomorphism {name}`TauCeti.TypeDStd.pinnedLieEquiv`. -/
theorem pinnedRep_ι_injective :
    Function.Injective fun x : (DynkinType.D n).lieAlgebra (DynkinType.valid_D.mpr hn) =>
      pinnedRep n hn (_root_.UniversalEnvelopingAlgebra.ι ℚ x) := by
  intro x y hxy
  apply (TypeDStd.pinnedLieEquiv n hn).injective
  apply (polarization n).typeDSpinLieRep_injective (polarizationBasis n)
    (splitEvenPolarization_line ℚ n)
  simpa only [pinnedRep_ι, LieEquiv.coe_toLieHom] using hxy

/-! ## The full-weight Chevalley datum -/

/-- *The full spin Chevalley datum of type $`D_n`*: the pinned spin action on the exterior algebra
of the split polarization, the exterior coordinate lattice with its basis
{lean}`TauCeti.TypeDSpinCarrier.latticeBasis n`, the spin weights
{lean}`TauCeti.TypeDSpinCarrier.basisWeight n`, and the fundamental weights as the basis of its
weight lattice. -/
-- The carrier, lattice and dimension are exposed so that dependent equations on representations,
-- basis vectors and matrix-valued points match `TauCeti.TypeDSpinCarrier` directly.
@[expose] def chevalleyDatum :
    (DynkinType.D n).ChevalleyDatum (DynkinType.valid_D.mpr hn) where
  carrier := ExteriorAlgebra ℚ (polarization n).W
  representation := pinnedRep n hn
  injective_representation_ι := pinnedRep_ι_injective n hn
  lattice := (lattice n).toAddSubgroup
  representation_mem_lattice := pinnedRep_kostantForm_mem_lattice n hn
  span_lattice_eq_top := by
    simpa only [Submodule.coe_toAddSubgroup] using
      TauCeti.ExteriorAlgebra.span_integralLattice_eq_top (polarizationBasis n)
  dim := dimension n
  basis := latticeBasis n
  weight := basisWeight n
  isCartanWeightVector_basis := isCartanWeightVector_pinnedRep_latticeBasis n hn
  weightLatticeBasis := (Pi.basisFun ℤ (Fin (DynkinType.D n).rank)).map
    (LinearEquiv.ofTop _ (span_range_basisWeight_eq_top n)).symm

/-- The full spin datum of type $`D_n` has dimension {lean}`TauCeti.TypeDSpinCarrier.dimension n`,
the number of sign sets. -/
theorem chevalleyDatum_dim : (chevalleyDatum n hn).dim = dimension n :=
  (rfl)

/-- The representation of the datum is {name}`TauCeti.TypeDSpinCarrier.pinnedRep`. -/
@[simp]
theorem chevalleyDatum_representation :
    (chevalleyDatum n hn).representation = pinnedRep n hn :=
  (rfl)

/-- The datum acts through {name}`TauCeti.TypeDSpinCarrier.pinnedRep` on enveloping algebra
elements. -/
-- Rewrite before simplifying the argument, since the generator equations are keyed on `ι`.
@[simp↓]
theorem chevalleyDatum_representation_apply
    (u : _root_.UniversalEnvelopingAlgebra ℚ
      ((DynkinType.D n).lieAlgebra (DynkinType.valid_D.mpr hn))) :
    (chevalleyDatum n hn).representation u = pinnedRep n hn u :=
  DFunLike.congr_fun (chevalleyDatum_representation n hn) u

/-- The admissible lattice of the datum is the exterior coordinate lattice. -/
@[simp]
theorem chevalleyDatum_lattice : (chevalleyDatum n hn).lattice = (lattice n).toAddSubgroup :=
  (rfl)

/-- The weight basis of the datum is {lean}`TauCeti.TypeDSpinCarrier.latticeBasis n`. -/
@[simp]
theorem chevalleyDatum_basis : (chevalleyDatum n hn).basis = latticeBasis n :=
  (rfl)

/-- Each basis vector of the datum is the exterior basis vector of its sign set. -/
@[simp↓]
theorem coe_chevalleyDatum_basis (a : Fin (dimension n)) :
    ((chevalleyDatum n hn).basis a : (chevalleyDatum n hn).carrier) =
      (polarizationBasis n).ExteriorAlgebra (signSet n a) :=
  coe_latticeBasis n a

/-- The basis weights of the datum are the spin weights
{lean}`TauCeti.TypeDSpinCarrier.basisWeight n`. -/
@[simp]
theorem chevalleyDatum_weight : (chevalleyDatum n hn).weight = basisWeight n :=
  (rfl)

/-- *The full spin datum of type $`D_n` has the full weight lattice*: the weights of the two
half-spin summands together span every fundamental weight. -/
@[simp]
theorem chevalleyDatum_weightLattice : (chevalleyDatum n hn).weightLattice = ⊤ :=
  (chevalleyDatum n hn).weightLattice_def.trans (span_range_basisWeight_eq_top n)

/-- The chosen weight-lattice basis of the datum is transported from {name}`Pi.basisFun`. -/
theorem chevalleyDatum_weightLatticeBasis :
    (chevalleyDatum n hn).weightLatticeBasis =
      (Pi.basisFun ℤ (Fin (DynkinType.D n).rank)).map
        (LinearEquiv.ofTop _ (chevalleyDatum_weightLattice n hn)).symm :=
  (rfl)

/-- The chosen weight-lattice basis of the datum is the standard basis of fundamental weights. -/
@[simp↓]
theorem coe_chevalleyDatum_weightLatticeBasis (i : Fin (DynkinType.D n).rank) :
    ((chevalleyDatum n hn).weightLatticeBasis i : Fin (DynkinType.D n).rank → ℤ) =
      Pi.single i 1 := by
  simp only [chevalleyDatum_weightLatticeBasis, Module.Basis.map_apply,
    LinearEquiv.coe_ofTop_symm_apply, Pi.basisFun_apply]

/-- The coordinate weights of the datum are the spin weights, without a change of basis. -/
@[simp]
theorem chevalleyDatum_coordinateWeight :
    (chevalleyDatum n hn).coordinateWeight = basisWeight n :=
  (chevalleyDatum n hn).coordinateWeight_eq_of_coe_weightLatticeBasis
    (coe_chevalleyDatum_weightLatticeBasis n hn)

/-- Restriction from the full weight lattice is the identity on torus parameters of the
datum. -/
@[simp↓]
theorem chevalleyDatum_fullWeightTorusRestriction {A : Type v} [CommRing A]
    (s : Fin (DynkinType.D n).rank → Aˣ) :
    (chevalleyDatum n hn).fullWeightTorusRestriction A s = s :=
  (chevalleyDatum n hn).fullWeightTorusRestriction_eq_of_coe_weightLatticeBasis A
    (coe_chevalleyDatum_weightLatticeBasis n hn) s

/-- The coordinate roots of the datum are the roots of the simply connected root datum of type
$`D_n` in fundamental-weight coordinates. -/
@[simp]
theorem chevalleyDatum_coordinateRoot (γ : Fin (DynkinType.D n).numRoots) :
    (chevalleyDatum n hn).coordinateRoot γ =
      ((DynkinType.D n).simplyConnectedRootDatum (DynkinType.valid_D.mpr hn)).root γ :=
  (chevalleyDatum n hn).coordinateRoot_eq_of_coe_weightLatticeBasis
    (coe_chevalleyDatum_weightLatticeBasis n hn) γ

end

end TauCeti.TypeDSpinCarrier
