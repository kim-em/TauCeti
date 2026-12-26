/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Character
public import TauCeti.RepresentationTheory.Induction.LinearCharacter
public import TauCeti.RepresentationTheory.Induction.Mackey.LinearCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Inducing a linear character from the rotation subgroup of a dihedral group

The dihedral group {forward_lean}`DihedralGroup n` has a rotation subgroup of index $`2`, cyclic and
so commutative by {name}`TauCeti.dihedralRotationsMulEquiv`, and every representation induced from
it has twice the dimension it was induced from. Inducing a *linear* character $`\psi` of the
rotations therefore produces a two-dimensional representation, and this file settles, over an
algebraically closed field of characteristic zero, when it is irreducible: exactly when $`\psi` is
not its own inverse.

The criterion is the Mackey criterion for a linear character of an inverted subgroup of index two,
{name}`TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv`: the rotation subgroup is
inverted by every reflection ({name}`TauCeti.conj_eq_inv_of_notMem_dihedralRotations`), so the
condition left is the single $`\psi \ne \psi^{-1}`, that some value of $`\psi` is not a square root
of $`1`. That condition is not only sufficient but necessary, so the result is an $`\iff`.

The concrete instance carried out below is $`n = 4`: the character sending the rotation
{lean}`(DihedralGroup.r 1 : DihedralGroup 4)` of $`D_4` to $`i` has $`\psi(r 1)^2 = -1 \ne 1`, so it
induces a two-dimensional irreducible representation of $`D_4` over $`\mathbb{C}`.

## Main definitions

* {forward}`TauCeti.dihedralGroupFourRotationChar`: a faithful linear character of the rotation
  subgroup of $`D_4`, sending {lean}`(DihedralGroup.r 1 : DihedralGroup 4)` to $`i`.

## Main statements

* {forward}`TauCeti.simple_indFDRep_ofLinearCharacter_dihedralRotations_iff`: *over an algebraically
  closed field of characteristic zero, inducing a linear character of the rotation subgroup is
  irreducible exactly when the character is not its own inverse.*
* {forward}`TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralRotations`: the induced
  representation is two-dimensional, over any field.
* {forward}`TauCeti.dihedralGroupFourRotationChar_injective`: that character of $`D_4` is faithful.
* {forward}`TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar`: *the
  representation of $`D_4` over $`\mathbb{C}` induced from that faithful linear character is
  irreducible*, the Mackey criterion certifying it.
* {forward}`TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar`: it is
  two-dimensional; with the previous statement this is the two-dimensional irreducible of $`D_4`.

## Implementation notes

{name}`TauCeti.dihedralRotationChar`, the character of the rotation subgroup attached to an $`n`-th
root of unity, is pure group theory and lives with the rotation subgroup in
{module}`TauCeti.GroupTheory.SpecificGroups.Dihedral.Character`; only its consequences for induced
representations are here.

The irreducibility criterion is stated over an algebraically closed field of characteristic zero,
which is what {name}`TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv` asks for, and its
coefficient field is moreover constrained to {lean}`Type` rather than {lean}`Type*`, that criterion
placing the field and the group in a common universe and {forward_lean}`DihedralGroup n` living in
{lean}`Type`. The dimension count asks for neither: it holds over any field, in any universe.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Chapter 5.3 and Chapter 7.4.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

section Dimension

variable {k : Type u} [Field k] {n : ℕ}

/-- *The induced representation is two-dimensional*: the rotation subgroup has index $`2` and a
linear character is one-dimensional. -/
theorem finrank_indFDRep_ofLinearCharacter_dihedralRotations (ψ : dihedralRotations n →* kˣ) :
    Module.finrank k (indFDRep (FDRep.ofLinearCharacter ψ)) = 2 := by
  rw [finrank_indFDRep_ofLinearCharacter, index_dihedralRotations]

end Dimension

section Irreducibility

variable {k : Type} [Field k] {n : ℕ} [NeZero n] [IsAlgClosed k] [CharZero k]

/-- *Over an algebraically closed field of characteristic zero, inducing a linear character of the
rotation subgroup of a dihedral group is irreducible exactly when the character is not its own
inverse.* The rotation subgroup has index two and is inverted by every reflection, so this is
{name}`TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv`. -/
theorem simple_indFDRep_ofLinearCharacter_dihedralRotations_iff (ψ : dihedralRotations n →* kˣ) :
    Simple (indFDRep (FDRep.ofLinearCharacter ψ)) ↔ ∃ x, ψ x ^ 2 ≠ 1 :=
  simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv (index_dihedralRotations n)
    (sr_notMem_dihedralRotations 0)
    (fun _ hx => conj_eq_inv_of_notMem_dihedralRotations (sr_notMem_dihedralRotations 0) hx) ψ

end Irreducibility

section DihedralFour

private theorem isPrimitiveRoot_unitI :
    IsPrimitiveRoot (Units.mk0 Complex.I Complex.I_ne_zero) 4 :=
  IsPrimitiveRoot.coe_units_iff.mp (by
    rw [Units.val_mk0]
    exact Complex.isPrimitiveRoot_I)

/-- *A faithful linear character of the rotation subgroup of $`D_4`*, sending the rotation
{lean}`(DihedralGroup.r 1 : DihedralGroup 4)` to the primitive fourth root of unity $`i`. -/
noncomputable def dihedralGroupFourRotationChar : dihedralRotations 4 →* ℂˣ :=
  dihedralRotationChar isPrimitiveRoot_unitI.pow_eq_one

/-- The value of {name}`TauCeti.dihedralGroupFourRotationChar` at a rotation is the corresponding
power of {lean}`i`. -/
@[simp]
theorem coe_dihedralGroupFourRotationChar_r (i : ZMod 4) :
    (dihedralGroupFourRotationChar ⟨DihedralGroup.r i, r_mem_dihedralRotations i⟩ : ℂ) =
      Complex.I ^ i.val := by
  rw [dihedralGroupFourRotationChar, dihedralRotationChar_r, Units.val_pow_eq_pow_val,
    Units.val_mk0]

/-- {name}`TauCeti.dihedralGroupFourRotationChar` sends the generating rotation to $`i`. -/
theorem coe_dihedralGroupFourRotationChar_r_one :
    (dihedralGroupFourRotationChar ⟨DihedralGroup.r 1, r_mem_dihedralRotations 1⟩ : ℂ) =
      Complex.I := by
  rw [coe_dihedralGroupFourRotationChar_r, ZMod.val_one_eq_one_mod]
  norm_num

/-- *{name}`TauCeti.dihedralGroupFourRotationChar` is faithful*: $`i` is a _primitive_ fourth root
of unity, so this is {name}`TauCeti.dihedralRotationChar_injective`. -/
theorem dihedralGroupFourRotationChar_injective :
    Function.Injective dihedralGroupFourRotationChar :=
  dihedralRotationChar_injective isPrimitiveRoot_unitI

/-- *The representation of $`D_4` induced from a faithful linear character of its rotation subgroup
is irreducible*, by the Mackey criterion: conjugation by a reflection sends $`i` to $`-i`. -/
theorem simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar :
    Simple (indFDRep (FDRep.ofLinearCharacter dihedralGroupFourRotationChar)) := by
  refine (simple_indFDRep_ofLinearCharacter_dihedralRotations_iff dihedralGroupFourRotationChar).mpr
    ⟨⟨DihedralGroup.r 1, r_mem_dihedralRotations 1⟩, fun hc => ?_⟩
  have h : (Complex.I) ^ 2 = 1 := by
    rw [← coe_dihedralGroupFourRotationChar_r_one, ← Units.val_pow_eq_pow_val, hc, Units.val_one]
  rw [Complex.I_sq] at h
  exact absurd h (by norm_num)

/-- *The induced representation of $`D_4` is two-dimensional*, so with
{name}`TauCeti.simple_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar` it is a
two-dimensional irreducible representation of $`D_4`. -/
theorem finrank_indFDRep_ofLinearCharacter_dihedralGroupFourRotationChar :
    Module.finrank ℂ (indFDRep (FDRep.ofLinearCharacter dihedralGroupFourRotationChar)) = 2 :=
  finrank_indFDRep_ofLinearCharacter_dihedralRotations dihedralGroupFourRotationChar

end DihedralFour

end TauCeti
