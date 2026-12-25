/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Character
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of the rotation subgroup of a dihedral group

The rotation subgroup {forward_lean}`TauCeti.dihedralRotations n` of {forward_lean}`DihedralGroup n`
is cyclic, its coordinate {name}`TauCeti.dihedralRotationsMulEquiv` identifying it with
{forward_lean}`Multiplicative (ZMod n)`. A character of it is therefore named by a single $`n`-th
root of unity $`\zeta`: this file specializes {name}`MulEquiv.zmodCoordChar` to that coordinate to
get {forward}`TauCeti.dihedralRotationChar`, the character sending the rotation
{name}`DihedralGroup.r` $`i` to $`\zeta^i`, and reads off that a _primitive_ root of unity gives a
faithful character.

This is separated from {module}`TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic` because
{name}`MulEquiv.zmodCoordChar` rests on {name}`AddChar.zmodChar`, which lives in the
number-theoretic part of Mathlib that the rotation subgroup itself does not need.

## Main definitions

* {forward}`TauCeti.dihedralRotationChar`: the character of the rotation subgroup sending
  {name}`DihedralGroup.r` $`i` to $`\zeta^i`, for $`\zeta` an $`n`-th root of unity.

## Main results

* {forward}`TauCeti.dihedralRotationChar_injective`: the character attached to a _primitive_ $`n`-th
  root of unity is faithful.
-/

public section

namespace TauCeti

variable {n : ℕ} {M : Type*} [CommMonoid M] {ζ : M} [NeZero n]

/-- *The character of the rotation subgroup attached to an {lean}`n`-th root of unity* {lean}`ζ`:
the rotation {name}`DihedralGroup.r` $`i` is sent to $`\zeta^i`, the exponent being the canonical
representative of $`i` in {lean}`ZMod n`. It is {name}`MulEquiv.zmodCoordChar` for the cyclic
coordinate {name}`TauCeti.dihedralRotationsMulEquiv`. -/
def dihedralRotationChar (hζ : ζ ^ n = 1) : dihedralRotations n →* M :=
  (dihedralRotationsMulEquiv n).zmodCoordChar hζ

@[simp]
theorem dihedralRotationChar_apply (hζ : ζ ^ n = 1) (x : dihedralRotations n) :
    dihedralRotationChar hζ x = ζ ^ (Multiplicative.toAdd (dihedralRotationsMulEquiv n x)).val :=
  (dihedralRotationsMulEquiv n).zmodCoordChar_apply hζ x

/-- The character sends the rotation {name}`DihedralGroup.r` $`i` to $`\zeta^i`. -/
theorem dihedralRotationChar_r (hζ : ζ ^ n = 1) (i : ZMod n) :
    dihedralRotationChar hζ ⟨DihedralGroup.r i, r_mem_dihedralRotations i⟩ = ζ ^ i.val := by
  rw [dihedralRotationChar_apply, dihedralRotationsMulEquiv_r, toAdd_ofAdd]

/-- *The character attached to a _primitive_ {lean}`n`-th root of unity is faithful*: this is
{name}`MulEquiv.zmodCoordChar_injective` for the rotation coordinate. -/
theorem dihedralRotationChar_injective (h : IsPrimitiveRoot ζ n) :
    Function.Injective (dihedralRotationChar h.pow_eq_one) :=
  (dihedralRotationsMulEquiv n).zmodCoordChar_injective h

end TauCeti
