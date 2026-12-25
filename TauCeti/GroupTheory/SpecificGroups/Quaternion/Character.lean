/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Character
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of the rotation subgroup of a quaternion group

The rotation subgroup of {forward_lean}`QuaternionGroup n` is cyclic of order $`2 \cdot n`, its
coordinate {name}`TauCeti.quaternionRotationsMulEquiv` identifying it with
{forward_lean}`Multiplicative (ZMod (2 * n))`. A $`(2 \cdot n)`-th root of unity therefore defines a
linear character by sending {forward_lean}`QuaternionGroup.a i` to the corresponding power: this
file specializes {name}`MulEquiv.zmodCoordChar` to that coordinate.

## Main definitions

* {forward}`TauCeti.quaternionRotationChar`: the character sending
  {forward_lean}`QuaternionGroup.a i` to $`\zeta^i`.
* {forward}`TauCeti.quaternionGroupTwoRotationChar`: the faithful character of the rotations of
  $`Q_8` sending {lean}`(QuaternionGroup.a 1 : QuaternionGroup 2)` to $`i`.

## Main results

* {forward}`TauCeti.quaternionRotationChar_injective`: a primitive root defines a faithful
  character.
-/

public section

namespace TauCeti

variable {n : ℕ} {M : Type*} [CommMonoid M] {ζ : M} [NeZero n]

/-- The character of the quaternion rotation subgroup attached to a $`(2 \cdot n)`-th root of unity
{lean}`ζ`, sending {forward_lean}`QuaternionGroup.a i` to $`\zeta^i`. It is
{name}`MulEquiv.zmodCoordChar` for the cyclic coordinate
{name}`TauCeti.quaternionRotationsMulEquiv`. -/
def quaternionRotationChar (hζ : ζ ^ (2 * n) = 1) : quaternionRotations n →* M :=
  (quaternionRotationsMulEquiv n).zmodCoordChar hζ

@[simp]
theorem quaternionRotationChar_apply (hζ : ζ ^ (2 * n) = 1) (x : quaternionRotations n) :
    quaternionRotationChar hζ x =
      ζ ^ (Multiplicative.toAdd (quaternionRotationsMulEquiv n x)).val :=
  (quaternionRotationsMulEquiv n).zmodCoordChar_apply hζ x

/-- The character sends {forward_lean}`QuaternionGroup.a i` to $`\zeta^i`. -/
theorem quaternionRotationChar_a (hζ : ζ ^ (2 * n) = 1) (i : ZMod (2 * n)) :
    quaternionRotationChar hζ ⟨QuaternionGroup.a i, a_mem_quaternionRotations i⟩ = ζ ^ i.val := by
  rw [quaternionRotationChar_apply, quaternionRotationsMulEquiv_a, toAdd_ofAdd]

/-- A primitive $`(2 \cdot n)`-th root of unity defines a faithful character of the quaternion
rotation subgroup: this is {name}`MulEquiv.zmodCoordChar_injective` for the rotation coordinate. -/
theorem quaternionRotationChar_injective (h : IsPrimitiveRoot ζ (2 * n)) :
    Function.Injective (quaternionRotationChar h.pow_eq_one) :=
  (quaternionRotationsMulEquiv n).zmodCoordChar_injective h

section QuaternionTwo

private theorem unitI_pow_four : (Units.mk0 Complex.I Complex.I_ne_zero) ^ 4 = 1 := by
  apply Units.ext
  simp

/-- The faithful character of the cyclic rotation subgroup of $`Q_8` sending
{lean}`(QuaternionGroup.a 1 : QuaternionGroup 2)` to $`i`. -/
noncomputable def quaternionGroupTwoRotationChar : quaternionRotations 2 →* ℂˣ :=
  quaternionRotationChar unitI_pow_four

/-- The value of {name}`TauCeti.quaternionGroupTwoRotationChar` at
{forward_lean}`QuaternionGroup.a i` is {lean}`i ^ i.val`. -/
@[simp]
theorem coe_quaternionGroupTwoRotationChar_a (i : ZMod 4) :
    (quaternionGroupTwoRotationChar
      ⟨QuaternionGroup.a i, by simp⟩ : ℂ) =
        Complex.I ^ i.val := by
  rw [quaternionGroupTwoRotationChar, quaternionRotationChar_a,
    Units.val_pow_eq_pow_val, Units.val_mk0]

/-- The character {name}`TauCeti.quaternionGroupTwoRotationChar` sends
{lean}`(QuaternionGroup.a 1 : QuaternionGroup 2)` to $`i`. -/
theorem coe_quaternionGroupTwoRotationChar_a_one :
    (quaternionGroupTwoRotationChar
      ⟨QuaternionGroup.a 1, a_mem_quaternionRotations (n := 2) 1⟩ : ℂ) = Complex.I := by
  rw [coe_quaternionGroupTwoRotationChar_a, ZMod.val_one_eq_one_mod]
  norm_num

/-- The character {name}`TauCeti.quaternionGroupTwoRotationChar` is faithful. -/
theorem quaternionGroupTwoRotationChar_injective :
    Function.Injective quaternionGroupTwoRotationChar := by
  apply quaternionRotationChar_injective
  apply IsPrimitiveRoot.coe_units_iff.mp
  rw [Units.val_mk0]
  exact Complex.isPrimitiveRoot_I

end QuaternionTwo

end TauCeti
