/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of a cyclic group read off a {name}`ZMod` coordinate

A group $`H` presented as cyclic of order $`m` by a coordinate
{lean}`∀ {H : Type} [Group H] {m : ℕ} (e : H ≃* Multiplicative (ZMod m)), e = e` has its characters
named by the $`m`-th roots of unity: the character attached to $`\zeta` sends the element with
coordinate $`i` to $`\zeta^i`. This file reads Mathlib's {name}`AddChar.zmodChar` through such a
coordinate to get {forward}`MulEquiv.zmodCoordChar`, and shows that a _primitive_ root of unity
gives a faithful character.

The coordinate is data, not merely the existence of
{lean}`∀ (H : Type) [Group H], IsCyclic H → True`: the character depends on which generator $`e`
names, a different coordinate permuting the characters among themselves. Concrete cyclic subgroups
come with a preferred coordinate -- the rotation subgroup of a dihedral or a generalized quaternion
group, for instance -- and the characters used there are the specializations of this one.

## Main definitions

* {forward}`MulEquiv.zmodCoordChar`: the character sending the element with coordinate $`i` to
  $`\zeta^i`, for $`\zeta` an $`m`-th root of unity.

## Main results

* {forward}`MulEquiv.zmodCoordChar_injective`: the character attached to a _primitive_ $`m`-th root
  of unity is faithful.
-/

public section

namespace MulEquiv

variable {H M : Type*} [Group H] [CommMonoid M] {m : ℕ} [NeZero m] {ζ : M}

/-- *The character of a cyclic group attached to an {lean}`m`-th root of unity* {lean}`ζ`, read off
a coordinate {lean}`e : H ≃* Multiplicative (ZMod m)`: the element with coordinate $`i` is sent to
$`\zeta^i`, the exponent being the canonical representative of $`i` in {lean}`ZMod m`. It is
Mathlib's {name}`AddChar.zmodChar` composed with {lean}`e`. -/
def zmodCoordChar (e : H ≃* Multiplicative (ZMod m)) (hζ : ζ ^ m = 1) : H →* M :=
  (AddChar.toMonoidHomEquiv (AddChar.zmodChar m hζ)).comp e.toMonoidHom

@[simp]
theorem zmodCoordChar_apply (e : H ≃* Multiplicative (ZMod m)) (hζ : ζ ^ m = 1) (x : H) :
    zmodCoordChar e hζ x = ζ ^ (Multiplicative.toAdd (e x)).val := by
  simp [zmodCoordChar, AddChar.zmodChar_apply]

/-- *The character attached to a _primitive_ {lean}`m`-th root of unity is faithful*: it takes the
value $`1` only at the identity. -/
theorem zmodCoordChar_injective (e : H ≃* Multiplicative (ZMod m)) (h : IsPrimitiveRoot ζ m) :
    Function.Injective (zmodCoordChar e h.pow_eq_one) := by
  refine (injective_iff_map_eq_one _).mpr fun x hx => ?_
  simpa [h.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff] using hx

end MulEquiv
