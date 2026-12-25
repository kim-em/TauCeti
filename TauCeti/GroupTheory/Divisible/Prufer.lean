/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AddCircle
public import TauCeti.GroupTheory.Divisible.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Prüfer groups in the rational circle

For any natural $`p`, {forward_lean}`TauCeti.ratCirclePrimaryComponent p` is the $`p`-primary
component of $`\mathbb{Q}/\mathbb{Z}`. When $`p` is prime this is the Prüfer $`p`-group. It is
divisible for every $`p`. For nonzero $`p`, {forward_lean}`ZMod.toRatCirclePrimaryComponent p`
identifies {forward_lean}`ZMod p` with its $`p`-torsion. At $`p = 0`, the map is zero.

## Main definitions

* {forward}`TauCeti.ratCirclePrimaryComponent`: the $`p`-primary component of the rational circle.
* {forward}`ZMod.toRatCirclePrimaryComponent`: the canonical cyclic map into that component.

## Main results

* {forward}`TauCeti.isDivisible_ratCirclePrimaryComponent`: every primary component of the rational
  circle is divisible.
* {forward}`ZMod.toRatCirclePrimaryComponent_injective`,
  {forward}`ZMod.toRatCirclePrimaryComponent_range`: for nonzero $`p`, the cyclic map is injective
  with image the $`p`-torsion.
-/

public section

namespace TauCeti

open AddSubgroup

/-- The {lean}`p`-primary component of $`\mathbb{Q}/\mathbb{Z}`; for prime {lean}`p`, this is the
Prüfer {lean}`p`-group. -/
abbrev ratCirclePrimaryComponent (p : ℕ) := AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) p

/-- Every primary component of the rational circle is divisible. -/
theorem isDivisible_ratCirclePrimaryComponent (p : ℕ) :
    (ratCirclePrimaryComponent p).IsDivisible := by
  exact AddCommGroup.isDivisible_primaryComponent p

end TauCeti

namespace ZMod

open TauCeti AddSubgroup

/-- The canonical map from {lean}`ZMod p` to the {lean}`p`-primary component of
$`\mathbb{Q}/\mathbb{Z}`. For nonzero {lean}`p`, it embeds the order-{lean}`p` cyclic group. At
$`p = 0`, it is the zero map. -/
def toRatCirclePrimaryComponent (p : ℕ) : ZMod p →+ ratCirclePrimaryComponent p where
  toFun x := ⟨ZMod.toRatAddCircle p x, 1, by
    have hx : p • ZMod.toRatAddCircle p x = 0 := by rw [← map_nsmul]; simp
    simpa using hx⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

/-- The cyclic map agrees with the rational-circle character. -/
@[simp]
theorem toRatCirclePrimaryComponent_coe (p : ℕ) (a : ZMod p) :
    (toRatCirclePrimaryComponent p a : AddCircle (1 : ℚ)) = ZMod.toRatAddCircle p a := by
  simp only [toRatCirclePrimaryComponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- The canonical cyclic map is injective for nonzero modulus. -/
theorem toRatCirclePrimaryComponent_injective (p : ℕ) [NeZero p] :
    Function.Injective (toRatCirclePrimaryComponent p) :=
  fun _ _ h ↦ ZMod.toRatAddCircle_injective p (congrArg Subtype.val h)

/-- For a nonzero modulus, only zero maps to zero in the primary component. -/
@[simp]
theorem toRatCirclePrimaryComponent_eq_zero (p : ℕ) [NeZero p] {a : ZMod p} :
    toRatCirclePrimaryComponent p a = 0 ↔ a = 0 :=
  (toRatCirclePrimaryComponent_injective p).eq_iff' (map_zero _)

/-- The image of the canonical cyclic embedding is exactly the {lean}`p`-torsion. -/
theorem toRatCirclePrimaryComponent_range (p : ℕ) [NeZero p] :
    (toRatCirclePrimaryComponent p).range = (ratCirclePrimaryComponent p)[p] := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul]
    simp
  · intro hx
    obtain ⟨a, ha⟩ := ZMod.exists_toRatAddCircle_eq_of_nsmul_eq_zero p
      (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp hx))
    exact ⟨a, Subtype.ext ha⟩

end ZMod
