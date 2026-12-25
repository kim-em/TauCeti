/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero extension of a unit character

{name}`MulChar.ofUnitHom` extends a unit homomorphism $`\chi \colon R^\times \to R'^\times` (a
monoid homomorphism) by zero to a multiplicative character. It carries the inverse of $`\chi` to
the inverse character, and for values in an
{name}`RCLike` field, where the values of $`\chi` on a finite unit group have norm one and so their
inverses are their conjugates, to the conjugate character. It also carries integer powers to
integer powers, and pulling homomorphisms back along a surjection onto their domain before
extending by zero is injective.

Restricting a character to a submonoid, {name}`MulChar.domRestrict`, is such a zero extension; it
commutes with inversion, and restricting to the top subring changes no values.

## Main results

* {forward}`MulChar.ofUnitHom_inv`:
  $`\operatorname{ofUnitHom}(\chi^{-1}) = \operatorname{ofUnitHom}(\chi)^{-1}`.
* {forward}`MulChar.ofUnitHom_inv_eq_star`: for {name}`RCLike` values,
  $`\operatorname{ofUnitHom}(\chi^{-1}) = \operatorname{star}(\operatorname{ofUnitHom}(\chi))`.
* {forward}`MulChar.ofUnitHom_zpow`:
  $`\operatorname{ofUnitHom}(\chi^n) = \operatorname{ofUnitHom}(\chi)^n`.
* {forward}`MulChar.star_apply_eq_pow_orderOf_sub_one`: for a nontrivial complex character $`\chi`
  of order $`d`, $`\operatorname{conj}(\chi(y)) = \chi(y)^{d - 1}`.
* {forward}`MulChar.ofUnitHom_comp_injective`: for a surjection $`f`, a monoid homomorphism from
  $`R^\times` onto $`G`, the map $`\chi \mapsto \operatorname{ofUnitHom}(\chi \circ f)` is
  injective.
* {forward}`MulChar.domRestrict_inv`:
  $`(\operatorname{domRestrict}(\chi, T))^{-1} = \operatorname{domRestrict}(\chi^{-1}, T)`.
* {forward}`MulChar.domRestrict_top_apply`: $`\operatorname{domRestrict}(\chi, \top)(x) = \chi(x)`.
-/

public section

namespace MulChar

/-- The zero extension of the inverse of a unit homomorphism is the inverse character. -/
theorem ofUnitHom_inv {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] (χ : Rˣ →* R'ˣ) :
    ofUnitHom χ⁻¹ = (ofUnitHom χ)⁻¹ := by
  simpa [ofUnitHom_eq] using map_inv (mulEquivToUnitHom (R := R) (R' := R')).symm χ

/-- The zero extension of an integer power of a unit homomorphism is that power of the zero
extension. -/
theorem ofUnitHom_zpow {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] (χ : Rˣ →* R'ˣ)
    (n : ℤ) : ofUnitHom (χ ^ n) = ofUnitHom χ ^ n := by
  simpa [ofUnitHom_eq] using map_zpow (mulEquivToUnitHom (R := R) (R' := R')).symm χ n

/-- Pulling unit homomorphisms back along a surjection onto {lean}`G` and extending by zero gives
different characters for different homomorphisms on {lean}`G`. -/
theorem ofUnitHom_comp_injective {R R' G : Type*} [CommMonoid R] [CommMonoidWithZero R']
    [MulOneClass G] {f : Rˣ →* G} (hf : Function.Surjective f) :
    Function.Injective fun χ : G →* R'ˣ ↦ ofUnitHom (χ.comp f) := fun a b hab ↦
  (MonoidHom.cancel_right hf).mp <| equivToUnitHom.symm.injective <| by
    simpa only [ofUnitHom_eq] using hab

/-- For a unit homomorphism {lean}`χ` with values in an {name}`RCLike` field {lean}`K` on a ring
with finitely many units, the zero extension of $`\chi^{-1}` is the conjugate of the zero extension
of {lean}`χ`. -/
theorem ofUnitHom_inv_eq_star {R K : Type*} [CommRing R] [Finite Rˣ] [RCLike K]
    (χ : Rˣ →* Kˣ) : ofUnitHom χ⁻¹ = star (ofUnitHom χ) := by
  ext a
  simpa using RCLike.inv_eq_conj
    (((Units.coeHom K).comp χ).isOfFinOrder (isOfFinOrder_of_finite a)).norm_eq_one

/-- For a nontrivial complex multiplicative character {lean}`χ` of order $`d` on a commutative ring
with finitely many units, $`\operatorname{conj}(\chi(y)) = \chi(y)^{d - 1}`. -/
theorem star_apply_eq_pow_orderOf_sub_one {R : Type*} [CommRing R] [Finite Rˣ]
    {χ : MulChar R ℂ} (hχ : χ ≠ 1) (y : R) : star (χ y) = χ y ^ (orderOf χ - 1) := by
  have hd : orderOf χ ≠ 1 := mt orderOf_eq_one_iff.mp hχ
  have hinv : χ⁻¹ = χ ^ (orderOf χ - 1) := inv_eq_of_mul_eq_one_right <| by
    rw [← pow_succ', Nat.sub_add_cancel χ.orderOf_pos, pow_orderOf_eq_one]
  rw [star_apply', hinv, pow_apply' χ (by have := χ.orderOf_pos; omega)]

/-- Restricting a character to a submonoid commutes with inversion. -/
@[simp]
theorem domRestrict_inv {R R' S : Type*} [CommMonoid R] [CommMonoidWithZero R'] [SetLike S R]
    [SubmonoidClass S R] (T : S) (χ : MulChar R R') :
    (χ.domRestrict T)⁻¹ = χ⁻¹.domRestrict T :=
  (map_inv (domRestrictHom T R') χ).symm

/-- Restricting a character of a ring to the top subring does not change its values. -/
theorem domRestrict_top_apply {A R' : Type*} [CommRing A] [CommMonoidWithZero R']
    (χ : MulChar A R') (x : (⊤ : Subring A)) : χ.domRestrict ⊤ x = χ x := by
  rw [domRestrict_apply]
  split_ifs with h
  · rfl
  · exact (χ.map_nonunit fun h' ↦ h ((isUnit_map_iff Subring.topEquiv x).mp h')).symm

end MulChar
