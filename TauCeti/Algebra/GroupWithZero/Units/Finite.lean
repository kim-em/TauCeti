/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import scripts.DocRoles

set_option doc.verso true

/-!
# Powers in a finite group with zero

In a finite group with zero $`G_0`, for instance a finite field, every element is fixed by the
{forward_lean}`Nat.card G₀`-th power map. The nonzero elements are the units, one fewer than the
elements ({name}`Nat.card_eq_card_units_add_one`), and by Lagrange's theorem
({name}`pow_card_eq_one'`) each unit $`u` has
{forward_lean}`∀ {G₀ : Type} [GroupWithZero G₀] (u : G₀ˣ) [Finite G₀], u ^ Nat.card G₀ˣ = 1`;
multiplying once more by $`u` gives
{forward_lean}`∀ {G₀ : Type} [GroupWithZero G₀] (u : G₀), u ^ Nat.card G₀ = u`.

Mathlib states this for finite fields as
{name (scope := "Mathlib.FieldTheory.Finite.Basic")}`FiniteField.pow_card`, with the order written
as {name}`Fintype.card`. The form here, with {name}`Nat.card` and only {forward_lean}`[Finite G₀]`,
is the one in which an equation such as {forward_lean}`Nat.card K = q ^ 2` is rewritten.

## Main results

* {forward}`TauCeti.pow_natCard`: in a finite group with zero,
  {forward_lean}`∀ {G₀ : Type} [GroupWithZero G₀] (a : G₀), a ^ Nat.card G₀ = a`.
* {forward}`TauCeti.pow_left_bijective_of_coprime`: in a group with zero, $`x \mapsto x^n` is
  bijective when $`n \ne 0` and {forward_lean}`(Nat.card G₀ - 1).Coprime n`.
* {forward}`TauCeti.pow_three_bijective_of_card_mod_three_eq_two`: cubing is bijective when
  {forward_lean}`Nat.card G₀ ≡ 2 [MOD 3]`.
* {forward}`Units.orderOf_dvd_card_sub_one`: the order of a unit of a finite group with zero
  divides {forward_lean}`∀ {G₀ : Type} [Fintype G₀], Fintype.card G₀ - 1 = Fintype.card G₀ - 1`.
* {forward}`Units.one_le_card_sub_one_div_orderOf`: in a finite group with zero, the quotient
  $`(\operatorname{card}(G_0) - 1) / \operatorname{orderOf}(u)` is positive.
-/

public section

namespace TauCeti

/-- In a finite group with zero {lean}`G₀`, for instance a finite field, every element is fixed by
the {lean}`Nat.card G₀`-th power map. This is Mathlib's
{name (scope := "Mathlib.FieldTheory.Finite.Basic")}`FiniteField.pow_card` with the order written as
{lean}`Nat.card G₀` and only {lean}`[Finite G₀]` assumed; it is proved from Lagrange's theorem
{name}`pow_card_eq_one'` on the units. -/
@[simp]
theorem pow_natCard {G₀ : Type*} [GroupWithZero G₀] [Finite G₀] (a : G₀) :
    a ^ Nat.card G₀ = a := by
  obtain rfl | ha := eq_or_ne a 0
  · exact zero_pow Nat.card_pos.ne'
  have h := congrArg Units.val (pow_card_eq_one' (x := Units.mk0 a ha))
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h
  rw [Nat.card_eq_card_units_add_one, pow_succ, h, one_mul]

/-- In a group with zero {lean}`G₀`, for instance a finite field, $`x \mapsto x^n` is bijective when
$`n \ne 0` is coprime to {lean}`Nat.card G₀ - 1`, the order of the unit group if {lean}`G₀` is
finite. If {lean}`G₀` is infinite, then {lean}`Nat.card G₀ = 0` and the coprimality forces $`n = 1`.
-/
theorem pow_left_bijective_of_coprime {G₀ : Type*} [GroupWithZero G₀] {n : ℕ} (hn0 : n ≠ 0)
    (hn : (Nat.card G₀ - 1).Coprime n) : Function.Bijective (fun x : G₀ ↦ x ^ n) := by
  rcases finite_or_infinite G₀ with hfin | hinf
  swap
  · rw [Nat.card_eq_zero_of_infinite, Nat.zero_sub, Nat.coprime_zero_left] at hn
    subst hn
    simp only [pow_one]
    exact Function.bijective_id
  have hu : (Nat.card G₀ˣ).Coprime n := by rwa [Nat.card_units]
  refine Finite.injective_iff_bijective.mp fun x y h ↦ ?_
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hn0] at h
    exact ((pow_eq_zero_iff hn0).mp h.symm).symm
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow hn0] at h
    exact (pow_eq_zero_iff hn0).mp h
  have huv : Units.mk0 x hx = Units.mk0 y hy :=
    hu.pow_left_bijective.injective (Units.ext (by simpa only [Units.val_pow_eq_pow_val,
      Units.val_mk0] using h))
  simpa only [Units.val_mk0] using congrArg Units.val huv

/-- In a group with zero {lean}`G₀` with {lean}`Nat.card G₀ ≡ 2 [MOD 3]`, for instance a finite
field, cubing is a bijection. -/
theorem pow_three_bijective_of_card_mod_three_eq_two {G₀ : Type*} [GroupWithZero G₀]
    (hq : Nat.card G₀ % 3 = 2) : Function.Bijective (fun x : G₀ ↦ x ^ 3) := by
  refine pow_left_bijective_of_coprime three_ne_zero ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega

end TauCeti

namespace Units

/-- In a finite group with zero {lean}`G₀`, for instance a finite division ring, the order of a unit
divides {lean}`Fintype.card G₀ - 1`, the number of units. This generalizes Mathlib's
{name (scope := "Mathlib.FieldTheory.Finite.Basic")}`ZMod.orderOf_units_dvd_card_sub_one`. -/
theorem orderOf_dvd_card_sub_one {G₀ : Type*} [GroupWithZero G₀] [Fintype G₀]
    (u : G₀ˣ) : orderOf u ∣ Fintype.card G₀ - 1 := by
  classical
  rw [← Fintype.card_units]
  exact orderOf_dvd_card

/-- In a finite group with zero {lean}`G₀`, for instance a finite division ring, the order of a
unit is at most the number {lean}`Fintype.card G₀ - 1` of units, so their quotient is positive. -/
theorem one_le_card_sub_one_div_orderOf {G₀ : Type*} [GroupWithZero G₀] [Fintype G₀] (u : G₀ˣ) :
    1 ≤ (Fintype.card G₀ - 1) / orderOf u :=
  Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (orderOf_dvd_card_sub_one u)) (orderOf_pos u)

end Units
