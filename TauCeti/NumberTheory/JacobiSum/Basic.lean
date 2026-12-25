/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.JacobiSum.Basic
public import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi sums: transport, shifts and scaling

Mathlib's {name}`jacobiSum_ringHomComp` moves a Jacobi sum
$`J(\chi, \psi) = \sum_x \chi(x) \psi(1 - x)` along a homomorphism of the coefficient ring. Here we
also change the domain: if a ring isomorphism $`e : R \simeq_{+*} S` of finite rings and a
coefficient homomorphism $`f` carry $`\chi` to $`\chi'` and $`\psi` to $`\psi'`, in the sense that
$`f(\chi(a)) = \chi'(e(a))` and $`f(\psi(a)) = \psi'(e(a))`, then
$`f (J(\chi, \psi)) = J(\chi', \psi')`. This is how a ring isomorphism of rings of integers acts on
Jacobi sums of characters of their residue fields, such as power residue symbols.

Point counts give the sum $`\sum_x \chi(x) \psi(c - x)` with a general $`c` in place of $`1`. For a
unit $`c` the substitution $`x = c y` turns it into $`(\chi \psi)(c) J(\chi, \psi)`. A unit factor
$`b` in $`\psi(a - b x)` comes out as $`\chi(b^{-1})`, for every $`a`. For $`c = 0` the sum is
$`\psi(-1) \sum_x (\chi \psi)(x)`. If the coefficient ring is a domain, this is
$`\chi(-1) \cdot \#F^\times` if $`\chi \psi = 1` and zero otherwise; for a finite field $`F` with
$`q` elements, $`\#F^\times = q - 1` (Mathlib's {name}`Fintype.card_units`).

## Main results

* {forward}`TauCeti.map_jacobiSum`: transport of Jacobi sums along $`e` and $`f`.
* {forward}`MulChar.sum_mul_apply_sub_eq_mul_jacobiSum`: for a unit $`c`,
  $`\sum_x \chi(x) \psi(c - x) = (\chi \psi)(c) J(\chi, \psi)`.
* {forward}`MulChar.sum_mul_apply_sub_mul_eq`: for a unit $`b`,
  $`\sum_x \chi(x) \psi(a - b x) = \chi(b^{-1}) \sum_x \chi(x) \psi(a - x)`.
* {forward}`MulChar.sum_mul_apply_sub_mul_eq_mul_jacobiSum`: for units $`a` and $`b`,
  $`\sum_x \chi(x) \psi(a - b x) = \chi(b^{-1}) (\chi \psi)(a) J(\chi, \psi)`.
* {forward}`MulChar.sum_mul_apply_add_eq_mul_jacobiSum`: for a unit $`a`,
  $`\sum_u \chi(u) \psi(u + a) = \psi(a) \chi(-a) J(\chi, \psi)`.
* {forward}`MulChar.sum_mul_apply_neg_eq_ite`: with values in a domain, $`\sum_x \chi(x) \psi(-x)`
  is $`\chi(-1) \cdot \#F^\times` if $`\chi \psi = 1` and zero otherwise.
* {forward}`MulChar.jacobiSum_one_right`: $`J(\chi, 1)` is the sum of $`\chi` over the $`x` with
  $`1 - x` a unit.
-/

public section

namespace TauCeti

variable {R S R' R'' F : Type*} [CommRing R] [Fintype R] [CommRing S] [Fintype S] [CommRing R']
  [CommRing R''] [FunLike F R' R''] [RingHomClass F R' R'']

/-- *Transport of Jacobi sums.* If a ring isomorphism {lean}`e` of the domains and a homomorphism
{lean}`f` of the coefficients carry {lean}`χ` to {lean}`χ'` and {lean}`ψ` to {lean}`ψ'`, then
$`f (J(\chi, \psi)) = J(\chi', \psi')`. -/
theorem map_jacobiSum {f : F} {e : R ≃+* S} {χ ψ : MulChar R R'} {χ' ψ' : MulChar S R''}
    (hχ : ∀ a, f (χ a) = χ' (e a)) (hψ : ∀ a, f (ψ a) = ψ' (e a)) :
    f (jacobiSum χ ψ) = jacobiSum χ' ψ' := by
  simp only [jacobiSum, map_sum, map_mul, hχ, hψ, map_sub, map_one]
  exact e.toEquiv.sum_comp fun x => χ' x * ψ' (1 - x)

end TauCeti

namespace MulChar

open Finset

variable {F R : Type*} [CommRing F] [Fintype F] [CommRing R]

/-- *Scaling a shifted sum.* For a unit {lean}`b`,
$`\sum_x \chi(x) \psi(a - b x) = \chi(b^{-1}) \sum_x \chi(x) \psi(a - x)`, by the substitution
$`x = b^{-1} y`. -/
theorem sum_mul_apply_sub_mul_eq (χ ψ : MulChar F R) (a : F) (b : Fˣ) :
    ∑ x, χ x * ψ (a - b * x) = χ ↑b⁻¹ * ∑ x, χ x * ψ (a - x) := by
  rw [mul_sum, ← Fintype.sum_bijective ((↑b⁻¹ : F) * ·) b⁻¹.mulLeft_bijective _ _ fun _ ↦ rfl]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Units.mul_inv_cancel_left, map_mul, mul_assoc]

/-- *The shifted Jacobi sum.* For a unit {lean}`c`,
$`\sum_x \chi(x) \psi(c - x) = (\chi \psi)(c) J(\chi, \psi)`: this is
{name}`MulChar.sum_mul_apply_mul_sub_eq` at the shift $`1`. -/
theorem sum_mul_apply_sub_eq_mul_jacobiSum (χ ψ : MulChar F R) (c : Fˣ) :
    ∑ x, χ x * ψ (c - x) = (χ * ψ) c * jacobiSum χ ψ := by
  rw [jacobiSum, ← sum_mul_apply_mul_sub_eq, mul_one]

/-- *The scaled Jacobi sum.* For units {lean}`a` and {lean}`b`,
$`\sum_x \chi(x) \psi(a - b x) = \chi(b^{-1}) (\chi \psi)(a) J(\chi, \psi)`. -/
theorem sum_mul_apply_sub_mul_eq_mul_jacobiSum (χ ψ : MulChar F R) (a b : Fˣ) :
    ∑ x, χ x * ψ (a - b * x) = χ ↑b⁻¹ * ((χ * ψ) a * jacobiSum χ ψ) := by
  rw [sum_mul_apply_sub_mul_eq, sum_mul_apply_sub_eq_mul_jacobiSum]

/-- *The translated Jacobi sum.* For a unit {lean}`a`,
$`\sum_u \chi(u) \psi(u + a) = \psi(a) \chi(-a) J(\chi, \psi)`. -/
theorem sum_mul_apply_add_eq_mul_jacobiSum (χ ψ : MulChar F R) (a : Fˣ) :
    ∑ u, χ u * ψ (u + a) = ψ a * χ (-(a : F)) * jacobiSum χ ψ := by
  -- This is `sum_mul_apply_sub_mul_eq_mul_jacobiSum` at `b = -1`.
  have h := sum_mul_apply_sub_mul_eq_mul_jacobiSum χ ψ a (-1)
  simp only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_mul, sub_neg_eq_add,
    mul_apply] at h
  simp_rw [add_comm _ (a : F)]
  rw [h, neg_eq_neg_one_mul (a : F), map_mul]
  ring

/-- *The Jacobi sum at $`c = 0`.* With values in a domain, $`\sum_x \chi(x) \psi(-x)` is
$`\chi(-1) \cdot \#F^\times` if $`\chi \psi = 1` and zero otherwise. -/
theorem sum_mul_apply_neg_eq_ite [IsDomain R] (χ ψ : MulChar F R) [Decidable (χ * ψ = 1)] :
    ∑ x, χ x * ψ (-x) = if χ * ψ = 1 then χ (-1) * (Nat.card Fˣ : R) else 0 := by
  have h (x : F) : χ x * ψ (-x) = ψ (-1) * (χ * ψ) x := by
    rw [neg_eq_neg_one_mul x, map_mul, mul_apply]
    ring
  simp_rw [h, ← mul_sum]
  split_ifs with hχψ
  · classical
    rw [hχψ, sum_one_eq_card_units, Nat.card_eq_fintype_card]
    -- `χ(-1) ψ(-1) = 1` and `ψ(-1) ^ 2 = 1` give `ψ(-1) = χ(-1)`.
    have h1 : χ (-1) * ψ (-1) = 1 := by rw [← mul_apply, hχψ, one_apply isUnit_one.neg]
    congr 1
    linear_combination (-ψ (-1)) * h1 + χ (-1) * ψ.apply_neg_one_mul_self
  · rw [sum_eq_zero_of_ne_one hχψ, mul_zero]

/-- The Jacobi sum of {lean}`χ` and the trivial character is the sum of {lean}`χ` over the $`x` with
$`1 - x` a unit. -/
theorem jacobiSum_one_right [DecidablePred (IsUnit : F → Prop)] (χ : MulChar F R) :
    jacobiSum χ 1 = ∑ x with IsUnit (1 - x), χ x := by
  rw [jacobiSum, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : IsUnit (1 - x)
  · simp [one_apply hx, hx]
  · simp [hx]

end MulChar
