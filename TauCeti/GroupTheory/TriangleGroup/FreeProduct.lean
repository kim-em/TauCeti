/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import TauCeti.GroupTheory.TriangleGroup.Basic
import TauCeti.Algebra.Group.Equiv.Pow
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.Coprod.NormalForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Free-product triangle groups $`\Delta(a, b, 0)`

When the third parameter of the oriented triangle group $`\Delta(a, b, c)` is $`0`, the power
relator $`z^0 = 1` is trivial and the product relator $`z \cdot y \cdot x = 1` eliminates
$`z = (y \cdot x)^{-1}`, leaving no relation between $`x` and $`y` beyond $`x^a = 1` and $`y^b = 1`.
Thus $`\Delta(a, b, 0)` is isomorphic to the free product
{forward_lean (ns := TauCeti.TriangleGroup)}`Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))`
for all natural numbers $`a` and $`b` (including $`a = 0` or $`b = 0`, where {lean}`ZMod 0 = ℤ`).

As a consequence of this decomposition, {forward_lean (ns := TauCeti.TriangleGroup)}`x a b 0` and
{forward_lean (ns := TauCeti.TriangleGroup)}`y a b 0` have exact orders $`a` and $`b`, while
{forward_lean (ns := TauCeti.TriangleGroup)}`z a b 0` has infinite order
({forward_lean (ns := TauCeti.TriangleGroup)}`orderOf (z a b 0) = 0`) whenever $`a \ne 1` and
$`b \ne 1`.

## Main definitions and results

* {forward}`TauCeti.TriangleGroup.equivCoprod`: the isomorphism
  {forward_lean (ns := TauCeti.TriangleGroup)}`TriangleGroup a b 0 ≃* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))`.
* {forward}`TauCeti.TriangleGroup.orderOf_x_zero`, {forward}`TauCeti.TriangleGroup.orderOf_y_zero`,
  {forward}`TauCeti.TriangleGroup.not_isOfFinOrder_z_zero`,
  {forward}`TauCeti.TriangleGroup.orderOf_z_zero_of_ne_one`,
  {forward}`TauCeti.TriangleGroup.orderOf_z_zero_one_left`,
  {forward}`TauCeti.TriangleGroup.orderOf_z_zero_one_right`,
  {forward}`TauCeti.TriangleGroup.orderOf_z_zero`: exact orders of the three generators.
-/

public section

noncomputable section

namespace TauCeti.TriangleGroup

/-- *Free-product decomposition of $`\Delta(a, b, 0)`.* For all $`a b : \mathbb{N}`, the triangle
group {lean}`TriangleGroup a b 0` is isomorphic to
{forward_lean (ns := TauCeti.TriangleGroup)}`Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b))`,
sending {name}`x` to
{lean}`Monoid.Coprod.inl (N := Multiplicative (ZMod b)) (Multiplicative.ofAdd (1 : ZMod a))` and
{name}`y` to
{lean}`Monoid.Coprod.inr (M := Multiplicative (ZMod a)) (Multiplicative.ofAdd (1 : ZMod b))`. -/
def equivCoprod (a b : ℕ) :
    TriangleGroup a b 0 ≃* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)) :=
  MonoidHom.toMulEquiv
    (lift (.inl (.ofAdd 1)) (.inr (.ofAdd 1)) (.inr (.ofAdd 1) * .inl (.ofAdd 1))⁻¹
      (by rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one])
      (by rw [← map_pow, Multiplicative.ofAdd_one_pow, map_one])
      (pow_zero _)
      (by rw [mul_assoc, inv_mul_cancel]))
    (Monoid.Coprod.lift (zmodLift (x a b 0) (x_pow a b 0) (fun _ ↦ Group.isUnit _))
      (zmodLift (y a b 0) (y_pow a b 0) (fun _ ↦ Group.isUnit _)))
    (by ext <;> simp)
    (Monoid.Coprod.hom_ext (MonoidHom.ext_mzmod (by simp)) (MonoidHom.ext_mzmod (by simp)))

/-- {name}`equivCoprod` maps the first generator {lean}`x a b 0` to
{lean}`Monoid.Coprod.inl (N := Multiplicative (ZMod b)) (Multiplicative.ofAdd (1 : ZMod a))`. -/
@[simp]
theorem equivCoprod_x (a b : ℕ) :
    equivCoprod a b (x a b 0) = .inl (.ofAdd 1) := by
  simp [equivCoprod]

/-- {name}`equivCoprod` maps the second generator {lean}`y a b 0` to
{lean}`Monoid.Coprod.inr (M := Multiplicative (ZMod a)) (Multiplicative.ofAdd (1 : ZMod b))`. -/
@[simp]
theorem equivCoprod_y (a b : ℕ) :
    equivCoprod a b (y a b 0) = .inr (.ofAdd 1) := by
  simp [equivCoprod]

/-- {name}`equivCoprod` maps the third generator {lean}`z a b 0` to
{lean}`Monoid.Coprod.inl (Multiplicative.ofAdd (-1 : ZMod a)) * Monoid.Coprod.inr (Multiplicative.ofAdd (-1 : ZMod b))`.
-/
@[simp]
theorem equivCoprod_z (a b : ℕ) :
    equivCoprod a b (z a b 0) = .inl (.ofAdd (-1)) * .inr (.ofAdd (-1)) := by
  simp [equivCoprod]

/-- The inverse of {name}`equivCoprod` sends
{lean}`Monoid.Coprod.inl (N := Multiplicative (ZMod b)) (Multiplicative.ofAdd (1 : ZMod a))` to
{lean}`x a b 0`. -/
@[simp]
theorem equivCoprod_symm_inl_ofAdd_one (a b : ℕ) :
    (equivCoprod a b).symm (.inl (.ofAdd 1)) = x a b 0 := by
  rw [← equivCoprod_x a b, MulEquiv.symm_apply_apply]

/-- The inverse of {name}`equivCoprod` sends
{lean}`Monoid.Coprod.inr (M := Multiplicative (ZMod a)) (Multiplicative.ofAdd (1 : ZMod b))` to
{lean}`y a b 0`. -/
@[simp]
theorem equivCoprod_symm_inr_ofAdd_one (a b : ℕ) :
    (equivCoprod a b).symm (.inr (.ofAdd 1)) = y a b 0 := by
  rw [← equivCoprod_y a b, MulEquiv.symm_apply_apply]

/-- The inverse of {name}`equivCoprod` sends
{lean}`Monoid.Coprod.inl (N := Multiplicative (ZMod b)) (Multiplicative.ofAdd (k : ZMod a))` to
{lean}`x a b 0 ^ k`. -/
@[simp]
theorem equivCoprod_symm_inl_ofAdd_intCast (a b : ℕ) (k : ℤ) :
    (equivCoprod a b).symm (.inl (.ofAdd (k : ZMod a))) = x a b 0 ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow, equivCoprod_symm_inl_ofAdd_one]

/-- The inverse of {name}`equivCoprod` sends
{lean}`Monoid.Coprod.inr (M := Multiplicative (ZMod a)) (Multiplicative.ofAdd (k : ZMod b))` to
{lean}`y a b 0 ^ k`. -/
@[simp]
theorem equivCoprod_symm_inr_ofAdd_intCast (a b : ℕ) (k : ℤ) :
    (equivCoprod a b).symm (.inr (.ofAdd (k : ZMod b))) = y a b 0 ^ k := by
  rw [Multiplicative.ofAdd_intCast, map_zpow, map_zpow, equivCoprod_symm_inr_ofAdd_one]

/-- The first generator {lean}`x a b 0` of $`\Delta(a, b, 0)` has order {lean}`a` (for $`a = 0`,
infinite order). -/
@[simp]
theorem orderOf_x_zero (a b : ℕ) : orderOf (x a b 0) = a := by
  rw [← (equivCoprod a b).orderOf_eq, equivCoprod_x,
    orderOf_injective (Monoid.Coprod.inl :
      Multiplicative (ZMod a) →* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)))
      Monoid.Coprod.inl_injective (.ofAdd 1),
    orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- The second generator {lean}`y a b 0` of $`\Delta(a, b, 0)` has order {lean}`b` (for $`b = 0`,
infinite order). -/
@[simp]
theorem orderOf_y_zero (a b : ℕ) : orderOf (y a b 0) = b := by
  rw [← (equivCoprod a b).orderOf_eq, equivCoprod_y,
    orderOf_injective (Monoid.Coprod.inr :
      Multiplicative (ZMod b) →* Monoid.Coprod (Multiplicative (ZMod a)) (Multiplicative (ZMod b)))
      Monoid.Coprod.inr_injective (.ofAdd 1),
    orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- When $`a \ne 1` and $`b \ne 1`, the third generator {lean}`z a b 0 = (y a b 0 * x a b 0)⁻¹` of
$`\Delta(a, b, 0)` has infinite order. -/
theorem not_isOfFinOrder_z_zero {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) :
    ¬IsOfFinOrder (z a b 0) := by
  rw [← (equivCoprod a b).isOfFinOrder_iff, equivCoprod_z]
  exact Monoid.Coprod.not_isOfFinOrder_inl_mul_inr
    (by simp [ZMod.one_eq_zero_iff, ha]) (by simp [ZMod.one_eq_zero_iff, hb])

/-- When $`a \ne 1` and $`b \ne 1`, {lean}`orderOf (z a b 0) = 0`. -/
theorem orderOf_z_zero_of_ne_one {a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) :
    orderOf (z a b 0) = 0 :=
  orderOf_eq_zero (not_isOfFinOrder_z_zero ha hb)

/-- When $`a = 1`, {lean}`x 1 b 0 = 1`, so {lean}`z 1 b 0 = (y 1 b 0)⁻¹` has order {lean}`b`. -/
@[simp]
theorem orderOf_z_zero_one_left (b : ℕ) : orderOf (z 1 b 0) = b := by
  have hx : x 1 b 0 = 1 := by simpa using x_pow 1 b 0
  rw [z_eq, hx, mul_one, orderOf_inv, orderOf_y_zero]

/-- When $`b = 1`, {lean}`y a 1 0 = 1`, so {lean}`z a 1 0 = (x a 1 0)⁻¹` has order {lean}`a`. -/
@[simp]
theorem orderOf_z_zero_one_right (a : ℕ) : orderOf (z a 1 0) = a := by
  have hy : y a 1 0 = 1 := by simpa using y_pow a 1 0
  rw [z_eq, hy, one_mul, orderOf_inv, orderOf_x_zero]

/-- Exact order of the third generator {lean}`z a b 0` in $`\Delta(a, b, 0)` for all
$`a, b : \mathbb{N}`. -/
theorem orderOf_z_zero (a b : ℕ) :
    orderOf (z a b 0) = if a = 1 then b else if b = 1 then a else 0 := by
  split_ifs with ha hb
  · subst ha; exact orderOf_z_zero_one_left b
  · subst hb; exact orderOf_z_zero_one_right a
  · exact orderOf_z_zero_of_ne_one ha hb

end TauCeti.TriangleGroup
