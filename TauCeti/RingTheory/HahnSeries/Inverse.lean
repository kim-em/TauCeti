/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Summable
import scripts.DocRoles

set_option doc.verso true

/-!
# {name (full := HahnSeries.leadingCoeff)}`leadingCoeff` and
{name (full := HahnSeries.order)}`order` of inverses, quotients, and integer powers of Hahn series

Over a field of coefficients a nonzero Hahn series is invertible, {name}`HahnSeries.leadingCoeff` is
multiplicative ({name}`HahnSeries.leadingCoeff_mul`), and {name}`HahnSeries.order` is additive on
nonzero products ({name}`HahnSeries.order_mul`). This file records what those give for inversion,
division, and integer powers, complementing Mathlib's {name}`HahnSeries.order_pow`.

There is deliberately no {name (full := HahnSeries.orderTop)}`orderTop` counterpart here. The other
invariant already has one, and a better one:
{name (scope := "Mathlib.RingTheory.HahnSeries.Valuation")}`HahnSeries.addVal` is an
{name (scope := "Mathlib.RingTheory.Valuation.Basic")}`AddValuation`
whose value is {name (full := HahnSeries.orderTop)}`orderTop`
({name (scope := "Mathlib.RingTheory.HahnSeries.Valuation")}`HahnSeries.addVal_apply`), so
{name (scope := "Mathlib.RingTheory.Valuation.Basic")}`AddValuation.map_inv` and
{name (scope := "Mathlib.RingTheory.Valuation.Basic")}`AddValuation.map_div` give
$`\operatorname{orderTop}(s^{-1}) = -\operatorname{orderTop}(s)` and
$`\operatorname{orderTop}(s / t) = \operatorname{orderTop}(s) - \operatorname{orderTop}(t)` directly
— and without any nonzero hypothesis, since $`-\top = \top` in the value group. By contrast,
{name}`HahnSeries.order` takes values in $`\Gamma` (with
{lean}`∀ (Γ R : Type) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field R], (0 : HahnSeries Γ R).order = 0`),
where $`\operatorname{order}(s^{-1}) = -\operatorname{order}(s)` and
$`\operatorname{order}(s^k) = k \cdot \operatorname{order}(s)` also hold unconditionally.

## Main results

* {forward}`HahnSeries.leadingCoeff_inv`:
  $`\operatorname{leadingCoeff}(s^{-1}) = \operatorname{leadingCoeff}(s)^{-1}`.
* {forward}`HahnSeries.leadingCoeff_div`:
  $`\operatorname{leadingCoeff}(s / t) = \operatorname{leadingCoeff}(s) / \operatorname{leadingCoeff}(t)`.
* {forward}`HahnSeries.order_inv`: $`\operatorname{order}(s^{-1}) = -\operatorname{order}(s)`.
* {forward}`HahnSeries.order_zpow`: $`\operatorname{order}(s^k) = k \cdot \operatorname{order}(s)`.

All four hold with no nonzero hypothesis, since inversion, division by zero, and powers of zero
agree on both sides, and all four are {attr}`@[simp]`.

## Provenance

{forward (full := HahnSeries.leadingCoeff_inv)}`leadingCoeff_inv` and
{forward (full := HahnSeries.leadingCoeff_div)}`leadingCoeff_div` were ported from the AINTLIB
HasseWeil project (Apache-2.0), revision [513e83879e2f][AINTLIB-513e838], file
HasseWeil/HahnSeriesAux.lean. That file's two further declarations,
[orderTop\_inv\_eq\_neg][HahnSeriesAux-33] and [orderTop\_div][HahnSeriesAux-58], are *not*
ported: they are the
{name (scope := "Mathlib.RingTheory.HahnSeries.Valuation")}`HahnSeries.addVal`
consequences described above, which the source predates.
{forward (full := HahnSeries.order_inv)}`order_inv` and
{forward (full := HahnSeries.order_zpow)}`order_zpow` were added directly for Tau Ceti.

[AINTLIB-513e838]: https://github.com/CBirkbeck/AINTLIB/commit/513e83879e2f8cbc626eb9e04d660e92be16ccba
[HahnSeriesAux-33]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/HahnSeriesAux.lean#L33
[HahnSeriesAux-58]: https://github.com/CBirkbeck/AINTLIB/blob/513e83879e2f8cbc626eb9e04d660e92be16ccba/projects/HasseWeil/HasseWeil/HahnSeriesAux.lean#L58
-/

public section

namespace HahnSeries

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {R : Type*} [Field R] {s t : HahnSeries Γ R}

/-- The leading coefficient of the inverse of a Hahn series over a field is the inverse of its
leading coefficient. No nonzero hypothesis is needed: at $`s = 0` both sides are $`0`. -/
@[simp]
theorem leadingCoeff_inv : s⁻¹.leadingCoeff = s.leadingCoeff⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  exact eq_inv_of_mul_eq_one_right (by simp [← leadingCoeff_mul, hs])

/-- The leading coefficient of a quotient of Hahn series over a field is the quotient of the
leading coefficients, with no nonzero hypothesis: at $`t = 0` both sides are $`0`. -/
@[simp]
theorem leadingCoeff_div : (s / t).leadingCoeff = s.leadingCoeff / t.leadingCoeff := by
  simp [div_eq_mul_inv]

/-- The order of the inverse of a Hahn series over a field is the negation of its order. No nonzero
hypothesis is needed: at $`s = 0` both sides are $`0`. -/
@[simp]
theorem order_inv (s : HahnSeries Γ R) : s⁻¹.order = -s.order := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hmul := order_mul (inv_ne_zero hs) hs
  rw [inv_mul_cancel₀ hs, order_one] at hmul
  exact eq_neg_of_add_eq_zero_left hmul.symm

/-- The order of an integer power of a Hahn series over a field is the corresponding integer
multiple of its order, with no nonzero hypothesis. -/
@[simp]
theorem order_zpow (s : HahnSeries Γ R) (k : ℤ) : (s ^ k).order = k • s.order := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, order_pow, natCast_zsmul]
  | negSucc n => rw [zpow_negSucc, order_inv, order_pow, negSucc_zsmul]

end HahnSeries
