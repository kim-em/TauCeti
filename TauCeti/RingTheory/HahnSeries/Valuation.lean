/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative valuation of Hahn series

Let $`\Gamma` be a linearly ordered additive group and $`R` a domain. Mathlib's
{name}`HahnSeries.addVal` is the additive valuation $`x \mapsto \operatorname{ord}(x)`, where
$`\operatorname{ord}(x)` is {name}`HahnSeries.orderTop` of $`x` with values in
{forward_lean}`WithTop Γ`. This file defines its multiplicative counterpart

the valuation {forward}`HahnSeries.valuation` of $`\Gamma` and $`R`, a {name}`Valuation` on
$`R⟦\Gamma⟧` with values in {name}`WithZero` of {name}`Multiplicative` $`\Gamma`,

sending a nonzero series of order $`g` to $`\exp (-g)` and $`0` to $`0`. Thus series of large order
have small valuation. For $`\Gamma = \mathbb{Z}` and a field $`K` of coefficients it takes the same
values as Mathlib's valuation on $`K((X))`, which sends $`f \ne 0` to $`\exp(-\operatorname{ord} f)`
({name (scope := "TauCeti.RingTheory.LaurentSeries.Basic")}`TauCeti.LaurentSeries.valuation_eq_exp_neg_order`);
for $`\Gamma = \mathbb{Q}` it restricts to the valuation of the Puiseux field.

The comparison lemmas translate between the two valuations: $`v(x) < \exp(-g)` exactly when
$`g < \operatorname{ord} x`, and $`v x \le \exp (-g)` exactly when $`g \le \operatorname{ord} x`.
These are the form in which balls of the valuation topology are described by orders.

## Main definitions

* {forward}`HahnSeries.valuation` of $`\Gamma` and $`R`: the multiplicative valuation
  $`x \mapsto \exp(-\operatorname{ord}(x))`.

## Main results

* {forward}`HahnSeries.valuation_eq_exp_neg_order`: a nonzero series of order $`g` has valuation
  $`\exp (-g)`.
* {forward}`HahnSeries.valuation_lt_exp_neg_iff`, {forward}`HahnSeries.valuation_le_exp_neg_iff`:
  valuation balls are order conditions.
* {forward}`HahnSeries.valuation_le_valuation_iff`: the valuation reverses the order of
  $`\operatorname{ord}`.
-/

public section

open WithZero

namespace HahnSeries

variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Ring R]
  [IsDomain R]

open scoped Classical in
variable (Γ R) in
/-- The multiplicative valuation on {lean}`R⟦Γ⟧`, sending a nonzero series of order $`g` to
$`\exp (-g)` and $`0` to $`0`. -/
noncomputable def valuation : Valuation R⟦Γ⟧ Γᵐ⁰ where
  toFun x := if x = 0 then 0 else exp (-x.order)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, exp_add, mul_comm]
  map_add_le_max' x y := by
    by_cases hx : x = 0; · simp [hx]
    by_cases hy : y = 0; · simp [hy]
    by_cases hxy : x + y = 0; · simp [hxy]
    simpa [hxy, hx, hy, le_max_iff] using min_order_le_order_add hxy

variable {x y : R⟦Γ⟧}

/-- A nonzero Hahn series of order $`g` has valuation $`\exp (-g)`. -/
theorem valuation_eq_exp_neg_order (hx : x ≠ 0) : valuation Γ R x = exp (-x.order) := by
  simp [valuation, hx]

/-- The valuation of {lean}`x` vanishes exactly when $`x = 0`. -/
@[simp]
theorem valuation_eq_zero_iff : valuation Γ R x = 0 ↔ x = 0 := by
  simp [valuation]

/-- The monomial $`r t^g`, for $`r \ne 0`, has valuation {lean}`exp (-g)`. -/
@[simp]
theorem valuation_single (g : Γ) {r : R} (hr : r ≠ 0) :
    valuation Γ R (single g r) = exp (-g) := by
  rw [valuation_eq_exp_neg_order (single_ne_zero hr), order_single hr]

/-- The valuation of {lean}`x` is below {lean}`exp (-g)` exactly when the order of {lean}`x` exceeds
{lean}`g`. -/
theorem valuation_lt_exp_neg_iff (g : Γ) :
    valuation Γ R x < exp (-g) ↔ (g : WithTop Γ) < x.orderTop := by
  by_cases hx : x = 0; · simp [hx]
  simp [valuation_eq_exp_neg_order hx, ← order_eq_orderTop_of_ne_zero hx]

/-- The valuation of {lean}`x` is at most {lean}`exp (-g)` exactly when the order of {lean}`x` is at
least {lean}`g`. -/
theorem valuation_le_exp_neg_iff (g : Γ) :
    valuation Γ R x ≤ exp (-g) ↔ (g : WithTop Γ) ≤ x.orderTop := by
  by_cases hx : x = 0; · simp [hx]
  simp [valuation_eq_exp_neg_order hx, ← order_eq_orderTop_of_ne_zero hx]

/-- The valuation reverses the order: $`v x \le v y` exactly when
$`\operatorname{ord} y \le \operatorname{ord} x`. -/
theorem valuation_le_valuation_iff :
    valuation Γ R x ≤ valuation Γ R y ↔ y.orderTop ≤ x.orderTop := by
  by_cases hy : y = 0; · simp [hy]
  rw [valuation_eq_exp_neg_order hy, valuation_le_exp_neg_iff, order_eq_orderTop_of_ne_zero hy]

end HahnSeries
