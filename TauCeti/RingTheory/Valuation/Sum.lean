/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted ultrametric bounds on finite sums

Mathlib's {name}`Valuation.map_sum_le` bounds the value of a finite sum by a common bound on the
values of its terms. This file records the weighted form: if every term satisfies
$`v(f(i)) \cdot c \le B`, then so does the sum, and {forward}`Valuation.map_sub_mul_le` is the
corresponding weighted form of {name}`Valuation.map_sub_le` for a difference. Weighted bounds of
this shape arise when estimating the terms of polynomial expressions against a varying scale, as in
{module -checked}`TauCeti.RingTheory.Valuation.Polynomial.Weighted`.

## Main results

* {forward}`Valuation.map_sum_mul_le`: the ultrametric bound on a finite sum, with every term
  weighted by a common factor.
* {forward}`Valuation.map_sub_mul_le`: the ultrametric bound on a difference, with both terms
  weighted by a common factor.
-/

public section

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)

/-- The ultrametric bound on a finite sum, with every term weighted by a common factor {lean}`c`. -/
theorem map_sum_mul_le {ι : Type*} {s : Finset ι} {f : ι → R} {c B : Γ₀}
    (h : ∀ i ∈ s, v (f i) * c ≤ B) : v (∑ i ∈ s, f i) * c ≤ B :=
  Finset.sum_induction f (fun x ↦ v x * c ≤ B) (fun x y hx hy ↦
    (mul_le_mul_left (v.map_add x y) c).trans ((max_mul ..).trans_le (max_le hx hy))) (by simp) h

/-- The ultrametric bound on a difference, with both terms weighted by a common factor {lean}`c`. -/
theorem map_sub_mul_le {x y : R} {c B : Γ₀} (hx : v x * c ≤ B) (hy : v y * c ≤ B) :
    v (x - y) * c ≤ B :=
  (mul_le_mul_left (v.map_sub x y) c).trans ((max_mul ..).trans_le (max_le hx hy))

end Valuation

end
