/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Ring.Cast
public import Mathlib.Order.Interval.Set.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Order properties of integer casts

In an ordered additive group with one and $`0 \le 1`, the integer cast is monotone
({name}`Int.cast_mono`) and additive, so it bundles as an order-preserving additive monoid
homomorphism from $`\mathbb{Z}` to $`R`, {forward}`Int.castOrderAddMonoidHom`. This lets APIs that
change coefficients along a map an order-preserving additive monoid homomorphism from $`K` to
$`L` read integer data in $`R`, for example in $`\mathbb{Q}` or $`\mathbb{R}`.

In a strict ordered ring, translation by a multiple of $`n` never moves a point from one interval
$`(a, a + 1)` to another with $`a < n`: for naturals $`a, b < n` and an integer $`m`,
$`x \in (a, a + 1)` and $`x + n m \in (b, b + 1)` force $`a = b`
({forward}`Nat.eq_of_mem_Ioo_of_add_mul_mem_Ioo`).
-/

public section

namespace Int

variable (R : Type*) [AddCommGroupWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R]

/-- The integer cast into an ordered additive group with one and $`0 \le 1`, as an order-preserving
additive monoid homomorphism. -/
def castOrderAddMonoidHom : ℤ →+o R :=
  .mk' Int.cast cast_mono cast_add

@[simp]
theorem coe_castOrderAddMonoidHom : ⇑(castOrderAddMonoidHom R) = Int.cast :=
  (rfl)

end Int

section StrictOrderedRing

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Two naturals $`a, b < n` with $`a < x < a + 1` and $`b < x + n m < b + 1` for an integer
{lean}`m` are equal: $`b - a - n m` is an integer strictly between $`-1` and $`1`, so $`b - a` is a
multiple of {lean}`n` strictly between $`-n` and {lean}`n`. -/
theorem Nat.eq_of_mem_Ioo_of_add_mul_mem_Ioo {n a b : ℕ} (ha : a < n) (hb : b < n) {x : R}
    (m : ℤ) (hx : x ∈ Set.Ioo (a : R) (a + 1)) (hx' : x + n * m ∈ Set.Ioo (b : R) (b + 1)) :
    a = b := by
  have h₀ : ((a + n * m : ℤ) : R) < (b + 1 : ℤ) := by
    push_cast
    exact (add_lt_add_left hx.1 _).trans hx'.2
  have h₁ : ((b : ℤ) : R) < (a + 1 + n * m : ℤ) := by
    push_cast
    exact hx'.1.trans (add_lt_add_left hx.2 _)
  rw [Int.cast_lt] at h₀ h₁
  have hd : (b : ℤ) - a = 0 :=
    Int.eq_zero_of_abs_lt_dvd (m := n) ⟨m, by omega⟩ (abs_lt.2 ⟨by omega, by omega⟩)
  omega

end StrictOrderedRing
