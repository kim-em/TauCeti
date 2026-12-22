/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AddGroupWithTop
import scripts.DocRoles

set_option doc.verso true

/-!
# Translating lower bounds in {forward_lean}`WithTop G`

For a linearly ordered additive commutative group $`G`, translating an element
{forward_lean}`(x : WithTop G)` by a finite $`c : G` translates its finite lower bounds by the same
amount. These are the {name}`WithTop` versions of
{name (full := Nat.sub_le_iff_le_add)}`sub_le_iff_le_add` and
{name (full := Nat.sub_le_sub_iff_right)}`sub_le_sub_iff_right`, which do not apply directly since
{forward_lean}`WithTop G` is not a group. It also records that $`0 \ne \top` in any nontrivial
linearly ordered additive commutative monoid with top, generalising the group version
{name}`LinearOrderedAddCommGroupWithTop.zero_ne_top`.

## Main results

* {forward}`WithTop.coe_le_add_coe_iff`: $`k \le x + c \leftrightarrow k - c \le x`.
* {forward}`WithTop.coe_lt_add_coe_iff`: $`k < x + c \leftrightarrow k - c < x`.
* {forward}`WithTop.coe_sub_le_sub_coe_iff`: $`k - c \le x - c \leftrightarrow k \le x`.
* {forward}`LinearOrderedAddCommMonoidWithTop.zero_ne_top`,
  {forward}`LinearOrderedAddCommMonoidWithTop.top_ne_zero`: $`0 \ne \top` in a nontrivial linearly
  ordered additive commutative monoid with top.
-/

public section

namespace WithTop

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {x : WithTop G}
  {k c : G}

/-- A finite lower bound {lean}`k` of $`x + c` is a lower bound $`k - c` of {lean}`x`. -/
theorem coe_le_add_coe_iff : (k : WithTop G) ≤ x + c ↔ ((k - c : G) : WithTop G) ≤ x := by
  rw [← add_le_add_iff_left_of_ne_top (a := (c : WithTop G)) coe_ne_top
    (b := ((k - c : G) : WithTop G)), ← coe_add, sub_add_cancel]

/-- A finite strict lower bound {lean}`k` of $`x + c` translates to the strict lower bound $`k - c`
of {lean}`x`. -/
theorem coe_lt_add_coe_iff : (k : WithTop G) < x + c ↔ ((k - c : G) : WithTop G) < x := by
  rw [← add_lt_add_iff_left_of_ne_top (a := (c : WithTop G)) coe_ne_top
    (b := ((k - c : G) : WithTop G)), ← coe_add, sub_add_cancel]

/-- Subtracting a finite {lean}`c` from both sides of a finite lower bound preserves it. -/
theorem coe_sub_le_sub_coe_iff : ((k - c : G) : WithTop G) ≤ x - c ↔ (k : WithTop G) ≤ x := by
  rw [LinearOrderedAddCommGroup.coe_sub,
    LinearOrderedAddCommGroupWithTop.sub_le_sub_iff_left_of_ne_top coe_ne_top]

end WithTop

namespace LinearOrderedAddCommMonoidWithTop

variable {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ] [Nontrivial Γ]

/-- In a nontrivial linearly ordered additive commutative monoid with top, $`0 \ne \top`. -/
@[simp]
theorem zero_ne_top : (0 : Γ) ≠ ⊤ := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (⊤ : Γ)
  exact hx (by rw [← add_zero x, h]; simp)

/-- In a nontrivial linearly ordered additive commutative monoid with top, $`\top \ne 0`. -/
@[simp]
theorem top_ne_zero : (⊤ : Γ) ≠ 0 :=
  zero_ne_top.symm

end LinearOrderedAddCommMonoidWithTop
