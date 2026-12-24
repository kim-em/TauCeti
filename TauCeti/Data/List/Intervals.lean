/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Intervals
public import Mathlib.Order.Interval.Finset.Nat
import scripts.DocRoles

set_option doc.verso true

/-!
# Products over the lists {forward_lean}`List.Ico a b`

The product of a function over the list {forward_lean}`List.Ico a b` of natural numbers is its
product over the finite set {name}`Finset.Ico` $`a` $`b` ({forward}`List.prod_map_Ico`, and
{forward}`List.sum_map_Ico` for sums).
-/

public section

namespace List

/-- The product of {lean}`f` over the list {lean}`List.Ico a b` is its product over
{lean}`Finset.Ico a b`. -/
@[to_additive /-- The sum of {lean}`f` over the list {lean}`List.Ico a b` is its sum over
{lean}`Finset.Ico a b`. -/]
theorem prod_map_Ico {M : Type*} [CommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ((Ico a b).map f).prod = ∏ k ∈ Finset.Ico a b, f k := by
  rw [← prod_toFinset f (Ico.nodup a b)]
  congr 1
  ext
  simp

end List
