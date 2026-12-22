/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and sums over a finite group with zero

In a group with zero $`G_0` the nonzero elements are exactly the units ({name}`unitsEquivNeZero`),
so a product over a finite group with zero, for instance a finite field, is its value at $`0` times
a product over the unit group $`G_0^x`, and a sum is its value at $`0` plus a sum over $`G_0^x`.
Character sums over a finite field are often computed in this form: the term at $`0` is split off
and the remaining terms are indexed by the multiplicative group.

## Main results

* {forward}`Fintype.prod_eq_mul_prod_units`, {forward}`Fintype.sum_eq_add_sum_units`:
  $`\prod_{x} f(x) = f(0) \cdot \prod_{u : G_0^\times} f(u)` and
  $`\sum_{x} f(x) = f(0) + \sum_{u : G_0^\times} f(u)`.
-/

public section

namespace Fintype

/-- A product over a finite group with zero is its value at $`0` times the product over the
units. -/
@[to_additive (dont_translate := G₀) sum_eq_add_sum_units /-- A sum over a finite group with zero
is its value at $`0` plus the sum over the units. -/]
theorem prod_eq_mul_prod_units {G₀ M : Type*} [GroupWithZero G₀] [Fintype G₀] [Fintype G₀ˣ]
    [CommMonoid M] (f : G₀ → M) : ∏ x, f x = f 0 * ∏ u : G₀ˣ, f u := by
  classical
  rw [prod_eq_mul_prod_subtype_ne f 0, prod_equiv unitsEquivNeZero (fun u : G₀ˣ ↦ f u)
    (fun x : {x : G₀ // x ≠ 0} ↦ f x) fun u ↦ by rw [unitsEquivNeZero_apply_coe]]

end Fintype
