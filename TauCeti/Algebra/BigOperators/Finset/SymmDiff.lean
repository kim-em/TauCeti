/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products over a symmetric difference

In a commutative monoid, the product of $`f` over the symmetric difference
$`S \mathbin{\triangle} D` of two finite index sets is the product of the two sub-products
$`\prod_S f` and $`\prod_D f`, provided the factors over the shared indices $`S \cap D` are
involutions: those terms occur twice on the right and cancel.

## Main results

* {forward}`TauCeti.prod_symmDiff`:
  $`\prod_{S \mathbin{\triangle} D} f = \left(\prod_S f\right) \left(\prod_D f\right)` when
  $`f i^2 = 1` on $`S \cap D`.
-/

public section

open scoped symmDiff

namespace TauCeti

variable {G ι : Type*}

/-- Sub-products over a symmetric difference, when the factors shared by the two index sets are
involutions: $`\prod_{S \mathbin{\triangle} D} f = \left(\prod_S f\right) \left(\prod_D f\right)`,
because the terms of $`S \cap D` occur twice on the right and cancel. -/
theorem prod_symmDiff [CommMonoid G] [DecidableEq ι] (f : ι → G) {S D : Finset ι}
    (hsq : ∀ i ∈ S ∩ D, f i ^ 2 = 1) :
    ∏ i ∈ S ∆ D, f i = (∏ i ∈ S, f i) * ∏ i ∈ D, f i := by
  rw [← Finset.prod_union_inter, ← Finset.prod_sdiff Finset.inter_subset_union, mul_assoc, ← sq,
    ← Finset.prod_pow, Finset.prod_eq_one hsq, mul_one, symmDiff_eq_sup_sdiff_inf]

end TauCeti
