/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjoints of list products

In a monoid with a product-reversing involution ({name}`StarMul`), taking {name}`star` of a list
product gives the product of the adjoints in reversed order. Mathlib's
{module -checked}`Mathlib.Algebra.Star.BigOperators` covers commutative
{name (scope := "Mathlib.Data.Finset.Defs")}`Finset` products; this file supplies the
ordered {name}`List.prod` counterpart.

## Main results

* {forward}`TauCeti.star_list_prod`:
  {lean}`∀ {M : Type} [Monoid M] [StarMul M] (l : List M), star l.prod = (l.map star).reverse.prod`.
-/

public section

namespace TauCeti

/-- In a star monoid, the adjoint of a list product is the product of the adjoints in reversed
order. -/
theorem star_list_prod {M : Type*} [Monoid M] [StarMul M] (l : List M) :
    star l.prod = (l.map star).reverse.prod :=
  unop_map_list_prod (starMulEquiv : M ≃* Mᵐᵒᵖ) l

end TauCeti
