/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.GroupWithZero.Action.Pi
public import Mathlib.GroupTheory.GroupAction.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariant inclusions into products

For distributive actions of a monoid $`M` on additive monoids $`N(j)`, the inclusion
{name}`Pi.single` $`i : N(i) \to \prod_j N(j)` of a factor into the product, with $`M` acting
coordinatewise, is an equivariant additive map. This is the counterpart for distributive actions of
Mathlib's {name (scope := "Mathlib.LinearAlgebra.Pi")}`LinearMap.single` and
{name}`Pi.evalMulActionHom`.

## Main definitions

* {forward}`Pi.singleDistribMulActionHom`: {name}`Pi.single` $`i` as an equivariant additive map
  $`N(i) \to \prod_j N(j)` commuting with the action of $`M`.
-/

public section

namespace Pi

variable (M : Type*) {ι : Type*} [DecidableEq ι] (N : ι → Type*) [Monoid M]
  [∀ i, AddMonoid (N i)] [∀ i, DistribMulAction M (N i)]

/-- *The inclusion of a factor into a product, as an equivariant map.* For distributive actions of
{lean}`M` on the $`N(j)`, {lean}`Pi.single i : N i → ∀ j, N j` as an {lean}`M`-equivariant additive
map. -/
@[expose] def singleDistribMulActionHom (i : ι) : N i →+[M] ∀ j, N j :=
  { AddMonoidHom.single N i with map_smul' := Pi.single_smul i }

/-- {lean}`Pi.singleDistribMulActionHom M N i` sends {lean}`x` to {lean}`Pi.single i x`. -/
@[simp]
theorem singleDistribMulActionHom_apply (i : ι) (x : N i) :
    singleDistribMulActionHom M N i x = Pi.single i x :=
  rfl

end Pi
