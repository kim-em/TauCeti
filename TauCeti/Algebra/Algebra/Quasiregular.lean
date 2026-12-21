/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
public import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The quasi-multiplication of a unital ring

In a nonunital semiring $`B`, the operation $`x \circ y = y + x + x \cdot y` makes
{forward_lean}`PreQuasiregular B` a monoid with identity $`0`, whose units are the quasiregular
elements. When $`B` is a ring with identity, $`(1 + x) \cdot (1 + y) = 1 + (x \circ y)`, so
$`x \mapsto 1 + x` is an isomorphism of monoids from {forward_lean}`PreQuasiregular B` onto the
multiplicative monoid of $`B`. On units it identifies the quasi-units with $`B^x`, which bundles
Mathlib's {name}`isQuasiregular_iff_isUnit`.

The unbundled form of the inverse map $`b \mapsto b - 1` turning products into quasi-products is the
ring identity $`a \cdot b - 1 = (a - 1) + (b - 1) + (a - 1) \cdot (b - 1)`.

## Main definitions

* {forward}`PreQuasiregular.oneAddMulEquiv`: the monoid isomorphism
  $`\operatorname{PreQuasiregular}(B) \simeq_{*} B`, $`x \mapsto 1 + x`, for a ring $`B`.

## Main results

* {forward}`TauCeti.mul_sub_one_eq_add_add_mul`:
  $`a \cdot b - 1 = (a - 1) + (b - 1) + (a - 1) \cdot (b - 1)`.
-/

public section

noncomputable section

namespace PreQuasiregular

variable (B : Type*) [Ring B]

/-- In a unital ring {lean}`B`, the map $`x \mapsto 1 + x` is a monoid isomorphism from
{lean}`PreQuasiregular B`, with operation $`x \circ y = y + x + x \cdot y`, onto the multiplicative
monoid of {lean}`B`; its inverse is $`b \mapsto b - 1`. -/
def oneAddMulEquiv : PreQuasiregular B ≃* B where
  toFun x := 1 + x.val
  invFun b := equiv (b - 1)
  left_inv x := equiv.symm.injective <| by simp
  right_inv b := by simp
  map_mul' x y := by
    simp only [val_mul]
    noncomm_ring

variable {B}

/-- {name}`PreQuasiregular.oneAddMulEquiv` sends {lean}`x` to $`1 + x`. -/
@[simp]
theorem oneAddMulEquiv_apply (x : PreQuasiregular B) : oneAddMulEquiv B x = 1 + x.val :=
  (rfl)

/-- The inverse of {name}`PreQuasiregular.oneAddMulEquiv` sends {lean}`b` to $`b - 1`. -/
@[simp]
theorem val_oneAddMulEquiv_symm_apply (b : B) : ((oneAddMulEquiv B).symm b).val = b - 1 :=
  (rfl)

end PreQuasiregular

namespace TauCeti

/-- Shifting by $`-1` turns a product into a quasi-product:
$`a \cdot b - 1 = (a - 1) + (b - 1) + (a - 1) \cdot (b - 1)` in any ring. -/
theorem mul_sub_one_eq_add_add_mul {B : Type*} [Ring B] (a b : B) :
    a * b - 1 = a - 1 + (b - 1) + (a - 1) * (b - 1) := by
  noncomm_ring

end TauCeti
