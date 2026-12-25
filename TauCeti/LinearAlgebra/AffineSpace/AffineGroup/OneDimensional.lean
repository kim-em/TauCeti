/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.SemidirectProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine group of a commutative ring

For a commutative ring $`F`, the one-dimensional affine group {forward}`TauCeti.AffineGroup` $`F`,
the semidirect product of the additive group of $`F` by its group of units, is the group
$`F \simeq^{\mathrm{a}}_{F} F` of affine automorphisms of $`F` as a module over itself: the linear
automorphisms of that module are the multiplications by units. The isomorphism sends $`(b, a)` to
the affine map $`x \mapsto b + a \cdot x`, so it carries the action of
{forward}`TauCeti.AffineGroup` $`F` on $`F` to evaluation. It is the composite of
{name}`TauCeti.affineEquivSemidirectProductMulEquiv` for $`F` at the base point $`0`, the
decomposition of $`F \simeq^{\mathrm{a}}_{F} F` into translations and linear automorphisms, with
the identification of the units of $`F` with the linear automorphisms of $`F`.

## Main definitions

* {forward}`TauCeti.AffineGroup.mulEquivAffineEquiv`: the isomorphism from
  {forward}`TauCeti.AffineGroup` $`F` to $`F \simeq^{\mathrm{a}}_{F} F`, with
  {forward}`TauCeti.AffineGroup.mulEquivAffineEquiv_apply` saying that it intertwines the two
  actions on $`F`. Its inverse sends $`f` to the pair formed by $`f(0)` and the linear part of $`f`
  evaluated at $`1` ({forward}`TauCeti.AffineGroup.toAdd_mulEquivAffineEquiv_symm_left`,
  {forward}`TauCeti.AffineGroup.coe_mulEquivAffineEquiv_symm_right`).
-/

public section

namespace TauCeti.AffineGroup

variable (F : Type*) [CommRing F]

/-- The one-dimensional affine group of a commutative ring {lean}`F` is the group of affine
automorphisms of {lean}`F` as a module over itself. The element $`(b, a)` corresponds to the affine
map $`x \mapsto b + a \cdot x`. -/
def mulEquivAffineEquiv : AffineGroup F ≃* (F ≃ᵃ[F] F) :=
  (SemidirectProduct.congr (MulEquiv.refl (Multiplicative F))
    ((Units.mapEquiv ((RingEquiv.toOpposite F).trans
      (RingEquiv.moduleEndSelf F)).toMulEquiv).trans
        (LinearMap.GeneralLinearGroup.generalLinearEquiv F F))
    fun u ↦ MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective (by simp [mul_comm])).trans
    (affineEquivSemidirectProductMulEquiv F (0 : F)).symm

variable {F}

/-- The isomorphism {name}`TauCeti.AffineGroup.mulEquivAffineEquiv` carries the action of the
one-dimensional affine group on {lean}`F` to evaluation: the affine automorphism of {lean}`g` sends
{lean}`x` to $`g \cdot x`. -/
@[simp]
theorem mulEquivAffineEquiv_apply (g : AffineGroup F) (x : F) :
    mulEquivAffineEquiv F g x = g • x := by
  simp [mulEquivAffineEquiv, AffineGroup.smul_def, mul_comm]

/-- The translation part of the element of the one-dimensional affine group corresponding to an
affine automorphism {lean}`f` is {lean}`f 0`. -/
@[simp]
theorem toAdd_mulEquivAffineEquiv_symm_left (f : F ≃ᵃ[F] F) :
    ((mulEquivAffineEquiv F).symm f).left.toAdd = f 0 := by
  simp [mulEquivAffineEquiv]

/-- The linear part of the element of the one-dimensional affine group corresponding to an affine
automorphism {lean}`f` is the unit {lean}`f.linear 1`. -/
@[simp]
theorem coe_mulEquivAffineEquiv_symm_right (f : F ≃ᵃ[F] F) :
    (((mulEquivAffineEquiv F).symm f).right : F) = f.linear 1 := by
  simp [mulEquivAffineEquiv, ← LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]

end TauCeti.AffineGroup
