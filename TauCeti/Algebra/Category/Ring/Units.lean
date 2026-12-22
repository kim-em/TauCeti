/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import TauCeti.GroupTheory.Divisible.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The additive units functor on commutative rings

This file defines {forward}`CommRingCat.additiveUnits`, the functor
{forward_lean}`CategoryTheory.Functor CommRingCat.{u} AddCommGrpCat.{u}` sending a commutative ring
$`R` to its group of units written additively ({forward_lean}`Additive (R : CommRingCat)ˣ`). It is
defined by composing {name}`CategoryTheory.forget₂` from {name}`CommRingCat` to {name}`CommMonCat`,
{name}`CommMonCat.units`, and {lean}`commGroupAddCommGroupEquivalence.functor`, so it is a right
adjoint and preserves limits. If $`R^x` is $`\mathbb{N}`-rootable, then
{forward_lean (ns := CommRingCat)}`additiveUnits.obj R` is $`\mathbb{N}`-divisible
({forward}`CommRingCat.instIsDivisibleByNatAdditiveUnits`, from
{name}`Additive.instIsDivisibleByNat`). The canonical additive equivalence
{forward}`CommRingCat.additiveUnitsEquiv` identifies
{forward_lean}`Additive (R : CommRingCat)ˣ` with {forward_lean}`CommRingCat.additiveUnits.obj R`
({forward}`CommRingCat.toMul_additiveUnitsEquiv`,
{forward}`CommRingCat.toMul_additiveUnitsEquiv_symm`,
{forward}`CommRingCat.additiveUnits_map_additiveUnitsEquiv`).

## References

* https://github.com/TauCetiProject/TauCeti/pull/52087 (weiwensangsang):
  the divisibility instance is adapted from it.
-/

public section

open CategoryTheory

universe u

namespace CommRingCat

/-- The functor from commutative rings to their groups of units, written additively. -/
abbrev additiveUnits : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ commGroupAddCommGroupEquivalence.functor

/-- On elements, {lean}`CommRingCat.additiveUnits.map f` acts via
{lean}`Units.map f.hom.toMonoidHom`. -/
theorem additiveUnits_map_apply {R S : CommRingCat.{u}} (f : R ⟶ S) (x : additiveUnits.obj R) :
    Additive.toMul ((additiveUnits.map f).hom x) =
      Units.map f.hom.toMonoidHom (Additive.toMul x) :=
  rfl

/-- The canonical additive equivalence {lean}`Additive Rˣ ≃+ CommRingCat.additiveUnits.obj R`. -/
def additiveUnitsEquiv (R : CommRingCat.{u}) : Additive Rˣ ≃+ additiveUnits.obj R :=
  AddEquiv.refl _

/-- Applying {name}`Additive.toMul` after {lean}`additiveUnitsEquiv R` recovers
{name}`Additive.toMul`. -/
theorem toMul_additiveUnitsEquiv (R : CommRingCat.{u}) (x : Additive Rˣ) :
    (Additive.toMul (additiveUnitsEquiv R x) : Rˣ) = Additive.toMul x := by
  rfl

/-- Applying {name}`Additive.toMul` after {lean}`(additiveUnitsEquiv R).symm` recovers
{name}`Additive.toMul`. -/
theorem toMul_additiveUnitsEquiv_symm (R : CommRingCat.{u}) (x : additiveUnits.obj R) :
    Additive.toMul ((additiveUnitsEquiv R).symm x) = (Additive.toMul x : Rˣ) := by
  rfl

/-- {lean}`CommRingCat.additiveUnits.map f` corresponds under {name}`additiveUnitsEquiv` to
{name}`Units.map`. -/
theorem additiveUnits_map_additiveUnitsEquiv {R S : CommRingCat.{u}} (f : R ⟶ S) (u : Rˣ) :
    additiveUnits.map f (additiveUnitsEquiv R (Additive.ofMul u)) =
      additiveUnitsEquiv S (Additive.ofMul (Units.map f.hom.toMonoidHom u)) := by
  rfl

/-- If $`R^x` is $`\mathbb{N}`-rootable, then {lean}`CommRingCat.additiveUnits.obj R` is
$`\mathbb{N}`-divisible. -/
instance instIsDivisibleByNatAdditiveUnits (R : CommRingCat.{u}) [IsRootableBy Rˣ ℕ] :
    IsDivisibleBy (additiveUnits.obj R) ℕ :=
  inferInstanceAs (IsDivisibleBy (Additive Rˣ) ℕ)

end CommRingCat
