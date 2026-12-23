/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# The map from a $`k`-algebra to the stalks of its spectrum

For a $`k`-algebra $`R`, the scheme $`\operatorname{Spec} R` lies over $`\operatorname{Spec} k`
(Mathlib's {name}`AlgebraicGeometry.specOverSpec`), so each of its stalks is a $`k`-algebra
({name (full := AlgebraicGeometry.Scheme.stalkBaseAlgebra)}`Scheme.stalkBaseAlgebra`). This file
shows that the localization map
{name (full := AlgebraicGeometry.StructureSheaf.toStalk)}`StructureSheaf.toStalk` of $`R` at $`x` is
a $`k`-algebra map for that structure, and that at the closed point of a local ring it is bijective.
At the generic point of a domain, the function field, the $`k`-algebra structure factors through
$`R`.

This lives apart from {module}`TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra` because importing
{name (full := AlgebraicGeometry.specOverSpec)}`specOverSpec` there makes it a second
{name (full := AlgebraicGeometry.Scheme.Over)}`Over` instance on $`\operatorname{Spec} k` over
itself, which breaks instance search for
{name (full := AlgebraicGeometry.Scheme.Hom.IsOver)}`Scheme.Hom.IsOver` in importers of that file.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.StructureSheaf.toStalkAlgHom`: the map from $`R` to the stalk
  of $`\operatorname{Spec} R` at $`x`, as a $`k`-algebra map.
* {forward}`TauCeti.AlgebraicGeometry.StructureSheaf.toStalkAlgHom_closedPoint_bijective`: for a
  local $`k`-algebra $`R`, the map to the stalk at the closed point is bijective.
* {forward}`TauCeti.AlgebraicGeometry.StructureSheaf.isScalarTower_functionField_Spec`: for a
  $`k`-algebra $`A` that is a domain, the $`k`-algebra structure of the function field of
  $`\operatorname{Spec} A` factors through $`A`.

## References

The scalar tower follows the computation of base scalars in
the file QPainleve/AlgebraicGeometry/OrderOfVanishing/Base.lean from QPainleve
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.StructureSheaf

variable (k : Type u) [CommRing k] (R : CommRingCat.{u}) [Algebra k R]

/-- For a {lean}`k`-algebra {lean}`R`, the map {lean}`StructureSheaf.toStalk R x` from {lean}`R` to
the stalk of {lean}`Spec R` at {lean}`x`, as a {lean}`k`-algebra map for the base-ring algebra
structure {name}`Scheme.stalkBaseAlgebra` of the stalk of {lean}`Spec R` over
$`\operatorname{Spec} k`. -/
def toStalkAlgHom (x : Spec R) : R →ₐ[k] (Spec R).presheaf.stalk x where
  __ := (StructureSheaf.toStalk R x).hom
  commutes' c := by
    -- `Scheme.fromSpecStalk_comp_over` identifies the stalk's algebra map `k → 𝒪_{Spec R, x}`
    -- with the ring map underlying `Spec 𝒪_{Spec R, x} ⟶ Spec R ⟶ Spec k`, which by
    -- `Spec.fromSpecStalk_eq'` and `specOverSpec_over` is `toStalk R x` composed with
    -- `algebraMap k R`.
    have h := Scheme.fromSpecStalk_comp_over k (Spec R) x
    rw [Spec.fromSpecStalk_eq', specOverSpec_over] at h
    exact congr($(Spec.map_injective ((Spec.map_comp _ _).trans h)) c)

/-- The {lean}`k`-algebra map {lean}`toStalkAlgHom k R x` is {lean}`StructureSheaf.toStalk R x`. -/
@[simp]
lemma coe_toStalkAlgHom (x : Spec R) :
    ⇑(toStalkAlgHom k R x) = StructureSheaf.toStalk R x :=
  (rfl)

/-- For a local {lean}`k`-algebra {lean}`R`, the map from {lean}`R` to the stalk of {lean}`Spec R`
at its closed point is bijective. -/
lemma toStalkAlgHom_closedPoint_bijective [IsLocalRing R] :
    Function.Bijective (toStalkAlgHom k R (IsLocalRing.closedPoint R)) := by
  have h := ConcreteCategory.bijective_of_isIso (stalkClosedPointIso R).inv
  rw [stalkClosedPointIso_inv] at h
  exact coe_toStalkAlgHom k R _ ▸ h

/-- For a domain {lean}`A` that is a {lean}`k`-algebra, the function field of
$`\operatorname{Spec} A`, the stalk at the generic point, is a {lean}`k`-algebra through {lean}`A`:
the base-ring map is $`k \to A \to K(\operatorname{Spec} A)`. -/
instance isScalarTower_functionField_Spec (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] :
    IsScalarTower k A (Spec (.of A)).functionField := by
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_Spec_apply]
  exact StructureSheaf.algebraMap_germ_apply ⊤ (genericPoint (Spec (.of A))) trivial
    (algebraMap k A c)

end TauCeti.AlgebraicGeometry.StructureSheaf

end
