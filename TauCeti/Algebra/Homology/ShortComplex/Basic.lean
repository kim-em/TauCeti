/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic lemmas on short complexes and $`3 \times 3` diagrams

A commutative $`3 \times 3` diagram is recorded as a short complex of short complexes
$`D : \operatorname{ShortComplex}(\operatorname{ShortComplex}(C))`: its objects
{name}`CategoryTheory.ShortComplex.X₁` of $`D`, {name}`CategoryTheory.ShortComplex.X₂` of $`D`,
{name}`CategoryTheory.ShortComplex.X₃` of $`D` are the rows, and its columns are the image of $`D`
under {name}`CategoryTheory.ShortComplex.map` along
{name (full := CategoryTheory.ShortComplex.π₁)}`ShortComplex.π₁`, the image of $`D` under
{name}`CategoryTheory.ShortComplex.map` along
{name (full := CategoryTheory.ShortComplex.π₂)}`ShortComplex.π₂` and the image of $`D` under
{name}`CategoryTheory.ShortComplex.map` along
{name (full := CategoryTheory.ShortComplex.π₃)}`ShortComplex.π₃`.

This file identifies the columns explicitly. The column obtained as the image of $`D` under
{name}`CategoryTheory.ShortComplex.map` along $`\pi_i` is the short complex built by
{name (full := CategoryTheory.ShortComplex.mk)}`ShortComplex.mk` from the $`i`-th components
$`\tau_i` of the maps $`f` and $`g` of $`D` ({forward}`CategoryTheory.ShortComplex.map_π₁_eq`,
{forward}`CategoryTheory.ShortComplex.map_π₂_eq`, {forward}`CategoryTheory.ShortComplex.map_π₃_eq`).
In the opposite diagram built from the opposites of the maps $`g` and $`f` of $`D`, whose rows are
{name}`Opposite.op` of {name}`CategoryTheory.ShortComplex.X₃` of $`D`, {name}`Opposite.op` of
{name}`CategoryTheory.ShortComplex.X₂` of $`D`, {name}`Opposite.op` of
{name}`CategoryTheory.ShortComplex.X₁` of $`D`, the $`i`-th column is the
{name (full := CategoryTheory.ShortComplex.op)}`op` of the image of $`D` under
{name}`CategoryTheory.ShortComplex.map` along $`\pi_{4-i}`
({forward}`CategoryTheory.ShortComplex.opMap_map_π₁`,
{forward}`CategoryTheory.ShortComplex.opMap_map_π₂`,
{forward}`CategoryTheory.ShortComplex.opMap_map_π₃`).

It also records that a morphism of short complexes $`\varphi : S \longrightarrow S'` maps
{name}`CategoryTheory.Limits.kernelSubobject` of the map $`g` of $`S` into
{name}`CategoryTheory.Limits.kernelSubobject` of the map $`g` of $`S'`
({forward}`CategoryTheory.ShortComplex.exists_kernelSubobject_le`) and
{name}`CategoryTheory.Limits.imageSubobject` of the map $`f` of $`S` into
{name}`CategoryTheory.Limits.imageSubobject` of the map $`f` of $`S'`
({forward}`CategoryTheory.ShortComplex.exists_imageSubobject_le`).

Finally, {forward}`CategoryTheory.ShortComplex.transportX₂` replaces the middle term of a short
complex along an isomorphism $`e` from {name}`CategoryTheory.ShortComplex.X₂` of $`S` to $`X`, and
{forward}`CategoryTheory.ShortComplex.transportX₂Iso` is the isomorphism from $`S` to the result,
along which exactness and splittings are transported. The components of $`\operatorname{eqToHom}(h)`
for $`h : S_1 = S_2` are {name (full := CategoryTheory.eqToHom)}`eqToHom`s
({forward}`CategoryTheory.ShortComplex.eqToHom_τ₁`,
{forward (full := CategoryTheory.ShortComplex.eqToHom_τ₂)}`eqToHom_τ₂`,
{forward (full := CategoryTheory.ShortComplex.eqToHom_τ₃)}`eqToHom_τ₃`).

## References

* https://github.com/TauCetiProject/TauCeti/pull/52087 (weiwensangsang):
  {forward (full := CategoryTheory.ShortComplex.eqToHom_τ₁)}`eqToHom_τ₁`,
  {forward (full := CategoryTheory.ShortComplex.eqToHom_τ₂)}`eqToHom_τ₂` and
  {forward (full := CategoryTheory.ShortComplex.eqToHom_τ₃)}`eqToHom_τ₃` are adapted from it.
-/

public section

namespace CategoryTheory.ShortComplex

open Limits

section ThreeByThree

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (D : ShortComplex (ShortComplex C))

/-- The left column of a $`3 \times 3` diagram {lean}`D` is the short complex {lean}`D.f.τ₁`,
{lean}`D.g.τ₁`. -/
theorem map_π₁_eq : D.map π₁ = mk D.f.τ₁ D.g.τ₁ (by simp [← comp_τ₁]) :=
  (rfl)

/-- The middle column of a $`3 \times 3` diagram {lean}`D` is the short complex {lean}`D.f.τ₂`,
{lean}`D.g.τ₂`. -/
theorem map_π₂_eq : D.map π₂ = mk D.f.τ₂ D.g.τ₂ (by simp [← comp_τ₂]) :=
  (rfl)

/-- The right column of a $`3 \times 3` diagram {lean}`D` is the short complex {lean}`D.f.τ₃`,
{lean}`D.g.τ₃`. -/
theorem map_π₃_eq : D.map π₃ = mk D.f.τ₃ D.g.τ₃ (by simp [← comp_τ₃]) :=
  (rfl)

/-- The left column of the opposite of a $`3 \times 3` diagram {lean}`D` is the opposite of its
right column. -/
theorem opMap_map_π₁ (w : opMap D.g ≫ opMap D.f = 0) : (mk _ _ w).map π₁ = (D.map π₃).op :=
  (rfl)

/-- The middle column of the opposite of a $`3 \times 3` diagram {lean}`D` is the opposite of its
middle column. -/
theorem opMap_map_π₂ (w : opMap D.g ≫ opMap D.f = 0) : (mk _ _ w).map π₂ = (D.map π₂).op :=
  (rfl)

/-- The right column of the opposite of a $`3 \times 3` diagram {lean}`D` is the opposite of its
left column. -/
theorem opMap_map_π₃ (w : opMap D.g ≫ opMap D.f = 0) : (mk _ _ w).map π₃ = (D.map π₁).op :=
  (rfl)

end ThreeByThree

/-- A morphism $`\varphi : S \longrightarrow S'` maps {lean}`kernelSubobject S.g` into
{lean}`kernelSubobject S'.g`. -/
lemma exists_kernelSubobject_le {C : Type*} [Category* C] [HasZeroMorphisms C] [HasImages C]
    {S S' : ShortComplex C} (φ : S ⟶ S') [HasKernel S.g] [HasKernel S'.g] :
    (Subobject.exists φ.τ₂).obj (kernelSubobject S.g) ≤ kernelSubobject S'.g :=
  Subobject.exists_le_of_comm φ.τ₂ (kernelSubobjectMap (Arrow.homMk φ.τ₂ φ.τ₃ φ.comm₂₃))
    (kernelSubobjectMap_arrow _)

/-- A morphism $`\varphi : S \longrightarrow S'` maps {lean}`imageSubobject S.f` into
{lean}`imageSubobject S'.f`. -/
lemma exists_imageSubobject_le {C : Type*} [Category* C] [HasZeroMorphisms C] [HasImages C]
    {S S' : ShortComplex C} (φ : S ⟶ S')
    [HasImageMap (Arrow.homMk (f := Arrow.mk S.f) (g := Arrow.mk S'.f) φ.τ₁ φ.τ₂ φ.comm₁₂)] :
    (Subobject.exists φ.τ₂).obj (imageSubobject S.f) ≤ imageSubobject S'.f :=
  Subobject.exists_le_of_comm φ.τ₂
    (imageSubobjectMap (Arrow.homMk (f := Arrow.mk S.f) (g := Arrow.mk S'.f) φ.τ₁ φ.τ₂ φ.comm₁₂))
    (imageSubobjectMap_arrow _)

section TransportX₂

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (S : ShortComplex C) {X : C}

/-- The short complex {lean}`S.X₁` $`\longrightarrow` {lean}`X` $`\longrightarrow` {lean}`S.X₃`
obtained from {lean}`S` by replacing its middle term along an isomorphism {lean}`e : S.X₂ ≅ X`: its
maps are {lean}`S.f ≫ e.hom` and {lean}`e.inv ≫ S.g`. -/
@[expose, simps]
def transportX₂ (e : S.X₂ ≅ X) : ShortComplex C :=
  mk (S.f ≫ e.hom) (e.inv ≫ S.g) (by simp)

/-- A short complex is isomorphic to the one obtained by replacing its middle term along an
isomorphism {lean}`e`, through the identity on the outer terms and {lean}`e` on the middle term.
Exactness and splittings move along it, by
{name (scope := "Mathlib.Algebra.Homology.ShortComplex.ShortExact")}`CategoryTheory.ShortComplex.shortExact_of_iso`
and
{name (scope := "Mathlib.Algebra.Homology.ShortComplex.Exact")}`CategoryTheory.ShortComplex.Splitting.ofIso`.
-/
@[expose, simps!]
def transportX₂Iso (e : S.X₂ ≅ X) : S ≅ S.transportX₂ e :=
  isoMk (Iso.refl _) e (Iso.refl _) (Category.id_comp _)
    ((e.hom_inv_id_assoc _).trans (Category.comp_id _).symm)

end TransportX₂

section EqToHom

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {S₁ S₂ : ShortComplex C}

/-- The {name}`X₁` component of an {name}`eqToHom` morphism of short complexes is {name}`eqToHom`.
-/
@[simp]
theorem eqToHom_τ₁ (h : S₁ = S₂) :
    (eqToHom h).τ₁ = eqToHom (congrArg ShortComplex.X₁ h) := by
  subst h; simp

/-- The {name}`X₂` component of an {name}`eqToHom` morphism of short complexes is {name}`eqToHom`.
-/
@[simp]
theorem eqToHom_τ₂ (h : S₁ = S₂) :
    (eqToHom h).τ₂ = eqToHom (congrArg ShortComplex.X₂ h) := by
  subst h; simp

/-- The {name}`X₃` component of an {name}`eqToHom` morphism of short complexes is {name}`eqToHom`.
-/
@[simp]
theorem eqToHom_τ₃ (h : S₁ = S₂) :
    (eqToHom h).τ₃ = eqToHom (congrArg ShortComplex.X₃ h) := by
  subst h; simp

end EqToHom

end CategoryTheory.ShortComplex
