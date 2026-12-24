/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# The points of a group object built from a representing presheaf

Let $`D` be a cartesian monoidal category, $`F` a presheaf of groups on $`D` and $`Y` an object of
$`D` that represents the underlying presheaf of sets of $`F`. Mathlib's
{name (full := CategoryTheory.GrpObj.ofRepresentableBy)}`GrpObj.ofRepresentableBy` makes $`Y` a
group object. This file shows that the representing bijection
$`(T \longrightarrow Y) \simeq F(\operatorname{op}(T))` is then an isomorphism of groups, for $`F`
with values in groups of any universe. Mathlib's
{name (full := CategoryTheory.yonedaGrpObjIsoOfRepresentableBy)}`yonedaGrpObjIsoOfRepresentableBy`
gives the same isomorphism only when the groups of $`F` lie in the universe of the morphisms of
$`D`. A representing object for an additive commutative group presheaf also represents the same
presheaf in multiplicative notation.

Dually, let $`C` be a category whose opposite is cartesian monoidal, $`F` a functor from $`C` to
groups and $`T` an object of $`C` that corepresents the underlying functor to sets of $`F`. Then
$`\operatorname{op} T` is a group object of $`C^{\mathrm{op}}`
({forward}`CategoryTheory.Functor.grpObjOfCorepresentableBy`): the corepresentation is a
representation of a presheaf of groups on $`C^{\mathrm{op}}`, to which
{name (full := CategoryTheory.GrpObj.ofRepresentableBy)}`GrpObj.ofRepresentableBy` applies.

## Main definitions

* {forward}`CategoryTheory.Functor.RepresentableBy.homMulEquiv`: the representing bijection as an
  isomorphism of groups.
* {forward}`CategoryTheory.Functor.RepresentableBy.toMultiplicative`: the representing bijection
  with values written multiplicatively.
* {forward}`CategoryTheory.Functor.grpObjOfCorepresentableBy`: the group object structure on the
  opposite of an object corepresenting a functor to groups.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite

universe w v u

namespace CategoryTheory.Functor.RepresentableBy

section Additive

variable {C : Type u} [Category.{v} C] {Y : C}

/-- A representation of an additive commutative group presheaf, written multiplicatively. -/
def toMultiplicative {A : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    (e : (A ⋙ forget AddCommGrpCat).RepresentableBy Y) :
    ((A ⋙ AddCommGrpCat.toCommGrp) ⋙ forget CommGrpCat).RepresentableBy Y :=
  e.ofIso (NatIso.ofComponents (fun _ ↦ Equiv.toIso Multiplicative.ofAdd) fun _ ↦ rfl)

/-- The multiplicative representation sends a morphism to the multiplicative form of its
additive class. -/
theorem toMultiplicative_homEquiv' {A : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    (e : (A ⋙ forget AddCommGrpCat).RepresentableBy Y) {T : C} (a : T ⟶ Y) :
    e.toMultiplicative.homEquiv' a = Multiplicative.ofAdd (e.homEquiv a) :=
  (rfl)

end Additive

variable {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] {Y : D}
  {F : Dᵒᵖ ⥤ GrpCat.{w}} (α : (F ⋙ forget _).RepresentableBy Y)

/-- If {lean}`Y` represents the underlying presheaf of sets of a presheaf of groups {lean}`F`, then
for the group structure {lean}`GrpObj.ofRepresentableBy Y F α` the representing bijection
{lean}`α.homEquiv'` is an isomorphism of groups
{lean}`letI := GrpObj.ofRepresentableBy Y F α; (T ⟶ Y) ≃* F.obj (op T)`. Unlike Mathlib's
{name}`yonedaGrpObjIsoOfRepresentableBy`, {lean}`F` may take values in groups of any universe $`w`.
-/
noncomputable def homMulEquiv (T : D) :
    letI := GrpObj.ofRepresentableBy Y F α
    (T ⟶ Y) ≃* F.obj (op T) :=
  letI := GrpObj.ofRepresentableBy Y F α
  { toEquiv := α.homEquiv'
    map_mul' x y := by
      -- The structure field is stated with `toFun`; `change` restates it with `homEquiv'`.
      change α.homEquiv' (x * y) = α.homEquiv' x * α.homEquiv' y
      -- `MonObj.ofRepresentableBy_mul` states the product through the representation composed
      -- with `forget₂ GrpCat MonCat`, so `Equiv.apply_symm_apply` only applies up to defeq.
      have hc := α.homEquiv'_comp (lift x y)
      rw [Hom.mul_def, MonObj.ofRepresentableBy_mul, hc]
      refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
      rw [map_mul]
      exact congrArg₂ (· * ·) ((hc _).symm.trans (congrArg _ (lift_fst x y)))
        ((hc _).symm.trans (congrArg _ (lift_snd x y))) }

/-- {name}`Functor.RepresentableBy.homMulEquiv` is the representing bijection {lean}`α.homEquiv'`.
-/
@[simp]
theorem homMulEquiv_apply {T : D} (x : T ⟶ Y) :
    letI := GrpObj.ofRepresentableBy Y F α
    α.homMulEquiv T x = α.homEquiv' x :=
  (rfl)

end CategoryTheory.Functor.RepresentableBy

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory Cᵒᵖ] (F : C ⥤ GrpCat.{w})
  {T : C} (e : (F ⋙ forget GrpCat.{w}).CorepresentableBy T)

/-- If {lean}`T` corepresents the underlying functor to sets of a functor {lean}`F` from {lean}`C`
to groups, and the opposite category $`C^{\mathrm{op}}` is cartesian monoidal, then {lean}`op T` is
a group object of $`C^{\mathrm{op}}`: the structure {name}`GrpObj.ofRepresentableBy` of the presheaf
of groups {lean}`unopUnop C ⋙ F` on $`C^{\mathrm{op}}`, which {lean}`op T` represents
({name}`CategoryTheory.Functor.CorepresentableBy.unopUnop`). Its group of morphisms from
$`\operatorname{op} A` is $`F(A)`, through
{name}`CategoryTheory.Functor.RepresentableBy.homMulEquiv`. -/
@[expose, instance_reducible]
noncomputable def grpObjOfCorepresentableBy : GrpObj (op T) :=
  GrpObj.ofRepresentableBy (op T) (unopUnop C ⋙ F) e.unopUnop

end CategoryTheory.Functor
