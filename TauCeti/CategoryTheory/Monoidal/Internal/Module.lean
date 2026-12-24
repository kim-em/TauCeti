/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutative monoid objects in {name}`ModuleCat` $`R`

Mathlib's {name}`ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing` makes the carrier of a monoid
object in {name}`ModuleCat` $`R` a ring, whose multiplication is $`x * y = \mu(x \otimes_t y)`, and
{name}`ModuleCat.monModuleEquivalenceAlgebra` identifies monoid objects in {name}`ModuleCat` $`R`
with $`R`-algebras. This file records that the ring is commutative when the monoid object is
commutative, and restricts Mathlib's equivalence to an equivalence between the category
{name}`CategoryTheory.CommMon` of commutative monoid objects in {name}`ModuleCat` $`R` and the
category {name}`CommAlgCat` $`R` of commutative $`R`-algebras.

## Main definitions

* {forward}`ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toCommRing`: the commutative ring structure
  on a commutative monoid object in {name}`ModuleCat` $`R`.
* {forward}`ModuleCat.commMonModuleEquivalenceCommAlgebra`: the equivalence between
  {name}`CategoryTheory.CommMon` of {name}`ModuleCat` $`R` and {name}`CommAlgCat` $`R`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

variable {R : Type u} [CommRing R]

open ModuleCat.MonModuleEquivalenceAlgebra in
/-- The commutative ring structure on a commutative monoid object in {lean}`ModuleCat R`: the ring
structure {name}`ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing`, with multiplication
$`x * y = \mu(x \otimes_t y)`.

Mathlib makes {name}`MonObj.toRing` only a scoped instance, since it does not round trip from a ring
to a monoid object and back; for the same reason, this is not an instance. -/
@[expose, instance_reducible]
noncomputable def _root_.ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toCommRing
    (A : ModuleCat.{u} R) [MonObj A] [IsCommMonObj A] : CommRing A :=
  { MonObj.toRing A with
    mul_comm x y := congr($(ModuleCat.hom_ext_iff.mp (IsCommMonObj.mul_comm A)) (y ⊗ₜ x)) }

end TauCeti

namespace ModuleCat

universe u

variable {R : Type u} [CommRing R]

namespace CommMonModuleEquivalenceCommAlgebra

open MonModuleEquivalenceAlgebra
open scoped MonObj

attribute [local instance] MonObj.toCommRing

/-- Converting a commutative monoid object in {lean}`ModuleCat R` to a bundled commutative algebra:
the restriction of {name}`ModuleCat.MonModuleEquivalenceAlgebra.functor`. -/
@[expose]
noncomputable def functor : CommMon (ModuleCat.{u} R) ⥤ CommAlgCat.{u} R where
  obj A := CommAlgCat.of R A.X
  map f := CommAlgCat.ofHom (MonModuleEquivalenceAlgebra.functor.map f.hom).hom

/-- Converting a bundled commutative algebra $`A` to a commutative monoid object in
{lean}`ModuleCat R`, with unit {name}`Algebra.linearMap` and multiplication
{name}`LinearMap.mul'` for $`R` and $`A`: the
restriction of {name}`ModuleCat.MonModuleEquivalenceAlgebra.inverse`. -/
@[expose]
noncomputable def inverse : CommAlgCat.{u} R ⥤ CommMon (ModuleCat.{u} R) where
  obj A :=
    letI := inverseObj (AlgCat.of R A)
    { X := ModuleCat.of R A
      comm.mul_comm := by
        ext : 1
        exact TensorProduct.ext' fun x y ↦ mul_comm y x }
  map f := CommMon.homMk (MonModuleEquivalenceAlgebra.inverse.map (AlgCat.ofHom f.hom))

theorem functor_obj (A : CommMon (ModuleCat.{u} R)) : functor.obj A = CommAlgCat.of R A.X :=
  rfl

@[simp]
theorem functor_map_apply {A B : CommMon (ModuleCat.{u} R)} (f : A ⟶ B) (x : A.X) :
    functor.map f x = f.hom.hom x :=
  rfl

/-- The unit of the commutative {lean}`R`-algebra attached to a commutative monoid object in
{lean}`ModuleCat R` is its monoid unit applied to $`1 : R`. -/
theorem functor_obj_one (A : CommMon (ModuleCat.{u} R)) :
    (1 : functor.obj A) = η[A.X] (1 : R) :=
  (rfl)

/-- Multiplication in the commutative {lean}`R`-algebra attached to a commutative monoid object in
{lean}`ModuleCat R` is its monoid multiplication applied to $`x \otimes_t y`. -/
theorem functor_obj_mul (A : CommMon (ModuleCat.{u} R)) (x y : functor.obj A) :
    x * y = μ[A.X] (TensorProduct.tmul R (M := A.X) (N := A.X) x y) :=
  (rfl)

/-- The unit of the commutative {lean}`R`-algebra attached to a mapped commutative monoid
{lean}`F.mapCommMon.obj A` is {lean}`F.map η[A.X]` applied to {lean}`Functor.LaxMonoidal.ε F 1`. -/
theorem functor_obj_mapCommMon_one {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (F : C ⥤ ModuleCat.{u} R) [F.LaxBraided] (A : CommMon C) :
    (1 : functor.obj (F.mapCommMon.obj A)) = F.map η[A.X] (Functor.LaxMonoidal.ε F (1 : R)) :=
  (functor_obj_one (F.mapCommMon.obj A)).trans
    (ConcreteCategory.congr_hom (Functor.obj.η_def (F := F) A.X) (1 : R))

/-- Multiplication in the commutative {lean}`R`-algebra attached to a mapped commutative monoid
{lean}`F.mapCommMon.obj A` applies {lean}`Functor.LaxMonoidal.μ F` followed by {lean}`F.map μ[A.X]`.
-/
theorem functor_obj_mapCommMon_mul {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] (F : C ⥤ ModuleCat.{u} R) [F.LaxBraided] (A : CommMon C)
    (x y : functor.obj (F.mapCommMon.obj A)) :
    x * y = F.map μ[A.X] (Functor.LaxMonoidal.μ F A.X A.X
      (TensorProduct.tmul R (M := F.obj A.X) (N := F.obj A.X) x y)) :=
  (functor_obj_mul (F.mapCommMon.obj A) x y).trans
    (ConcreteCategory.congr_hom (Functor.obj.μ_def (F := F) A.X)
      (TensorProduct.tmul R (M := F.obj A.X) (N := F.obj A.X) x y))

@[simp]
theorem inverse_obj_X (A : CommAlgCat.{u} R) : (inverse.obj A).X = ModuleCat.of R A :=
  rfl

@[simp]
theorem inverse_obj_one (A : CommAlgCat.{u} R) :
    η[(inverse.obj A).X] = ModuleCat.ofHom (Algebra.linearMap R A) :=
  rfl

@[simp]
theorem inverse_obj_mul (A : CommAlgCat.{u} R) :
    μ[(inverse.obj A).X] = ModuleCat.ofHom (LinearMap.mul' R A) :=
  rfl

@[simp]
theorem inverse_map_hom_hom {A B : CommAlgCat.{u} R} (f : A ⟶ B) :
    (inverse.map f).hom.hom = ModuleCat.ofHom f.hom.toLinearMap :=
  rfl

end CommMonModuleEquivalenceCommAlgebra

open CommMonModuleEquivalenceCommAlgebra MonModuleEquivalenceAlgebra

attribute [local instance] MonObj.toCommRing

/-- The category of commutative monoid objects in {lean}`ModuleCat R` is equivalent to the category
of bundled commutative {lean}`R`-algebras. This is the restriction of
{name}`ModuleCat.monModuleEquivalenceAlgebra`. -/
@[expose]
noncomputable def commMonModuleEquivalenceCommAlgebra :
    CommMon (ModuleCat.{u} R) ≌ CommAlgCat.{u} R where
  functor := functor
  inverse := inverse
  unitIso := NatIso.ofComponents
    (fun A ↦ CommMon.mkIso (Iso.refl _) (by ext; rfl) (by ext : 1; exact TensorProduct.ext rfl))
    (fun f ↦ by ext : 3; rfl)
  counitIso := NatIso.ofComponents
    (fun A ↦ CommAlgCat.isoMk
      { toFun := _root_.id
        invFun := _root_.id
        left_inv _ := rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_mul' x y := LinearMap.mul'_apply (R := R) (a := x) (b := y)
        map_smul' _ _ := rfl })
    (fun f ↦ by ext; rfl)

@[simp]
theorem commMonModuleEquivalenceCommAlgebra_functor :
    commMonModuleEquivalenceCommAlgebra.functor =
      (functor : CommMon (ModuleCat.{u} R) ⥤ CommAlgCat.{u} R) :=
  (rfl)

@[simp]
theorem commMonModuleEquivalenceCommAlgebra_inverse :
    commMonModuleEquivalenceCommAlgebra.inverse =
      (inverse : CommAlgCat.{u} R ⥤ CommMon (ModuleCat.{u} R)) :=
  (rfl)

instance : (functor : CommMon (ModuleCat.{u} R) ⥤ CommAlgCat.{u} R).IsEquivalence := by
  rw [← commMonModuleEquivalenceCommAlgebra_functor]
  infer_instance

instance : (inverse : CommAlgCat.{u} R ⥤ CommMon (ModuleCat.{u} R)).IsEquivalence := by
  rw [← commMonModuleEquivalenceCommAlgebra_inverse]
  infer_instance

end ModuleCat
