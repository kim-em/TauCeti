/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import TauCeti.Algebra.Category.Grp.FunctorTensor
import Mathlib.Algebra.Algebra.Bilinear

set_option doc.verso true

/-!
# Ring multiplication pairings for objectwise tensor products

This file constructs the multiplication pairing {forward}`CategoryTheory.Functor.mulPairing` for
any ring-valued functor $`\Phi` from a category $`C` to {name}`RingCat`, together with its
evaluation on pure tensors, naturality, restriction compatibility, associativity, and
commutativity for functors from $`C` to {name}`CommRingCat`.

## Main definitions and results

* {forward}`CategoryTheory.Functor.mulPairing`,
  {forward}`CategoryTheory.Functor.mulPairing_app_tmul`,
  {forward}`CategoryTheory.Functor.mulPairing_naturality`,
  {forward}`CategoryTheory.Functor.whiskerLeft_mulPairing`,
  {forward}`CategoryTheory.Functor.mulPairing_assoc`,
  {forward}`CategoryTheory.Functor.comm_comp_mulPairing`:
  multiplication pairing $`(\Phi \ggg U) \otimes (\Phi \ggg U) \longrightarrow \Phi \ggg U` for a
  functor $`\Phi` from $`C` to {name}`RingCat` (where $`U` is
  {lean}`CategoryTheory.forget₂ RingCat AddCommGrpCat`), its evaluation, naturality, restriction
  compatibility, associativity, and commutativity for functors from $`C` to {name}`CommRingCat`.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean (commit
  e4a38e1fd292c45690e455458c58cca52d646a87, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  src/Lib/Cohomology/Hodge/Site.lean (the source's multiplication pairing), generalized here from
  the category of $`k`-algebras to {name}`RingCat`.
-/

public section

open CategoryTheory TensorProduct

universe w v u v' u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]

local notation "T" => objectwiseTensor C
local notation "U" => forget₂ RingCat AddCommGrpCat

/-- For {lean}`(Φ : C ⥤ RingCat)`, the multiplication pairing
$`(\Phi \ggg U) \otimes (\Phi \ggg U) \longrightarrow \Phi \ggg U` in {lean}`C ⥤ AddCommGrpCat`
sending $`a \otimes b` to $`a \cdot b`. -/
noncomputable def mulPairing (Φ : C ⥤ RingCat.{w}) :
    ((T).obj (Φ ⋙ U)).obj (Φ ⋙ U) ⟶ Φ ⋙ U where
  app c := AddCommGrpCat.ofHom (LinearMap.mul' ℤ (Φ.obj c)).toAddMonoidHom
  -- Both sides evaluate on `a ⊗ₜ b` via `TensorProduct.map_tmul`, `LinearMap.mul'_apply`, and
  -- `forget₂ RingCat AddCommGrpCat` to `Φ.map f a * Φ.map f b` and `Φ.map f (a * b)`.
  naturality _ _ f := AddCommGrpCat.tensor_hom_ext fun (a b : Φ.obj _) ↦
    (map_mul (Φ.map f).hom a b).symm

/-- Evaluation of {lean}`Φ.mulPairing` on a pure tensor is ring multiplication. -/
@[simp]
lemma mulPairing_app_tmul (Φ : C ⥤ RingCat.{w}) (c : C) (a b : Φ.obj c) :
    dsimp% only [comp_obj]
      (Φ.mulPairing.app c) (show (((T).obj (Φ ⋙ U)).obj (Φ ⋙ U)).obj c from a ⊗ₜ b) = a * b :=
  LinearMap.mul'_apply (R := ℤ) (A := Φ.obj c)

/-- Naturality of {name}`mulPairing` with respect to natural transformations of ring-valued
functors. -/
@[reassoc]
lemma mulPairing_naturality {Φ Ψ : C ⥤ RingCat.{w}} (η : Φ ⟶ Ψ) :
    ((T).map (Functor.whiskerRight η U)).app (Φ ⋙ U) ≫
      ((T).obj (Ψ ⋙ U)).map (Functor.whiskerRight η U) ≫ Ψ.mulPairing =
      Φ.mulPairing ≫ Functor.whiskerRight η U :=
  objectwiseTensor.hom_ext fun c (a b : Φ.obj c) ↦ by
    repeat first
      | rw [NatTrans.comp_app]
      | rw [ConcreteCategory.comp_apply]
      | rw [objectwiseTensor.map_app_app_tmul]
      | rw [objectwiseTensor.obj_map_app_tmul]
      | rw [mulPairing_app_tmul]
    exact (map_mul (η.app c).hom a b).symm

/-- Restricting {name}`mulPairing` along a functor {lean}`φ : C' ⥤ C` gives {name}`mulPairing` of
{lean}`φ ⋙ Φ`. -/
@[simp]
lemma whiskerLeft_mulPairing {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
    (Φ : C ⥤ RingCat.{w}) : φ.whiskerLeft Φ.mulPairing = (φ ⋙ Φ).mulPairing :=
  NatTrans.ext (funext fun c ↦ AddCommGrpCat.tensor_hom_ext fun (a b : Φ.obj (φ.obj c)) ↦
    (mulPairing_app_tmul Φ (φ.obj c) a b).trans (mulPairing_app_tmul (φ ⋙ Φ) c a b).symm)

/-- Associativity of {name}`mulPairing` with respect to {name}`objectwiseTensor.assoc`. -/
@[reassoc]
lemma mulPairing_assoc (Φ : C ⥤ RingCat.{w}) :
    ((T).map Φ.mulPairing).app (Φ ⋙ U) ≫ Φ.mulPairing =
      (objectwiseTensor.assoc (Φ ⋙ U) (Φ ⋙ U) (Φ ⋙ U)).hom ≫
        ((T).obj (Φ ⋙ U)).map Φ.mulPairing ≫ Φ.mulPairing :=
  objectwiseTensor.hom_ext₃ fun _ (a b d : Φ.obj _) ↦ by
    repeat first
      | rw [NatTrans.comp_app]
      | rw [ConcreteCategory.comp_apply]
      | rw [objectwiseTensor.map_app_app_tmul]
      | rw [objectwiseTensor.obj_map_app_tmul]
      | rw [objectwiseTensor.assoc_hom_app_tmul]
      | rw [mulPairing_app_tmul]
    exact mul_assoc a b d

/-- For {lean}`Φ : C ⥤ CommRingCat`, {name}`mulPairing` is symmetric with respect to
{name}`objectwiseTensor.comm`. -/
@[reassoc]
lemma comm_comp_mulPairing (Φ : C ⥤ CommRingCat.{w}) :
    (objectwiseTensor.comm (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w} ⋙ U)
        (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w} ⋙ U)).hom ≫
      (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w}).mulPairing =
      (Φ ⋙ forget₂ CommRingCat.{w} RingCat.{w}).mulPairing :=
  objectwiseTensor.hom_ext fun _ (a b : Φ.obj _) ↦ by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, objectwiseTensor.comm_hom_app_tmul,
      mulPairing_app_tmul, mulPairing_app_tmul]
    exact mul_comm b a

end CategoryTheory.Functor
