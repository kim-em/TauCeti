/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of extra degeneracies on constant simplicial objects

This file supplements {module}`Mathlib.AlgebraicTopology.ExtraDegeneracy` with:
* {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.const_homotopyEquiv_hom)}`ExtraDegeneracy.const_homotopyEquiv_hom`,
  {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.const_homotopyEquiv_inv)}`ExtraDegeneracy.const_homotopyEquiv_inv`,
  {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.const_homotopyEquiv_inv_naturality)}`ExtraDegeneracy.const_homotopyEquiv_inv_naturality`:
  component formulas and naturality for the homotopy equivalence
  {name (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv)}`homotopyEquiv`
  of
  {name (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.const)}`ExtraDegeneracy.const`
  applied to $`X`.
* {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.constAugment)}`ExtraDegeneracy.constAugment`,
  {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.constSection)}`ExtraDegeneracy.constSection`,
  {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.constSection_comp_constAugment)}`ExtraDegeneracy.constSection_comp_constAugment`:
  the natural retraction of {name}`CategoryTheory.SimplicialObject.const` composed with
  {name}`AlgebraicTopology.alternatingFaceMapComplex` for $`C` onto {name}`ChainComplex.single₀` for
  $`C`.
* {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.homotopy_zero)}`ExtraDegeneracy.homotopy_zero`,
  {forward (full := CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.homotopy_succ)}`ExtraDegeneracy.homotopy_succ`:
  degree-$`0` and positive-degree contracting homotopy identities for an arbitrary extra degeneracy
  in a preadditive category.
-/

public noncomputable section

universe v u

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy

/-- The forward map of {lean}`(ExtraDegeneracy.const X).homotopyEquiv` is the canonical augmentation
{lean}`AlgebraicTopology.AlternatingFaceMapComplex.ε.app (SimplicialObject.Augmented.const.obj X)`.
-/
@[simp]
lemma const_homotopyEquiv_hom {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    (X : C) : (const X).homotopyEquiv.hom =
      AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (SimplicialObject.Augmented.const.obj X) := rfl

/-- The backward map of {lean}`(ExtraDegeneracy.const X).homotopyEquiv` is the canonical section
the image of {lean}`𝟙 X` under the inverse of {name}`ChainComplex.fromSingle₀Equiv`. -/
@[simp]
lemma const_homotopyEquiv_inv {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    (X : C) : (const X).homotopyEquiv.inv = (ChainComplex.fromSingle₀Equiv
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj
        ((SimplicialObject.const C).obj X)) X).symm (𝟙 X) := rfl

/-- Naturality of the inverse homotopy equivalence
{lean}`(ExtraDegeneracy.const X).homotopyEquiv.inv` with respect to morphisms
$`f : X \longrightarrow Y`. -/
@[reassoc]
lemma const_homotopyEquiv_inv_naturality {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] {X Y : C} (f : X ⟶ Y) :
    (ChainComplex.single₀ C).map f ≫ (const Y).homotopyEquiv.inv = (const X).homotopyEquiv.inv ≫
      (AlgebraicTopology.alternatingFaceMapComplex C).map ((SimplicialObject.const C).map f) := by
  ext; erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  simp only [const_homotopyEquiv_inv]
  rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  simp only [ChainComplex.single₀_map_f_zero]; erw [Category.comp_id, Category.id_comp]; rfl

/-- The natural augmentation from the alternating face map complex of a constant simplicial
object to {name}`ChainComplex.single₀`. -/
def constAugment {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] :
    SimplicialObject.const C ⋙ AlgebraicTopology.alternatingFaceMapComplex C ⟶
      ChainComplex.single₀ C :=
  Functor.whiskerLeft SimplicialObject.Augmented.const AlgebraicTopology.AlternatingFaceMapComplex.ε

/-- At $`X : C`, {name}`constAugment` evaluates to the canonical augmentation on
{lean}`SimplicialObject.Augmented.const.obj X`. -/
@[simp]
lemma constAugment_app {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] (X : C) :
    (constAugment (C := C)).app X =
      AlgebraicTopology.AlternatingFaceMapComplex.ε.app
        (SimplicialObject.Augmented.const.obj X) := (rfl)

/-- The natural section from {name}`ChainComplex.single₀` into the alternating face map complex of a
constant simplicial object, given componentwise by
{lean}`fun X : C => (ExtraDegeneracy.const X).homotopyEquiv.inv`. -/
def constSection {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] :
    ChainComplex.single₀ C ⟶
      SimplicialObject.const C ⋙ AlgebraicTopology.alternatingFaceMapComplex C where
  app X := (const X).homotopyEquiv.inv
  naturality _ _ f := const_homotopyEquiv_inv_naturality f

/-- At $`X : C`, {name}`constSection` evaluates to the image of {lean}`𝟙 X` under the inverse of
{name}`ChainComplex.fromSingle₀Equiv`.
-/
@[simp]
lemma constSection_app {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] (X : C) :
    (constSection (C := C)).app X = (ChainComplex.fromSingle₀Equiv
      ((AlgebraicTopology.alternatingFaceMapComplex C).obj
        ((SimplicialObject.const C).obj X)) X).symm (𝟙 X) := (rfl)

/-- {name}`constSection` is a right inverse to {name}`constAugment`. -/
@[reassoc (attr := simp)]
lemma constSection_comp_constAugment {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] : (constSection (C := C)) ≫ constAugment = 𝟙 (ChainComplex.single₀ C) := by
  refine NatTrans.ext (funext fun X ↦ ?_); ext
  rw [NatTrans.comp_app, HomologicalComplex.comp_f, constSection_app, constAugment_app,
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero,
    AlgebraicTopology.AlternatingFaceMapComplex.ε_app_f_zero]; simp

/-- Degree-$`0` contracting homotopy identity for an extra degeneracy on an augmented simplicial
object in a preadditive category. -/
lemma homotopy_zero {C : Type u} [Category.{v} C] [Preadditive C]
    {X : SimplicialObject.Augmented C} (ed : ExtraDegeneracy X) :
    (X.hom.app (op ⦋0⦌) ≫ ed.s' : X.left _⦋0⦌ ⟶ X.left _⦋0⦌) +
      (ed.s 0 ≫ (AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d 1 0 :
        X.left _⦋0⦌ ⟶ X.left _⦋0⦌) =
      𝟙 (X.left _⦋0⦌) := by
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_two, ed.s_comp_δ₀, ed.s₀_comp_δ₁]

/-- Positive-degree contracting homotopy identity for an extra degeneracy on an augmented simplicial
object in a preadditive category. -/
lemma homotopy_succ {C : Type u} [Category.{v} C] [Preadditive C]
    {X : SimplicialObject.Augmented C} (ed : ExtraDegeneracy X) (m : ℕ) :
    ((AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d (m + 1) m ≫ ed.s m :
        X.left _⦋m + 1⦌ ⟶ X.left _⦋m + 1⦌) +
      (ed.s (m + 1) ≫ (AlgebraicTopology.AlternatingFaceMapComplex.obj X.left).d (m + 2) (m + 1) :
        X.left _⦋m + 1⦌ ⟶ X.left _⦋m + 1⦌) =
      𝟙 (X.left _⦋m + 1⦌) := by
  rw [AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq,
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq]
  simp [Fin.sum_univ_succ (n := m + 2), Preadditive.sum_comp, Preadditive.comp_sum,
    ed.s_comp_δ₀, ed.s_comp_δ, pow_succ]

end CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy
