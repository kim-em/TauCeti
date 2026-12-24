/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting off the first factor of a finite product

In a cartesian monoidal category $`C`, the product $`\prod f` of a family
$`f \colon \operatorname{Fin}(n + 1) \to C` is the binary product
$`f(0) \otimes \prod_{i : \operatorname{Fin}(n)} f(\operatorname{succ}(i))` of its first factor and
the product of the others. The isomorphism
{forward}`CategoryTheory.CartesianMonoidalCategory.piFinSuccIso` applied to $`f` sends
$`(a_0, a_1, \ldots, a_n)` to $`(a_0, (a_1, \ldots, a_n))`; its inverse reassembles the tuple in
order. It is the categorical form of {name}`Fin.consEquiv`, and is used to separate the head
coordinate of a power $`G \times_S \cdots \times_S G` of a group scheme from its tail.

Likewise the product of a family $`f \colon \operatorname{Option}(\alpha) \to C` is the binary
product $`f(\operatorname{none}) \otimes \prod_{a} f(\operatorname{some}(a))` of its factor at
{name}`none` and the product of the others
({forward}`CategoryTheory.CartesianMonoidalCategory.piOptionIso` applied to $`f`), the form used in
inductions on a finite index type through {name}`Finite.induction_empty_option`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.CartesianMonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {n : ℕ} (f : Fin (n + 1) → C)
  [HasProduct f] [HasProduct fun i : Fin n => f i.succ]

/-- The product of a family {lean}`f : Fin (n + 1) → C` is the binary product of its first factor
and the product of the remaining factors:
$`(a_0, a_1, \ldots, a_n) \mapsto (a_0, (a_1, \ldots, a_n))`. -/
noncomputable def piFinSuccIso : ∏ᶜ f ≅ f 0 ⊗ ∏ᶜ fun i : Fin n => f i.succ where
  hom := lift (Pi.π f 0) (Pi.lift fun i => Pi.π f i.succ)
  inv := Pi.lift (Fin.cons (fst _ _) fun i => snd _ _ ≫ Pi.π _ i)
  hom_inv_id := Pi.hom_ext _ _ fun i => by cases i using Fin.cases <;> simp
  inv_hom_id := by ext <;> simp

/-- The first component of {lean}`piFinSuccIso f` is the first projection of the product. -/
@[reassoc (attr := simp)]
theorem piFinSuccIso_hom_fst : (piFinSuccIso f).hom ≫ fst _ _ = Pi.π f 0 := by
  simp [piFinSuccIso]

/-- Coordinate {lean}`i` of the second component of {lean}`piFinSuccIso f` is coordinate $`i + 1` of
the product. -/
@[reassoc (attr := simp)]
theorem piFinSuccIso_hom_snd_π (i : Fin n) :
    (piFinSuccIso f).hom ≫ snd _ _ ≫ Pi.π _ i = Pi.π f i.succ := by
  simp [piFinSuccIso]

/-- The inverse of {lean}`piFinSuccIso f` puts the first factor in coordinate $`0`. -/
@[reassoc (attr := simp)]
theorem piFinSuccIso_inv_π_zero : (piFinSuccIso f).inv ≫ Pi.π f 0 = fst _ _ := by
  simp [piFinSuccIso]

/-- The inverse of {lean}`piFinSuccIso f` puts coordinate {lean}`i` of the second factor in
coordinate $`i + 1`. -/
@[reassoc (attr := simp)]
theorem piFinSuccIso_inv_π_succ (i : Fin n) :
    (piFinSuccIso f).inv ≫ Pi.π f i.succ = snd _ _ ≫ Pi.π _ i := by
  simp [piFinSuccIso]

/-- On a point $`(a_0, \ldots, a_n)` with values in {lean}`T`, {lean}`piFinSuccIso f` gives
$`(a_0, (a_1, \ldots, a_n))`. -/
@[reassoc (attr := simp)]
theorem lift_comp_piFinSuccIso_hom {T : C} (a : ∀ i, T ⟶ f i) :
    Pi.lift a ≫ (piFinSuccIso f).hom = lift (a 0) (Pi.lift fun i : Fin n => a i.succ) := by
  ext <;> simp

/-- On a point $`(a_0, (a_1, \ldots, a_n))` with values in {lean}`T`, the inverse of
{lean}`piFinSuccIso f` gives $`(a_0, a_1, \ldots, a_n)`. -/
@[reassoc (attr := simp)]
theorem lift_comp_piFinSuccIso_inv {T : C} (a₀ : T ⟶ f 0) (a : T ⟶ ∏ᶜ fun i : Fin n => f i.succ) :
    lift a₀ a ≫ (piFinSuccIso f).inv = Pi.lift (Fin.cons a₀ fun i => a ≫ Pi.π _ i) :=
  Pi.hom_ext _ _ fun i => by cases i using Fin.cases <;> simp

section Option

variable {α : Type*} (f : Option α → C) [HasProduct f] [HasProduct fun a => f (some a)]

/-- The product of a family {lean}`f : Option α → C` is the binary product of its factor at
{name}`none` and the product of the factors at {forward_lean}`some a`. -/
noncomputable def piOptionIso : ∏ᶜ f ≅ f none ⊗ ∏ᶜ fun a => f (some a) where
  hom := lift (Pi.π f none) (Pi.lift fun a => Pi.π f (some a))
  inv := Pi.lift fun o => match o with
    | none => fst _ _
    | some a => snd _ _ ≫ Pi.π _ a
  hom_inv_id := Pi.hom_ext _ _ fun o => by cases o <;> simp
  inv_hom_id := by ext1 <;> [simp; exact Pi.hom_ext _ _ fun a => by simp]

/-- The first component of {lean}`piOptionIso f` is the projection to the factor at {name}`none`. -/
@[reassoc (attr := simp)]
theorem piOptionIso_hom_fst : (piOptionIso f).hom ≫ fst _ _ = Pi.π f none := by
  simp [piOptionIso]

/-- Coordinate {lean}`a` of the second component of {lean}`piOptionIso f` is coordinate
{lean}`some a` of the product. -/
@[reassoc (attr := simp)]
theorem piOptionIso_hom_snd_π (a : α) :
    (piOptionIso f).hom ≫ snd _ _ ≫ Pi.π _ a = Pi.π f (some a) := by
  simp [piOptionIso]

/-- The inverse of {lean}`piOptionIso f` puts the first factor in coordinate {name}`none`. -/
@[reassoc (attr := simp)]
theorem piOptionIso_inv_π_none : (piOptionIso f).inv ≫ Pi.π f none = fst _ _ := by
  simp [piOptionIso]

/-- The inverse of {lean}`piOptionIso f` puts coordinate {lean}`a` of the second factor in
coordinate {lean}`some a`. -/
@[reassoc (attr := simp)]
theorem piOptionIso_inv_π_some (a : α) :
    (piOptionIso f).inv ≫ Pi.π f (some a) = snd _ _ ≫ Pi.π _ a := by
  simp [piOptionIso]

end Option

end CategoryTheory.CartesianMonoidalCategory
