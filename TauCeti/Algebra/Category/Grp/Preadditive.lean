/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of abelian groups

{forward}`AddCommGrpCat.homLinearEquiv` identifies morphisms of abelian groups with
$`\mathbb{Z}`-linear maps between the underlying groups.

A natural number $`e` kills an abelian group $`M` exactly when the endomorphism $`e \cdot 𝟙 M`
vanishes ({forward}`AddCommGrpCat.nsmul_id_eq_zero_iff`). This is the analogue for
{name}`AddCommGrpCat` of
{name (scope := "TauCeti.Algebra.Category.ModuleCat.End")}`ModuleCat.nsmul_id_eq_zero_iff`.

{forward}`AddCommGrpCat.sum_apply` evaluates a finite sum of morphisms in {name}`AddCommGrpCat`
pointwise.

{forward}`CategoryTheory.NatTrans.app_apply_eq_zero_of_comp_eq_zero` evaluates a vanishing composite
of natural transformations into {name}`AddCommGrpCat` pointwise.
-/

public section

open CategoryTheory

namespace AddCommGrpCat

variable {M N : AddCommGrpCat}

/-- The morphisms of abelian groups are the $`\mathbb{Z}`-linear maps between their underlying
groups. -/
def homLinearEquiv : (M ⟶ N) ≃ₗ[ℤ] (M →ₗ[ℤ] N) :=
  homAddEquiv.toIntLinearEquiv.trans (addMonoidHomLequivInt ℤ)

/-- The forward equivalence takes the underlying additive map as a $`\mathbb{Z}`-linear map. -/
@[simp]
theorem homLinearEquiv_apply (f : M ⟶ N) : homLinearEquiv f = f.hom.toIntLinearMap := (rfl)

/-- The inverse equivalence bundles the underlying additive map as a categorical morphism. -/
@[simp]
theorem homLinearEquiv_symm_apply (f : M →ₗ[ℤ] N) :
    homLinearEquiv.symm f = ofHom f.toAddMonoidHom := (rfl)

/-- A natural number {lean}`e` kills an abelian group {lean}`M`, in the sense that
$`e \cdot 𝟙 M = 0`, exactly when $`e \cdot x = 0` for every element $`x` of {lean}`M`. -/
theorem nsmul_id_eq_zero_iff {M : AddCommGrpCat} {e : ℕ} : e • 𝟙 M = 0 ↔ ∀ x : M, e • x = 0 :=
  ⟨fun h x ↦ by simpa using ConcreteCategory.congr_hom h x, fun h ↦ by ext x; simpa using h x⟩

/-- Evaluating a finite sum of morphisms in {name}`AddCommGrpCat` at an element {lean}`x` yields the
sum of their values at {lean}`x`. -/
@[simp]
theorem sum_apply {ι : Type*} {P Q : AddCommGrpCat.{u}} (s : Finset ι) (f : ι → (P ⟶ Q)) (x : P) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end AddCommGrpCat

/-- If a composite $`\alpha \gg \beta` of natural transformations into {name}`AddCommGrpCat` is
zero, then {lean}`β.app c (α.app c x) = 0`. -/
theorem CategoryTheory.NatTrans.app_apply_eq_zero_of_comp_eq_zero
    {C : Type*} [Category* C] {L M N : C ⥤ AddCommGrpCat.{u}}
    {α : L ⟶ M} {β : M ⟶ N} (h : α ≫ β = 0) (c : C) (x : L.obj c) :
    β.app c (α.app c x) = 0 := by
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h c) x
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.app_zero,
    AddCommGrpCat.zero_apply] using h'
