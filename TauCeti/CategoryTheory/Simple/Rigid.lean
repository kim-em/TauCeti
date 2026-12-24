/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Simple
public import TauCeti.CategoryTheory.Simple.Classes
import scripts.DocRoles

set_option doc.verso true

/-!
# Duality on simple classes

In a rigid monoidal abelian category with additive tensor product the right dual of a simple object
is simple ({name}`TauCeti.simple_rightDual`), so duality acts on the simple isomorphism classes:
{forward}`TauCeti.SimpleClasses.dual` sends the class of $`X` to the class of $`X^{\vee}`. In a
finite semisimple rigid category with simple tensor unit this action is an involution
({name (scope := "TauCeti.CategoryTheory.Semisimple.Rigid")}`TauCeti.SimpleClasses.dual_dual`, in
{module -checked}`TauCeti.CategoryTheory.Semisimple.Rigid`).

## Main declarations

* {forward}`TauCeti.SimpleClasses.dual`: the dual simple class;
* {forward}`TauCeti.SimpleClasses.dualReprIso`: its representative is isomorphic to the right dual
  of the representative;
* {forward}`TauCeti.SimpleClasses.dual_classOf` and {forward}`TauCeti.SimpleClasses.eq_dual_iff`:
  characterizations of the dual class;
* {forward}`TauCeti.SimpleClasses.hom_rightDual_eq_zero`: the unit object maps nontrivially to the
  right dual of a simple object only if its class is that of the unit.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §4.8
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C]

namespace SimpleClasses

/-- The *dual* of a simple class: the class of the right dual of its representative. -/
def dual (S : SimpleClasses C) : SimpleClasses C :=
  classOf S.reprᘁ

/-- The representative of the dual class is isomorphic to the right dual of the representative. -/
def dualReprIso (S : SimpleClasses C) : S.dual.repr ≅ S.reprᘁ :=
  classOfReprIso _

/-- The dual of the class of a simple object is the class of its right dual. -/
@[simp]
theorem dual_classOf (X : C) [Simple X] : (classOf X).dual = classOf Xᘁ :=
  (classOf_eq_iff_nonempty_iso _ _).2 ⟨(classOfReprIso X).rightAdjointMate.symm⟩

/-- A simple class is the dual of {lean}`S` exactly when its representative is isomorphic to the
right dual of the representative of {lean}`S`. -/
theorem eq_dual_iff (S T : SimpleClasses C) : T = S.dual ↔ Nonempty (T.repr ≅ S.reprᘁ) := by
  rw [eq_iff_nonempty_iso]
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ dualReprIso S⟩, fun ⟨e⟩ ↦ ⟨e ≪≫ (dualReprIso S).symm⟩⟩

/-- There are no nonzero morphisms from a simple unit object to the right dual of a simple object
whose class is not that of the unit: by Frobenius reciprocity they correspond to morphisms from the
object to the unit, which vanish by Schur's lemma. -/
theorem hom_rightDual_eq_zero [Simple (𝟙_ C)] {X : C} [Simple X] (hX : classOf X ≠ classOf (𝟙_ C))
    (f : 𝟙_ C ⟶ Xᘁ) : f = 0 := by
  have hg : (ExactPairing.homUnitEquiv X Xᘁ).symm f = 0 := by
    by_contra h
    exact hX (classOf_eq_iff_exists_ne_zero.2 ⟨_, h⟩)
  rw [← (ExactPairing.homUnitEquiv X Xᘁ).apply_symm_apply f, hg,
    ExactPairing.homUnitEquiv_apply, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    Limits.comp_zero]

end SimpleClasses

end TauCeti
