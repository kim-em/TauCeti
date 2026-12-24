/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split
public import TauCeti.CategoryTheory.Triangulated.Biproduct
public import Mathlib.CategoryTheory.Triangulated.Subcategory
import scripts.DocRoles

set_option doc.verso true

/-!
# Split $`K_0` and dense subcategories of a pretriangulated category

Let $`C` be an essentially small pretriangulated category and $`A` an isomorphism-closed property of
objects of $`C` which is _dense_: $`\operatorname{retractClosure}(A) = \top`, so that every object
of $`C` is a direct summand of an object satisfying $`A`
({name}`CategoryTheory.ObjectProperty.prop_retractClosure_iff_exists_biprod`).

Two objects have the same class in split $`K_0` of $`C` exactly when
$`X \boxplus W \cong Y \boxplus W` for some $`W`. Density lets one choose $`W` in $`A`: pick $`W'`
with $`W \boxplus W'` in $`A` and add $`W'` on both sides. Consequently, when $`A` is moreover a
triangulated subcategory, two objects of $`A` with the same class in split $`K_0` of $`C` already
have the same class in split $`K_0` of $`A`, so the inclusion induces an injection of split $`K_0`
groups.

## Main results

* {forward}`TauCeti.SplitK0.of_eq_of_iff_of_retractClosure_eq_top`: for dense $`A`, $`[X] = [Y]` in
  split $`K_0` of $`C` if and only if $`X \boxplus B \cong Y \boxplus B` for some $`B` satisfying
  $`A`.
* {forward}`TauCeti.SplitK0.map_ι_injective_of_retractClosure_eq_top`: for a dense triangulated
  subcategory $`A`, the map from split $`K_0` of $`A` to split $`K_0` of $`C` is injective.

## References

* R. W. Thomason, _The classification of triangulated subcategories_, Compositio Mathematica
  *105* (1997), 1–27, Lemma 2.2.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe w w' v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [EssentiallySmall.{w} C]

namespace SplitK0

variable (A : ObjectProperty C) [A.IsClosedUnderIsomorphisms]

/-- *Stable isomorphisms are realised in a dense subcategory*: if {lean}`A` is dense, two objects
have the same class in split $`K_0` exactly when they become isomorphic after adding an object of
{lean}`A`. -/
theorem of_eq_of_iff_of_retractClosure_eq_top (hA : A.retractClosure = ⊤) {X Y : C} :
    (of X : SplitK0 C) = of Y ↔ ∃ B : C, A B ∧ Nonempty (X ⊞ B ≅ Y ⊞ B) :=
  of_eq_of_iff_of_forall_exists_biprod A (A.exists_prop_biprod_of_retractClosure_eq_top hA)

variable [A.IsTriangulated] [EssentiallySmall.{w'} A.FullSubcategory]

/-- For a dense triangulated subcategory {lean}`A`, the inclusion is injective on split $`K_0`: two
objects of {lean}`A` which become isomorphic after adding an object of {lean}`C` already become
isomorphic after adding an object of {lean}`A`. -/
theorem map_ι_injective_of_retractClosure_eq_top (hA : A.retractClosure = ⊤) :
    Function.Injective (map A.ι) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨P, Q, rfl⟩ := exists_eq_sub s
  rw [map_sub, map_of, map_of, sub_eq_zero, of_eq_of_iff_of_retractClosure_eq_top A hA] at hs
  obtain ⟨W, hW, ⟨e⟩⟩ := hs
  have : PreservesBinaryBiproducts A.ι := preservesBinaryBiproducts_of_preservesBiproducts _
  let B : A.FullSubcategory := ⟨W, hW⟩
  have h := of_congr (C := A.FullSubcategory) (A.fullyFaithfulι.preimageIso
    (A.ι.mapBiprod P B ≪≫ e ≪≫ (A.ι.mapBiprod Q B).symm))
  rw [of_biprod, of_biprod] at h
  rw [add_right_cancel h, sub_self]

end SplitK0

end TauCeti
