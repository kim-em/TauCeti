/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting obstructions in distinguished triangles and triangulated functors

Let $`A \longrightarrow B \longrightarrow Q \longrightarrow A[1]` be a distinguished triangle $`T`
in a pretriangulated category. A morphism $`s : M \longrightarrow Q` lifts along
$`B \longrightarrow Q` exactly when its obstruction
$`s \gg \operatorname{mor}_3(T) : M \longrightarrow A[1]` vanishes
({forward}`CategoryTheory.Pretriangulated.Triangle.exists_comp_mor₂_eq_iff`), and
$`B \longrightarrow Q` is a split epimorphism exactly when the connecting morphism
{name}`CategoryTheory.Pretriangulated.Triangle.mor₃` of $`T` vanishes
({forward}`CategoryTheory.Pretriangulated.Triangle.isSplitEpi_mor₂_iff`). These restate Mathlib's
{name (full := CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₃)}`Triangle.coyoneda_exact₃`
and
{name (full := CategoryTheory.Pretriangulated.Triangle.mor₃_eq_zero_iff_epi₂)}`Triangle.mor₃_eq_zero_iff_epi₂`
as characterizations.

A triangulated functor $`F` carries the obstruction of $`s` to the obstruction of $`F(s)` for the
image triangle $`F(T)` (via {name}`CategoryTheory.Functor.mapTriangle`), up to the isomorphism
expressing that $`F` commutes with the shift. Consequently, if $`F` is injective on
$`M \longrightarrow A[1]`, then $`s` lifts as soon as $`F(s)` lifts
({forward}`CategoryTheory.Functor.exists_comp_map_mor₂_eq_iff_of_injective`), and if $`F` is
injective on $`Q \longrightarrow A[1]`, then $`B \longrightarrow Q` splits as soon as its image does
({forward}`CategoryTheory.Functor.isSplitEpi_map_mor₂_iff_of_injective`). This is how a splitting is
certified by computing in a target category in which obstructions are easier to control, as in
Bhatt's proof of the derived direct summand conjecture. The injectivity hypothesis cannot be
dropped: a functor may kill a nonzero obstruction, and then the image triangle splits although the
original one does not.

## References

* B. Bhatt, _On the direct summand conjecture and its derived variant_, Invent. Math. 212
  (2018), proof of Theorem 5.4.
-/

public section

namespace CategoryTheory

open Category Limits Preadditive Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

variable [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

namespace Pretriangulated

variable {T : Triangle C} (hT : T ∈ distTriang C)
include hT

/-- A morphism into the third object of a distinguished triangle lifts along the second
morphism exactly when its composite with the connecting morphism vanishes. -/
theorem Triangle.exists_comp_mor₂_eq_iff {M : C} (s : M ⟶ T.obj₃) :
    (∃ g : M ⟶ T.obj₂, g ≫ T.mor₂ = s) ↔ s ≫ T.mor₃ = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    rw [assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero]
  · obtain ⟨g, hg⟩ := T.coyoneda_exact₃ hT s h
    exact ⟨g, hg.symm⟩

/-- The second morphism of a distinguished triangle is a split epimorphism exactly when the
connecting morphism vanishes. -/
theorem Triangle.isSplitEpi_mor₂_iff : IsSplitEpi T.mor₂ ↔ T.mor₃ = 0 := by
  rw [T.mor₃_eq_zero_iff_epi₂ hT]
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ isSplitEpi_of_epi _⟩

end Pretriangulated

namespace Functor

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {T : Triangle C} (hT : T ∈ distTriang C)
include hT

/-- Let {lean}`F` be a triangulated functor and {lean}`T` a distinguished triangle. If {lean}`F` is
injective on morphisms {lean}`M ⟶ T.obj₁⟦1⟧`, then a morphism {lean}`s : M ⟶ T.obj₃` lifts along
{lean}`T.mor₂` exactly when {lean}`F.map s` lifts along {lean}`F.map T.mor₂`. -/
theorem exists_comp_map_mor₂_eq_iff_of_injective {M : C} (s : M ⟶ T.obj₃)
    (hF : Function.Injective (F.map : (M ⟶ T.obj₁⟦(1 : ℤ)⟧) → _)) :
    (∃ g : F.obj M ⟶ F.obj T.obj₂, g ≫ F.map T.mor₂ = F.map s) ↔
      ∃ g : M ⟶ T.obj₂, g ≫ T.mor₂ = s := by
  rw [Triangle.exists_comp_mor₂_eq_iff hT]
  refine (Triangle.exists_comp_mor₂_eq_iff (F.map_distinguished T hT) (F.map s)).trans ?_
  dsimp only [mapTriangle_obj, Triangle.mk_mor₃]
  rw [← F.map_comp_assoc, IsIso.comp_right_eq_zero, ← F.map_zero, hF.eq_iff]

/-- Let {lean}`F` be a triangulated functor and {lean}`T` a distinguished triangle. If {lean}`F` is
injective on morphisms {lean}`T.obj₃ ⟶ T.obj₁⟦1⟧`, then {lean}`T.mor₂` is a split epimorphism
exactly when {lean}`F.map T.mor₂` is. -/
theorem isSplitEpi_map_mor₂_iff_of_injective
    (hF : Function.Injective (F.map : (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) → _)) :
    IsSplitEpi (F.map T.mor₂) ↔ IsSplitEpi T.mor₂ := by
  rw [Triangle.isSplitEpi_mor₂_iff hT]
  refine (Triangle.isSplitEpi_mor₂_iff (F.map_distinguished T hT)).trans ?_
  rw [mapTriangle_obj, Triangle.mk_mor₃, IsIso.comp_right_eq_zero, ← F.map_zero, hF.eq_iff]

end Functor

end CategoryTheory
