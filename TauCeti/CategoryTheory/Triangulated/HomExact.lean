/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of $`\operatorname{Hom}` along distinguished triangles

Let $`T : X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow X_1[1]` be a distinguished
triangle in a pretriangulated category. For every object $`Y`, the sequence
$`\operatorname{Hom}(X_3, Y) \longrightarrow \operatorname{Hom}(X_2, Y) \longrightarrow \operatorname{Hom}(X_1, Y)`
of precompositions is exact, and for every object $`X`, the sequence
$`\operatorname{Hom}(X, X_1) \longrightarrow \operatorname{Hom}(X, X_2) \longrightarrow \operatorname{Hom}(X, X_3)`
of postcompositions is exact. These are Mathlib's
{name}`CategoryTheory.Pretriangulated.Triangle.yoneda_exact₂` and
{name}`CategoryTheory.Pretriangulated.Triangle.coyoneda_exact₂`, stated as {name}`Function.Exact` of
additive maps. Mathlib's {module -checked}`Mathlib.CategoryTheory.Triangulated.Yoneda` states the
same exactness for short complexes of abelian groups
({name (scope := "Mathlib.CategoryTheory.Triangulated.Yoneda")}`CategoryTheory.Pretriangulated.preadditiveYoneda_map_distinguished`
and the homological instances of
{name (scope := "Mathlib.CategoryTheory.Preadditive.Yoneda.Basic")}`CategoryTheory.preadditiveCoyoneda`).
This file does not import it, which would bring the opposite pretriangulated category and
{module -checked}`Mathlib.Algebra.Homology.ShortComplex.Ab` into every importer.

Exactness at the middle term gives a criterion for injectivity: precomposition with
$`X_1 \longrightarrow X_2` is injective on morphisms $`X_2 \longrightarrow B` if and only if every
morphism $`X_3 \longrightarrow B` becomes zero when precomposed with $`X_2 \longrightarrow X_3`, and
postcomposition with $`X_2 \longrightarrow X_3` is injective on morphisms $`A \longrightarrow X_2`
if and only if every morphism $`A \longrightarrow X_1` becomes zero when composed with
$`X_1 \longrightarrow X_2`. In particular one vanishing Hom group is enough, and applied to the
rotated triangles this gives injectivity of composition with each of the first two maps of $`T`.

## Main results

* {forward}`CategoryTheory.Pretriangulated.Triangle.exact_leftComp` and
  {forward}`CategoryTheory.Pretriangulated.Triangle.exact_rightComp`: the long exact sequences of
  $`\operatorname{Hom}(-, Y)` and of $`\operatorname{Hom}(X, -)` at the middle vertex of a
  distinguished triangle.
* {forward}`CategoryTheory.Pretriangulated.Triangle.mor₁_comp_injective_iff` and
  {forward}`CategoryTheory.Pretriangulated.Triangle.comp_mor₂_injective_iff`: the injectivity
  criteria.
* {forward}`CategoryTheory.Pretriangulated.Triangle.mor₁_comp_injective`,
  {forward}`CategoryTheory.Pretriangulated.Triangle.mor₂_comp_injective`,
  {forward}`CategoryTheory.Pretriangulated.Triangle.comp_mor₂_injective` and
  {forward}`CategoryTheory.Pretriangulated.Triangle.comp_mor₁_injective`: injectivity of composition
  with $`X_1 \longrightarrow X_2` or $`X_2 \longrightarrow X_3` when one Hom group vanishes.
-/

public section

namespace CategoryTheory.Pretriangulated

open Limits Preadditive

-- The full name `CategoryTheory.shiftFunctor`: in the `Triangle.` declarations below, a bare
-- `shiftFunctor` would resolve to `Triangle.shiftFunctor`.
variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- *The long exact sequence of $`\operatorname{Hom}(-, Y)`* at the middle vertex of a distinguished
triangle {lean}`T`: precomposition with {lean}`T.mor₂` and then with {lean}`T.mor₁` is exact. -/
theorem Triangle.exact_leftComp {T : Triangle C} (hT : T ∈ distTriang C) (Y : C) :
    Function.Exact (leftComp Y T.mor₂) (leftComp Y T.mor₁) := by
  intro g
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ T hT g h
    exact ⟨f, hf.symm⟩
  · rintro ⟨f, rfl⟩
    simp [leftComp, comp_distTriang_mor_zero₁₂_assoc T hT]

/-- *The long exact sequence of $`\operatorname{Hom}(X, -)`* at the middle vertex of a distinguished
triangle {lean}`T`: postcomposition with {lean}`T.mor₁` and then with {lean}`T.mor₂` is exact. -/
theorem Triangle.exact_rightComp {T : Triangle C} (hT : T ∈ distTriang C) (X : C) :
    Function.Exact (rightComp X T.mor₁) (rightComp X T.mor₂) := by
  intro g
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ T hT g h
    exact ⟨f, hf.symm⟩
  · rintro ⟨f, rfl⟩
    simp [rightComp, comp_distTriang_mor_zero₁₂ T hT]

/-- In a distinguished triangle
$`X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow X_1[1]`, precomposition with
$`X_1 \longrightarrow X_2` is injective on morphisms $`X_2 \longrightarrow B` if and only if every
morphism $`X_3 \longrightarrow B` becomes zero when precomposed with $`X_2 \longrightarrow X_3`. -/
theorem Triangle.mor₁_comp_injective_iff (T : Triangle C) (hT : T ∈ distTriang C) {B : C} :
    (Function.Injective fun g : T.obj₂ ⟶ B ↦ T.mor₁ ≫ g) ↔ ∀ φ : T.obj₃ ⟶ B, T.mor₂ ≫ φ = 0 := by
  simpa [LinearMap.ext_iff, leftComp] using
    LinearMap.injective_iff_eq_zero_of_exact (f := (leftComp B T.mor₂).toIntLinearMap)
      (g := (leftComp B T.mor₁).toIntLinearMap) (Triangle.exact_leftComp hT B)

/-- In a distinguished triangle
$`X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow X_1[1]`, precomposition with
$`X_1 \longrightarrow X_2` is injective on morphisms $`X_2 \longrightarrow B` when $`X_3` has no
nonzero morphism to {lean}`B`. -/
theorem Triangle.mor₁_comp_injective (T : Triangle C) (hT : T ∈ distTriang C) {B : C}
    (h : ∀ φ : T.obj₃ ⟶ B, φ = 0) : Function.Injective fun g : T.obj₂ ⟶ B ↦ T.mor₁ ≫ g :=
  (T.mor₁_comp_injective_iff hT).2 fun φ ↦ by rw [h φ, comp_zero]

/-- In a distinguished triangle
$`X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow X_1[1]`, precomposition with
$`X_2 \longrightarrow X_3` is injective on morphisms $`X_3 \longrightarrow B` when $`X_1[1]` has no
nonzero morphism to {lean}`B`. -/
theorem Triangle.mor₂_comp_injective (T : Triangle C) (hT : T ∈ distTriang C) {B : C}
    (h : ∀ φ : T.obj₁⟦(1 : ℤ)⟧ ⟶ B, φ = 0) :
    Function.Injective fun g : T.obj₃ ⟶ B ↦ T.mor₂ ≫ g := by
  simpa using T.rotate.mor₁_comp_injective (rot_of_distTriang _ hT) (by simpa using h)

/-- In a distinguished triangle
$`X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow X_1[1]`, postcomposition with
$`X_2 \longrightarrow X_3` is injective on morphisms $`A \longrightarrow X_2` if and only if every
morphism $`A \longrightarrow X_1` becomes zero when composed with $`X_1 \longrightarrow X_2`. -/
theorem Triangle.comp_mor₂_injective_iff (T : Triangle C) (hT : T ∈ distTriang C) {A : C} :
    (Function.Injective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂) ↔ ∀ φ : A ⟶ T.obj₁, φ ≫ T.mor₁ = 0 := by
  simpa [LinearMap.ext_iff, rightComp] using
    LinearMap.injective_iff_eq_zero_of_exact (f := (rightComp A T.mor₁).toIntLinearMap)
      (g := (rightComp A T.mor₂).toIntLinearMap) (Triangle.exact_rightComp hT A)

/-- In a distinguished triangle
$`X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow X_1[1]`, postcomposition with
$`X_2 \longrightarrow X_3` is injective on morphisms $`A \longrightarrow X_2` when {lean}`A` has no
nonzero morphism to $`X_1`. -/
theorem Triangle.comp_mor₂_injective (T : Triangle C) (hT : T ∈ distTriang C) {A : C}
    (h : ∀ φ : A ⟶ T.obj₁, φ = 0) : Function.Injective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂ :=
  (T.comp_mor₂_injective_iff hT).2 fun φ ↦ by rw [h φ, zero_comp]

/-- In a distinguished triangle
$`X_1 \longrightarrow X_2 \longrightarrow X_3 \longrightarrow X_1[1]`, postcomposition with
$`X_1 \longrightarrow X_2` is injective on morphisms $`A \longrightarrow X_1` when {lean}`A` has no
nonzero morphism to $`X_3[-1]`. -/
theorem Triangle.comp_mor₁_injective (T : Triangle C) (hT : T ∈ distTriang C) {A : C}
    (h : ∀ φ : A ⟶ T.obj₃⟦(-1 : ℤ)⟧, φ = 0) :
    Function.Injective fun f : A ⟶ T.obj₁ ↦ f ≫ T.mor₁ := by
  simpa using T.invRotate.comp_mor₂_injective (inv_rot_of_distTriang _ hT) (by simpa using h)

end CategoryTheory.Pretriangulated
