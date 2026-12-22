/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence

set_option doc.verso true

/-!
# Evaluating the short complex of diagrams associated to a diagram of short complexes

Mathlib's {name}`CategoryTheory.ShortComplex.functorEquivalence` identifies the category of short
complexes in $`J \rightarrow C` (functors from $`J` to $`C`) with the functor category functors from
$`J` to {name}`CategoryTheory.ShortComplex` $`C`. This file packages the component at $`j : J` of
its counit on $`F`, a functor from $`J` to {name}`CategoryTheory.ShortComplex` $`C` as the
isomorphism {forward}`CategoryTheory.ShortComplex.diagramEvaluationIso` of $`F` and $`j` from the
image under {name}`CategoryTheory.ShortComplex.map` of the object of $`F` under the inverse of
{name}`CategoryTheory.ShortComplex.functorEquivalence` for $`J` and $`C`, along the evaluation
functor {name}`CategoryTheory.evaluation` of $`J` and $`C` at $`j` to $`F(j)`, together with
its {attr}`@[simp]` component lemmas ($`\tau_1`, $`\tau_2`, $`\tau_3`) and naturality in $`j`.
-/

public section

namespace CategoryTheory.ShortComplex

variable {C J : Type*} [Category* C] [Limits.HasZeroMorphisms C] [Category* J]

/-- Evaluating the short complex of diagrams attached to {lean}`F : J ⥤ ShortComplex C` at {lean}`j`
gives back {lean}`F.obj j`. This is the component at {lean}`j` of the counit of
{name}`ShortComplex.functorEquivalence`, stated with the evaluated short complex as its source so
that later composites are well typed. -/
def diagramEvaluationIso (F : J ⥤ ShortComplex C) (j : J) :
    ((functorEquivalence J C).inverse.obj F).map ((evaluation J C).obj j) ≅ F.obj j :=
  ((functorEquivalence J C).counitIso.app F).app j

/-- The first component of the forward morphism of {name}`ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_hom_τ₁ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).hom.τ₁ = 𝟙 (F.obj j).X₁ := by rfl

/-- The second component of the forward morphism of {name}`ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_hom_τ₂ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).hom.τ₂ = 𝟙 (F.obj j).X₂ := by rfl

/-- The third component of the forward morphism of {name}`ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_hom_τ₃ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).hom.τ₃ = 𝟙 (F.obj j).X₃ := by rfl

/-- The first component of the inverse morphism of {name}`ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_inv_τ₁ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).inv.τ₁ = 𝟙 (F.obj j).X₁ := by rfl

/-- The second component of the inverse morphism of {name}`ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_inv_τ₂ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).inv.τ₂ = 𝟙 (F.obj j).X₂ := by rfl

/-- The third component of the inverse morphism of {name}`ShortComplex.diagramEvaluationIso` is the
identity. -/
@[simp]
theorem diagramEvaluationIso_inv_τ₃ (F : J ⥤ ShortComplex C) (j : J) :
    (diagramEvaluationIso F j).inv.τ₃ = 𝟙 (F.obj j).X₃ := by rfl

/-- Naturality of the forward morphism of {name}`ShortComplex.diagramEvaluationIso`. -/
@[reassoc]
theorem diagramEvaluationIso_hom_naturality (F : J ⥤ ShortComplex C) {X Y : J} (f : X ⟶ Y) :
    ((functorEquivalence J C).inverse.obj F).mapNatTrans ((evaluation J C).map f) ≫
        (diagramEvaluationIso F Y).hom =
      (diagramEvaluationIso F X).hom ≫ F.map f :=
  ((functorEquivalence J C).counitIso.app F).hom.naturality f

/-- Naturality of the inverse morphism of {name}`ShortComplex.diagramEvaluationIso`. -/
@[reassoc]
theorem diagramEvaluationIso_inv_naturality (F : J ⥤ ShortComplex C) {X Y : J} (f : X ⟶ Y) :
    F.map f ≫ (diagramEvaluationIso F Y).inv =
      (diagramEvaluationIso F X).inv ≫
        ((functorEquivalence J C).inverse.obj F).mapNatTrans ((evaluation J C).map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, diagramEvaluationIso_hom_naturality, Iso.inv_hom_id_assoc]

end CategoryTheory.ShortComplex
