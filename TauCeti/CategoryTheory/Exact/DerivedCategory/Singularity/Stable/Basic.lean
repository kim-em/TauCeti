/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.DerivedCategory.Singularity.Basic
public import TauCeti.CategoryTheory.Exact.Stable.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# From the stable category to the singularity category

Let $`E` be an exact structure. Placing an object in degree zero gives a functor
$`C \to D_{\mathrm{sg}}(E)` to the singularity category $`D^b(E) / K^b(\operatorname{proj}(E))`.
Projective objects vanish in $`D_{\mathrm{sg}}(E)`, and every morphism factoring through a
projective object becomes zero. Hence the functor factors through the projective stable category:

```
stable(E) ⥤ D_sg(E).
```

For a Frobenius exact structure this is the Keller–Vossieck comparison functor.

## Main definitions

* {forward}`TauCeti.ExactStructure.singleToSingularity`: the functor $`C \to D_{\mathrm{sg}}(E)`
  placing an object in degree zero, with its defining equation
  {forward (full := TauCeti.ExactStructure.singleToSingularity_eq)}`singleToSingularity_eq`.
* {forward}`TauCeti.ExactStructure.stableToSingularity`: the induced functor
  $`\operatorname{stable}(E) \to D_{\mathrm{sg}}(E)`, with its defining equation
  {forward (full := TauCeti.ExactStructure.stableToSingularity_eq)}`stableToSingularity_eq` and the
  factorization
  {forward (full := TauCeti.ExactStructure.projectiveStableFunctor_comp_stableToSingularity)}`projectiveStableFunctor_comp_stableToSingularity`.
* {forward}`TauCeti.ExactStructure.stableToSingularityObjIso`: the identification of its values with
  objects placed in degree zero, natural by
  {forward (full := TauCeti.ExactStructure.stableToSingularity_map_comp_stableToSingularityObjIso_hom)}`stableToSingularity_map_comp_stableToSingularityObjIso_hom`.

## References

* Bernhard Keller, Dieter Vossieck, _Sous les catégories dérivées_, C. R. Acad. Sci. Paris
  *305* (1987), 225--228, Example 2.3.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C)

/-- The functor $`C \to D_{\mathrm{sg}}(E)` placing an object in degree zero. -/
noncomputable def singleToSingularity : C ⥤ E.SingularityCategory :=
  HomotopyCategory.Bounded.singleFunctor C 0 ⋙ BoundedDerivedCategory.Q E ⋙
    SingularityCategory.Q E

/-- The functor $`C \to D_{\mathrm{sg}}(E)` places an object in degree zero of $`K^b(C)` and passes
to the quotients $`D^b(E)` and $`D_{\mathrm{sg}}(E)`. -/
theorem singleToSingularity_eq : E.singleToSingularity =
    HomotopyCategory.Bounded.singleFunctor C 0 ⋙ BoundedDerivedCategory.Q E ⋙
      SingularityCategory.Q E :=
  (rfl)

theorem singleToSingularity_obj (X : C) :
    E.singleToSingularity.obj X = (SingularityCategory.Q E).obj
      ((BoundedDerivedCategory.Q E).obj ((HomotopyCategory.Bounded.singleFunctor C 0).obj X)) :=
  (rfl)

theorem singleToSingularity_map {X Y : C} (f : X ⟶ Y) :
    E.singleToSingularity.map f = eqToHom (E.singleToSingularity_obj X) ≫
      (SingularityCategory.Q E).map
        ((BoundedDerivedCategory.Q E).map ((HomotopyCategory.Bounded.singleFunctor C 0).map f)) ≫
          eqToHom (E.singleToSingularity_obj Y).symm := by
  simp [Functor.congr_hom E.singleToSingularity_eq f]

instance : E.singleToSingularity.Additive := by
  dsimp only [singleToSingularity]
  infer_instance

/-- A projective object vanishes in the singularity category. -/
theorem isZero_singleToSingularity_obj {P : C} (hP : E.isProjective P) :
    IsZero (E.singleToSingularity.obj P) :=
  ObjectProperty.TrWLocalization.isZero_obj E.boundedProjective (SingularityCategory.Q E)
    (E.boundedProjective_Q_obj_singleFunctor_obj 0 hP)

/-- A morphism factoring through a projective object vanishes in the singularity category. -/
theorem singleToSingularity_map_eq_zero {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ E.projectiveStableIdeal.hom X Y) : E.singleToSingularity.map f = 0 := by
  obtain ⟨P, hP, p, q, rfl⟩ :=
    (ObjectProperty.factorsThrough_iff _ _).1 ((E.mem_projectiveStableIdeal_iff).1 hf)
  rw [Functor.map_comp,
    (E.isZero_singleToSingularity_obj hP).eq_of_src (E.singleToSingularity.map q) 0, comp_zero]

/-- Morphisms factoring through a projective object lie in the kernel of
$`C \to D_{\mathrm{sg}}(E)`. -/
theorem projectiveStableIdeal_le_kerIdeal_singleToSingularity :
    E.projectiveStableIdeal ≤ E.singleToSingularity.kerIdeal := fun _ _ _ hf ↦
  (Functor.mem_kerIdeal_hom _).2 (E.singleToSingularity_map_eq_zero hf)

/-- The functor $`\operatorname{stable}(E) \to D_{\mathrm{sg}}(E)` induced by placing objects in
degree zero. -/
noncomputable def stableToSingularity :
    E.ProjectiveStableCategory ⥤ E.SingularityCategory :=
  E.projectiveStableIdeal.lift E.singleToSingularity
    E.projectiveStableIdeal_le_kerIdeal_singleToSingularity

/-- The functor $`\operatorname{stable}(E) \to D_{\mathrm{sg}}(E)` is the functor induced by
{name}`singleToSingularity` on the quotient by the projective stable ideal. -/
theorem stableToSingularity_eq : E.stableToSingularity =
    E.projectiveStableIdeal.lift E.singleToSingularity
      E.projectiveStableIdeal_le_kerIdeal_singleToSingularity :=
  (rfl)

instance : E.stableToSingularity.Additive := by
  dsimp only [stableToSingularity]
  infer_instance

/-- The functor $`\operatorname{stable}(E) \to D_{\mathrm{sg}}(E)` restricts to
{name}`singleToSingularity` along the quotient.
-/
theorem projectiveStableFunctor_comp_stableToSingularity :
    E.projectiveStableFunctor ⋙ E.stableToSingularity = E.singleToSingularity := by
  dsimp only [stableToSingularity]
  exact CategoryTheory.Quotient.lift_spec _ _ _

@[simp]
theorem stableToSingularity_obj_projectiveStableFunctor_obj (X : C) :
    E.stableToSingularity.obj (E.projectiveStableFunctor.obj X) = E.singleToSingularity.obj X :=
  (rfl)

/-- On the image of a morphism of {lean}`C`, {name}`stableToSingularity` is
{name}`singleToSingularity`. -/
@[simp]
theorem stableToSingularity_map_projectiveStableFunctor_map {X Y : C} (f : X ⟶ Y) :
    E.stableToSingularity.map (E.projectiveStableFunctor.map f) =
      eqToHom (E.stableToSingularity_obj_projectiveStableFunctor_obj X) ≫
        E.singleToSingularity.map f ≫
          eqToHom (E.stableToSingularity_obj_projectiveStableFunctor_obj Y).symm :=
  Functor.congr_hom E.projectiveStableFunctor_comp_stableToSingularity f

/-- The image of an object of the stable category in the singularity category is the object
placed in degree zero. -/
noncomputable def stableToSingularityObjIso (X : C) :
    E.stableToSingularity.obj (E.projectiveStableFunctor.obj X) ≅
      (SingularityCategory.Q E).obj ((BoundedDerivedCategory.Q E).obj
        ((HomotopyCategory.Bounded.singleFunctor C 0).obj X)) :=
  eqToIso ((E.stableToSingularity_obj_projectiveStableFunctor_obj X).trans
    (E.singleToSingularity_obj X))

@[simp]
theorem stableToSingularityObjIso_hom (X : C) :
    (E.stableToSingularityObjIso X).hom = eqToHom
      ((E.stableToSingularity_obj_projectiveStableFunctor_obj X).trans
        (E.singleToSingularity_obj X)) :=
  (rfl)

@[simp]
theorem stableToSingularityObjIso_inv (X : C) :
    (E.stableToSingularityObjIso X).inv = eqToHom
      ((E.stableToSingularity_obj_projectiveStableFunctor_obj X).trans
        (E.singleToSingularity_obj X)).symm :=
  (rfl)

/-- The identification {name}`stableToSingularityObjIso` is natural. -/
@[reassoc]
theorem stableToSingularity_map_comp_stableToSingularityObjIso_hom {X Y : C} (f : X ⟶ Y) :
    E.stableToSingularity.map (E.projectiveStableFunctor.map f) ≫
        (E.stableToSingularityObjIso Y).hom =
      (E.stableToSingularityObjIso X).hom ≫ (SingularityCategory.Q E).map
        ((BoundedDerivedCategory.Q E).map
          ((HomotopyCategory.Bounded.singleFunctor C 0).map f)) := by
  simp [Functor.congr_hom E.singleToSingularity_eq f]

end TauCeti.ExactStructure
