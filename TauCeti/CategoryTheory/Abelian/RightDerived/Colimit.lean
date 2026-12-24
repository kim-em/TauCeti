/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
public import TauCeti.CategoryTheory.Abelian.RightDerived
import scripts.DocRoles

set_option doc.verso true

/-!
# Right derived functors commute with exact colimits of functors

Let $`F : J \to C \to D` be a diagram of additive functors and $`c` a cocone over it whose
evaluation at every object of $`C` is a colimit cocone, so that
{name}`CategoryTheory.Limits.Cocone.pt` of $`c` is the pointwise colimit of the functors $`F(j)`. If
colimits of shape $`J` in $`D` exist and are exact (for instance $`J` filtered and $`D` a category
of modules), then the right derived functors of the $`F(j)` have the right derived functor of
$`c_{\operatorname{pt}}` as colimit:
$`R^n(\operatorname{colim}_j F(j)) = \operatorname{colim}_j R^n(F(j))`, through the maps induced by
the legs of $`c` ({forward}`CategoryTheory.Limits.Cocone.isColimitRightDerived`).

On an object $`X` with injective resolution $`I`, the cocone of complexes
$`F(j)(I) \to c_{\operatorname{pt}}(I)` is a colimit cocone, degreewise by hypothesis, and taking
cohomology preserves colimits of shape $`J`
({name}`HomologicalComplex.preservesColimitsOfShape_homologyFunctor`).

For example, the $`J`-power torsion functor of a module is the filtered colimit of the functors
$`\operatorname{Hom}(R / J^n, -)`, so its right derived functors are the colimits of the groups
$`\operatorname{Ext}^i(R / J^n, -)`, which is how Mathlib's
{name (scope := "Mathlib.Algebra.Homology.LocalCohomology")}`localCohomology` is defined.

## Main definitions

* {forward}`CategoryTheory.Functor.rightDerivedDiagram` of $`F` and $`n`: the diagram
  $`j \mapsto R^n(F j)`.
* {forward}`CategoryTheory.Limits.Cocone.rightDerived` of $`c` and $`n`: the cocone
  $`R^n(F(j)) \to R^n(c_{\operatorname{pt}})` over it.

## Main results

* {forward}`CategoryTheory.Limits.Cocone.isColimitRightDerivedEvaluation`: if $`c` is a colimit at
  every object and colimits of shape $`J` in $`D` are exact, then so is
  {forward}`CategoryTheory.Limits.Cocone.rightDerived` of $`c` and $`n`.
* {forward}`CategoryTheory.Limits.Cocone.isColimitRightDerived`: the same cocone is a colimit cocone
  of functors.
-/

public section

universe v u

namespace CategoryTheory

open Category Limits

variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
  [Abelian C] [HasInjectiveResolutions C] [Abelian D] {J : Type*} [Category* J]

/-- The diagram of right derived functors $`j \mapsto R^n(F j)` of a diagram {lean}`F` of additive
functors, with the transition maps induced by those of {lean}`F`. -/
-- Exposed: the type of the legs of `Cocone.rightDerived` mentions `(F.rightDerivedDiagram n).obj`.
@[expose, simps]
noncomputable def Functor.rightDerivedDiagram (F : J ⥤ C ⥤ D) [∀ j, (F.obj j).Additive]
    (n : ℕ) : J ⥤ C ⥤ D where
  obj j := (F.obj j).rightDerived n
  map f := NatTrans.rightDerived (F.map f) n
  map_id j := by rw [F.map_id, NatTrans.rightDerived_id]
  map_comp f g := by rw [F.map_comp, NatTrans.rightDerived_comp]

namespace Limits.Cocone

variable {F : J ⥤ C ⥤ D} [∀ j, (F.obj j).Additive] (c : Cocone F) [c.pt.Additive]

/-- The cocone of right derived functors $`R^n(F(j)) \to R^n(c_{\operatorname{pt}})` induced by a
cocone {lean}`c` of additive functors. -/
-- Exposed: consumers of `isColimitRightDerived` use that its point is `Rⁿ(c.pt)`.
@[expose, simps]
noncomputable def rightDerived (n : ℕ) : Cocone (F.rightDerivedDiagram n) where
  pt := c.pt.rightDerived n
  ι :=
    { app j := NatTrans.rightDerived (G := c.pt) (c.ι.app j) n
      naturality _ j' f :=
        (NatTrans.rightDerived_comp (H := c.pt) (F.map f) (c.ι.app j') n).symm.trans
          ((congrArg (fun φ ↦ NatTrans.rightDerived (G := c.pt) φ n) (c.w f)).trans
            (comp_id _).symm) }

variable [HasColimitsOfShape J D] [HasExactColimitsOfShape J D]

/-- *Right derived functors commute with exact colimits.* If the evaluation of {lean}`c` at every
object is a colimit cocone and colimits of shape {lean}`J` in {lean}`D` are exact, then the
evaluation of the cocone of right derived functors {lean}`c.rightDerived n` at every object is a
colimit cocone: $`R^n(c_{\operatorname{pt}})(X) = \operatorname{colim}_j R^n(F(j))(X)`. -/
noncomputable def isColimitRightDerivedEvaluation
    (hc : ∀ X, IsColimit (((evaluation C D).obj X).mapCocone c)) (n : ℕ) (X : C) :
    IsColimit (((evaluation C D).obj X).mapCocone (c.rightDerived n)) := by
  let P := injectiveResolution X
  -- The diagram and cocone of complexes obtained by applying the `F j` and `c.pt` to `P`.
  let K : J ⥤ CochainComplex D ℕ :=
    { obj j := ((F.obj j).mapHomologicalComplex _).obj P.cocomplex
      map f := (NatTrans.mapHomologicalComplex (F.map f) _).app P.cocomplex
      map_id j := by rw [F.map_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
      map_comp f g := by
        rw [F.map_comp, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] }
  let cK : Cocone K :=
    { pt := (c.pt.mapHomologicalComplex _).obj P.cocomplex
      ι :=
        { app j := (NatTrans.mapHomologicalComplex (G := c.pt) (c.ι.app j) _).app P.cocomplex
          naturality _ j' f :=
            (NatTrans.comp_app (NatTrans.mapHomologicalComplex (F.map f) _)
              (NatTrans.mapHomologicalComplex (G := c.pt) (c.ι.app j') _) P.cocomplex).symm.trans
              ((congrArg (fun φ ↦ NatTrans.app φ P.cocomplex)
                ((NatTrans.mapHomologicalComplex_comp _ _ _).symm.trans
                  (congrArg (fun φ ↦ NatTrans.mapHomologicalComplex (G := c.pt) φ _)
                    (c.w f)))).trans (comp_id _).symm) } }
  -- It is a colimit cocone, degree by degree.
  have hcK : IsColimit cK := HomologicalComplex.isColimitOfEval _ _ fun i ↦
    (IsColimit.equivOfNatIsoOfIso (NatIso.ofComponents (fun _ ↦ Iso.refl _))
      (((evaluation C D).obj (P.cocomplex.X i)).mapCocone c)
      ((HomologicalComplex.eval D _ i).mapCocone cK) (Cocone.ext (Iso.refl _)))
      (hc (P.cocomplex.X i))
  refine (IsColimit.equivOfNatIsoOfIso
    (NatIso.ofComponents (fun j ↦ (P.isoRightDerivedObj (F.obj j) n).symm) fun f ↦ ?_)
    ((HomologicalComplex.homologyFunctor D _ n).mapCocone cK)
    (((evaluation C D).obj X).mapCocone (c.rightDerived n))
    (Cocone.ext (P.isoRightDerivedObj c.pt n).symm fun j ↦ ?_))
    (isColimitOfPreserves (HomologicalComplex.homologyFunctor D _ n) hcK)
  · exact (P.isoRightDerivedObj_inv_comp_rightDerived_app (F.map f) n).symm
  · exact (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).mp
      (P.isoRightDerivedObj_inv_comp_rightDerived_app (G := c.pt) (c.ι.app j) n)).symm

/-- *Right derived functors commute with exact colimits*, as a colimit of functors: if the
evaluation of {lean}`c` at every object is a colimit cocone and colimits of shape {lean}`J` in
{lean}`D` are exact, then $`R^n(c_{\operatorname{pt}})` is the colimit of the $`R^n(F j)`. -/
noncomputable def isColimitRightDerived
    (hc : ∀ X, IsColimit (((evaluation C D).obj X).mapCocone c)) (n : ℕ) :
    IsColimit (c.rightDerived n) :=
  evaluationJointlyReflectsColimits _ (c.isColimitRightDerivedEvaluation hc n)

end Limits.Cocone

end CategoryTheory
