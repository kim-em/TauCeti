/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.OpenSubfunctor
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.ZariskiSheafEquiv
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.LocallyRepresentable

/-!
# LRS-schemes give FOP schemes

The points functor of an LRS-scheme `X` over `Spec R` is a FOP scheme in the native sense of
`TauCeti.FunctorOfPoints.IsLocallyRepresentable`: it is an algebraic Zariski sheaf, being the
restriction to affines of the Zariski sheaf represented by `X`, and the affine opens `U` of `X`
give a Zariski-jointly surjective family of open subfunctors, each representable by `Γ(X, U)`.
The resulting functor from LRS-schemes over `Spec R` to FOP schemes is fully faithful. This is a
comparison: the native theory does not use it.

## Main declarations

* `TauCeti.CommAlgCat.pointsFunctor_isLocallyRepresentable`: the points functor of an
  LRS-scheme is a FOP scheme.
* `TauCeti.CommAlgCat.schemeFunctor`, `TauCeti.CommAlgCat.fullyFaithfulSchemeFunctor`: the fully
  faithful functor from LRS-schemes over `Spec R` to FOP schemes over `R`.

## References

* [N. P. Strickland, *Formal schemes and formal groups*, §3](https://arxiv.org/abs/math/0011121)
* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.4.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.CommAlgCat

open TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The points functor of an LRS-scheme over `Spec R` is an algebraic Zariski sheaf: it is the
restriction to affines of the Zariski sheaf represented by `X` (`zariskiSheafEquiv_yoneda`). -/
theorem isSheaf_pointsFunctor_obj (X : Over (Spec (CommRingCat.of R))) :
    Presheaf.IsSheaf (zariskiTopology R) ((pointsFunctor R).obj X) :=
  ((zariskiSheafEquiv R).functor.obj
    ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj X)).property

/-- The points functor of an LRS-scheme over `Spec R` whose underlying scheme is affine is
representable. -/
theorem isRepresentable_pointsFunctor_obj_of_isAffine (Y : Over (Spec (CommRingCat.of R)))
    [IsAffine Y.left] : ((pointsFunctor R).obj Y).IsRepresentable := by
  -- Instance search does not find Mathlib's `Full` and `Faithful` instances of `algSpec` at
  -- `algSpec (CommRingCat.of R)`, so they are provided from `algSpec.fullyFaithful`.
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).full
  let _ := (algSpec.fullyFaithful (R := CommRingCat.of R)).faithful
  have : IsIso ((algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app Y) :=
    (algΓAlgSpecAdjunction (CommRingCat.of R)).isIso_unit_app_iff_mem_essImage.2
      (essImage_algSpec.2 inferInstance)
  exact isRepresentable_of_natIso _
    (((pointsFunctor R).mapIso (asIso ((algΓAlgSpecAdjunction (CommRingCat.of R)).unit.app Y))) ≪≫
      (pointsFunctorAlgSpecIso R).app _).symm

/-- The points of `X` landing in an affine open `U` form a representable functor. -/
theorem isRepresentable_openPoints (X : Over (Spec (CommRingCat.of R)))
    (U : X.left.affineOpens) : (openPoints X U.val).toFunctor.IsRepresentable := by
  have : IsAffine (Over.mk (U.val.ι ≫ X.hom)).left := U.property
  have := isRepresentable_pointsFunctor_obj_of_isAffine (Over.mk (U.val.ι ≫ X.hom))
  refine isRepresentable_of_natIso ((pointsFunctor R).obj (Over.mk (U.val.ι ≫ X.hom)))
    (NatIso.ofComponents (fun A ↦ Equiv.toIso
      ((Scheme.overHomEquivOfIsOpenImmersion (openOverι X U.val)).trans
        (Equiv.subtypeEquivRight fun x ↦ by
          change Set.range x.left ⊆ Set.range U.val.ι ↔ Set.range x.left ⊆ U.val
          rw [Scheme.Opens.range_ι]))) fun _ ↦ ?_)
  ext y
  apply Subtype.ext
  exact Category.assoc (obj := Over (Spec (CommRingCat.of R))) _ _ _

/-- **LRS-schemes give FOP schemes.** The points functor of an LRS-scheme `X` over `Spec R` is a
Zariski sheaf covered, Zariski-jointly surjectively, by the representable open subfunctors of
points landing in the affine opens of `X`. -/
theorem pointsFunctor_isLocallyRepresentable (X : Over (Spec (CommRingCat.of R))) :
    IsLocallyRepresentable ((pointsFunctor R).obj X) where
  isSheaf := isSheaf_pointsFunctor_obj X
  exists_cover := ⟨X.left.affineOpens, fun U ↦ openPoints X U.val,
    fun U ↦ isOpenSubfunctor_openPoints U.val, isRepresentable_openPoints X,
    (iSup_eq_top_iff_jointlySurjectiveZariski _).1 (iSup_affineOpens_eq_top X.left)⟩

variable (R) in
/-- The functor from LRS-schemes over `Spec R` to FOP schemes over `R`, sending `X` to its points
functor. -/
noncomputable def schemeFunctor : Over (Spec (CommRingCat.of R)) ⥤ LocallyRepresentable R :=
  ObjectProperty.lift _ ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda ⋙
    (zariskiSheafEquiv R).functor) pointsFunctor_isLocallyRepresentable

/-- The underlying presheaf of the FOP scheme of `X` is the points functor of `X`. -/
@[simp]
theorem schemeFunctor_obj_obj_obj (X : Over (Spec (CommRingCat.of R))) :
    ((schemeFunctor R).obj X).obj.obj = (pointsFunctor R).obj X :=
  (rfl)

variable (R) in
/-- The underlying presheaves of the FOP schemes of LRS-schemes are their points functors. -/
noncomputable def schemeFunctorCompToPresheafIso :
    schemeFunctor R ⋙ LocallyRepresentable.toPresheaf R ≅ pointsFunctor R :=
  Iso.refl _

variable (R) in
/-- **LRS-schemes embed into FOP schemes.** The functor from LRS-schemes over `Spec R` to FOP
schemes over `R` is fully faithful, since the points functor is. -/
noncomputable def fullyFaithfulSchemeFunctor : (schemeFunctor R).FullyFaithful :=
  .ofCompFaithful (G := LocallyRepresentable.toPresheaf R) <|
    Functor.FullyFaithful.ofIso (fullyFaithfulPointsFunctor R)
      (schemeFunctorCompToPresheafIso R).symm

instance : (schemeFunctor R).Full := (fullyFaithfulSchemeFunctor R).full

instance : (schemeFunctor R).Faithful := (fullyFaithfulSchemeFunctor R).faithful

end TauCeti.CommAlgCat
