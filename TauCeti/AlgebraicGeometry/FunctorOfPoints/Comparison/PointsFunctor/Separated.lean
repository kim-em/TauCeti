/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Charted
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import scripts.DocRoles

set_option doc.verso true

/-!
# Points of a separated scheme form a separated functor

Let $`k` be an algebra over a commutative ring $`R` and $`Y` a scheme over $`\operatorname{Spec} R`.
The points of $`Y` with values in $`k`-algebras ({name}`TauCeti.CommAlgCat.algPointsFunctor` applied
to $`R` and $`k`) form a separated functor ({name}`CategoryTheory.Functor.IsSeparated`) as soon as
$`Y` is separated over $`\operatorname{Spec} R`: two points
$`x, y : \operatorname{Spec} A \longrightarrow Y` over $`\operatorname{Spec} R` agree after a map
$`\varphi : A \longrightarrow B` of $`k`-algebras exactly when $`\varphi` kills an ideal of $`A`,
the ideal cutting out the preimage of the closed diagonal of $`Y` over $`\operatorname{Spec} R`.

## Main results

* {forward}`TauCeti.CommAlgCat.isSeparated_opOp_comp_pointsFunctor_obj`: the points of a scheme
  separated over $`\operatorname{Spec} R`, with values in $`R`-algebras, form a separated functor.
* {forward}`TauCeti.CommAlgCat.isSeparated_opOp_comp_algPointsFunctor_obj`: the same with values in
  $`k`-algebras.

## References

* grh-lean, https://github.com/lsernau/grh-lean (revision [72fead1][grhlean-72fead1]), file
  [src/Lib/General/Geometry/PointsOfProperSchemes.lean][PointsOfProperSchemes] (declaration stating
  that the points of a proper variety with values in algebras form a separated functor); Apache 2.0,
  Copyright 2026 Anthropic, PBC. There the scheme is assumed proper; separatedness suffices.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PointsOfProperSchemes]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Geometry/PointsOfProperSchemes.lean
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.CommAlgCat

variable {R k : Type u} [CommRing R] [CommRing k] [Algebra R k]

/-- *Points of a separated scheme form a separated functor.* If {lean}`Y` is separated over
$`\operatorname{Spec} R`, its points with values in {lean}`R`-algebras form a separated functor:
points $`x, y : \operatorname{Spec} A \longrightarrow Y` over $`\operatorname{Spec} R` agree after
$`\varphi : A \longrightarrow B` exactly when $`\varphi` kills the ideal cutting out the pullback of
the diagonal of {lean}`Y` over $`\operatorname{Spec} R` along $`(x, y)`. -/
theorem isSeparated_opOp_comp_pointsFunctor_obj (Y : Over (Spec (CommRingCat.of R)))
    [IsSeparated Y.hom] :
    (opOp (_root_.CommAlgCat.{u} R) ⋙ (pointsFunctor R).obj Y).IsSeparated
      (forget₂ (_root_.CommAlgCat.{u} R) CommRingCat) := by
  refine Functor.isSeparated_iff.2 fun A x y ↦ ?_
  obtain ⟨I, hI⟩ := Scheme.Hom.exists_ideal_le_ker_iff_points_eq_of_isSeparated Y.hom x.left y.left
    (by rw [Over.w x, Over.w y])
  refine ⟨I, fun B φ ↦ Iff.trans ?_ (hI _ ((forget₂ _ CommRingCat).map φ))⟩
  rw [Functor.comp_map, pointsFunctor_obj_map_apply Y _ x, pointsFunctor_obj_map_apply Y _ y]
  -- A point over `Spec R` is determined by its underlying morphism of schemes, and the morphism
  -- underlying `algSpec R` of `φ` is `Spec.map` of `φ` as a ring map.
  exact Over.OverMorphism.ext_iff

/-- *Points of a separated scheme on {lean}`k`-algebras form a separated functor.* If {lean}`Y` is
separated over $`\operatorname{Spec} R`, its points with values in {lean}`k`-algebras form a
separated functor. This is {name}`isSeparated_opOp_comp_pointsFunctor_obj` restricted along
{lean}`k`-algebras regarded as {lean}`R`-algebras. -/
theorem isSeparated_opOp_comp_algPointsFunctor_obj (Y : Over (Spec (CommRingCat.of R)))
    [IsSeparated Y.hom] :
    (opOp (_root_.CommAlgCat.{u} k) ⋙ (algPointsFunctor R k).obj Y).IsSeparated
      (forget₂ (_root_.CommAlgCat.{u} k) CommRingCat) :=
  (isSeparated_opOp_comp_pointsFunctor_obj Y).whiskerLeft
    (_root_.CommAlgCat.restrictScalars (algebraMap R k))

end TauCeti.CommAlgCat
