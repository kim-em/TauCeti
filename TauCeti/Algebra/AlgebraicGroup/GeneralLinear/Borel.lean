/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-triangular Borel subgroup scheme of $`\operatorname{GL}_2`

For a commutative ring $`R`, this file specializes the standard upper-triangular subgroup of
$`\operatorname{GL}_n` to rank two. For the weights $`(1, 0)`
({lean}`TauCeti.GeneralLinear.UpperTriangular.weights 2`) the only forbidden coordinate is the
lower-left one, so the defining Hopf ideal
{name}`TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal` for $`R` and $`n = 2` in the
coordinate Hopf algebra of $`\operatorname{GL}_2` is the principal ideal $`(X_{10})`.

Everything else about this subgroup is the general-rank upper-triangular API at $`n = 2`: its
coordinate Hopf algebra {name}`TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra` for $`R`
and $`n = 2`, the closed subgroup scheme {name}`TauCeti.GeneralLinear.UpperTriangular.groupScheme`
for $`R` and $`n = 2`, its closed immersion {name}`TauCeti.GeneralLinear.UpperTriangular.inclusion`
for $`R` and $`n = 2` into $`\operatorname{GL}_2`, the description of its points as upper-triangular
matrices ({name}`TauCeti.GeneralLinear.UpperTriangular.pointsMulEquiv`), and the fact that it is a
Borel subgroup over every field
({name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel")}`TauCeti.GeneralLinear.UpperTriangular.isBorel_definingHopfIdeal`).

## Main declarations

* {forward}`TauCeti.GeneralLinear.Borel.lowerLeftCoordinate`: the coordinate $`X_{10}` of
  $`O(\operatorname{GL}_2)`.
* {forward}`TauCeti.GeneralLinear.Borel.definingHopfIdeal_toIdeal`: the underlying ideal of
  {forward_lean}`TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal R 2` is generated
  by $`X_{10}`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §§12 and 21.
* R. W. Carter, _Simple Groups of Lie Type_ (1972), §8.2.
-/

public section

namespace TauCeti.GeneralLinear.Borel

universe u

variable (R : Type u) [CommRing R]

/-- The lower-left coordinate of the localized generic $`2 \times 2` matrix. -/
noncomputable def lowerLeftCoordinate : GeneralLinear.coordinateHopfAlgebra R 2 :=
  GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2
    (GeneralLinear.coordinateRingMap R 2 (MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))))

/-- The lower-left coordinate is the image of the corresponding generic matrix variable. -/
theorem lowerLeftCoordinate_def :
    lowerLeftCoordinate R =
      GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2
        (GeneralLinear.coordinateRingMap R 2
          (MvPolynomial.X ((1 : Fin 2), (0 : Fin 2)))) := by
  unfold lowerLeftCoordinate
  rfl

/-- For the weights $`(1, 0)` of {lean}`UpperTriangular.weights 2`, the weight-parabolic relation
set is the singleton containing the lower-left coordinate. -/
theorem weightParabolicRelationSet_weights :
    GeneralLinear.weightParabolicRelationSet R (UpperTriangular.weights 2) =
      {lowerLeftCoordinate R} := by
  ext x
  simp [Fin.exists_fin_two, lowerLeftCoordinate_def]

/-- The underlying ideal of the Hopf ideal {lean}`UpperTriangular.definingHopfIdeal R 2` cutting out
the upper-triangular matrices inside $`\operatorname{GL}_2` is the principal ideal $`(X_{10})`. -/
theorem definingHopfIdeal_toIdeal :
    (UpperTriangular.definingHopfIdeal R 2).toIdeal = Ideal.span {lowerLeftCoordinate R} := by
  rw [UpperTriangular.definingHopfIdeal, GeneralLinear.weightParabolicDefiningHopfIdeal_toIdeal,
    weightParabolicRelationSet_weights]

end TauCeti.GeneralLinear.Borel
