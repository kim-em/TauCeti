/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective scheme of a homogeneous ideal of a polynomial ring

Let $`I` be a homogeneous ideal of $`R[X_0, \ldots, X_n]`, graded by total degree, and let
$`A = R[X_0, \ldots, X_n] / I` with the induced grading ({name}`HomogeneousIdeal.quotientGrading`).
This file makes the closed subscheme $`\operatorname{Proj} A` of projective $`n`-space a scheme over
$`\operatorname{Spec} R`, through the coefficient morphism
{name}`AlgebraicGeometry.Proj.toSpecCoeff`, and shows that it is proper over $`R` and covered by the
standard affine charts $`D_+(X_j)`. The charts themselves are computed in
{name}`HomogeneousIdeal.awayEquivDehomogenize`.

## Main results

* the {name}`AlgebraicGeometry.IsProper` instance for the structure morphism
  $`\operatorname{Proj} A \to \operatorname{Spec} R`: $`\operatorname{Proj} A` is proper over $`R`.
* {forward}`HomogeneousIdeal.iSup_basicOpen_eq_top`: the standard charts $`D_+(X_j)` cover
  $`\operatorname{Proj} A`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem II.4.9 and
  Proposition II.2.5.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HomogeneousIdeal

variable {R : Type u} [CommRing R] {n : ℕ}
  (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) R))

/-- The {name}`Proj` of the quotient of $`R[X_0, \ldots, X_n]` by a homogeneous ideal is a scheme
over $`\operatorname{Spec} R` through the coefficient morphism {name}`Proj.toSpecCoeff`. -/
noncomputable instance : (Proj I.quotientGrading).Over (Spec (.of R)) where
  hom := Proj.toSpecCoeff _

/-- The structure morphism of $`\operatorname{Proj} (R[X_0, \ldots, X_n] / I)` as a scheme over
$`\operatorname{Spec} R` is the coefficient morphism {name}`Proj.toSpecCoeff`. -/
theorem over_proj_quotientGrading :
    Proj I.quotientGrading ↘ Spec (.of R) = Proj.toSpecCoeff _ :=
  (rfl)

/-- *{name}`Proj` of a quotient of a polynomial ring by a homogeneous ideal is proper.* -/
instance : IsProper (Proj I.quotientGrading ↘ Spec (.of R)) :=
  inferInstanceAs (IsProper (Proj.toSpecCoeff _))

/-- *The standard charts $`D_+(X_j)` cover $`\operatorname{Proj} (R[X_0, \ldots, X_n] / I)`.* -/
theorem iSup_basicOpen_eq_top :
    ⨆ j, Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X j)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top _ _ I.irrelevant_le_span_range_mk_X

end HomogeneousIdeal
