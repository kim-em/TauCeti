/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Quotient.Cohomology
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Non-vanishing central extension class of $`\operatorname{SL}(2, R)`

Through {name}`Subgroup.exists_complement_iff_cohomologyClass_eq_zero` and
{name}`Matrix.SpecialLinearGroup.not_exists_isComplement'_center`, over any commutative ring $`R`
with $`(2 : R) \ne 0`, the central quotient extension
$`1 \to Z(\operatorname{SL}_2(R)) \to \operatorname{SL}_2(R) \to \operatorname{PSL}_2(R) \to 1` has
nonzero class in
$`H^2(\operatorname{SL}_2(R) / Z(\operatorname{SL}_2(R)), Z(\operatorname{SL}_2(R)))` (in particular
for $`\operatorname{SL}(2, \operatorname{ZMod}(3))`).

This is separated from {module}`TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic` so the
elementary matrix-group API of $`\operatorname{SL}_2(R)` does not pull in group cohomology.

## Main results

* {forward}`Matrix.SpecialLinearGroup.cohomologyClass_center_ne_zero`: over any commutative ring
  $`R` with an instance {name}`NeZero` of $`(2 : R)`, the central quotient extension of
  $`\operatorname{SL}(2, R)` has nonzero class in $`H^2`.
-/

public section

open scoped IsMulCommutative MatrixGroups

namespace Matrix.SpecialLinearGroup

attribute [local instance] Subgroup.quotientConjugationAction

/-- Over any commutative ring {lean}`R` with $`(2 : R) \ne 0`, the central quotient extension
$`1 \to Z(\operatorname{SL}_2(R)) \to \operatorname{SL}_2(R) \to \operatorname{PSL}_2(R) \to 1` has
nonzero cohomology class in $`H^2`. -/
theorem cohomologyClass_center_ne_zero {R : Type} [CommRing R] [NeZero (2 : R)]
    (σ : (Subgroup.center SL(2, R)).quotientExtension.Section) (hσ : σ 1 = 1) :
    (TauCeti.GroupExtension.factorSet σ hσ
      (Subgroup.center SL(2, R)).quotientExtension_inducesAction).cohomologyClass ≠ 0 :=
  mt ((Subgroup.center SL(2, R)).exists_complement_iff_cohomologyClass_eq_zero σ hσ).mpr
    not_exists_isComplement'_center

end Matrix.SpecialLinearGroup
