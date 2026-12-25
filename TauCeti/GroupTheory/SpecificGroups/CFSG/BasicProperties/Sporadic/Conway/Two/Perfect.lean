/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Presentation.Perfect
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Perfectness of the presentation of $`\mathrm{Co}_2`

The exact carrier {lean}`TauCeti.SporadicName.Co2.Group`, presented by the transcribed presentation
{name}`TauCeti.Sporadic.co2Presentation` of the second Conway group on its standard generators $`a`
and $`b`, is perfect, already from the first three relations $`a^2 = b^5 = (ab^2)^9 = 1`. A
homomorphism to a commutative group sends $`a` to an element $`x` with $`x^2 = 1` and $`b` to an
element $`y` with $`y^5 = 1`, and the third relation gives $`x^9 y^{18} = x y^3 = 1`; then
$`y^6 = x^{-2} = 1`, so $`y = 1` and $`x = 1`. In the form of
{name}`TauCeti.GroupPresentation.isPerfect_of_expSum_two`: integer combinations of the exponent-sum
vectors $`(2, 0)`, $`(0, 5)` and $`(9, 18)` of the three relators give $`(1, 0)` and $`(0, 1)`.

The proof does not assume finiteness or simplicity of the presented group, and does not use the
permutation model.

## Main results

* {forward}`TauCeti.Sporadic.isPerfect_group_Co2`: the exact carrier attached to the name
  {name}`TauCeti.SporadicName.Co2` is perfect.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., _ATLAS of Finite Group Representations_,
  version 3, presentation Co2G1-P1, contributed by John Bray,
  {url}`https://brauer.maths.qmul.ac.uk/Atlas/v3/pres/Co2G1-P1`, for the presentation; its
  demonstration of correctness notes that the first three relations force perfectness.
-/

public section

namespace TauCeti.Sporadic

/-- The exact carrier attached to the sporadic name {name}`TauCeti.SporadicName.Co2`, presented by
the ten relators of {name}`co2Presentation`, is perfect. -/
instance isPerfect_group_Co2 : Group.IsPerfect SporadicName.Co2.Group :=
  (congrArg (fun P : GroupPresentation => Group.IsPerfect P.Group)
    SporadicName.presentation_Co2).mpr <|
    -- The first three relators have exponent sums (2, 0), (0, 5) and (9, 18).
    co2Presentation.isPerfect_of_expSum_two co2Presentation_generatorCount [-22, -18, 5]
      [-9, -7, 2] (by simp) (by simp) (by simp) (by simp)

end TauCeti.Sporadic
