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
# Perfectness of the presentation of $`\mathrm{Fi}_{22}`

The exact carrier {lean}`TauCeti.SporadicName.Fi22.Group`, presented by the transcribed presentation
{name}`TauCeti.Sporadic.fi22Presentation` of the Fischer group $`\mathrm{Fi}_{22}` on its standard
generators $`a` and $`b`, is perfect, already from the first three relations
$`a^2 = b^{13} = (ab)^{11} = 1`, whose exponents are pairwise coprime
({name}`TauCeti.GroupPresentation.isPerfect_of_coprime`): a homomorphism to a commutative group
sends $`a` to an element $`x` with $`x^2 = 1` and $`b` to an element $`y` with $`y^{13} = 1`, and
$`(xy)^{11} = 1` then gives $`x^{11} = y^{-11}`, an element whose order divides both $`2` and $`13`,
so $`x^{11} = y^{11} = 1`; then $`x = 1` and $`y = 1`, because $`11` is prime to $`2` and to $`13`.

The proof does not assume finiteness or simplicity of the presented group, and does not use the
permutation model. It is that of
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.McLaughlin.Perfect")}`TauCeti.Sporadic.isPerfect_group_McL`,
whose presentation has power relations of the same shape.

## Main results

* {forward}`TauCeti.Sporadic.isPerfect_group_Fi22`: the exact carrier attached to the name
  {name}`TauCeti.SporadicName.Fi22` is perfect.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., _ATLAS of Finite Group Representations_,
  version 3, presentation {lit}`F22G1-P1`,
  {url}`https://brauer.maths.qmul.ac.uk/Atlas/v3/pres/F22G1-P1`.
-/

public section

namespace TauCeti.Sporadic

/-- The exact carrier attached to the sporadic name {name}`TauCeti.SporadicName.Fi22`, presented by
the thirteen relators of {name}`fi22Presentation`, is perfect. -/
instance isPerfect_group_Fi22 : Group.IsPerfect SporadicName.Fi22.Group :=
  (congrArg (fun P : GroupPresentation => Group.IsPerfect P.Group)
    SporadicName.presentation_Fi22).mpr <|
    -- The relators `a²`, `b¹³` and `(ab)¹¹` are the first three of the transcribed list.
    fi22Presentation.isPerfect_of_coprime fi22Presentation_generatorCount (a := 2) (b := 13)
      (c := 11) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)

end TauCeti.Sporadic
