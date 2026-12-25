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
# Perfectness of the presentation of {name (full := TauCeti.SporadicName.Ru)}`Ru`

The exact carrier {lean}`TauCeti.SporadicName.Ru.Group`, presented by the transcribed presentation
{name}`TauCeti.Sporadic.ruPresentation` of the Rudvalis group on three generators $`u`, $`v` and
$`t`, is perfect. This is read off five of the twelve relators, $`v^2`, $`t^2`, $`(uv)^7`,
$`(u^2v)^3` and $`(uvut)^{13}`: a homomorphism to a commutative group sends $`u`, $`v` and $`t` to
elements $`x`, $`y` and $`z` with $`y^2 = z^2 = 1`, $`x^7y^7 = 1`, $`x^6y^3 = 1` and
$`x^{26}y^{13}z^{13} = 1`. Dividing the second relation by the third gives $`xy^4 = 1`, so $`x = 1`;
then $`y^7 = 1` and $`y^2 = 1` give $`y = 1`; and then $`z^{13} = 1` and $`z^2 = 1` give $`z = 1`.
In the form of {name}`TauCeti.GroupPresentation.isPerfect_of_expSum`: integer combinations of the
exponent-sum vectors $`(0, 2, 0)`, $`(0, 0, 2)`, $`(7, 7, 0)`, $`(6, 3, 0)` and $`(26, 13, 13)` of
these relators give the three unit vectors.

The proof does not assume finiteness or simplicity of the presented group, and does not use the
permutation model.

## Main results

* {forward}`TauCeti.Sporadic.isPerfect_group_Ru`: the exact carrier attached to the name
  {name (full := TauCeti.SporadicName.Ru)}`Ru` is perfect.

## References

* J. D. Bradley, R. T. Curtis, and M. Aslam Malik, _Symmetric generation of the Rudvalis group_,
  Journal of the London Mathematical Society *82* (2010), 643--662,
  {url}`https://doi.org/10.1112/jlms/jdq039`, for the presentation.
* L. H. Soicher, [tcenum](https://github.com/lhsoicher/tcenum), presentation file
  [presentations/Ru](https://github.com/lhsoicher/tcenum/blob/fb9dd89130fca8ad7dc4a92537c96ce7b30b62f1/presentations/Ru),
  commit [fb9dd89130fca8ad7dc4a92537c96ce7b30b62f1][tcenum-fb9dd89],
  {url}`https://github.com/lhsoicher/tcenum/blob/fb9dd89130fca8ad7dc4a92537c96ce7b30b62f1/presentations/Ru`.

[tcenum-fb9dd89]: https://github.com/lhsoicher/tcenum/tree/fb9dd89130fca8ad7dc4a92537c96ce7b30b62f1
-/

public section

namespace TauCeti.Sporadic

/-- The exact carrier attached to the sporadic name {name (full := TauCeti.SporadicName.Ru)}`Ru`,
presented by the twelve relators of {name}`ruPresentation`, is perfect. -/
instance isPerfect_group_Ru : Group.IsPerfect SporadicName.Ru.Group := by
  refine (congrArg (fun P : GroupPresentation => Group.IsPerfect P.Group)
    SporadicName.presentation_Ru).mpr (ruPresentation.isPerfect_of_expSum ?_)
  have h3 (i : Fin ruPresentation.generatorCount) : i.val < 3 :=
    i.isLt.trans_eq ruPresentation_generatorCount
  /- Row `i` holds the coefficients that combine the relators into the unit vector of the
  generator of index `i`, in the order `u`, `v`, `t`. The relators are numbered from zero: `0` is
  `v²`, `1` is `t²`, `3` is `(uv)⁷`, `4` is `(u²v)³` and `8` is `(uvut)¹³`, with exponent-sum
  vectors `2v`, `2t`, `7u + 7v`, `6u + 3v` and `26u + 13v + 13t`. -/
  let coefficients : List (List ℤ) :=
    [[-2, 0, 0, 1, -1],
     [11, 0, 0, -6, 7],
     [-91, -6, 0, 52, -65, 0, 0, 0, 1]]
  refine fun i ↦ ⟨coefficients.getD i [], fun j ↦ ?_⟩
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  have hi' := h3 ⟨i, hi⟩
  have hj' := h3 ⟨j, hj⟩
  interval_cases i <;> interval_cases j <;> simp [coefficients, ruPresentation_transcribed]

end TauCeti.Sporadic
