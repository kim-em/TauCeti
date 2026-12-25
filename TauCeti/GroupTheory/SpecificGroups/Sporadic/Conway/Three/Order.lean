/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Three.Orbits
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Three.Presentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The order of the third Conway permutation model

The degree-276 ATLAS permutation model {name}`TauCeti.Sporadic.Co3` has order
$`495766656000 = 2^{10} \cdot 3^7 \cdot 5^3 \cdot 7 \cdot 11 \cdot 23`. Along the base
$`0, 1, 2, 3, 4, 5` its stabilizer chain has basic-orbit lengths $`276, 275, 162, 56, 45, 16` and
trivial six-point stabilizer, as proved in
{module}`TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Three.Orbits`. The order theorem here
concerns this concrete permutation model rather than the group defined by a finite presentation.
Through the surjection
{name (full := TauCeti.Sporadic.exists_surjective_Co3)}`exists_surjective_Co3`, the presented third
Conway group has at least $`495766656000` elements whenever it is finite
({forward}`TauCeti.Sporadic.le_natCard_group_Co3`).

## Main declarations

* {forward}`TauCeti.Sporadic.card_Co3`: the permutation model
  {forward_lean (ns := TauCeti.Sporadic)}`Co3` has order $`495766656000`.
* {forward}`TauCeti.Sporadic.le_natCard_group_Co3`: the presented group, when finite, has at least
  $`495766656000` elements.

## References

* R. A. Wilson, R. A. Parker, J. N. Bray et al., _ATLAS of Finite Group Representations_,
  version 3, representation Co3G1-p276B0,
  {url}`https://brauer.maths.qmul.ac.uk/Atlas/v3/permrep/Co3G1-p276B0`.
* Á. Seress, _Permutation Group Algorithms_, Cambridge Tracts in Mathematics 152,
  Cambridge University Press, 2003, §4.1.
-/

public section

namespace TauCeti.Sporadic

/-- The degree-276 ATLAS permutation model of the third Conway group has order
$`495766656000 = 276 \cdot 275 \cdot 162 \cdot 56 \cdot 45 \cdot 16`. -/
theorem card_Co3 : Nat.card Co3 = 495766656000 := by
  rw [Co3.card_eq_12295800_mul_card_stabilizerChain, Co3.card_stabilizerChain_three]

/-- When finite, the group presented by {lean}`SporadicName.Co3.presentation` has at least
$`495766656000` elements. The positivity hypothesis excludes infinite groups, for which
{name}`Nat.card` takes the junk value $`0`. -/
theorem le_natCard_group_Co3 (h : 0 < Nat.card SporadicName.Co3.Group) :
    495766656000 ≤ Nat.card SporadicName.Co3.Group := by
  have := Nat.finite_of_card_ne_zero h.ne'
  obtain ⟨f, hf⟩ := exists_surjective_Co3
  exact card_Co3 ▸ Nat.card_le_card_of_surjective f hf

end TauCeti.Sporadic
