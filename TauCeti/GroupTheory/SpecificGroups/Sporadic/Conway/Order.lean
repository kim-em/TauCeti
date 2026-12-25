/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.MinimalVectors
public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.NormEightVectors
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Arf
import scripts.DocRoles

set_option doc.verso true

/-!
# The order of the Conway groups

The isometry group $`\mathrm{Co}_0` of the Leech lattice $`\Lambda` has order

$`8315553613086720000 = 2^{22} \cdot 3^9 \cdot 5^4 \cdot 7^2 \cdot 11 \cdot 13 \cdot 23`,

and its quotient $`\mathrm{Co}_1` by negation has half that order, $`4157776806543360000`. This file
proves both, and the order $`42305421312000` of the stabilizer in $`\mathrm{Co}_1` of an antipodal
pair of minimal vectors, which is classically the second Conway group $`\mathrm{Co}_2`.

The monomial subgroup $`2^{12} : M_{24}`, of order $`1002795171840`, is the stabilizer of the frame
class of $`\Lambda / 2\Lambda`, so the order of $`\mathrm{Co}_0` is $`1002795171840` times the
length of the orbit of that class
({name}`TauCeti.Sporadic.Co0.natCard_eq_mul_ncard_orbit_leechFrameClass`). Because $`\mathrm{Co}_0`
is transitive on the vectors of norm $`8`, the orbit consists of all the classes represented by such
vectors ({name}`TauCeti.Sporadic.Co1.orbit_leechFrameClass`), and there are exactly $`8292375` of
them ({name}`TauCeti.ncard_normClassesModTwo_eight_leechLattice`). Hence

$`|\mathrm{Co}_0| = 1002795171840 \cdot 8292375 = 8315553613086720000`.

The group $`\mathrm{Co}_1` is transitive on the $`98280` antipodal pairs of minimal vectors,
equivalently on the $`98280` classes of type 2 of $`\Lambda / 2\Lambda`, so the stabilizer of a
pair, or of a class of type 2, has order $`4157776806543360000 / 98280 = 42305421312000`.

## Main results

* {forward}`TauCeti.Sporadic.Co1.ncard_orbit_leechFrameClass` and
  {forward}`TauCeti.Sporadic.Co0.index_monomialSubgroup`: the orbit of the frame class has
  $`8292375` elements, so the monomial subgroup has index $`8292375` in $`\mathrm{Co}_0`.
* {forward}`TauCeti.Sporadic.card_Co0`: $`\mathrm{Co}_0` has $`8315553613086720000` elements.
* {forward}`TauCeti.Sporadic.card_Co1`: $`\mathrm{Co}_1` has $`4157776806543360000` elements.
* {forward}`TauCeti.Sporadic.Co1.natCard_stabilizer_antipodalPairs` and
  {forward}`TauCeti.Sporadic.Co1.natCard_stabilizer_of_mem_normClassesModTwo_four`: the stabilizer
  in $`\mathrm{Co}_1` of an antipodal pair of minimal vectors, or of a class of type 2 of
  $`\Lambda / 2\Lambda`, has $`42305421312000` elements.

## References

* J. H. Conway, _A group of order 8,315,553,613,086,720,000_, Bull. London Math. Soc. *1*
  (1969), 79–88.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 10, §3.3
  (Theorems 27 and 28), for the transitivity and the classes of $`\Lambda / 2\Lambda`.
* R. A. Wilson, _The Finite Simple Groups_, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice MulAction

/-- The orbit of the frame class of $`\Lambda / 2\Lambda` under $`\mathrm{Co}_1` has $`8292375`
elements: it consists of all the classes represented by vectors of norm $`8`. -/
theorem Co1.ncard_orbit_leechFrameClass : (orbit Co1 leechFrameClass).ncard = 8292375 := by
  rw [Co1.orbit_leechFrameClass, ncard_normClassesModTwo_eight_leechLattice]

namespace Co0

/-- The monomial subgroup $`2^{12} : M_{24}` has index $`8292375 = 3^6 \cdot 5^3 \cdot 7 \cdot 13`
in $`\mathrm{Co}_0`. -/
theorem index_monomialSubgroup : monomialSubgroup.index = 8292375 :=
  index_monomialSubgroup_eq_ncard_orbit_leechFrameClass.trans Co1.ncard_orbit_leechFrameClass

end Co0

/-- *The order of $`\mathrm{Co}_0`.* The isometry group of the Leech lattice has
$`8315553613086720000 = 2^{22} \cdot 3^9 \cdot 5^4 \cdot 7^2 \cdot 11 \cdot 13 \cdot 23` elements:
the monomial subgroup $`2^{12} : M_{24}`, of order $`1002795171840`, is the stabilizer of the frame
class of $`\Lambda / 2\Lambda`, whose orbit has $`8292375` elements. -/
theorem card_Co0 : Nat.card Co0 = 8315553613086720000 := by
  rw [Co0.natCard_eq_mul_ncard_orbit_leechFrameClass, Co1.ncard_orbit_leechFrameClass]

/-- *The order of $`\mathrm{Co}_1`.* The quotient of the isometry group of the Leech lattice by
negation has
$`4157776806543360000 = 2^{21} \cdot 3^9 \cdot 5^4 \cdot 7^2 \cdot 11 \cdot 13 \cdot 23` elements,
half as many as that group. -/
theorem card_Co1 : Nat.card Co1 = 4157776806543360000 := by
  have h : 2 * Nat.card Co1 = Nat.card Co0 :=
    Isometry.two_mul_natCard_quotient_zpowers_neg leechLattice
  have h' := card_Co0
  omega

namespace Co1

/-- *The stabilizer of a minimal pair in $`\mathrm{Co}_1` has order $`42305421312000`*, which is
$`2^{18} \cdot 3^6 \cdot 5^3 \cdot 7 \cdot 11 \cdot 23`, the order of the second Conway group
$`\mathrm{Co}_2`: the group $`\mathrm{Co}_1` is transitive on the $`98280` antipodal pairs of
minimal vectors of the Leech lattice. -/
theorem natCard_stabilizer_antipodalPairs (p : leechLattice.antipodalPairs 4) :
    Nat.card (stabilizer Co1 p) = 42305421312000 := by
  have h := natCard_eq_mul_natCard_stabilizer_antipodalPairs p
  rw [card_Co1] at h
  omega

/-- *The stabilizer of a class of type 2 of $`\Lambda / 2\Lambda` in $`\mathrm{Co}_1` has order
$`42305421312000`*, the order of the second Conway group $`\mathrm{Co}_2`: the group
$`\mathrm{Co}_1` is transitive on the $`98280` classes of the minimal vectors of the Leech lattice.
-/
theorem natCard_stabilizer_of_mem_normClassesModTwo_four
    {c : QuotSMulTop (2 : ℤ) leechLattice} (hc : c ∈ leechLattice.normClassesModTwo 4) :
    Nat.card (stabilizer Co1 c) = 42305421312000 := by
  have h := (stabilizer Co1 c).index_mul_card
  rw [index_stabilizer_of_mem_normClassesModTwo_four hc, card_Co1] at h
  omega

end Co1

end TauCeti.Sporadic
