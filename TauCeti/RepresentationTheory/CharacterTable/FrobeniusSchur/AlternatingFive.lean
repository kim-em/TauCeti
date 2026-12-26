/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.Dixon.Cyclotomic.AlternatingFive.Basic
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.TotallyOrthogonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The alternating group $`A_5` is totally orthogonal

Every irreducible complex representation of $`A_5` is orthogonal: its Frobenius--Schur indicator is
$`1`. By {name}`TauCeti.card_squareRoot_one_eq_sum_characterDegree_iff`, this follows from the
equality

$`\#\{g : g^2 = 1\} = \sum_{\chi} \chi(1)`.

The left side is $`16`, consisting of the identity and the fifteen double transpositions. The right
side is $`1 + 3 + 3 + 4 + 5 = 16`, read from the certified exact cyclotomic character table in
{module}`TauCeti.RepresentationTheory.CharacterTable.Dixon.Cyclotomic.AlternatingFive.Basic`.

## Main statements

* {forward}`TauCeti.card_squareRoot_one_alternatingGroupFive`: $`A_5` has sixteen elements whose
  square is one.
* {forward}`TauCeti.sum_characterDegree_alternatingGroupFive`: its irreducible character degrees sum
  to sixteen.
* {forward}`TauCeti.frobeniusSchurIndicatorRow_alternatingGroupFive_eq_one`: every character-table
  row has Frobenius--Schur indicator $`1`.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, GTM 42 (1977), §5.8 and §13.2.
-/

public section

namespace TauCeti

/-- $`A_5` has sixteen solutions of $`g^2 = 1`: the identity and the fifteen double
transpositions. -/
theorem card_squareRoot_one_alternatingGroupFive :
    Nat.card {g : alternatingGroup (Fin 5) // g * g = 1} = 16 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- The character degrees of $`A_5` sum to $`16`. -/
@[simp]
theorem sum_characterDegree_alternatingGroupFive :
    ∑ i, characterDegree ℂ (G := alternatingGroup (Fin 5)) i = 16 := by
  rw [isCyclotomicCharacterTableSpec_alternatingGroupFive.sum_characterDegree_eq_sum_degree]
  simp only [alternatingGroupFiveCandidateCharacterDegrees_apply]
  decide

/-- *$`A_5` is totally orthogonal*: every row of its character table has Frobenius--Schur
indicator $`1`. -/
@[simp]
theorem frobeniusSchurIndicatorRow_alternatingGroupFive_eq_one
    (i : Fin (Nat.card (ConjClasses (alternatingGroup (Fin 5))))) :
    frobeniusSchurIndicatorRow ℂ i = 1 :=
  (card_squareRoot_one_eq_sum_characterDegree_iff ℂ (alternatingGroup (Fin 5))).mp
    (by rw [card_squareRoot_one_alternatingGroupFive,
      sum_characterDegree_alternatingGroupFive]) i

end TauCeti
