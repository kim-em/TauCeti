/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple
import scripts.DocRoles

set_option doc.verso true

/-!
# Representations of the free group of rank two in $`S_3`

There are $`36` homomorphisms $`F_2 \to S_3` and $`11` conjugacy classes of them. Through
{name}`TauCeti.FreeGroup.conjugacyClassEquivTuple` the classes are the pairs of permutations up to
simultaneous conjugation, and Burnside's lemma counts them: a permutation with centralizer $`C`
fixes $`|C|^2` pairs, so the sum over $`S_3` of the fixed points is
$`36 + 3 \cdot 4 + 2 \cdot 9 = 66`, and there are $`66 / 6 = 11` orbits.

For the thrice-punctured sphere, whose fundamental group is $`F_2`, this is the set of $`11` classes
on which the mapping class group acts, lifted to the $`36` points of the representation variety.

## Main results

* {forward}`TauCeti.FreeGroup.card_monoidHom_freeGroup_fin_two_perm_fin_three`:
  $`|\operatorname{Hom}(F_2, S_3)| = 36`.
* {forward}`TauCeti.FreeGroup.card_conjugacyClass_freeGroup_fin_two_perm_fin_three`:
  $`|\operatorname{Rep}(F_2, S_3)| = 11`.
-/

public section

namespace TauCeti.FreeGroup

/-- There are $`36` homomorphisms from the free group of rank two to $`S_3`: one for each pair of
permutations. -/
theorem card_monoidHom_freeGroup_fin_two_perm_fin_three :
    Nat.card (_root_.FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)) = 36 := by
  simp [_root_.FreeGroup.natCard_monoidHom, Fintype.card_perm, Nat.factorial]

/-- *Burnside's count* for pairs in $`S_3`: the numbers of pairs fixed by simultaneous
conjugation by the elements of $`S_3` sum to $`66`. -/
private theorem sum_card_fixedBy_pair_perm_fin_three :
    ∑ k : ConjAct (Equiv.Perm (Fin 3)),
      Fintype.card (MulAction.fixedBy (Fin 2 → Equiv.Perm (Fin 3)) k) = 66 := by
  decide

/-- There are $`11` conjugacy classes of homomorphisms from the free group of rank two to $`S_3`. -/
theorem card_conjugacyClass_freeGroup_fin_two_perm_fin_three :
    Nat.card (MonoidHom.ConjugacyClass (_root_.FreeGroup (Fin 2)) (Equiv.Perm (Fin 3))) = 11 := by
  classical
  rw [Nat.card_congr (conjugacyClassEquivTuple (Fin 2) (Equiv.Perm (Fin 3)))]
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (ConjAct (Equiv.Perm (Fin 3))) (Fin 2 → Equiv.Perm (Fin 3))
  rw [sum_card_fixedBy_pair_perm_fin_three] at h
  -- Burnside's lemma counts `Quotient (orbitRel _ _)`, which `orbitRel.Quotient` abbreviates.
  unfold MulAction.orbitRel.Quotient
  simp [ConjAct.card, Fintype.card_perm, Nat.factorial] at h ⊢
  omega

end TauCeti.FreeGroup
