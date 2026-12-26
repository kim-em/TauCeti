/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FinThree.Basic
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A Frobenius group: $`S_3` with complement a point stabilizer

$`S_3` is the smallest Frobenius group. It decomposes as $`A_3 \rtimes \langle(a+1 a+2)\rangle`,
with complement the point stabilizer of $`a` -- of order two -- and kernel the alternating subgroup,
of order three; the complement acts on the kernel without nonidentity fixed points because a
transposition inverts each of the two three-cycles, and a three-cycle is not its own inverse.

That makes $`S_3` a place to run the character-theoretic construction of
{module}`TauCeti.RepresentationTheory.FrobeniusGroup.Basic` against a group whose normal complement
is already known. The Frobenius kernel is built as the common kernel of representations affording
the extended irreducible characters of the two-element subgroup $`\langle(a+1 a+2)\rangle`, with no
reference to $`A_3` anywhere in the construction, and it comes out equal to $`A_3`
({forward}`TauCeti.frobeniusKernelSubgroup_stabilizer_perm_fin_three`).

The group theory this consumes -- the complementarity, the fixed-point freeness, and the
trivial-intersection property {name}`TauCeti.isTISubgroup_stabilizer_perm_fin_three` they yield --
is settled over the six permutations in {module}`TauCeti.GroupTheory.Perm.FinThree.Basic`, as the
rest of the description of the two subgroups of $`S_3` is. All this file adds is the passage through
the character theory.

## Main statements

* {forward}`TauCeti.frobeniusKernelSubgroup_stabilizer_perm_fin_three`: *the Frobenius kernel of a
  point stabilizer of $`S_3` is $`A_3`*, of order three by
  {forward}`TauCeti.card_frobeniusKernelSubgroup_stabilizer_perm_fin_three`.
-/

public section

namespace TauCeti

/-- *The Frobenius kernel of a point stabilizer of $`S_3` is the alternating group $`A_3`.* The
kernel that the exceptional-character correspondence constructs -- as the common kernel of
representations affording the extended irreducible characters of the two-element subgroup
$`\langle(a+1 a+2)\rangle`, with no reference to $`A_3` at all -- is the alternating subgroup that
the semidirect decomposition $`S_3 = A_3 \rtimes \langle(a+1 a+2)\rangle` supplies directly. -/
@[simp]
theorem frobeniusKernelSubgroup_stabilizer_perm_fin_three (a : Fin 3) :
    frobeniusKernelSubgroup (isTISubgroup_stabilizer_perm_fin_three a)
      = alternatingGroup (Fin 3) :=
  frobeniusKernelSubgroup_eq_of_isComplement' _
    (isComplement'_alternatingGroup_stabilizer_perm_fin_three a)

/-- *The Frobenius kernel of a point stabilizer of $`S_3` has order three.* -/
theorem card_frobeniusKernelSubgroup_stabilizer_perm_fin_three (a : Fin 3) :
    Nat.card (frobeniusKernelSubgroup (isTISubgroup_stabilizer_perm_fin_three a)) = 3 := by
  rw [frobeniusKernelSubgroup_stabilizer_perm_fin_three, card_alternatingGroup_fin_three]

end TauCeti
