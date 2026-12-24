/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.Perm.FixedBy
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: coset permutation characters of the order-two subgroups of $`S_3`

In the symmetric group {forward_lean}`S₃ = Equiv.Perm (Fin 3)`, the order-two subgroups
$`H_1 = \langle(0 1)\rangle` and $`H_2 = \langle(1 2)\rangle` are conjugate: conjugation by $`(0 2)`
carries {forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.H₁)}`H₁` onto
{forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.H₂)}`H₂`. Hence they are almost
conjugate, and their coset permutation characters agree.

Here $`G / H` is the set of left cosets $`xH`, on which $`G` acts by left multiplication, and the
coset permutation character of $`H` is $`g \mapsto \#(G / H)^g`, the number of cosets fixed by $`g`.
This is the convention of
{name (scope := "TauCeti.GroupTheory.AlmostConjugate")}`TauCeti.Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq`.
The group element $`g` fixes the coset $`xH` exactly when $`x^{-1} g x \in H`. As
{forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.H₁)}`H₁` is the stabilizer of $`2`
and {forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.H₂)}`H₂` the stabilizer of
$`0`, each coset space is {lean}`Fin 3` with its natural action of $`S_3`. The coset permutation
characters are therefore $`3, 1, 0` on the identity, the transpositions and the three-cycles. Over
any field $`k` these are the values of the character of the permutation representation
$`k[S_3 / H_i]`
({forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.char_ofMulAction_quotient_H₁)}`char_ofMulAction_quotient_H₁`,
{forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.char_ofMulAction_quotient_H₂)}`char_ofMulAction_quotient_H₂`).

Equal characters do not see the convention, but the fixed cosets themselves do. The transposition
$`(0 1)` fixes exactly the identity coset among the cosets of
{forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.H₁)}`H₁`
({forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.fixedBy_swap_zero_one_quotient_H₁)}`fixedBy_swap_zero_one_quotient_H₁`),
while among the cosets of {forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.H₂)}`H₂`
it fixes only $`(0 2)H_2` and not the identity coset
({forward (full := TauCeti.Examples.AlmostConjugateSymmetricThree.fixedBy_swap_zero_one_quotient_H₂)}`fixedBy_swap_zero_one_quotient_H₂`).

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, Springer GTM 42 (1977), §2.3, Exercise
  2.6 (the character of a permutation representation is the number of fixed points).
-/

public section

namespace TauCeti.Examples.AlmostConjugateSymmetricThree

open Equiv MulAction
open scoped Pointwise

/-- The order-two subgroup $`\langle(0 1)\rangle` of $`S_3`. -/
abbrev H₁ : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1)

/-- The order-two subgroup $`\langle(1 2)\rangle` of $`S_3`. -/
abbrev H₂ : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 1 2)

/-- Conjugation by the transposition $`(0 2)` carries $`\langle(0 1)\rangle` onto
$`\langle(1 2)\rangle`. -/
theorem conj_smul_H₁ : MulAut.conj (swap 0 2 : Perm (Fin 3)) • H₁ = H₂ := by
  rw [Subgroup.pointwise_smul_def]
  exact (MonoidHom.map_zpowers _ _).trans (congrArg Subgroup.zpowers (by decide))

/-- The two order-two subgroups $`\langle(0 1)\rangle` and $`\langle(1 2)\rangle` of $`S_3` are
almost conjugate. -/
theorem almostConjugate_H₁_H₂ : H₁.AlmostConjugate H₂ :=
  conj_smul_H₁ ▸ Subgroup.almostConjugate_conj_smul _ H₁

/-- $`\langle(0 1)\rangle` is the stabilizer of $`2`. -/
theorem stabilizer_two : stabilizer (Perm (Fin 3)) (2 : Fin 3) = H₁ := by
  simpa using stabilizer_perm_fin_three_eq_zpowers 2

/-- $`\langle(1 2)\rangle` is the stabilizer of $`0`. -/
theorem stabilizer_zero : stabilizer (Perm (Fin 3)) (0 : Fin 3) = H₂ := by
  simpa using stabilizer_perm_fin_three_eq_zpowers 0

/-- *The coset permutation character of $`\langle(0 1)\rangle`* is the permutation character of
$`S_3` on {lean}`Fin 3`: the coset $`xH_1` corresponds to the point $`x \cdot 2`. -/
theorem natCard_fixedBy_quotient_H₁ (g : Perm (Fin 3)) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) g) = Nat.card (fixedBy (Fin 3) g) :=
  stabilizer_two ▸ natCard_fixedBy_quotient_stabilizer (Perm (Fin 3)) 2 g

/-- *The coset permutation character of $`\langle(1 2)\rangle`* is the permutation character of
$`S_3` on {lean}`Fin 3`: the coset $`xH_2` corresponds to the point $`x \cdot 0`. -/
theorem natCard_fixedBy_quotient_H₂ (g : Perm (Fin 3)) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) g) = Nat.card (fixedBy (Fin 3) g) :=
  stabilizer_zero ▸ natCard_fixedBy_quotient_stabilizer (Perm (Fin 3)) 0 g

/-- The identity fixes the three points of {lean}`Fin 3`. -/
theorem natCard_fixedBy_fin_three_one : Nat.card (fixedBy (Fin 3) (1 : Perm (Fin 3))) = 3 := by
  rw [Perm.natCard_fixedBy, Perm.supportFinset_one, Finset.card_empty, Fintype.card_fin]

/-- A transposition of {lean}`Fin 3` fixes one point. -/
theorem natCard_fixedBy_fin_three_of_isSwap {g : Perm (Fin 3)} (hg : g.IsSwap) :
    Nat.card (fixedBy (Fin 3) g) = 1 := by
  rw [hg.natCard_fixedBy, Fintype.card_fin]

/-- A three-cycle of {lean}`Fin 3` fixes no point. -/
theorem natCard_fixedBy_fin_three_of_isThreeCycle {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy (Fin 3) g) = 0 := by
  rw [hg.natCard_fixedBy, Fintype.card_fin]

-- The coset permutation characters of `⟨(0 1)⟩` and `⟨(1 2)⟩` are `3` at the identity.
example : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) (1 : Perm (Fin 3))) = 3 := by
  rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_fin_three_one]

example : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) (1 : Perm (Fin 3))) = 3 := by
  rw [natCard_fixedBy_quotient_H₂, natCard_fixedBy_fin_three_one]

-- They are `1` at every transposition, including the generators `(0 1)` and `(1 2)` themselves.
example {g : Perm (Fin 3)} (hg : g.IsSwap) : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) g) = 1 := by
  rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_fin_three_of_isSwap hg]

example {g : Perm (Fin 3)} (hg : g.IsSwap) : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) g) = 1 := by
  rw [natCard_fixedBy_quotient_H₂, natCard_fixedBy_fin_three_of_isSwap hg]

-- They are `0` at every three-cycle.
example {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) g) = 0 := by
  rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_fin_three_of_isThreeCycle hg]

example {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) g) = 0 := by
  rw [natCard_fixedBy_quotient_H₂, natCard_fixedBy_fin_three_of_isThreeCycle hg]

-- Equal coset permutation characters recover the almost-conjugacy of `⟨(0 1)⟩` and `⟨(1 2)⟩`.
example : H₁.AlmostConjugate H₂ :=
  Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.2 fun g ↦ by
    rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_quotient_H₂]

/-! ### The permutation representations $`k[S_3 / H_i]` -/

section Character

variable (k : Type*) [Field k]

/-- *The character of the permutation representation $`k[S_3 / \langle(0 1)\rangle]`* at {lean}`g`
is the number of points of {lean}`Fin 3` fixed by {lean}`g`. -/
theorem char_ofMulAction_quotient_H₁ (g : Perm (Fin 3)) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character g =
      Nat.card (fixedBy (Fin 3) g) := by
  rw [char_ofMulAction, ← natCard_fixedBy_quotient_H₁,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_fixedBy.symm)]

/-- *The character of the permutation representation $`k[S_3 / \langle(1 2)\rangle]`* at {lean}`g`
is the number of points of {lean}`Fin 3` fixed by {lean}`g`. -/
theorem char_ofMulAction_quotient_H₂ (g : Perm (Fin 3)) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₂)).character g =
      Nat.card (fixedBy (Fin 3) g) := by
  rw [char_ofMulAction, ← natCard_fixedBy_quotient_H₂,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_fixedBy.symm)]

-- The character of `k[S₃ ⧸ ⟨(0 1)⟩]` is `3, 1, 0` on the identity, transpositions, three-cycles.
example : (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character 1 = 3 := by
  rw [char_ofMulAction_quotient_H₁, natCard_fixedBy_fin_three_one, Nat.cast_ofNat]

example {g : Perm (Fin 3)} (hg : g.IsSwap) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character g = 1 := by
  rw [char_ofMulAction_quotient_H₁, natCard_fixedBy_fin_three_of_isSwap hg, Nat.cast_one]

example {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character g = 0 := by
  rw [char_ofMulAction_quotient_H₁, natCard_fixedBy_fin_three_of_isThreeCycle hg, Nat.cast_zero]

end Character

/-! ### The left action on cosets -/

/-- For a transposition {lean}`τ` of $`S_3`, the cosets of $`\langle\tau\rangle` fixed by {lean}`g`
are exactly the coset $`y\langle\tau\rangle` when $`x^{-1} g x \in \{1, \tau\}` holds exactly for
the $`x` with $`x^{-1} y \in \{1, \tau\}`. Both conditions are decidable statements about $`S_3`, so
instances are checked by enumeration. -/
private theorem fixedBy_quotient_zpowers_eq_singleton {τ : Perm (Fin 3)} (hτ : τ.IsSwap)
    (g y : Perm (Fin 3))
    (h : ∀ x : Perm (Fin 3),
      (x⁻¹ * g * x = 1 ∨ x⁻¹ * g * x = τ) ↔ (x⁻¹ * y = 1 ∨ x⁻¹ * y = τ)) :
    fixedBy (Perm (Fin 3) ⧸ Subgroup.zpowers τ) g = {(y : Perm (Fin 3) ⧸ Subgroup.zpowers τ)} := by
  ext q
  induction q using QuotientGroup.induction_on with | H x => ?_
  rw [mem_fixedBy, smul_quotientGroup_mk_eq_self_iff, Set.mem_singleton_iff, QuotientGroup.eq,
    Subgroup.mem_zpowers_iff_of_orderOf_eq_two hτ.orderOf,
    Subgroup.mem_zpowers_iff_of_orderOf_eq_two hτ.orderOf]
  exact h x

/-- Among the cosets of $`\langle(0 1)\rangle`, the transposition $`(0 1)` fixes exactly the
identity coset. -/
theorem fixedBy_swap_zero_one_quotient_H₁ :
    fixedBy (Perm (Fin 3) ⧸ H₁) (swap 0 1 : Perm (Fin 3)) =
      {((1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H₁)} :=
  fixedBy_quotient_zpowers_eq_singleton (Perm.swap_isSwap_iff.2 (by decide)) _ _ (by decide)

/-- Among the cosets of $`\langle(1 2)\rangle`, the transposition $`(0 1)` fixes exactly the coset
$`(0 2)\langle(1 2)\rangle`, and not the identity coset: the action is by left multiplication, under
which $`g` fixes $`x\langle(1 2)\rangle` exactly when $`x^{-1} g x \in \langle(1 2)\rangle`. -/
theorem fixedBy_swap_zero_one_quotient_H₂ :
    fixedBy (Perm (Fin 3) ⧸ H₂) (swap 0 1 : Perm (Fin 3)) =
      {((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H₂)} :=
  fixedBy_quotient_zpowers_eq_singleton (Perm.swap_isSwap_iff.2 (by decide)) _ _ (by decide)

end TauCeti.Examples.AlmostConjugateSymmetricThree
