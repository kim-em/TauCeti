/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.AlmostConjugate.Regular
import scripts.DocRoles

set_option doc.verso true

/-!
# A Gassmann pair in $`S_{16}`

The groups $`C_4 \times C_4` = {lean}`Multiplicative (ZMod 4) × Multiplicative (ZMod 4)` and
$`Q_8 \times C_2` = {lean}`QuaternionGroup 2 × Multiplicative (ZMod 2)` both have one element of
order $`1`, three of order $`2` and twelve of order $`4`. Their regular actions have the full cycle
types $`1^{16}`, $`2^8` and $`4^4`, with multiplicities $`1`, $`3` and $`12`. (Mathlib's
{name}`Equiv.Perm.cycleType` omits the fixed points, so it records these as the empty multiset,
$`2^8` and $`4^4`.) The first group is commutative and the second is not, so by
{name}`Equiv.almostConjugate_range_permutationRepresentation` and
{name}`Equiv.not_exists_map_conj_range_permutationRepresentation_eq` their regular images are two
non-conjugate almost-conjugate subgroups of {lean}`Equiv.Perm (Fin 16)`.

## Main statements

* {forward}`TauCeti.natCard_orderOf_zmod_four_prod_eq_quaternionGroup_prod`: $`C_4 \times C_4` and
  $`Q_8 \times C_2` have the same number of elements of each order.
* {forward}`TauCeti.exists_S16_gassmann_pair`: {lean}`Equiv.Perm (Fin 16)` has two almost-conjugate
  subgroups of order $`16` that are not conjugate.

## References

* F. Gassmann, _Bemerkungen zur vorstehenden Arbeit von Hurwitz_, Math. Z. *25* (1926), 665–675.
* R. Perlis, _On the equation $`\zeta_K(s) = \zeta_K'(s)`_, J. Number Theory *9* (1977), 342–360.
-/

public section

namespace TauCeti

/-- *$`C_4 \times C_4` and $`Q_8 \times C_2` have the same order statistics*: for every {lean}`n`,
they have equally many elements of order {lean}`n`. Both have one element of order $`1`, three of
order $`2` and twelve of order $`4`. -/
theorem natCard_orderOf_zmod_four_prod_eq_quaternionGroup_prod (n : ℕ) :
    Nat.card {a : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) // orderOf a = n} =
      Nat.card {b : QuaternionGroup 2 × Multiplicative (ZMod 2) // orderOf b = n} := by
  -- In a group of exponent dividing four the order of an element is read off from whether it and
  -- its square are trivial, so the two order counts become a finite computation.
  have key (M : Type) [Group M] [Fintype M] [DecidableEq M] (h : ∀ a : M, a ^ 4 = 1) :
      Nat.card {a : M // orderOf a = n} = Multiset.count n ((Finset.univ : Finset M).val.map
        fun a ↦ if a = 1 then 1 else if a ^ 2 = 1 then 2 else 4) := by
    have hord (a : M) : orderOf a = if a = 1 then 1 else if a ^ 2 = 1 then 2 else 4 := by
      split_ifs with h1 h2
      · rw [h1, orderOf_one]
      · exact orderOf_eq_prime h2 h1
      · simpa using orderOf_eq_prime_pow (p := 2) (n := 1) h2 (h a)
    rw [Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [hord, eq_comm (a := n), ← Finset.filter_val, Finset.card_val]
  rw [key _ (by decide), key _ (by decide)]
  congr 1
  decide

/-- *A Gassmann pair in $`S_{16}`.* The symmetric group on sixteen letters has two subgroups of
order $`16` that are almost conjugate but not conjugate: the regular representations of
$`C_4 \times C_4` and of $`Q_8 \times C_2`. -/
theorem exists_S16_gassmann_pair :
    ∃ H K : Subgroup (Equiv.Perm (Fin 16)), Nat.card H = 16 ∧ Nat.card K = 16 ∧
      H.AlmostConjugate K ∧ ¬ ∃ σ : Equiv.Perm (Fin 16), H.map (MulAut.conj σ) = K := by
  let e : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃ Fin 16 :=
    Fintype.equivFinOfCardEq (by decide)
  let f : QuaternionGroup 2 × Multiplicative (ZMod 2) ≃ Fin 16 :=
    Fintype.equivFinOfCardEq (by decide)
  refine ⟨_, _, ?_, ?_, e.almostConjugate_range_permutationRepresentation f
      natCard_orderOf_zmod_four_prod_eq_quaternionGroup_prod,
    e.not_exists_map_conj_range_permutationRepresentation_eq f ?_⟩
  · rw [e.natCard_range_permutationRepresentation, Nat.card_eq_fintype_card]
    decide
  · rw [f.natCard_range_permutationRepresentation, Nat.card_eq_fintype_card]
    decide
  · rw [isMulCommutative_iff]
    decide

end TauCeti
