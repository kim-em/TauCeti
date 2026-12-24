/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Brauer.Generator
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brauer diagrams on at most two strands

On few strands the Brauer diagrams can be listed. This file lists them, and reads off the
multiplication table that the loop-weighted stacking of
{module}`TauCeti.Combinatorics.Brauer.Compose` and {module}`TauCeti.Combinatorics.Brauer.LoopCount`
gives them.

What decides the list is the count {name}`TauCeti.card_brauerDiagram`: there are $`(2k - 1)!!`
Brauer diagrams on $`k` strands. On $`k \le 1` strands that count is $`1`, so the identity diagram
is the only diagram ({forward}`TauCeti.BrauerDiagram.eq_permToBrauer_one_of_le_one`). On two strands
it is $`3`, and the three diagrams

$`1` (two through strands), $`s` (the crossing), and $`e` (the cap on the bottom together with the
cup on the top),

are pairwise distinct, hence all of them
({forward}`TauCeti.BrauerDiagram.univ_two` and
{forward}`TauCeti.BrauerDiagram.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup`).

Their nine products are then Brauer's relations for $`B_2(\delta)`. On the diagram basis $`1` is a
two-sided identity, $`s` composed with itself is $`1`, and $`e` absorbs every diagram from either
side ({forward}`TauCeti.composeDiagram_capCup_left_two` and
{forward}`TauCeti.composeDiagram_capCup_right_two`). The loop-weighted multiplication
$`D_1 \cdot D_2 = \delta^{\operatorname{middleLoopCount}(D_1, D_2)} \cdot \operatorname{composeDiagram}(D_1, D_2)`
of $`B_2(\delta)` differs from that stacking for the product of $`e` with itself alone, where
exactly one loop closes up in the middle ({forward}`TauCeti.middleLoopCount_two`). So the relations
of $`B_2(\delta)` read $`s \cdot s = 1`, $`s \cdot e = e = e \cdot s` and
$`e \cdot e = \delta \cdot e`.

## Main results

* {forward}`TauCeti.BrauerDiagram.eq_permToBrauer_one_of_le_one`: on at most one strand the identity
  diagram is the only diagram.
* {forward}`TauCeti.permToBrauer_one_ne_permToBrauer_swap`: the identity diagram and the crossing
  are different, which together with {name}`TauCeti.permToBrauer_ne_capCup` makes the three diagrams
  pairwise distinct.
* {forward}`TauCeti.BrauerDiagram.univ_two` and
  {forward}`TauCeti.BrauerDiagram.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup`: *the
  three Brauer diagrams on two strands*, as an enumeration of the whole type and as a case
  distinction.
* {forward}`TauCeti.composeDiagram_capCup_left_two` and
  {forward}`TauCeti.composeDiagram_capCup_right_two`: on two strands the cap-cup diagram absorbs
  every diagram from either side.
* {forward}`TauCeti.middleLoopCount_two`: on two strands a loop closes up in the middle only for the
  product of the cap-cup diagram with itself, where exactly one does.

## References

* {cite "brauer1937"}[R. Brauer, _On algebras which are connected with the semisimple continuous
  groups_], Annals of Mathematics 38 (1937), 857-872.
-/

public section

open scoped Nat

namespace TauCeti

namespace BrauerDiagram

/-! ### At most one strand -/

/-- *On at most one strand the identity diagram is the only Brauer diagram.* -/
theorem eq_permToBrauer_one_of_le_one {k : ℕ} (D : BrauerDiagram k) (hk : k ≤ 1) :
    D = permToBrauer 1 := by
  have hcard : Fintype.card (BrauerDiagram k) ≤ 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [card_brauerDiagram]
      decide
    · rw [card_brauerDiagram]
      decide
  exact Fintype.card_le_one_iff.mp hcard D (permToBrauer 1)

end BrauerDiagram

/-! ### Two strands -/

/-- The identity diagram and the crossing are different. -/
@[simp]
theorem permToBrauer_one_ne_permToBrauer_swap :
    permToBrauer (1 : Equiv.Perm (Fin 2)) ≠ permToBrauer (Equiv.swap 0 1) := fun h =>
  absurd (permToBrauer_injective 2 h) (by decide)

namespace BrauerDiagram

/-- *The enumeration of the Brauer diagrams on two strands*: the identity diagram, the crossing
and the cap-cup diagram, which are three in number as {name}`TauCeti.card_brauerDiagram` asks. -/
theorem univ_two : (Finset.univ : Finset (BrauerDiagram 2)) =
    {permToBrauer 1, permToBrauer (Equiv.swap 0 1), capCup 0 1} := by
  have hswap : permToBrauer (Equiv.swap (0 : Fin 2) 1) ≠ capCup 0 1 :=
    permToBrauer_ne_capCup (by decide) _
  have hmem : permToBrauer (1 : Equiv.Perm (Fin 2)) ∉
      ({permToBrauer (Equiv.swap 0 1), capCup 0 1} : Finset (BrauerDiagram 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact fun h => h.elim permToBrauer_one_ne_permToBrauer_swap
      (permToBrauer_ne_capCup (by decide) 1)
  refine (Finset.eq_univ_of_card _ ?_).symm
  rw [Finset.card_insert_of_notMem hmem, Finset.card_pair_eq_two_iff.mpr hswap,
    card_brauerDiagram]
  decide

/-- *The three Brauer diagrams on two strands*: the identity diagram, the crossing, and the
cap-cup diagram. -/
theorem eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup (D : BrauerDiagram 2) :
    D = permToBrauer 1 ∨ D = permToBrauer (Equiv.swap 0 1) ∨ D = capCup 0 1 := by
  have hD : D ∈ ({permToBrauer 1, permToBrauer (Equiv.swap 0 1), capCup 0 1} :
      Finset (BrauerDiagram 2)) := by
    rw [← univ_two]
    exact Finset.mem_univ D
  simpa using hD

-- The three diagrams are `(2 * 2 - 1)‼` in number, the dimension of `B₂(δ)`.
example : ({permToBrauer 1, permToBrauer (Equiv.swap 0 1), capCup 0 1} :
    Finset (BrauerDiagram 2)).card = (2 * 2 - 1)‼ := by
  rw [← univ_two, Finset.card_univ, card_brauerDiagram]

end BrauerDiagram

/-! ### The multiplication table on two strands -/

/-- *The cap-cup diagram absorbs on the left*: on two strands, stacking any diagram underneath
$`e` gives $`e` back. -/
@[simp]
theorem composeDiagram_capCup_left_two (D : BrauerDiagram 2) :
    composeDiagram (capCup 0 1) D = capCup 0 1 := by
  rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl
  · exact composeDiagram_permToBrauer_one_right _
  · exact composeDiagram_capCup_permToBrauer_swap 0 1
  · exact composeDiagram_capCup_capCup 0 1

/-- *The cap-cup diagram absorbs on the right*: on two strands, stacking any diagram above $`e`
gives $`e` back. -/
@[simp]
theorem composeDiagram_capCup_right_two (D : BrauerDiagram 2) :
    composeDiagram D (capCup 0 1) = capCup 0 1 := by
  rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl
  · exact composeDiagram_permToBrauer_one_left _
  · exact composeDiagram_permToBrauer_swap_capCup 0 1
  · exact composeDiagram_capCup_capCup 0 1

/-- *The loop rule on two strands*: the only product of Brauer diagrams on two strands that
closes a loop up in the middle is $`e \cdot e`, which closes exactly one. So the loop-weighted
multiplication of $`B_2(\delta)` is the stacking of diagrams with the single correction
$`e \cdot e = \delta \cdot e`. -/
@[simp]
theorem middleLoopCount_two (D₁ D₂ : BrauerDiagram 2) :
    middleLoopCount D₁ D₂ = if D₁ = capCup 0 1 ∧ D₂ = capCup 0 1 then 1 else 0 := by
  have hperm : ∀ D : BrauerDiagram 2, D ≠ capCup 0 1 →
      ∃ σ : Equiv.Perm (Fin 2), D = permToBrauer σ := by
    intro D hD
    rcases D.eq_permToBrauer_one_or_eq_permToBrauer_swap_or_eq_capCup with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨Equiv.swap 0 1, rfl⟩
    · exact absurd rfl hD
  rcases eq_or_ne D₁ (capCup 0 1) with rfl | h₁
  · rcases eq_or_ne D₂ (capCup 0 1) with rfl | h₂
    · rw [middleLoopCount_capCup_capCup (by decide)]
      simp
    · obtain ⟨σ, rfl⟩ := hperm D₂ h₂
      rw [middleLoopCount_permToBrauer_right]
      simp [h₂]
  · obtain ⟨σ, rfl⟩ := hperm D₁ h₁
    rw [middleLoopCount_permToBrauer_left]
    simp [h₁]

/-! The four products of permutation diagrams complete the table. They are instances of
{name}`TauCeti.composeDiagram_permToBrauer`, so no name is claimed for them; what the examples
record is that the general relations do assemble into the table of $`B_2(\delta)`, with $`1` a
two-sided identity and $`s \cdot s = 1`. -/

-- `1 * 1 = 1`.
example : composeDiagram (permToBrauer (1 : Equiv.Perm (Fin 2))) (permToBrauer 1) =
    permToBrauer 1 := by rw [composeDiagram_permToBrauer, one_mul]

-- `1 * s = s` and `s * 1 = s`.
example : composeDiagram (permToBrauer (1 : Equiv.Perm (Fin 2))) (permToBrauer (Equiv.swap 0 1)) =
    permToBrauer (Equiv.swap 0 1) := by rw [composeDiagram_permToBrauer, one_mul]

example : composeDiagram (permToBrauer (Equiv.swap (0 : Fin 2) 1)) (permToBrauer 1) =
    permToBrauer (Equiv.swap 0 1) := by rw [composeDiagram_permToBrauer, mul_one]

-- `s * s = 1`.
example : composeDiagram (permToBrauer (Equiv.swap (0 : Fin 2) 1))
    (permToBrauer (Equiv.swap 0 1)) = permToBrauer 1 := by
  rw [composeDiagram_permToBrauer, Equiv.swap_mul_self]

end TauCeti
