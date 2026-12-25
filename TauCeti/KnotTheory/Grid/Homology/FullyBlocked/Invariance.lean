/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.Commutation.FullyBlocked
public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Symmetry
public import TauCeti.KnotTheory.Grid.Move.Components
public import TauCeti.KnotTheory.Grid.Move.Unknot
public import TauCeti.KnotTheory.Grid.Stabilization.NorthEast.Grading
public import TauCeti.KnotTheory.Grid.Unknot.PoincareSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Grid-move invariance of fully blocked grid homology up to stabilization

The fully blocked grid homology $`\widetilde{GH}(G)` of a grid diagram $`G` (written
$`\widetilde{GH}` in the literature) is not an invariant of the link that $`G` presents: a
stabilization tensors it with the two-dimensional bigraded vector space $`W`, with generators in
bidegrees $`(0, 0)` and $`(-1, -1)`. This file proves that this is the only dependence on the
diagram. For grid diagrams with an odd number of components, so that the
$`(\text{O-Maslov}, \text{Alexander})` bigrading is integral, the Poincaré series $`P(G)` of
$`\widetilde{GH}(G)` satisfies

$`P(G) \cdot W^m = P(G') \cdot W^n`

whenever the $`n \times n` diagram $`G` and the $`m \times m` diagram $`G'` are related by grid
moves
({forward (full := TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo)}`OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo`).
Since a finite-dimensional bigraded vector space over $`\mathbb{F}_2` is determined by its Poincaré
series, this says that $`\widetilde{GH}(G) \otimes W^{\otimes m}` and
$`\widetilde{GH}(G') \otimes W^{\otimes n}` are isomorphic bigraded vector spaces. In particular the
class of $`P(G)` modulo $`\otimes W`-stabilization is an invariant of grid links with an odd number
of components
({forward (full := TauCeti.GridLink.stableFullyBlockedHomologySeries)}`GridLink.stableFullyBlockedHomologySeries`),
and the Alexander-graded Euler characteristic of $`\widetilde{GH}(G)` divided by $`(1 - T^{-1})^n`
does not depend on the diagram.

The proof assembles the elementary moves.

* *Symmetries.* A cyclic permutation of the rows or of the columns, the diagonal reflection and the
  half-turn each relabel grid states, intertwine the fully blocked differentials and preserve the
  bidegree of every state, so they preserve $`P(G)`
  ({name (full := TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_of_intertwining)}`OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_of_intertwining`,
  in {module}`TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Symmetry`).
* *Commutations.* A column commutation preserves $`P(G)` by the pentagon comparison, and a row
  commutation is a column commutation of the diagonal reflections.
* *Stabilizations.* The stabilization whose new $`O`-marking is the south-west corner of the new
  block multiplies $`P(G)` by $`W`; the half-turn exchanges it with the north-east one, which
  therefore does too. Every other stabilization is connected to one of these two by cyclic
  permutations and commutations
  ({name (full := TauCeti.GridDiagram.IsStabilization.exists_commutationMovesTo)}`GridDiagram.IsStabilization.exists_commutationMovesTo`).

Combined with the identification
$`\widetilde{GH}(G) \cong \widehat{G}(L) \otimes W^{\otimes(n - \ell)}` for an
$`\mathcal{l}`-component link $`L`, cancelling the factors $`W` gives the invariance of the bigraded
Poincaré series of simply blocked homology $`\widehat{G}` of links with an odd number of components
({name (scope := "TauCeti.KnotTheory.Grid.Homology.Series.Invariance")}`TauCeti.OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo`,
in a later file). Only the isomorphism class of the bigraded vector space is shown to be invariant;
no maps are attached to the moves.

## Main results

* {forward (full := TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization)}`OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization`:
  every elementary stabilization multiplies the Poincaré series of $`\widetilde{GH}` by $`W`.
* {forward (full := TauCeti.OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo)}`OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo`:
  *invariance of $`\widetilde{GH}` up to stabilization*, with the exact number of factors $`W`.
* {forward (full := TauCeti.OddComponentGridDiagram.isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo)}`OddComponentGridDiagram.isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo`:
  the stable classes of the Poincaré series agree.
* {forward}`TauCeti.GridLink.stableFullyBlockedHomologySeries`: the stable class as an invariant of
  grid links with an odd number of components, with value $`[1]` on the unknot
  ({forward}`TauCeti.GridLink.stableFullyBlockedHomologySeries_unknot`).

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical Surveys
  and Monographs 208, 2015, Chapter 5, in particular the invariance of $`\widetilde{GH}` up to the
  factor $`W` under commutation and stabilization (Sections 5.1 and 5.2).
* C. Manolescu, P. Ozsváth, Z. Szabó, D. Thurston, _On combinatorial link Floer homology_,
  Geom. Topol. 11 (2007), arXiv:math/0610559, Section 3.
-/

public section

namespace TauCeti.OddComponentGridDiagram

open GridDiagram

variable {n m : ℕ}

local notation "P" => bigradedFullyBlockedHomologyPoincareSeries

variable (G : OddComponentGridDiagram n)

/-! ### Commutations -/

/-- An elementary row or column commutation preserves the Poincaré series of $`\widetilde{GH}`; a
row commutation is a column commutation of the diagonal reflections. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_of_isCommutation
    {G G' : OddComponentGridDiagram n} (h : IsCommutation G.val G'.val) : P G = P G' := by
  rcases (isCommutation_iff _ _).mp h with h | h
  · rw [← G.bigradedFullyBlockedHomologyPoincareSeries_transpose,
      ← G'.bigradedFullyBlockedHomologyPoincareSeries_transpose]
    exact bigradedFullyBlockedHomologyPoincareSeries_eq_of_isColumnCommutation
      ((isColumnCommutation_transpose _ _).mpr h)
  · exact bigradedFullyBlockedHomologyPoincareSeries_eq_of_isColumnCommutation h

/-- Diagrams connected by cyclic permutations and commutations have the same Poincaré series of
$`\widetilde{GH}`. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
    {G G' : OddComponentGridDiagram n} (h : CommutationMovesTo G.val G'.val) : P G = P G' := by
  obtain ⟨G, hG⟩ := G
  obtain ⟨G', hG'⟩ := G'
  exact h.induction_on
    (motive := fun A B => ∀ (hA : Odd A.componentCount) (hB : Odd B.componentCount),
      P ⟨A, hA⟩ = P ⟨B, hB⟩)
    (fun A hA _ =>
      (bigradedFullyBlockedHomologyPoincareSeries_relabelRows_finRotate ⟨A, hA⟩).symm.trans
        (congrArg P (Subtype.ext (val_relabelRows _ _))))
    (fun A hA _ =>
      (bigradedFullyBlockedHomologyPoincareSeries_relabelColumns_finRotate ⟨A, hA⟩).symm.trans
        (congrArg P (Subtype.ext (val_relabelColumns _ _))))
    (fun h hA hB => bigradedFullyBlockedHomologyPoincareSeries_eq_of_isCommutation
      (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) h)
    (fun _ _ _ => rfl)
    (fun _ ih hA hB => (ih hB hA).symm)
    (fun h _ ih ih' hA hC =>
      have hB := h.movesTo.componentCount_eq ▸ hA
      (ih hA hB).trans (ih' hB hC))
    hG hG'

/-! ### Stabilizations -/

/-- The north-east corner stabilization multiplies the Poincaré series of $`\widetilde{GH}` by $`W`:
it is the half-turn of the south-west corner stabilization of the half-turned diagram. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_stabilizeXSucc (s : Fin n) :
    P (G.stabilizeXSucc s) = P G * Bigraded.W := by
  rw [← bigradedFullyBlockedHomologyPoincareSeries_rotate, rotate_stabilizeXSucc,
    bigradedFullyBlockedHomologyPoincareSeries_stabilizeX,
    bigradedFullyBlockedHomologyPoincareSeries_rotate]

/-- *Every elementary stabilization multiplies the Poincaré series of $`\widetilde{GH}` by $`W`.* -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization
    {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram (n + 1)}
    (h : IsStabilization G.val G'.val) : P G' = P G * Bigraded.W := by
  obtain ⟨s, hs | hs⟩ := h.exists_commutationMovesTo
  · rw [bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
      (G' := G.stabilizeX s) hs, bigradedFullyBlockedHomologyPoincareSeries_stabilizeX]
  · rw [bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
      (G' := G.stabilizeXSucc s) hs, bigradedFullyBlockedHomologyPoincareSeries_stabilizeXSucc]

/-! ### Grid moves -/

/-- The move invariance on diagrams of varying size, stated for the presenting pairs. -/
private theorem mul_W_pow_eq_of_isMove {A B : Σ n, GridDiagram n} (h : IsMove A B)
    (hA : Odd A.2.componentCount) (hB : Odd B.2.componentCount) :
    P (⟨A.2, hA⟩ : OddComponentGridDiagram A.1) * Bigraded.W ^ B.1 =
      P (⟨B.2, hB⟩ : OddComponentGridDiagram B.1) * Bigraded.W ^ A.1 := by
  cases h with
  | cyclicRows h =>
    rcases h with rfl | rfl
    · exact congrArg (· * _) (bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
        (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) (commutationMovesTo_relabelRows_finRotate _))
    · exact congrArg (· * _) (bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
        (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) (commutationMovesTo_relabelRows_finRotate _).symm)
  | cyclicColumns h =>
    rcases h with rfl | rfl
    · exact congrArg (· * _) (bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
        (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) (commutationMovesTo_relabelColumns_finRotate _))
    · exact congrArg (· * _) (bigradedFullyBlockedHomologyPoincareSeries_eq_of_commutationMovesTo
        (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) (commutationMovesTo_relabelColumns_finRotate _).symm)
  | commutation h =>
    exact congrArg (· * _) (bigradedFullyBlockedHomologyPoincareSeries_eq_of_isCommutation
      (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) h)
  | stabilization h =>
    rw [bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization
      (G := ⟨_, hA⟩) (G' := ⟨_, hB⟩) h, pow_succ]
    ring
  | destabilization h =>
    rw [bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_of_isStabilization
      (G := ⟨_, hB⟩) (G' := ⟨_, hA⟩) ((isDestabilization_iff_isStabilization _ _).mp h), pow_succ]
    ring

/-- *Invariance of fully blocked grid homology up to stabilization.* If the $`n \times n` diagram
{lean}`G` and the $`m \times m` diagram {lean}`G'` are related by grid moves, then
$`\widetilde{GH}(G) \otimes W^{\otimes m}` and $`\widetilde{GH}(G') \otimes W^{\otimes n}` have the
same Poincaré series. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo
    {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m}
    (h : MovesTo G.val G'.val) : P G * Bigraded.W ^ m = P G' * Bigraded.W ^ n := by
  obtain ⟨G, hG⟩ := G
  obtain ⟨G', hG'⟩ := G'
  refine h.induction_on
    (motive := fun A B => ∀ (hA : Odd A.2.componentCount) (hB : Odd B.2.componentCount),
      P (⟨A.2, hA⟩ : OddComponentGridDiagram A.1) * Bigraded.W ^ B.1 =
        P (⟨B.2, hB⟩ : OddComponentGridDiagram B.1) * Bigraded.W ^ A.1)
    (fun h hA hB => mul_W_pow_eq_of_isMove h hA hB) (fun _ _ _ => rfl)
    (fun _ ih hA hB => (ih hB hA).symm) (fun {A B C} h _ ih ih' hA hC => ?_) hG hG'
  -- Multiply the two witnesses together and cancel the factor `W ^ k` of the middle diagram.
  have hB : Odd B.2.componentCount := h.componentCount_eq ▸ hA
  refine mul_left_injective₀ (pow_ne_zero B.1 Bigraded.W_ne_zero) ?_
  calc P ⟨A.2, hA⟩ * Bigraded.W ^ C.1 * Bigraded.W ^ B.1
      = P ⟨A.2, hA⟩ * Bigraded.W ^ B.1 * Bigraded.W ^ C.1 := by ring
    _ = P ⟨B.2, hB⟩ * Bigraded.W ^ C.1 * Bigraded.W ^ A.1 := by rw [ih hA hB]; ring
    _ = P ⟨C.2, hC⟩ * Bigraded.W ^ A.1 * Bigraded.W ^ B.1 := by rw [ih' hB hC]; ring

/-- Diagrams related by grid moves have stably equivalent Poincaré series of $`\widetilde{GH}`. -/
theorem isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo
    {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m}
    (h : MovesTo G.val G'.val) : Bigraded.IsStablyEquiv (P G) (P G') :=
  Bigraded.stableMk_eq_stableMk_iff.mp (by
    rw [← Bigraded.stableMk_mul_W_pow (P G) m,
      bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo h,
      Bigraded.stableMk_mul_W_pow])

/-- The Alexander-graded Euler characteristics $`\chi` of $`\widetilde{GH}` of an $`n \times n`
diagram {lean}`G` and of an $`m \times m` diagram {lean}`G'` related by grid moves satisfy
$`\chi(G) (1 - T^{-1})^m = \chi(G') (1 - T^{-1})^n`: the quotient of $`\chi(G)` by $`(1 - T^{-1})^n`
does not depend on the diagram. -/
theorem euler_bigradedFullyBlockedHomologyPoincareSeries_mul_eq_of_movesTo
    {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m}
    (h : MovesTo G.val G'.val) :
    Bigraded.euler (P G) * (1 - LaurentPolynomial.T (-1)) ^ m =
      Bigraded.euler (P G') * (1 - LaurentPolynomial.T (-1)) ^ n := by
  rw [← Bigraded.euler_mul_W_pow, ← Bigraded.euler_mul_W_pow,
    bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo h]

end TauCeti.OddComponentGridDiagram

namespace TauCeti.GridLink

open OddComponentGridDiagram

local notation "P" => bigradedFullyBlockedHomologyPoincareSeries

/-- The class modulo $`\otimes W`-stabilization of the Poincaré series of fully blocked grid
homology of a grid link with an odd number of components, evaluated on a presenting diagram.

It is independent of the presenting diagram by
{name}`OddComponentGridDiagram.isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo`.
-/
noncomputable def stableFullyBlockedHomologySeries (L : GridLink) (hL : Odd L.componentCount) :
    Bigraded.StableSeries :=
  let G := Classical.choose L.exists_gridDiagram
  Bigraded.stableMk (P (⟨G.2, by
    rwa [← componentCount_toGridLink, Classical.choose_spec L.exists_gridDiagram]⟩ :
      OddComponentGridDiagram G.1))

/-- Evaluate the stable class on any diagram presenting the grid link. -/
theorem stableFullyBlockedHomologySeries_eq_of_toGridLink_eq {L : GridLink}
    (hL : Odd L.componentCount) {n : ℕ} (G : OddComponentGridDiagram n)
    (h : G.val.toGridLink = L) :
    L.stableFullyBlockedHomologySeries hL = Bigraded.stableMk (P G) := by
  rw [stableFullyBlockedHomologySeries, Bigraded.stableMk_eq_stableMk_iff]
  exact isStablyEquiv_bigradedFullyBlockedHomologyPoincareSeries_of_movesTo
    ((GridDiagram.toGridLink_eq_iff_movesTo _).mp
      ((Classical.choose_spec L.exists_gridDiagram).trans h.symm))

/-- On the grid link presented by a diagram, the stable class is that of the diagram's Poincaré
series of $`\widetilde{GH}`. -/
@[simp]
theorem stableFullyBlockedHomologySeries_toGridLink {n : ℕ} (G : OddComponentGridDiagram n)
    (h : Odd G.val.toGridLink.componentCount) :
    G.val.toGridLink.stableFullyBlockedHomologySeries h = Bigraded.stableMk (P G) :=
  stableFullyBlockedHomologySeries_eq_of_toGridLink_eq h G rfl

/-- The unknot has the stable class of the series $`1`: its fully blocked homology on an
$`n \times n` grid is $`W^{n - 1}`. -/
@[simp]
theorem stableFullyBlockedHomologySeries_unknot (h : Odd unknot.componentCount) :
    unknot.stableFullyBlockedHomologySeries h = Bigraded.stableMk 1 := by
  rw [stableFullyBlockedHomologySeries_eq_of_toGridLink_eq h
      (GridDiagram.isKnot_unknot 0).toOddComponentGridDiagram (GridDiagram.toGridLink_unknot 0),
    bigradedFullyBlockedHomologyPoincareSeries_unknot, ← one_mul (Bigraded.W ^ _),
    Bigraded.stableMk_mul_W_pow]

end TauCeti.GridLink
