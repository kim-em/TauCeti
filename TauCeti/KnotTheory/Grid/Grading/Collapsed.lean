/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Tactic.Linarith
public import TauCeti.KnotTheory.Grid.Grading.Component
public import TauCeti.KnotTheory.Grid.Grading.HalfTurn
public import TauCeti.KnotTheory.Grid.Grading.Parity
import scripts.DocRoles

set_option doc.verso true

/-!
# The collapsed Alexander grading of a grid diagram of a link

The Alexander grading {name (full := TauCeti.GridDiagram.alexander)}`GridDiagram.alexander` of a
grid state carries the knot normalization $`A(x) = (M_O(x) - M_X(x)) / 2 - (n - 1) / 2`. For a grid
diagram of size $`n` presenting an $`\mathcal{l}`-component link this is a half-integer that is an
integer only when $`\mathcal{l}` is odd
({name (full := TauCeti.GridDiagram.alexander_exists_int_iff)}`GridDiagram.alexander_exists_int_iff`).
The grading used for links is the _collapsed_ Alexander grading, with the link normalization

$`A(x) = (M_O(x) - M_X(x)) / 2 - (n - \mathcal{l}) / 2`

(Ozsváth--Stipsicz--Szabó, equation (8.2)). It is an integer for every number of components (Lemma
8.2.1), so it is defined here as an integer,
{forward (full := TauCeti.GridDiagram.collapsedAlexander)}`GridDiagram.collapsedAlexander`, and its
rational value is the displayed formula
({forward (full := TauCeti.GridDiagram.intCast_collapsedAlexander)}`GridDiagram.intCast_collapsedAlexander`).
Integrality comes from the parity of the Maslov gradings: $`M_O(x) - M_X(x)` has the parity of
$`n + \mathcal{l}`
({name (full := TauCeti.GridDiagram.negOnePow_alexanderTwoℤ)}`GridDiagram.negOnePow_alexanderTwoℤ`).

The collapsed grading differs from the knot-normalized one by the constant $`(\mathcal{l} - 1) / 2`
({forward (full := TauCeti.GridDiagram.intCast_collapsedAlexander_eq_alexander_add)}`GridDiagram.intCast_collapsedAlexander_eq_alexander_add`),
so the two agree on knot grids
({forward (full := TauCeti.GridDiagram.IsKnot.collapsedAlexander_eq_alexanderℤ)}`GridDiagram.IsKnot.collapsedAlexander_eq_alexanderℤ`);
it is the sum of the Alexander multigrading
({forward (full := TauCeti.GridDiagram.sum_componentAlexander_eq_collapsedAlexander)}`GridDiagram.sum_componentAlexander_eq_collapsedAlexander`,
Lemma 11.2.4); and across a rectangle it changes by the number of $`X`-markings minus the number of
$`O`-markings the rectangle covers
({forward (full := TauCeti.GridDiagram.collapsedAlexander_sub_collapsedAlexander_eq_card_sub_card)}`GridDiagram.collapsedAlexander_sub_collapsedAlexander_eq_card_sub_card`).
With the $`O`-Maslov grading it forms the bidegree
{forward (full := TauCeti.GridDiagram.collapsedBidegree)}`GridDiagram.collapsedBidegree` of a grid
state, whose behaviour under the diagonal reflection, the half-turn and the exchange of the two
marking types is recorded here.

The extension of the collapsed bigrading to the unblocked grid complex $`GC^-` is in
{module -checked}`TauCeti.KnotTheory.Grid.Grading.Unblocked.Collapsed`, and its behaviour under an
$`X`-stabilization, which raises $`n` by one and keeps $`\mathcal{l}`, is in
{module -checked}`TauCeti.KnotTheory.Grid.Stabilization.Grading`.

## Main definitions

* {forward}`TauCeti.GridDiagram.collapsedAlexander`: the collapsed Alexander grading of a grid
  state.
* {forward}`TauCeti.GridDiagram.collapsedBidegree`: the ($`O`-Maslov, collapsed Alexander) bidegree
  of a grid state.

## Main results

* {forward}`TauCeti.GridDiagram.two_mul_collapsedAlexander`:
  $`2 A(x) = M_O(x) - M_X(x) - (n - \mathcal{l})` in $`\mathbb{Z}`.
* {forward}`TauCeti.GridDiagram.intCast_collapsedAlexander`: the collapsed grading is the rational
  formula $`(M_O(x) - M_X(x)) / 2 - (n - \mathcal{l}) / 2`.
* {forward}`TauCeti.GridDiagram.intCast_collapsedAlexander_eq_alexander_add`: it is the
  knot-normalized Alexander grading plus $`(\mathcal{l} - 1) / 2`.
* {forward}`TauCeti.GridDiagram.IsKnot.collapsedAlexander_eq_alexanderℤ` and
  {forward}`TauCeti.OddComponentGridDiagram.collapsedAlexander_eq_alexanderℤ_add`: comparison with
  the integer Alexander grading of a diagram with an odd number of components.
* {forward}`TauCeti.GridDiagram.sum_componentAlexander_eq_collapsedAlexander`: the Alexander
  multigrading sums to the collapsed grading.
* {forward}`TauCeti.GridDiagram.collapsedAlexander_sub_collapsedAlexander_eq_card_sub_card`: the
  change across a rectangle.
* {forward}`TauCeti.GridDiagram.collapsedBidegree_transpose`,
  {forward}`TauCeti.GridDiagram.collapsedBidegree_rotate_halfTurn` and
  {forward}`TauCeti.GridDiagram.collapsedBidegree_swapMarkings`: the bidegree under the symmetries
  of the grid.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, _Grid Homology for Knots and Links_, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2 (equation (8.2) and Lemma 8.2.1) and Section 11.2
  (Lemma 11.2.4).
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) {x y : GridState n}

/-- The integer $`M_O(x) - M_X(x) - (n - \mathcal{l})` is even: by the parity of the Maslov
gradings, twice the knot-normalized Alexander grading has the parity of $`\mathcal{l} + 1`. -/
private theorem even_maslovOℤ_sub_maslovXℤ_sub (x : GridState n) :
    Even (G.maslovOℤ x - G.maslovXℤ x - ((n : ℤ) - G.componentCount)) := by
  have h := (Int.negOnePow_eq_iff _ _).mp (G.negOnePow_alexanderTwoℤ x)
  rw [alexanderTwoℤ_def] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k + G.componentCount, by omega⟩

/-- The collapsed Alexander grading of a grid state of a diagram of size {lean}`n` presenting an
$`\mathcal{l}`-component link: $`A(x) = (M_O(x) - M_X(x)) / 2 - (n - \mathcal{l}) / 2`.

The integer $`M_O(x) - M_X(x) - (n - \mathcal{l})` is even
({forward}`GridDiagram.two_mul_collapsedAlexander`), so the integer division by two is exact. For a
knot this is the Alexander grading {name}`GridDiagram.alexander`; for a link it differs from it by
$`(\mathcal{l} - 1) / 2`. -/
def collapsedAlexander (x : GridState n) : ℤ :=
  (G.maslovOℤ x - G.maslovXℤ x - ((n : ℤ) - G.componentCount)) / 2

/-- *Twice the collapsed Alexander grading* is $`M_O(x) - M_X(x) - (n - \mathcal{l})`. -/
theorem two_mul_collapsedAlexander (x : GridState n) :
    2 * G.collapsedAlexander x =
      G.maslovOℤ x - G.maslovXℤ x - ((n : ℤ) - G.componentCount) := by
  obtain ⟨k, hk⟩ := G.even_maslovOℤ_sub_maslovXℤ_sub x
  rw [collapsedAlexander, hk]
  omega

/-- Twice the collapsed Alexander grading is twice the knot-normalized Alexander grading plus
$`\mathcal{l} - 1`. -/
theorem two_mul_collapsedAlexander_eq_alexanderTwoℤ_add (x : GridState n) :
    2 * G.collapsedAlexander x = G.alexanderTwoℤ x + ((G.componentCount : ℤ) - 1) := by
  rw [two_mul_collapsedAlexander, alexanderTwoℤ_def]
  ring

/-- *The collapsed Alexander grading is the link-normalized formula*
$`A(x) = (M_O(x) - M_X(x)) / 2 - (n - \mathcal{l}) / 2`. In particular this rational expression is
an integer for every number of link components (Ozsváth--Stipsicz--Szabó, Lemma 8.2.1). -/
theorem intCast_collapsedAlexander (x : GridState n) :
    (G.collapsedAlexander x : ℚ) =
      (G.maslovO x - G.maslovX x) / 2 - ((n : ℚ) - G.componentCount) / 2 := by
  have h : ((2 * G.collapsedAlexander x : ℤ) : ℚ) =
      ((G.maslovOℤ x - G.maslovXℤ x - ((n : ℤ) - G.componentCount) : ℤ) : ℚ) :=
    congrArg _ (G.two_mul_collapsedAlexander x)
  rw [G.maslovO_eq_intCast, G.maslovX_eq_intCast]
  push_cast at h
  linarith

/-- The collapsed Alexander grading is the knot-normalized Alexander grading shifted by
$`(\mathcal{l} - 1) / 2`. -/
theorem intCast_collapsedAlexander_eq_alexander_add (x : GridState n) :
    (G.collapsedAlexander x : ℚ) = G.alexander x + ((G.componentCount : ℚ) - 1) / 2 := by
  rw [intCast_collapsedAlexander, alexander_def]
  push_cast
  ring

/-- *The Alexander multigrading sums to the collapsed Alexander grading*
(Ozsváth--Stipsicz--Szabó, Lemma 11.2.4). -/
theorem sum_componentAlexander_eq_collapsedAlexander (x : GridState n) :
    ∑ q, G.componentAlexander q x = G.collapsedAlexander x := by
  rw [sum_componentAlexander, intCast_collapsedAlexander_eq_alexander_add]

/-- *The change of the collapsed Alexander grading across a rectangle.* If {lean}`r` is a rectangle
from {lean}`x` to {lean}`y`, then $`A(x) - A(y)` is the number of {name}`X`-markings that {lean}`r`
covers minus the number of {name}`O`-markings that it covers. -/
theorem collapsedAlexander_sub_collapsedAlexander_eq_card_sub_card
    (r : GridRectangleBetween x y) :
    G.collapsedAlexander x - G.collapsedAlexander y =
      ((G.XSet ∩ r.toGridRectangle.coveredSquares).card : ℤ) -
        ((G.OSet ∩ r.toGridRectangle.coveredSquares).card : ℤ) := by
  have h := G.alexander_sub_alexander_eq_card_sub_card r
  have hx := G.intCast_collapsedAlexander_eq_alexander_add x
  have hy := G.intCast_collapsedAlexander_eq_alexander_add y
  have hq : ((G.collapsedAlexander x - G.collapsedAlexander y : ℤ) : ℚ) =
      (((G.XSet ∩ r.toGridRectangle.coveredSquares).card : ℤ) -
        ((G.OSet ∩ r.toGridRectangle.coveredSquares).card : ℤ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hq

/-- The diagonal reflection of a diagram and a grid state preserves the collapsed Alexander
grading. -/
@[simp]
theorem collapsedAlexander_transpose (x : GridState n) :
    G.transpose.collapsedAlexander x.transpose = G.collapsedAlexander x := by
  rw [collapsedAlexander, collapsedAlexander, maslovOℤ_transpose, maslovXℤ_transpose,
    componentCount_transpose]

/-- The half-turn of a diagram and a grid state preserves the collapsed Alexander grading. -/
@[simp]
theorem collapsedAlexander_rotate_halfTurn (x : GridState n) :
    G.rotate.collapsedAlexander x.halfTurn = G.collapsedAlexander x := by
  have h : (G.rotate.collapsedAlexander x.halfTurn : ℚ) = G.collapsedAlexander x := by
    rw [intCast_collapsedAlexander_eq_alexander_add, intCast_collapsedAlexander_eq_alexander_add,
      alexander_rotate_halfTurn, componentCount_rotate]
  exact_mod_cast h

/-- Exchanging the {name}`O`- and {name}`X`-markings negates the collapsed Alexander grading up to
the normalization shift: $`A_{\mathrm{swap}}(x) = -A(x) - (n - \ell)`. -/
@[simp]
theorem collapsedAlexander_swapMarkings (x : GridState n) :
    G.swapMarkings.collapsedAlexander x =
      -G.collapsedAlexander x - ((n : ℤ) - G.componentCount) := by
  have h := G.swapMarkings.two_mul_collapsedAlexander x
  have h' := G.two_mul_collapsedAlexander x
  rw [maslovOℤ_swapMarkings, maslovXℤ_swapMarkings, componentCount_swapMarkings] at h
  omega

/-! ### The collapsed bidegree of a grid state -/

/-- The ({name}`O`-Maslov, collapsed Alexander) bidegree of a grid state. -/
def collapsedBidegree (x : GridState n) : ℤ × ℤ :=
  (G.maslovOℤ x, G.collapsedAlexander x)

/-- The first component of the collapsed bidegree is the integer {name}`O`-Maslov grading. -/
@[simp]
theorem collapsedBidegree_fst (x : GridState n) : (G.collapsedBidegree x).1 = G.maslovOℤ x :=
  (rfl)

/-- The second component of the collapsed bidegree is the collapsed Alexander grading. -/
@[simp]
theorem collapsedBidegree_snd (x : GridState n) :
    (G.collapsedBidegree x).2 = G.collapsedAlexander x :=
  (rfl)

/-- The diagonal reflection preserves the collapsed bidegree of a grid state. -/
@[simp]
theorem collapsedBidegree_transpose (x : GridState n) :
    G.transpose.collapsedBidegree x.transpose = G.collapsedBidegree x := by
  refine Prod.ext ?_ ?_
  · rw [collapsedBidegree_fst, collapsedBidegree_fst, maslovOℤ_transpose]
  · rw [collapsedBidegree_snd, collapsedBidegree_snd, collapsedAlexander_transpose]

/-- The half-turn preserves the collapsed bidegree of a grid state. -/
@[simp]
theorem collapsedBidegree_rotate_halfTurn (x : GridState n) :
    G.rotate.collapsedBidegree x.halfTurn = G.collapsedBidegree x := by
  refine Prod.ext ?_ ?_
  · rw [collapsedBidegree_fst, collapsedBidegree_fst, maslovOℤ_rotate_halfTurn]
  · rw [collapsedBidegree_snd, collapsedBidegree_snd, collapsedAlexander_rotate_halfTurn]

/-- Exchanging the {name}`O`- and {name}`X`-markings sends the collapsed bidegree $`(m, a)` of a
grid state to $`(m - 2a - (n - \mathcal{l}), -a - (n - \mathcal{l}))`: its {name}`O`-Maslov grading
is the {name}`X`-Maslov grading of the original diagram. -/
theorem collapsedBidegree_swapMarkings (x : GridState n) :
    G.swapMarkings.collapsedBidegree x =
      ((G.collapsedBidegree x).1 - 2 * (G.collapsedBidegree x).2 -
          ((n : ℤ) - G.componentCount),
        -(G.collapsedBidegree x).2 - ((n : ℤ) - G.componentCount)) := by
  have h := G.two_mul_collapsedAlexander x
  refine Prod.ext ?_ ?_
  · rw [collapsedBidegree_fst, collapsedBidegree_fst, collapsedBidegree_snd,
      maslovOℤ_swapMarkings]
    omega
  · rw [collapsedBidegree_snd, collapsedBidegree_snd, collapsedAlexander_swapMarkings]

/-- *For a knot the collapsed Alexander grading is the integer Alexander grading.* -/
theorem IsKnot.collapsedAlexander_eq_alexanderℤ {G : GridDiagram n} (hG : G.IsKnot)
    (x : GridState n) :
    G.collapsedAlexander x = hG.toOddComponentGridDiagram.alexanderℤ x := by
  have h := G.two_mul_collapsedAlexander_eq_alexanderTwoℤ_add x
  rw [G.isKnot_def.mp hG, ← hG.toOddComponentGridDiagram.two_mul_alexanderℤ x] at h
  omega

/-- For a knot the collapsed bidegree is the ({name}`O`-Maslov, Alexander) bidegree. -/
theorem IsKnot.collapsedBidegree_eq_bidegree {G : GridDiagram n} (hG : G.IsKnot)
    (x : GridState n) :
    G.collapsedBidegree x = hG.toOddComponentGridDiagram.bidegree x := by
  refine Prod.ext ?_ ?_
  · rw [collapsedBidegree_fst, OddComponentGridDiagram.bidegree_fst,
      IsKnot.val_toOddComponentGridDiagram]
  · rw [collapsedBidegree_snd, OddComponentGridDiagram.bidegree_snd,
      hG.collapsedAlexander_eq_alexanderℤ]

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

/-- For a diagram with an odd number $`\mathcal{l}` of components, the collapsed Alexander grading
is the integer Alexander grading shifted by $`(\mathcal{l} - 1) / 2`; the integer division is exact
since $`\mathcal{l}` is odd. -/
theorem collapsedAlexander_eq_alexanderℤ_add (x : GridState n) :
    G.val.collapsedAlexander x = G.alexanderℤ x + ((G.val.componentCount : ℤ) - 1) / 2 := by
  have h := G.val.two_mul_collapsedAlexander_eq_alexanderTwoℤ_add x
  rw [← G.two_mul_alexanderℤ x] at h
  obtain ⟨k, hk⟩ := G.property
  rw [hk] at h ⊢
  push_cast at h ⊢
  omega

end OddComponentGridDiagram

end TauCeti
