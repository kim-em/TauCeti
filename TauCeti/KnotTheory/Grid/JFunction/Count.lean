/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
public import TauCeti.KnotTheory.Grid.JFunction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The grid $`J`-function as a neighbor count

The ordered southwest count {forward_lean (ns := TauCeti.GridPoint)}`GridPoint.I s t` and the
symmetrized $`J`-function are defined in the J-function module as cardinalities of a filtered
product of point sets. This file records their fiberwise reading:
{forward_lean (ns := TauCeti.GridPoint)}`I s t` is the sum over the left points of the number of
right points strictly northeast of them, and dually over the right points. Specializing the left (or
right) argument to a singleton turns each $`J`-pairing against a single grid point into a plain
count of the strictly comparable points of the other set.

The fiberwise statements are proved first for the relation-parametric
{name (full := TauCeti.GridPoint.ICount)}`GridPoint.ICount`, so the strict $`I`-pairing here and the
weak half of the marking pairing in {module -checked}`TauCeti.KnotTheory.Grid.JFunction.Center`
share the same counting API. That companion module records the resulting
{name (scope := "TauCeti.KnotTheory.Grid.JFunction.Center")}`TauCeti.GridPoint.JCenter` singleton
formulas.

## Main results

* {forward}`TauCeti.GridPoint.ICount_eq_sum_card_filter`,
  {forward}`TauCeti.GridPoint.ICount_eq_sum_card_filter_right`: an arbitrary ordered relation count
  as a sum of fiber counts.
* {forward}`TauCeti.GridPoint.JNumMixed_eq_sum_singleton_left`: an arbitrary mixed numerator as a
  sum of its singleton-left contributions.
* {forward}`TauCeti.GridPoint.I_eq_sum_card_filter`,
  {forward}`TauCeti.GridPoint.I_eq_sum_card_filter_right`: the ordered southwest count as a sum of
  fiber counts over the left (resp. right) point set.
* {forward}`TauCeti.GridPoint.I_singleton_left`, {forward}`TauCeti.GridPoint.I_singleton_right`: the
  ordered southwest count against a single grid point, as the number of strictly northeast (resp.
  southwest) points of the other set.
* {forward}`TauCeti.GridPoint.JNum_singleton_left`,
  {forward}`TauCeti.GridPoint.JNum_singleton_left_eq_card`: the symmetrized numerator against a
  single point, as the two directed counts and as the single count of strictly comparable points.
* {forward}`TauCeti.GridPoint.J_singleton_left`,
  {forward}`TauCeti.GridPoint.two_mul_J_singleton_left`: the $`J`-pairing against a single point is
  half the number of strictly comparable points, so twice it is that integer count.

## References

The $`J`-function is the symmetrized northeast/southwest point-pair count of Ozsváth--Stipsicz--
Szabó, _Grid Homology for Knots and Links_, Chapter 4.3.
-/

public section

namespace TauCeti

namespace GridPoint

variable {n : ℕ}

/-- An ordered relation count is the sum, over the left points, of its right fibers. -/
theorem ICount_eq_sum_card_filter
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (s t : Finset (Fin n × Fin n)) :
    ICount r s t = ∑ p ∈ s, (t.filter fun q => r p q).card := by
  classical
  rw [ICount_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm

/-- An ordered relation count is the sum, over the right points, of its left fibers. -/
theorem ICount_eq_sum_card_filter_right
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (s t : Finset (Fin n × Fin n)) :
    ICount r s t = ∑ q ∈ t, (s.filter fun p => r p q).card := by
  classical
  rw [ICount_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun q _ => (Finset.card_filter _ _).symm

/-- The ordered relation count of a singleton on the left is the corresponding right fiber. -/
theorem ICount_singleton_left
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (p : Fin n × Fin n) (t : Finset (Fin n × Fin n)) :
    ICount r {p} t = (t.filter fun q => r p q).card := by
  rw [ICount_eq_sum_card_filter, Finset.sum_singleton]

/-- The ordered relation count of a singleton on the right is the corresponding left fiber. -/
theorem ICount_singleton_right
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (s : Finset (Fin n × Fin n)) (p : Fin n × Fin n) :
    ICount r s {p} = (s.filter fun q => r q p).card := by
  rw [ICount_eq_sum_card_filter_right, Finset.sum_singleton]

/-- The ordered southwest count {lean}`I s t` is the sum, over the left points $`p \in s`, of the
number of points of {lean}`t` strictly northeast of $`p`. -/
theorem I_eq_sum_card_filter (s t : Finset (Fin n × Fin n)) :
    I s t = ∑ p ∈ s, (t.filter fun q => IsSouthWest p q).card :=
  ICount_eq_sum_card_filter _ s t

/-- The ordered southwest count {lean}`I s t` is the sum, over the right points $`q \in t`, of the
number of points of {lean}`s` strictly southwest of $`q`. -/
theorem I_eq_sum_card_filter_right (s t : Finset (Fin n × Fin n)) :
    I s t = ∑ q ∈ t, (s.filter fun p => IsSouthWest p q).card :=
  ICount_eq_sum_card_filter_right _ s t

/-- The ordered southwest count of a single grid point against a point set {lean}`t` is the number
of points of {lean}`t` strictly northeast of it. -/
theorem I_singleton_left (p : Fin n × Fin n) (t : Finset (Fin n × Fin n)) :
    I {p} t = (t.filter fun q => IsSouthWest p q).card :=
  ICount_singleton_left _ p t

/-- The ordered southwest count of a point set {lean}`s` against a single grid point is the number
of points of {lean}`s` strictly southwest of it. -/
theorem I_singleton_right (s : Finset (Fin n × Fin n)) (p : Fin n × Fin n) :
    I s {p} = (s.filter fun q => IsSouthWest q p).card :=
  ICount_singleton_right _ s p

/-- A mixed numerator is the sum, over the left point set, of its singleton-left
contributions. -/
theorem JNumMixed_eq_sum_singleton_left
    (r : (Fin n × Fin n) → (Fin n × Fin n) → Prop) [DecidableRel r]
    (s t : Finset (Fin n × Fin n)) :
    JNumMixed r s t = ∑ p ∈ s, JNumMixed r {p} t := by
  rw [JNumMixed_def, ICount_eq_sum_card_filter, I_eq_sum_card_filter_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by
    rw [JNumMixed_def, ICount_singleton_left, I_singleton_right]

/-- The symmetrized numerator of the {name}`J`-function against a single grid point splits into the
two directed counts: the points of {lean}`t` strictly northeast of the point and the points strictly
southwest of it. -/
theorem JNum_singleton_left (p : Fin n × Fin n) (t : Finset (Fin n × Fin n)) :
    JNum {p} t =
      (t.filter fun q => IsSouthWest p q).card + (t.filter fun q => IsSouthWest q p).card := by
  rw [JNum_def, I_singleton_left, I_singleton_right]

/-- No point of a set is both strictly northeast and strictly southwest of a fixed grid point, so
the two directed neighbor sets are disjoint. -/
private theorem disjoint_filter_isSouthWest (p : Fin n × Fin n) (t : Finset (Fin n × Fin n)) :
    Disjoint (t.filter fun q => IsSouthWest p q) (t.filter fun q => IsSouthWest q p) := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [Finset.mem_filter] at hq hq'
  exact not_isSouthWest_swap hq.2 hq'.2

/-- The symmetrized numerator of the {name}`J`-function against a single grid point is the number of
points of {lean}`t` strictly comparable to it: those either strictly northeast or strictly
southwest. The two directions never overlap, so the two counts combine into a single filter
cardinality. -/
theorem JNum_singleton_left_eq_card (p : Fin n × Fin n) (t : Finset (Fin n × Fin n)) :
    JNum {p} t = (t.filter fun q => IsSouthWest p q ∨ IsSouthWest q p).card := by
  rw [JNum_singleton_left, ← Finset.card_union_of_disjoint (disjoint_filter_isSouthWest p t),
    ← Finset.filter_or]

/-- The {name}`J`-pairing of a single grid point against a point set {lean}`t` is half the number of
points of {lean}`t` strictly comparable to it. -/
theorem J_singleton_left (p : Fin n × Fin n) (t : Finset (Fin n × Fin n)) :
    GridPoint.J {p} t =
      (((t.filter fun q => IsSouthWest p q ∨ IsSouthWest q p).card : ℕ) : ℚ) / 2 := by
  rw [J_def, JNum_singleton_left_eq_card]

/-- Twice the {name}`J`-pairing of a single grid point against a point set {lean}`t` is the number
of points of {lean}`t` strictly comparable to it: in particular this pairing is a half-integer whose
double is a natural number. -/
theorem two_mul_J_singleton_left (p : Fin n × Fin n) (t : Finset (Fin n × Fin n)) :
    2 * GridPoint.J {p} t = ((t.filter fun q => IsSouthWest p q ∨ IsSouthWest q p).card : ℚ) := by
  rw [J_singleton_left]
  ring

end GridPoint

end TauCeti
