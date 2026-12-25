/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Domain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Intersection numbers of boundary chains at crossings

Sarkar's index formulas for Whitney polygons in Heegaard multi-diagrams involve the intersection
numbers $`\partial_a D \cdot \partial_b E` of the parts of the boundaries of two domains on two
curve families $`a` and $`b`. The two $`1`-chains may have endpoints at the crossings of $`a` and
$`b`, so Sarkar averages the intersection numbers of the four small diagonal translates of the first
chain with the second. At a crossing this contributes the sum of the coefficients of $`\partial_a D`
on the two $`a`-arcs there times the sum of the coefficients of $`\partial_b E` on the two
$`b`-arcs, divided by four, with the sign of the crossing. The sum of the coefficients of
$`\partial_a D` times that sign is the change, along the $`b`-curve, of the sum of the
multiplicities of $`D` on the two sides of $`b`, so the intersection number can be computed from the
region labels along $`b` alone, with no record of crossing signs.

This file defines that computation, {forward}`TauCeti.HeegaardRegionSystem.crossingPairing`, for a
curve family with arcs labelled by $`B` and crossings $`\iota : P \to B` with another family. At
compatible crossings ({name}`TauCeti.HeegaardRegionSystem.IsCrossingCompatible`), the same
intersection number can be read along the other family, with the opposite sign
({forward}`TauCeti.HeegaardRegionSystem.crossingPairing_eq_neg`). The intersection numbers of
Heegaard triple and quadruple diagrams are instances of this pairing. Their point measures, the
average multiplicity of a domain at the four corners at a crossing, are instances of
{forward}`TauCeti.HeegaardRegionSystem.crossingPointMeasure`, and the point measures of their
generators are instances of {forward}`TauCeti.HeegaardRegionSystem.sumPointMeasure`.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.crossingPointMeasure`: the corner-averaged multiplicity of
  a domain at the crossings, Sarkar's point measure.
* {forward}`TauCeti.HeegaardRegionSystem.sumPointMeasure`: the sum of a point measure over a family
  of points, such as the points of a generator.
* {forward}`TauCeti.HeegaardRegionSystem.crossingPairing`: the corner-averaged intersection number
  of the boundary parts of two domains on two families, read along the second family.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.crossingPairing_apply`: the defining formula.
* {forward}`TauCeti.HeegaardRegionSystem.crossingPairing_eq_neg`: at compatible crossings, reading
  along either family gives the same number up to sign.
* {forward}`TauCeti.HeegaardRegionSystem.crossingPairing_eq_zero_of_right` and
  {forward}`TauCeti.HeegaardRegionSystem.crossingPairing_eq_zero_of_left`: the pairing vanishes when
  either boundary part is zero.

## References

* S. Sarkar, _Maslov index formulas for Whitney n-gons_, J. Symplectic Geom. *9* (2011),
  [arXiv:math/0609673](https://arxiv.org/abs/math/0609673), §2, the corner-averaged intersection
  numbers.
-/

public section

open Finset

namespace TauCeti

namespace HeegaardRegionSystem

variable {P A B R : Type*}

/-- The point measure at the crossings $`\iota : P \to B` of a curve family with arcs labelled by
{lean}`B`, successor {lean}`next` and side regions {lean}`left` and {lean}`right`, with another
family: the average multiplicity of a domain at the four corners at each crossing, read along the
arcs of the family ending and starting there. -/
def crossingPointMeasure (next : Equiv.Perm B) (left right : B → R) (ι : P → B) :
    (R → ℤ) →+ P → ℚ where
  toFun D p := ((D (left (next.symm (ι p))) + D (right (next.symm (ι p))) +
    (D (left (ι p)) + D (right (ι p))) : ℤ) : ℚ) / 4
  map_zero' := by ext; simp
  map_add' D E := by ext; simp only [Pi.add_apply, Int.cast_add]; ring

theorem crossingPointMeasure_apply (next : Equiv.Perm B) (left right : B → R) (ι : P → B)
    (D : R → ℤ) (p : P) :
    crossingPointMeasure next left right ι D p = ((D (left (next.symm (ι p))) +
      D (right (next.symm (ι p))) + (D (left (ι p)) + D (right (ι p))) : ℤ) : ℚ) / 4 :=
  (rfl)

/-- The point measure $`n_x(D) = \sum_i m(D)(x_i)` of a family of points {lean}`x : Fin n → P`, such
as the points of a generator, for a point measure {lean}`m`. -/
def sumPointMeasure {n : ℕ} (m : (R → ℤ) →+ P → ℚ) (x : Fin n → P) : (R → ℤ) →+ ℚ where
  toFun D := ∑ i, m D (x i)
  map_zero' := by simp
  map_add' D E := by simp only [map_add, Pi.add_apply, sum_add_distrib]

@[simp]
theorem sumPointMeasure_apply {n : ℕ} (m : (R → ℤ) →+ P → ℚ) (x : Fin n → P) (D : R → ℤ) :
    sumPointMeasure m x D = ∑ i, m D (x i) :=
  (rfl)

/-- When the whole surface has point measure one everywhere, it has point measure {lean}`n` at a
family of {lean}`n` points. -/
theorem sumPointMeasure_one {n : ℕ} {m : (R → ℤ) →+ P → ℚ} (hm : m 1 = 1) (x : Fin n → P) :
    sumPointMeasure m x 1 = n := by
  simp only [sumPointMeasure_apply, hm, Pi.one_apply, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

variable [Fintype P]

/-- The intersection number of the boundary parts of two domains at the crossings $`\iota : P \to B`
of a curve family with arcs labelled by {lean}`B`, successor {lean}`next` and side regions
{lean}`left` and {lean}`right`, with another family: at each crossing, the sum of the coefficients
of the boundary of $`E` on the two arcs of the family there, times the change along the family of
the sum of the multiplicities of $`D` on its two sides, summed and divided by four. For curve
families $`a` and $`b`, the pairing along $`b` at the crossings of $`a` with $`b` is Sarkar's
$`\partial_a D \cdot \partial_b E`. -/
def crossingPairing (next : Equiv.Perm B) (left right : B → R) (ι : P → B) :
    (R → ℤ) →+ (R → ℤ) →+ ℚ :=
  AddMonoidHom.mk' (fun D => AddMonoidHom.mk' (fun E =>
    ((∑ p, (E (left (next.symm (ι p))) - E (right (next.symm (ι p))) +
        (E (left (ι p)) - E (right (ι p)))) *
      (D (left (ι p)) + D (right (ι p)) -
        (D (left (next.symm (ι p))) + D (right (next.symm (ι p))))) : ℤ) : ℚ) / 4)
    (fun E E' => by
      rw [← add_div, ← Int.cast_add, ← sum_add_distrib]
      congr 3
      exact funext fun p => by simp only [Pi.add_apply]; ring))
    (fun D D' => by
      ext E
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [← add_div, ← Int.cast_add, ← sum_add_distrib]
      congr 3
      exact funext fun p => by simp only [Pi.add_apply]; ring)

theorem crossingPairing_apply (next : Equiv.Perm B) (left right : B → R) (ι : P → B)
    (D E : R → ℤ) :
    crossingPairing next left right ι D E =
      ((∑ p, (E (left (next.symm (ι p))) - E (right (next.symm (ι p))) +
          (E (left (ι p)) - E (right (ι p)))) *
        (D (left (ι p)) + D (right (ι p)) -
          (D (left (next.symm (ι p))) + D (right (next.symm (ι p))))) : ℤ) : ℚ) / 4 :=
  (rfl)

/-- At compatible crossings, the intersection number $`\partial_a D \cdot \partial_b E` read along
$`b` is minus the pairing read along $`a` with the two domains exchanged: it can be computed from
the coefficients of $`\partial_a D` and the change of the multiplicities of {lean}`E` along $`a`. -/
theorem crossingPairing_eq_neg {aNext : Equiv.Perm A} {aLeft aRight : A → R}
    {bNext : Equiv.Perm B} {bLeft bRight : B → R} {ιa : P → A} {ιb : P → B}
    (h : ∀ p, IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight (ιa p) (ιb p))
    (D E : R → ℤ) :
    crossingPairing bNext bLeft bRight ιb D E = -crossingPairing aNext aLeft aRight ιa E D := by
  rw [crossingPairing_apply, crossingPairing_apply, ← neg_div, ← Int.cast_neg, ← sum_neg_distrib]
  congr 3
  exact funext fun p => by linear_combination (h p).cross_add_cross_eq_zero D E

/-- The pairing vanishes when the second domain has no boundary on the family:
$`\partial_a D \cdot \partial_b E = 0` when $`\partial_b E = 0`. -/
theorem crossingPairing_eq_zero_of_right {next : Equiv.Perm B} {left right : B → R} (ι : P → B)
    {E : R → ℤ} (h : ∀ b, E (left b) = E (right b)) (D : R → ℤ) :
    crossingPairing next left right ι D E = 0 := by
  simp [crossingPairing_apply, h]

/-- At compatible crossings, the pairing vanishes when the first domain has no boundary on the
other family: $`\partial_a D \cdot \partial_b E = 0` when $`\partial_a D = 0`. -/
theorem crossingPairing_eq_zero_of_left {aNext : Equiv.Perm A} {aLeft aRight : A → R}
    {bNext : Equiv.Perm B} {bLeft bRight : B → R} {ιa : P → A} {ιb : P → B}
    (hc : ∀ p, IsCrossingCompatible aNext aLeft aRight bNext bLeft bRight (ιa p) (ιb p))
    {D : R → ℤ} (h : ∀ a, D (aLeft a) = D (aRight a)) (E : R → ℤ) :
    crossingPairing bNext bLeft bRight ιb D E = 0 := by
  rw [crossingPairing_eq_neg hc, crossingPairing_eq_zero_of_right ιa h, neg_zero]

end HeegaardRegionSystem

end TauCeti
