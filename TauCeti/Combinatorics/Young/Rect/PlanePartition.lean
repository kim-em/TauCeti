/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Rect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Plane partitions in a box and rectangular semistandard tableaux

A plane partition in the $`a \times b \times c` box is a function
$`\pi : \operatorname{Fin}(a) \times \operatorname{Fin}(b) \to \operatorname{Fin}(c + 1)` that is
weakly decreasing in each argument, that is, antitone for the componentwise order: a stack of unit
cubes in the box, $`\pi (i, j)` cubes high over the square $`(i, j)`. Its size
$`|\pi| = \sum \pi(i, j)` is the number of cubes.

Turning $`\pi` by a half turn and adding $`i` to every entry of row $`i` makes its rows weakly
increasing and its columns strictly increasing. This identifies the plane partitions in the
$`a \times b \times c` box with the semistandard tableaux of the rectangular shape
{forward_lean}`YoungDiagram.rect a b` written in the alphabet $`\{0, \ldots, a + c - 1\}`, the entry
at $`(i, j)` being $`\pi (a - 1 - i, b - 1 - j) + i`. The entries of the tableau of $`\pi` add up to
$`|\pi| + \sum_{(i, j) \in \operatorname{rect}(a, b)} i`, which makes the principal specialization
of the Schur polynomial of the rectangle equal to
$`q^{\sum_{(i, j) \in \operatorname{rect}(a, b)} i}` times the generating function of the plane
partitions by size.

## Main definitions

* {forward_lean}`TauCeti.PlanePartition a b c`: the plane partitions in the $`a \times b \times c`
  box.
* {forward_lean}`TauCeti.BoundedSSYT.planePartitionEquiv a b c`: the equivalence with
  {forward_lean}`TauCeti.BoundedSSYT (a + c) (YoungDiagram.rect a b)`.

## Main results

* {forward}`TauCeti.BoundedSSYT.planePartitionEquiv_apply_entry` and
  {forward}`TauCeti.BoundedSSYT.val_planePartitionEquiv_symm_apply`: the entries of the tableau of a
  plane partition, and the values of the plane partition of a tableau.
* {forward}`TauCeti.BoundedSSYT.sum_planePartitionEquiv_entry`: the entries of the tableau of $`\pi`
  add up to $`|\pi| + \sum_{(i, j) \in \operatorname{rect}(a, b)} i`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Examples.
* R. P. Stanley, _Enumerative Combinatorics_, Vol. 2, Sections 7.20 and 7.21.
-/

public section

open Finset

namespace TauCeti

/-- A *plane partition in the $`a \times b \times c` box*: a function
{lean}`Fin a × Fin b → Fin (c + 1)` that is weakly decreasing in each argument, that is, antitone
for the componentwise order on {lean}`Fin a × Fin b`. Its size is the sum $`\sum_p \pi(p)` of
its values. -/
abbrev PlanePartition (a b c : ℕ) : Type :=
  {π : Fin a × Fin b → Fin (c + 1) // Antitone π}

variable {a b c : ℕ}

namespace PlanePartition

/-- The tableau of a plane partition: the entry at $`(i, j)` is $`\pi (a - 1 - i, b - 1 - j) + i`.
-/
private def toSSYT (π : PlanePartition a b c) :
    SemistandardYoungTableau (YoungDiagram.rect a b) where
  entry i j := if h : i < a ∧ j < b then (π.val (Fin.rev ⟨i, h.1⟩, Fin.rev ⟨j, h.2⟩) : ℕ) + i else 0
  row_weak' {i j₁ j₂} hj hcell := by
    obtain ⟨hi, hj₂⟩ := YoungDiagram.mem_rect.1 hcell
    simp only [hi, hj₂, hj.trans hj₂, and_self, dite_true, add_le_add_iff_right, Fin.val_fin_le]
    exact π.property ⟨le_rfl, Fin.rev_le_rev.2 (Fin.le_def.2 hj.le)⟩
  col_strict' {i₁ i₂ j} hi hcell := by
    obtain ⟨hi₂, hj⟩ := YoungDiagram.mem_rect.1 hcell
    simp only [hi₂, hj, hi.trans hi₂, and_self, dite_true]
    have : π.val (Fin.rev ⟨i₁, hi.trans hi₂⟩, Fin.rev ⟨j, hj⟩) ≤
        π.val (Fin.rev ⟨i₂, hi₂⟩, Fin.rev ⟨j, hj⟩) :=
      π.property ⟨Fin.rev_le_rev.2 (Fin.le_def.2 hi.le), le_rfl⟩
    rw [Fin.le_def] at this
    omega
  zeros' {i j} hnot := dite_eq_right (YoungDiagram.mem_rect.not.1 hnot)

private theorem toSSYT_apply (π : PlanePartition a b c) (i j : ℕ) :
    toSSYT π i j =
      if h : i < a ∧ j < b then (π.val (Fin.rev ⟨i, h.1⟩, Fin.rev ⟨j, h.2⟩) : ℕ) + i else 0 :=
  (rfl)

/-- The tableau of a plane partition, written in the alphabet $`\{0, \ldots, a + c - 1\}`. -/
private def toBoundedSSYT (π : PlanePartition a b c) :
    BoundedSSYT (a + c) (YoungDiagram.rect a b) :=
  ⟨toSSYT π, fun i j hcell => by
    obtain ⟨hi, hj⟩ := YoungDiagram.mem_rect.1 hcell
    rw [toSSYT_apply, dite_eq_left ⟨hi, hj⟩]
    have := (π.val (Fin.rev ⟨i, hi⟩, Fin.rev ⟨j, hj⟩)).isLt
    omega⟩

private theorem toBoundedSSYT_entry (π : PlanePartition a b c) (i j : ℕ) :
    (toBoundedSSYT π).val i j =
      if h : i < a ∧ j < b then (π.val (Fin.rev ⟨i, h.1⟩, Fin.rev ⟨j, h.2⟩) : ℕ) + i else 0 :=
  (rfl)

/-- The value at $`(i, j)` of the plane partition of a tableau {lean}`T`: the entry of {lean}`T` at
$`(a - 1 - i, b - 1 - j)` minus its row index $`a - 1 - i`. -/
private def ofBoundedSSYT (T : BoundedSSYT (a + c) (YoungDiagram.rect a b)) :
    PlanePartition a b c :=
  ⟨fun p => ⟨T.val p.1.rev p.2.rev - p.1.rev, by
    -- the entry `T r j` is at least `a - 1 - r` below the entry `T (a - 1) j < a + c`
    have hcell : (a - 1, (p.2.rev : ℕ)) ∈ YoungDiagram.rect a b :=
      YoungDiagram.mem_rect.2 ⟨Nat.sub_one_lt_of_lt p.1.isLt, p.2.rev.isLt⟩
    have := T.entry_lt hcell
    have := T.val.entry_add_sub_le_entry (Nat.le_sub_one_of_lt p.1.rev.isLt) hcell
    omega⟩,
  fun p₁ p₂ hp => by
    -- with `r₂ ≤ r₁` and `j₂ ≤ j₁` the reversed indices: `T r₂ j₂ + (r₁ - r₂) ≤ T r₁ j₁`
    have h₁ := T.val.entry_add_sub_le_entry (Fin.le_def.1 (Fin.rev_le_rev.2 hp.1))
      (YoungDiagram.mk_val_mem_rect p₁.1.rev p₂.2.rev)
    have h₂ := T.val.row_weak_of_le (Fin.le_def.1 (Fin.rev_le_rev.2 hp.2))
      (YoungDiagram.mk_val_mem_rect p₁.1.rev p₁.2.rev)
    have h₃ := T.val.le_entry (YoungDiagram.mk_val_mem_rect p₂.1.rev p₂.2.rev)
    rw [Fin.le_def]
    dsimp only
    omega⟩

private theorem val_ofBoundedSSYT_apply (T : BoundedSSYT (a + c) (YoungDiagram.rect a b))
    (p : Fin a × Fin b) :
    ((ofBoundedSSYT T).val p : ℕ) = T.val p.1.rev p.2.rev - p.1.rev :=
  (rfl)

end PlanePartition

namespace BoundedSSYT

open PlanePartition in
/-- *Plane partitions in a box are rectangular semistandard tableaux.* The plane partitions in the
$`a \times b \times c` box correspond to the semistandard tableaux of shape
{lean}`YoungDiagram.rect a b` in the alphabet $`\{0, \ldots, a + c - 1\}`: the tableau of $`\pi` has
entry $`\pi (a - 1 - i, b - 1 - j) + i` at the cell $`(i, j)`. -/
def planePartitionEquiv (a b c : ℕ) :
    PlanePartition a b c ≃ BoundedSSYT (a + c) (YoungDiagram.rect a b) where
  toFun := toBoundedSSYT
  invFun := ofBoundedSSYT
  left_inv π := by
    refine Subtype.ext (funext fun p => Fin.ext ?_)
    rw [val_ofBoundedSSYT_apply, toBoundedSSYT_entry, dite_eq_left ⟨p.1.rev.isLt, p.2.rev.isLt⟩]
    simp only [Fin.eta, Fin.rev_rev, add_tsub_cancel_right]
  right_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j => ?_)
    rw [toBoundedSSYT_entry]
    by_cases h : i < a ∧ j < b
    · rw [dite_eq_left h, val_ofBoundedSSYT_apply]
      have := T.val.le_entry (YoungDiagram.mem_rect.2 h)
      simp only [Fin.rev_rev]
      omega
    · exact (dite_eq_right h).trans (T.val.zeros (YoungDiagram.mem_rect.not.2 h)).symm

/-- The entry of the tableau of a plane partition {lean}`π` at a cell $`(i, j)` of the rectangle is
$`\pi (a - 1 - i, b - 1 - j) + i`. -/
@[simp]
theorem planePartitionEquiv_apply_entry (π : PlanePartition a b c) (i : Fin a) (j : Fin b) :
    (planePartitionEquiv a b c π).val i j = (π.val (i.rev, j.rev) : ℕ) + i :=
  (PlanePartition.toBoundedSSYT_entry π i j).trans (dite_eq_left ⟨i.isLt, j.isLt⟩)

/-- The value at $`(i, j)` of the plane partition of a rectangular tableau {lean}`T` is the entry of
{lean}`T` at $`(a - 1 - i, b - 1 - j)` minus $`a - 1 - i`. -/
@[simp]
theorem val_planePartitionEquiv_symm_apply (T : BoundedSSYT (a + c) (YoungDiagram.rect a b))
    (p : Fin a × Fin b) :
    (((planePartitionEquiv a b c).symm T).val p : ℕ) = T.val p.1.rev p.2.rev - p.1.rev :=
  (rfl)

/-- *The entries of the tableau of a plane partition* {lean}`π` in the $`a \times b \times c` box
add up to $`|\pi| + \sum_{(i, j) \in \operatorname{rect}(a, b)} i`: the cell $`(i, j)` carries
$`\pi (a - 1 - i, b - 1 - j) + i`, and the half turn permutes the cells. -/
theorem sum_planePartitionEquiv_entry (π : PlanePartition a b c) :
    ∑ x ∈ (YoungDiagram.rect a b).cells, (planePartitionEquiv a b c π).val x.1 x.2 =
      ∑ p, (π.val p : ℕ) + ∑ x ∈ (YoungDiagram.rect a b).cells, x.1 := by
  rw [YoungDiagram.sum_cells_rect, YoungDiagram.sum_cells_rect]
  simp only [planePartitionEquiv_apply_entry, sum_add_distrib]
  congr 1
  exact Equiv.sum_comp (Fin.revPerm.prodCongr Fin.revPerm) fun p => (π.val p : ℕ)

end BoundedSSYT

end TauCeti
