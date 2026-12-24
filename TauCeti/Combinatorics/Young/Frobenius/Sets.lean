/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Young.Frobenius.Coordinates
-- `TauCeti.Data.Finset.Range` and `TauCeti.Data.Finset.Threshold` are imported privately: they
-- supply the lemmas on lower sets of naturals and the counting lemmas for `#{x ∈ A | t ≤ x}`,
-- used only in proofs.
import TauCeti.Data.Finset.Range
import TauCeti.Data.Finset.Threshold
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius coordinates in set form

Let $`r` be the Durfee size of a Young diagram $`\mu`. The Frobenius coordinates of $`\mu` in set
form are the finite sets
$`\operatorname{frobeniusArms}(\mu) = \{\operatorname{rowLen}(i) - i - 1 \mid i < r\}` and
$`\operatorname{frobeniusLegs}(\mu) = \operatorname{frobeniusArms}(\mu^T)`, the values of the arm
and leg lengths of the diagonal cells. Both have $`r` elements, since the arm and leg lengths
strictly decrease down the diagonal, and $`|\mu| = \sum A + \sum B + r` for
{forward_lean (ns := YoungDiagram)}`A = frobeniusArms μ`,
{forward_lean (ns := YoungDiagram)}`B = frobeniusLegs μ`.

The sets determine the diagram: the cell $`(i, i + t)` on or above the diagonal lies in $`\mu`
exactly when more than $`i` elements of $`A` are at least $`t`, and the cell $`(i + t, i)` on or
below it exactly when more than $`i` elements of $`B` are at least $`t`. Conversely, for every pair
$`(A, B)` of finite sets of naturals with $`\#A = \#B` these conditions define a Young diagram with
Frobenius coordinates $`(A, B)`. So Frobenius coordinates identify Young diagrams with pairs of
finite sets of naturals of equal cardinality.

## Main definitions

* {forward}`YoungDiagram.frobeniusArms`, {forward}`YoungDiagram.frobeniusLegs`: the Frobenius
  coordinates in set form.
* {forward}`YoungDiagram.frobeniusSetsEquiv`: Young diagrams are equivalent to pairs of finite sets
  of naturals of equal cardinality.

## Main results

* {forward}`YoungDiagram.frobeniusArms_eq_image_armLength`,
  {forward}`YoungDiagram.frobeniusLegs_eq_image_legLength`: the sets are the values of the arm and
  leg lengths of the diagonal cells.
* {forward}`YoungDiagram.card_frobeniusArms`, {forward}`YoungDiagram.card_frobeniusLegs`: both sets
  have $`r` elements.
* {forward}`YoungDiagram.card_eq_sum_frobeniusArms_add_sum_frobeniusLegs`: the size of a diagram.
* {forward}`YoungDiagram.mk_add_mem_iff_lt_card_filter_frobeniusArms`,
  {forward}`YoungDiagram.add_mk_mem_iff_lt_card_filter_frobeniusLegs`: the cells of a diagram in
  terms of its Frobenius coordinates.
* {forward}`YoungDiagram.frobeniusArms_frobeniusLegs_injective`: the two sets determine the diagram.
* {forward}`YoungDiagram.exists_frobenius_eq`: every pair of finite sets of naturals of equal
  cardinality is the pair of Frobenius coordinates of a diagram.

## References

* R. P. Stanley, _Enumerative Combinatorics_, vol. 1, 2nd ed., Cambridge University Press, 2012,
  p. 65 (the rank of a partition), and Exercise 1.70(a), p. 115, with its solution and
  Figure 1.33, p. 161 (the Frobenius notation).
* The construction of a diagram from its Frobenius coordinates generalizes the symmetric case
  $`(T \mid T)` of B. Braams, lean-COMB ({url}`https://github.com/bjbraams/lean-COMB`), file
  [COMB/Partitions/SelfConjugate.lean](https://github.com/bjbraams/lean-COMB/blob/main/COMB/Partitions/SelfConjugate.lean).
-/

public section

open Finset

namespace YoungDiagram

/-! ### Frobenius coordinates in set form -/

/-- The arms of the diagonal hooks of {lean}`μ`, as a finite set: the numbers
$`\operatorname{rowLen}(i) - i - 1` for {forward_lean}`i < durfeeSize μ`, the arm lengths of the
diagonal cells. -/
def frobeniusArms (μ : YoungDiagram) : Finset ℕ :=
  (range μ.durfeeSize).image fun i => μ.rowLen i - i - 1

/-- The legs of the diagonal hooks of {lean}`μ`, as a finite set: the arms of the transpose, which
are the leg lengths of the diagonal cells. -/
def frobeniusLegs (μ : YoungDiagram) : Finset ℕ :=
  frobeniusArms μ.transpose

/-- Unfolding lemma for {name}`frobeniusArms`. -/
theorem frobeniusArms_def (μ : YoungDiagram) :
    frobeniusArms μ = (range μ.durfeeSize).image fun i => μ.rowLen i - i - 1 :=
  (rfl)

/-- Unfolding lemma for {name}`frobeniusLegs`. -/
theorem frobeniusLegs_def (μ : YoungDiagram) : frobeniusLegs μ = frobeniusArms μ.transpose :=
  (rfl)

/-- A number is a Frobenius arm of {lean}`μ` if it is $`\operatorname{rowLen}(i) - i - 1` for a row
$`i` meeting the diagonal inside {lean}`μ`. -/
theorem mem_frobeniusArms {μ : YoungDiagram} {a : ℕ} :
    a ∈ frobeniusArms μ ↔ ∃ i < μ.durfeeSize, μ.rowLen i - i - 1 = a := by
  simp [frobeniusArms_def]

/-- The arms in set form are the arm lengths {forward_lean}`armLength μ (i, i)` of the diagonal
cells. -/
theorem frobeniusArms_eq_image_armLength (μ : YoungDiagram) :
    frobeniusArms μ = (range μ.durfeeSize).image fun i => μ.armLength (i, i) := by
  simp [frobeniusArms_def, armLength_def]

/-- The legs in set form are the leg lengths {forward_lean}`legLength μ (i, i)` of the diagonal
cells. -/
theorem frobeniusLegs_eq_image_legLength (μ : YoungDiagram) :
    frobeniusLegs μ = (range μ.durfeeSize).image fun i => μ.legLength (i, i) := by
  simp [frobeniusLegs_def, frobeniusArms_def, legLength_def]

/-- The first coordinates of the Frobenius list form the set of diagonal arm lengths. -/
theorem toFinset_map_fst_frobeniusCoordinates (μ : YoungDiagram) :
    (μ.frobeniusCoordinates.map Prod.fst).toFinset = μ.frobeniusArms := by
  rw [frobeniusArms_eq_image_armLength]
  ext t
  simp [mem_frobeniusCoordinates]

/-- The second coordinates of the Frobenius list form the set of diagonal leg lengths. -/
theorem toFinset_map_snd_frobeniusCoordinates (μ : YoungDiagram) :
    (μ.frobeniusCoordinates.map Prod.snd).toFinset = μ.frobeniusLegs := by
  rw [frobeniusLegs_eq_image_legLength]
  ext t
  simp [mem_frobeniusCoordinates]

/-- A number is a Frobenius leg of {lean}`μ` if it is $`\operatorname{colLen}(j) - j - 1` for a
column $`j` meeting the diagonal inside {lean}`μ`. -/
theorem mem_frobeniusLegs {μ : YoungDiagram} {b : ℕ} :
    b ∈ frobeniusLegs μ ↔ ∃ j < μ.durfeeSize, μ.colLen j - j - 1 = b := by
  simp [frobeniusLegs_def, frobeniusArms_def]

/-- Transposition turns the arms into the legs. -/
@[simp]
theorem frobeniusArms_transpose (μ : YoungDiagram) :
    frobeniusArms μ.transpose = frobeniusLegs μ :=
  (rfl)

/-- Transposition turns the legs into the arms. -/
@[simp]
theorem frobeniusLegs_transpose (μ : YoungDiagram) :
    frobeniusLegs μ.transpose = frobeniusArms μ := by
  rw [frobeniusLegs_def, transpose_transpose]

/-- There are {lean}`durfeeSize μ` Frobenius arms, since the arm lengths of the diagonal cells
strictly decrease. -/
@[simp]
theorem card_frobeniusArms (μ : YoungDiagram) : #(frobeniusArms μ) = μ.durfeeSize := by
  rw [frobeniusArms_eq_image_armLength, card_image_of_injOn μ.injOn_armLength_diag, card_range]

/-- There are {lean}`durfeeSize μ` Frobenius legs. -/
@[simp]
theorem card_frobeniusLegs (μ : YoungDiagram) : #(frobeniusLegs μ) = μ.durfeeSize := by
  rw [← frobeniusArms_transpose, card_frobeniusArms, durfeeSize_transpose]

/-- *The size of a diagram in Frobenius coordinates*: $`|\mu| = \sum A + \sum B + \#A` for the arms
$`A` and the legs $`B` of {lean}`μ`. -/
theorem card_eq_sum_frobeniusArms_add_sum_frobeniusLegs (μ : YoungDiagram) :
    μ.card = ∑ a ∈ frobeniusArms μ, a + ∑ b ∈ frobeniusLegs μ, b + #(frobeniusArms μ) := by
  rw [card_frobeniusArms, frobeniusArms_eq_image_armLength, frobeniusLegs_eq_image_legLength,
    sum_image μ.injOn_armLength_diag, sum_image μ.injOn_legLength_diag,
    card_eq_durfeeSize_add_sum_armLength_add_sum_legLength]
  omega

/-! ### The cells of a diagram in terms of its Frobenius coordinates -/

/-- The cell $`(i, i + t)` lies in {lean}`μ` exactly when more than {lean}`i` Frobenius arms of
{lean}`μ` are at least {lean}`t`. -/
theorem mk_add_mem_iff_lt_card_filter_frobeniusArms (μ : YoungDiagram) (i t : ℕ) :
    (i, i + t) ∈ μ ↔ i < #{a ∈ frobeniusArms μ | t ≤ a} := by
  have hcard : #{a ∈ frobeniusArms μ | t ≤ a} = #{k ∈ range μ.durfeeSize | (k, k + t) ∈ μ} := by
    rw [frobeniusArms_eq_image_armLength, filter_image,
      card_image_of_injOn (μ.injOn_armLength_diag.mono (coe_subset.2 (filter_subset _ _)))]
    refine congrArg card (filter_congr fun k hk ↦ ?_)
    rw [mk_mem_iff_of_le μ (Nat.le_add_right k t)]
    simp only [mem_range.1 hk, true_and]
    omega
  rw [hcard, ← mem_iff_lt_card_of_isLowerSet, mem_filter, mem_range, iff_and_self]
  · exact fun h ↦ (mk_mem_iff_lt_durfeeSize μ i).1 (μ.up_left_mem le_rfl (Nat.le_add_right i t) h)
  · intro k k' hk' hk
    rw [mem_coe, mem_filter, mem_range] at hk ⊢
    exact ⟨hk'.trans_lt hk.1, μ.up_left_mem hk' (by omega) hk.2⟩

/-- The cell $`(i + t, i)` lies in {lean}`μ` exactly when more than {lean}`i` Frobenius legs of
{lean}`μ` are at least {lean}`t`. -/
theorem add_mk_mem_iff_lt_card_filter_frobeniusLegs (μ : YoungDiagram) (i t : ℕ) :
    (i + t, i) ∈ μ ↔ i < #{b ∈ frobeniusLegs μ | t ≤ b} := by
  rw [← frobeniusArms_transpose, ← mk_add_mem_iff_lt_card_filter_frobeniusArms, mem_transpose,
    Prod.swap_prod_mk]

/-- *Injectivity.* The Frobenius arms and legs determine the diagram. -/
theorem frobeniusArms_frobeniusLegs_injective :
    Function.Injective fun μ : YoungDiagram ↦ (frobeniusArms μ, frobeniusLegs μ) := by
  intro μ ν h
  simp only [Prod.mk.injEq] at h
  refine YoungDiagram.ext (Finset.ext fun c ↦ ?_)
  obtain ⟨i, j⟩ := c
  rw [mem_cells, mem_cells]
  rcases le_total i j with hij | hij
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [mk_add_mem_iff_lt_card_filter_frobeniusArms, mk_add_mem_iff_lt_card_filter_frobeniusArms,
      h.1]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [add_mk_mem_iff_lt_card_filter_frobeniusLegs, add_mk_mem_iff_lt_card_filter_frobeniusLegs,
      h.2]

/-! ### Surjectivity -/

/-- The cells $`(i, j)` of the diagram with Frobenius coordinates $`(A \mid B)`: on or above the
diagonal when more than $`i` elements of {lean}`A` are at least $`j - i`, on or below it when more
than $`j` elements of {lean}`B` are at least $`i - j`. -/
private def FrobeniusCell (A B : Finset ℕ) (c : ℕ × ℕ) : Prop :=
  c.1 ≤ c.2 ∧ c.1 < #{x ∈ A | c.2 - c.1 ≤ x} ∨ c.2 ≤ c.1 ∧ c.2 < #{x ∈ B | c.1 - c.2 ≤ x}

/-- Membership of a cell is decidable. -/
private instance (A B : Finset ℕ) : DecidablePred (FrobeniusCell A B) := fun _ => by
  unfold FrobeniusCell
  infer_instance

/-- The cells on and above the diagonal: $`(i, i + t)` is a cell when more than {lean}`i` elements
of {lean}`A` are at least {lean}`t`. -/
private theorem frobeniusCell_add_iff {A B : Finset ℕ} (h : #A = #B) (i t : ℕ) :
    FrobeniusCell A B (i, i + t) ↔ i < #{x ∈ A | t ≤ x} := by
  unfold FrobeniusCell
  dsimp only
  rw [Nat.add_sub_cancel_left]
  rcases t with _ | t
  · simp only [add_zero, le_refl, true_and, Nat.sub_self,
      filter_true_of_mem fun _ _ ↦ Nat.zero_le _, h, or_self]
  · have : ¬i + (t + 1) ≤ i := by omega
    simp only [this, false_and, or_false, Nat.le_add_right, true_and]

/-- Swapping {lean}`A` and {lean}`B` transposes the cells. -/
private theorem frobeniusCell_swap {A B : Finset ℕ} {c : ℕ × ℕ} :
    FrobeniusCell A B c ↔ FrobeniusCell B A c.swap := by
  unfold FrobeniusCell
  rw [Prod.fst_swap, Prod.snd_swap, or_comm]

/-- The cells of the diagram with Frobenius coordinates $`(A \mid B)` lie in a bounded box. -/
private theorem frobeniusCell_lt {A B : Finset ℕ} {c : ℕ × ℕ} (hc : FrobeniusCell A B c) :
    c.1 < #A + #B + A.sup id + B.sup id + 1 ∧ c.2 < #A + #B + A.sup id + B.sup id + 1 := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    have := lt_card_and_le_sup_of_lt_card_filter_le h2 <;> omega

/-- When {lean}`#A = #B` and more than {lean}`i` elements of {lean}`A` are at least $`j - i`, as for
a cell $`(i, j)` on or above the diagonal, every $`(i', j') \le (i, j)` is a cell of the diagram
with Frobenius coordinates $`(A \mid B)`: the bound
{name}`Finset.card_filter_le_le_card_filter_le_add` replaces the strict decrease of the sorted sets.
-/
private theorem frobeniusCell_of_le_of_lt_card_filter {A B : Finset ℕ} (h : #A = #B)
    {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) (hc : i < #{x ∈ A | j - i ≤ x}) :
    FrobeniusCell A B (i', j') := by
  have hA : #{x ∈ A | j - i ≤ x} ≤ #A := card_filter_le _ _
  have f1 : #{x ∈ A | j - i' ≤ x} ≤ #{x ∈ A | j' - i' ≤ x} :=
    antitone_card_filter_le A (by omega)
  have f2 := card_filter_le_le_card_filter_le_add A (j - i) (j - i')
  have f3 := card_filter_le_le_card_filter_le_add B 0 (i' - j')
  rw [filter_true_of_mem fun _ _ ↦ Nat.zero_le _] at f3
  unfold FrobeniusCell
  dsimp only
  omega

/-- The cells of the diagram with Frobenius coordinates $`(A \mid B)` form a lower set when
{lean}`#A = #B`. The cells below the diagonal reduce to those above it by
{name}`frobeniusCell_swap`. -/
private theorem frobeniusCell_of_le {A B : Finset ℕ} (h : #A = #B) {i j i' j' : ℕ} (hi : i' ≤ i)
    (hj : j' ≤ j) (hc : FrobeniusCell A B (i, j)) : FrobeniusCell A B (i', j') := by
  rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
  · exact frobeniusCell_of_le_of_lt_card_filter h hi hj hc
  · exact frobeniusCell_swap.2 (frobeniusCell_of_le_of_lt_card_filter h.symm hj hi hc)

/-- The diagram with Frobenius coordinates $`(A \mid B)`, for {lean}`#A = #B`. -/
private def frobeniusDiagram (A B : Finset ℕ) (h : #A = #B) : YoungDiagram where
  cells := {c ∈ range (#A + #B + A.sup id + B.sup id + 1) ×ˢ
    range (#A + #B + A.sup id + B.sup id + 1) | FrobeniusCell A B c}
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ hc
    rw [mem_coe, mem_filter] at hc ⊢
    have hb := frobeniusCell_of_le h hi hj hc.2
    exact ⟨mem_product.2 ⟨mem_range.2 (frobeniusCell_lt hb).1, mem_range.2 (frobeniusCell_lt hb).2⟩,
      hb⟩

/-- The cells of {lean}`frobeniusDiagram A B h` are the cells of {lean}`FrobeniusCell A B`. -/
private theorem mem_frobeniusDiagram {A B : Finset ℕ} {h : #A = #B} {c : ℕ × ℕ} :
    c ∈ frobeniusDiagram A B h ↔ FrobeniusCell A B c := by
  rw [← mem_cells]
  simp only [frobeniusDiagram, mem_filter, mem_product, mem_range]
  exact ⟨And.right, fun hc => ⟨frobeniusCell_lt hc, hc⟩⟩

/-- A diagram whose cells $`(i, i + t)` on and above the diagonal are those with $`i` less than the
number of elements of {lean}`A` that are at least $`t` has Frobenius arms {lean}`A`. -/
private theorem frobeniusArms_eq_of_forall {μ : YoungDiagram} {A : Finset ℕ}
    (hμ : ∀ i t, (i, i + t) ∈ μ ↔ i < #{x ∈ A | t ≤ x}) : frobeniusArms μ = A :=
  eq_of_forall_card_filter_le_eq fun t ↦ eq_of_forall_lt_iff fun i ↦ by
    rw [← mk_add_mem_iff_lt_card_filter_frobeniusArms, hμ]

/-- The diagram with Frobenius coordinates $`(A \mid B)` has arms {lean}`A`. -/
private theorem frobeniusArms_frobeniusDiagram {A B : Finset ℕ} (h : #A = #B) :
    frobeniusArms (frobeniusDiagram A B h) = A :=
  frobeniusArms_eq_of_forall fun i t ↦ by rw [mem_frobeniusDiagram, frobeniusCell_add_iff h]

/-- The diagram with Frobenius coordinates $`(A \mid B)` has legs {lean}`B`. -/
private theorem frobeniusLegs_frobeniusDiagram {A B : Finset ℕ} (h : #A = #B) :
    frobeniusLegs (frobeniusDiagram A B h) = B := by
  rw [frobeniusLegs_def]
  refine frobeniusArms_eq_of_forall fun i t ↦ ?_
  rw [mem_transpose, Prod.swap_prod_mk, mem_frobeniusDiagram, frobeniusCell_swap,
    Prod.swap_prod_mk, frobeniusCell_add_iff h.symm]

/-- *Frobenius coordinates in set form* identify Young diagrams with pairs of finite sets of
naturals of equal cardinality. -/
def frobeniusSetsEquiv : YoungDiagram ≃ {p : Finset ℕ × Finset ℕ // #p.1 = #p.2} where
  toFun μ := ⟨(frobeniusArms μ, frobeniusLegs μ), by rw [card_frobeniusArms, card_frobeniusLegs]⟩
  invFun p := frobeniusDiagram p.val.1 p.val.2 p.property
  left_inv μ := frobeniusArms_frobeniusLegs_injective
    (Prod.ext (frobeniusArms_frobeniusDiagram _) (frobeniusLegs_frobeniusDiagram _))
  right_inv p :=
    Subtype.ext (Prod.ext (frobeniusArms_frobeniusDiagram _) (frobeniusLegs_frobeniusDiagram _))

/-- The pair attached to {lean}`μ` by {name}`frobeniusSetsEquiv` is its pair of Frobenius arms and
legs. -/
@[simp]
theorem coe_frobeniusSetsEquiv (μ : YoungDiagram) :
    (frobeniusSetsEquiv μ : Finset ℕ × Finset ℕ) = (frobeniusArms μ, frobeniusLegs μ) :=
  (rfl)

/-- The diagram attached to a pair $`(A, B)` by {lean}`frobeniusSetsEquiv.symm` has arms $`A`. -/
@[simp]
theorem frobeniusArms_frobeniusSetsEquiv_symm (p : {p : Finset ℕ × Finset ℕ // #p.1 = #p.2}) :
    frobeniusArms (frobeniusSetsEquiv.symm p) = p.val.1 :=
  frobeniusArms_frobeniusDiagram p.property

/-- The diagram attached to a pair $`(A, B)` by {lean}`frobeniusSetsEquiv.symm` has legs $`B`. -/
@[simp]
theorem frobeniusLegs_frobeniusSetsEquiv_symm (p : {p : Finset ℕ × Finset ℕ // #p.1 = #p.2}) :
    frobeniusLegs (frobeniusSetsEquiv.symm p) = p.val.2 :=
  frobeniusLegs_frobeniusDiagram p.property

/-- Every pair $`(A, B)` of finite sets of naturals of equal cardinality is the pair of Frobenius
coordinates of a Young diagram. -/
theorem exists_frobenius_eq {A B : Finset ℕ} (h : #A = #B) :
    ∃ μ : YoungDiagram, frobeniusArms μ = A ∧ frobeniusLegs μ = B :=
  ⟨frobeniusSetsEquiv.symm ⟨(A, B), h⟩, frobeniusArms_frobeniusSetsEquiv_symm _,
    frobeniusLegs_frobeniusSetsEquiv_symm _⟩

end YoungDiagram
