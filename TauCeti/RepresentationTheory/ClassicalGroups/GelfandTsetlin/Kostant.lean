/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finset.Pairs
public import TauCeti.Combinatorics.VectorPartition.Basic
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.TypeA
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Weight
import scripts.DocRoles

set_option doc.verso true

/-!
# Gelfand–Tsetlin patterns near the highest weight and the Kostant partition function

Let $`P` be a Gelfand–Tsetlin pattern for $`\operatorname{GL} n` with top row $`l`. Going down one
row in the column of entries $`\lambda_{i,\cdot}` decreases the entry by a nonnegative amount, and
these decrements, read off the pairs $`i < j`,

$`d(P)_{i,j} = \lambda_{i,j+1} - \lambda_{i,j}`

({forward}`TauCeti.GTPattern.rowDifference`), are indexed exactly like the positive roots
$`e_i - e_j` of $`\operatorname{GL} n`. They telescope: the simple-root coordinates of
$`l - \operatorname{wt}(P)` are the coordinates of $`\sum_{i<j} d(P)_{i,j} (e_i - e_j)`, that is

$`\operatorname{intervalMatrix}(n) \cdot d(P) = \left(k \mapsto \sum_{i \le k} (l_i - \operatorname{wt}(P)_i)\right)`

({forward}`TauCeti.GTPattern.intervalMatrix_mulVec_rowDifference`). Since a pattern is recovered
from its top row and its row differences, a pattern of weight $`l - \zeta` gives a vector partition,
by the columns of the interval matrix, of the simple-root coordinates $`(\sum_{i \le k} \zeta_i)_k`
of $`\zeta`, and distinct patterns give distinct partitions
({forward}`TauCeti.GTPattern.toVectorPartition_injective`).

The row differences only record half of the interlacing inequalities, namely
$`\lambda_{i,j} \le \lambda_{i,j+1}`; the other half, $`\lambda_{i+1,j+1} \le \lambda_{i,j}`, is
dropped. Every entry of $`P` is at most the top-row entry above it and at least $`l_i` minus the
total of the row differences, which is at most the height $`\sum_k \sum_{i \le k} \zeta_i` of
$`\zeta`. So the dropped inequalities hold automatically once every adjacent gap $`l_i - l_{i+1}` of
the top row is at least that height, and then, for $`\zeta` of total sum zero (an element of the
root lattice), the weight fiber is in bijection with the vector partitions
({forward}`TauCeti.GTPattern.rowWeightFiberEquivVectorPartitions`). Through the type-A
identification of the Kostant partition function with the interval-matrix count, the multiplicity of
the weight $`l - \zeta` in the Gelfand–Tsetlin count is then the number of ways of writing $`\zeta`
as a sum of positive roots ({forward}`TauCeti.GTPattern.card_topRow_rowWeight_eq_kostantPartition`).
The threshold is uniform only for the single fiber of $`\zeta`; no statement about all fibers
simultaneously is made.

## Main definitions

* {forward}`TauCeti.GTPattern.rowDifference`: the row differences of a pattern, indexed by positive
  roots.
* {forward}`TauCeti.GTPattern.toVectorPartition`: the row differences of a pattern of weight
  $`l - \zeta`, as a vector partition of the simple-root coordinates of $`\zeta`.

## Main results

* {forward}`TauCeti.GTPattern.intervalMatrix_mulVec_rowDifference`: the row differences sum, along
  the columns of the interval matrix, to the simple-root coordinates of $`l - \operatorname{wt}(P)`.
* {forward}`TauCeti.GTPattern.toVectorPartition_injective` and
  {forward}`TauCeti.GTPattern.card_topRow_rowWeight_le_vectorPartitionCount`: the weight
  multiplicity is at most the vector partition count, for every top row.
* {forward}`TauCeti.GTPattern.rowWeightFiberEquivVectorPartitions` and
  {forward}`TauCeti.GTPattern.card_topRow_rowWeight_eq_vectorPartitionCount`: equality when $`\zeta`
  has total sum zero and every adjacent gap of the top row is at least the height of $`\zeta`.
* {forward}`TauCeti.GTPattern.card_topRow_rowWeight_eq_kostantPartition`: the same count is the
  Kostant partition function of any base of Cartan type $`A_m`, for $`n = m + 1`.

## References

* S. Billey, V. Guillemin and E. Rassart, *A vector partition function for the multiplicities
  of $`sl_k \mathbb{C}`*, J. Algebra *278* (2004), 251–293, §1.
* I. M. Gelfand and M. L. Tsetlin, *Finite-dimensional representations of the group of unimodular
  matrices*, Dokl. Akad. Nauk SSSR *71* (1950), 825-828.
-/

public section

open Matrix Finset

namespace TauCeti

namespace GTPattern

variable {n : ℕ}

/-! ### Row differences -/

/-- The *row differences* of a Gelfand–Tsetlin pattern: for a positive root $`e_i - e_j` of
$`\operatorname{GL} n`, $`i < j`, the amount $`\lambda_{i,j+1} - \lambda_{i,j} \ge 0` by which the
entry in position $`i` drops from row $`j + 1` to row $`j`. -/
def rowDifference (P : GTPattern n) (p : PositiveInterval n) : ℕ :=
  (P p.val.1 (p.val.2 + 1) - P p.val.1 p.val.2).toNat

/-- The row difference at $`e_i - e_j` is $`\lambda_{i,j+1} - \lambda_{i,j}`. -/
@[simp]
theorem natCast_rowDifference (P : GTPattern n) (p : PositiveInterval n) :
    (P.rowDifference p : ℤ) = P p.val.1 (p.val.2 + 1) - P p.val.1 p.val.2 := by
  rw [rowDifference, Int.toNat_of_nonneg]
  exact sub_nonneg.2 (P.entry_le_entry_succ_row p.property p.val.2.isLt)

/-- An entry of row $`j \le n` is the top-row entry in the same position minus the successive drops
down the column between rows {lean}`n` and {lean}`j`. -/
theorem entry_eq_topRow_sub_sum (P : GTPattern n) (i : ℕ) {j : ℕ} (hj : j ≤ n) :
    P i j = P i n - ∑ j' ∈ Ico j n, (P i (j' + 1) - P i j') := by
  rw [Finset.sum_Ico_sub (fun j' ↦ P i j') hj]
  ring

/-- *The row differences telescope to the simple-root coordinates of $`l - \operatorname{wt}(P)`.*
Summing the row difference of $`e_i - e_j` over the columns of the interval matrix, that is over
$`i \le k < j`, gives the $`k`-th partial sum of {lean}`P.topRow - P.rowWeight`. -/
theorem intervalMatrix_mulVec_rowDifference (P : GTPattern n) :
    intervalMatrix n *ᵥ (fun p ↦ (P.rowDifference p : ℤ)) =
      fun k ↦ prefixSum (k.val + 1) (P.topRow - P.rowWeight) := by
  funext k
  have hk : k.val + 1 ≤ n := by omega
  have hpre : prefixSum (k.val + 1) (P.topRow - P.rowWeight) =
      ∑ i ∈ range (k.val + 1), (P i n - P i (k.val + 1)) := by
    rw [prefixSum_sub, P.prefixSum_topRow, P.prefixSum_rowWeight hk, rowSum_def,
      Finset.sum_sub_distrib]
  rw [hpre, mulVec, dotProduct]
  simp only [intervalMatrix_apply, natCast_rowDifference, ite_mul, one_mul, zero_mul]
  rw [sum_finStrictUpper_eq_sum_range_sum_Ico n
      (fun i j ↦ if i ≤ k.val ∧ k.val < j then P i (j + 1) - P i j else 0)]
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have htail : ∑ i ∈ Ico (k.val + 1) n, ∑ j ∈ Ico (i + 1) n,
      (if i ≤ k.val ∧ k.val < j then P i (j + 1) - P i j else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
      have := (Finset.mem_Ico.mp hi).1
      rw [ite_eq_right (by omega)]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  -- Split the columns `j > i` at `k`: those with `j ≤ k` miss row `k`, the rest contain it.
  rw [← Finset.sum_Ico_consecutive _ (show i + 1 ≤ k.val + 1 by omega) hk]
  have hlow : ∑ j ∈ Ico (i + 1) (k.val + 1),
      (if i ≤ k.val ∧ k.val < j then P i (j + 1) - P i j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have := (Finset.mem_Ico.mp hj).2
      rw [ite_eq_right (by omega)]
  have hhigh : ∑ j ∈ Ico (k.val + 1) n,
      (if i ≤ k.val ∧ k.val < j then P i (j + 1) - P i j else 0) =
        ∑ j ∈ Ico (k.val + 1) n, (P i (j + 1) - P i j) :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left ⟨hi, (Finset.mem_Ico.mp hj).1⟩
  -- The remaining column drops telescope to `P i n - P i (k + 1)`.
  rw [hlow, hhigh, zero_add, Finset.sum_Ico_sub (fun j ↦ P i j) hk]

/-- A pattern is determined by its top row and its row differences. -/
theorem eq_of_topRow_eq_of_rowDifference_eq {P Q : GTPattern n} (ht : P.topRow = Q.topRow)
    (hd : P.rowDifference = Q.rowDifference) : P = Q := by
  have hcol : ∀ i j, i < j → j < n → P i (j + 1) - P i j = Q i (j + 1) - Q i j := by
    intro i j hij hj
    have h := congrArg (fun d ↦ (d ⟨(⟨i, hij.trans hj⟩, ⟨j, hj⟩), hij⟩ : ℤ)) hd
    simp only [natCast_rowDifference] at h
    exact h
  ext i j
  by_cases h : i < j ∧ j ≤ n
  · rw [P.entry_eq_topRow_sub_sum i h.2, Q.entry_eq_topRow_sub_sum i h.2,
      show P i n = Q i n by simpa using congrFun ht ⟨i, by omega⟩,
      Finset.sum_congr rfl fun j' hj' ↦ hcol i j' (by have := (Finset.mem_Ico.mp hj').1; omega)
        (Finset.mem_Ico.mp hj').2]
  · rw [P.entry_eq_zero (by omega), Q.entry_eq_zero (by omega)]

/-! ### The pattern with prescribed row differences -/

/-- The row differences {lean}`d`, extended by zero to all pairs of natural numbers. -/
private def extendDifference (d : PositiveInterval n → ℕ) (i j : ℕ) : ℤ :=
  if h : i < j ∧ j < n then d ⟨(⟨i, h.1.trans h.2⟩, ⟨j, h.2⟩), h.1⟩ else 0

private theorem extendDifference_nonneg (d : PositiveInterval n → ℕ) (i j : ℕ) :
    0 ≤ extendDifference d i j := by
  unfold extendDifference
  split_ifs <;> simp

/-- Restricted to $`i < j`, the extended differences sum to the total of {lean}`d`. -/
private theorem sum_sum_extendDifference (d : PositiveInterval n → ℕ) :
    ∑ i ∈ range n, ∑ j ∈ Ico (i + 1) n, extendDifference d i j = ∑ p, (d p : ℤ) := by
  rw [← sum_finStrictUpper_eq_sum_range_sum_Ico n (extendDifference d)]
  refine Fintype.sum_congr _ _ fun p ↦ ?_
  rw [extendDifference, dite_eq_left ⟨p.property, p.val.2.isLt⟩]

/-- The extended differences in one column are bounded by the total of {lean}`d`. -/
private theorem sum_Ico_extendDifference_le (d : PositiveInterval n → ℕ) {i : ℕ} (hi : i < n)
    (j : ℕ) : ∑ j' ∈ Ico j n, extendDifference d i j' ≤ ∑ p, (d p : ℤ) := by
  rw [← sum_sum_extendDifference]
  calc ∑ j' ∈ Ico j n, extendDifference d i j'
      ≤ ∑ j' ∈ Ico (i + 1) n, extendDifference d i j' := by
        rw [← Finset.sum_filter_add_sum_filter_not (Ico j n) (fun j' ↦ i < j'),
          Finset.sum_eq_zero (s := (Ico j n).filter fun j' ↦ ¬ i < j') fun j' hj' ↦ by
            rw [extendDifference, dite_eq_right (by have := (Finset.mem_filter.mp hj').2; omega)],
          add_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j' hj' ↦ ?_)
          fun _ _ _ ↦ extendDifference_nonneg d _ _
        simp only [Finset.mem_filter, Finset.mem_Ico] at hj' ⊢
        omega
    _ ≤ ∑ i' ∈ range n, ∑ j' ∈ Ico (i' + 1) n, extendDifference d i' j' :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j' ∈ Ico (i' + 1) n, extendDifference d i' j')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ extendDifference_nonneg d _ _)
          (Finset.mem_range.mpr hi)

/-- The array with top row {lean}`l` whose entries drop by $`d(e_i - e_j)` from row $`j + 1` to row
{lean}`j`: $`\lambda_{i,j} = l_i - \sum_{j \le j' < n} d(e_i - e_{j'})`. -/
private def ofRowDifferenceEntry (l : Fin n → ℤ) (d : PositiveInterval n → ℕ) (i j : ℕ) : ℤ :=
  if h : i < j ∧ j ≤ n then l ⟨i, by omega⟩ - ∑ j' ∈ Ico j n, extendDifference d i j' else 0

private theorem ofRowDifferenceEntry_of_lt (l : Fin n → ℤ) (d : PositiveInterval n → ℕ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ n) : ofRowDifferenceEntry l d i j =
      l ⟨i, by omega⟩ - ∑ j' ∈ Ico j n, extendDifference d i j' := by
  rw [ofRowDifferenceEntry, dite_eq_left ⟨hij, hj⟩]

/-- Going down a row drops the entry by the prescribed difference. -/
private theorem ofRowDifferenceEntry_succ_sub (l : Fin n → ℤ) (d : PositiveInterval n → ℕ)
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    ofRowDifferenceEntry l d i (j + 1) - ofRowDifferenceEntry l d i j = extendDifference d i j := by
  rw [ofRowDifferenceEntry_of_lt l d (by omega) hj, ofRowDifferenceEntry_of_lt l d hij hj.le,
    Finset.sum_eq_sum_Ico_succ_bot hj]
  ring

/-- The second interlacing inequality for the entries above holds once every adjacent gap of
{lean}`l` is at least the total of the row differences. -/
private theorem ofRowDifferenceEntry_succ_succ_le (l : Fin n → ℤ) (d : PositiveInterval n → ℕ)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), ∑ p, (d p : ℤ) ≤ l i - l ⟨i.val + 1, hi⟩)
    {i j : ℕ} (hij : i < j) (hj : j < n) :
    ofRowDifferenceEntry l d (i + 1) (j + 1) ≤ ofRowDifferenceEntry l d i j := by
  rw [ofRowDifferenceEntry_of_lt l d (by omega) hj, ofRowDifferenceEntry_of_lt l d hij hj.le]
  have h₁ := Finset.sum_nonneg (s := Ico (j + 1) n) fun j' _ ↦
    extendDifference_nonneg d (i + 1) j'
  have h₂ := sum_Ico_extendDifference_le d (show i < n by omega) j
  have h₃ : ∑ p, (d p : ℤ) ≤ l ⟨i, by omega⟩ - l ⟨i + 1, by omega⟩ :=
    hgap ⟨i, by omega⟩ (by simp only; omega)
  simp only [Nat.succ_eq_add_one] at ⊢
  omega

/-- The Gelfand–Tsetlin pattern with top row {lean}`l` and row differences {lean}`d`, when every
adjacent gap of {lean}`l` is at least the total of {lean}`d`. The first interlacing inequality holds
because {lean}`d` is nonnegative, the second because of the gaps. -/
private def ofRowDifference (l : Fin n → ℤ) (d : PositiveInterval n → ℕ)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), ∑ p, (d p : ℤ) ≤ l i - l ⟨i.val + 1, hi⟩) :
    GTPattern n where
  entry := ofRowDifferenceEntry l d
  zeros' := by
    intro i j hij
    rw [ofRowDifferenceEntry, dite_eq_right (by omega)]
  interlacing' := by
    intro i j hij hj
    refine ⟨?_, ofRowDifferenceEntry_succ_succ_le l d hgap hij hj⟩
    have := ofRowDifferenceEntry_succ_sub l d hij hj
    have := extendDifference_nonneg d i j
    omega

private theorem ofRowDifference_apply (l : Fin n → ℤ) (d : PositiveInterval n → ℕ)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), ∑ p, (d p : ℤ) ≤ l i - l ⟨i.val + 1, hi⟩)
    (i j : ℕ) : ofRowDifference l d hgap i j = ofRowDifferenceEntry l d i j := (rfl)

private theorem topRow_ofRowDifference (l : Fin n → ℤ) (d : PositiveInterval n → ℕ)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), ∑ p, (d p : ℤ) ≤ l i - l ⟨i.val + 1, hi⟩) :
    (ofRowDifference l d hgap).topRow = l := by
  funext i
  rw [topRow_apply, ofRowDifference_apply, ofRowDifferenceEntry_of_lt l d i.isLt le_rfl,
    Finset.Ico_self, Finset.sum_empty, sub_zero]

private theorem rowDifference_ofRowDifference (l : Fin n → ℤ) (d : PositiveInterval n → ℕ)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n), ∑ p, (d p : ℤ) ≤ l i - l ⟨i.val + 1, hi⟩) :
    (ofRowDifference l d hgap).rowDifference = d := by
  funext p
  have hc := natCast_rowDifference (ofRowDifference l d hgap) p
  rw [ofRowDifference_apply, ofRowDifference_apply,
    ofRowDifferenceEntry_succ_sub l d p.property p.val.2.isLt, extendDifference,
    dite_eq_left ⟨p.property, p.val.2.isLt⟩] at hc
  exact_mod_cast hc

/-! ### Weight fibers and vector partitions -/

/-- The row differences of a pattern of top row {lean}`l` and weight $`l - \zeta` form a vector
partition of the simple-root coordinates $`(\sum_{i \le k} \zeta_i)_k` of {lean}`ζ` by the columns
of the interval matrix. -/
theorem rowDifference_mem_vectorPartitions {P : GTPattern n} {l ζ : Fin n → ℤ}
    (hl : P.topRow = l) (hw : P.rowWeight = l - ζ) :
    P.rowDifference ∈ (intervalMatrix n).vectorPartitions fun k ↦ prefixSum (k.val + 1) ζ := by
  rw [Matrix.mem_vectorPartitions, intervalMatrix_mulVec_rowDifference, hl, hw, sub_sub_cancel]

/-- For a pattern with top row {lean}`l` and {lean}`ζ` of total sum zero, the weight is $`l - \zeta`
exactly when the row differences form a vector partition of the simple-root coordinates
$`(\sum_{i \le k} \zeta_i)_k` of {lean}`ζ`. -/
theorem rowWeight_eq_sub_iff_rowDifference_mem {P : GTPattern n} {l ζ : Fin n → ℤ}
    (hl : P.topRow = l) (hζ : ∑ i, ζ i = 0) :
    P.rowWeight = l - ζ ↔
      P.rowDifference ∈ (intervalMatrix n).vectorPartitions fun k ↦ prefixSum (k.val + 1) ζ := by
  refine ⟨rowDifference_mem_vectorPartitions hl, fun hc ↦ ?_⟩
  rw [Matrix.mem_vectorPartitions, intervalMatrix_mulVec_rowDifference, hl] at hc
  set x : Fin n → ℤ := l - P.rowWeight - ζ with hx
  -- All prefix sums of `x` vanish: the proper ones by `hc`, the total because both `l - wt(P)`
  -- and `ζ` have total sum zero.
  have hpre : ∀ j ≤ n, prefixSum j x = 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact prefixSum_zero x
    rcases Nat.lt_or_ge j n with hjn | hjn
    · have := congrFun hc ⟨j - 1, by omega⟩
      simp only [Nat.sub_add_cancel hj0] at this
      rw [hx, prefixSum_sub, this, sub_self]
    · rw [prefixSum_of_le hjn, hx]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, P.sum_rowWeight, hl, hζ]
      ring
  funext m
  have h := prefixSum_succ m.isLt x
  rw [hpre _ m.isLt, hpre _ m.isLt.le, zero_add] at h
  have hm : x m = 0 := h.symm
  rw [hx] at hm
  simp only [Pi.sub_apply] at hm ⊢
  omega

/-- The row differences of a pattern of top row {lean}`l` and weight $`l - \zeta`, as a vector
partition of the simple-root coordinates of {lean}`ζ` by the columns of the interval matrix. -/
def toVectorPartition {l ζ : Fin n → ℤ}
    (P : {P : GTPattern n // P.topRow = l ∧ P.rowWeight = l - ζ}) :
    (intervalMatrix n).vectorPartitions fun k ↦ prefixSum (k.val + 1) ζ :=
  ⟨P.val.rowDifference, rowDifference_mem_vectorPartitions P.property.1 P.property.2⟩

@[simp]
theorem coe_toVectorPartition {l ζ : Fin n → ℤ}
    (P : {P : GTPattern n // P.topRow = l ∧ P.rowWeight = l - ζ}) :
    (toVectorPartition P : PositiveInterval n → ℕ) = P.val.rowDifference := (rfl)

/-- Distinct patterns of the same top row and weight have distinct row differences. -/
theorem toVectorPartition_injective {l ζ : Fin n → ℤ} :
    Function.Injective (toVectorPartition (l := l) (ζ := ζ)) := fun P Q h ↦
  Subtype.ext <| eq_of_topRow_eq_of_rowDifference_eq (P.property.1.trans Q.property.1.symm)
    (congrArg Subtype.val h)

/-- *The weight multiplicity is at most the vector partition count.* For every top row {lean}`l` and
every {lean}`ζ`, the number of patterns of top row {lean}`l` and weight $`l - \zeta` is at most the
number of vector partitions of the simple-root coordinates of {lean}`ζ` by the interval matrix. -/
theorem card_topRow_rowWeight_le_vectorPartitionCount (l ζ : Fin n → ℤ) :
    Nat.card {P : GTPattern n // P.topRow = l ∧ P.rowWeight = l - ζ} ≤
      (intervalMatrix n).vectorPartitionCount fun k ↦ prefixSum (k.val + 1) ζ := by
  have := (Matrix.finite_vectorPartitions (one_vecMul_intervalMatrix_pos n)
    (fun k : Fin (n - 1) ↦ prefixSum (k.val + 1) ζ)).to_subtype
  rw [vectorPartitionCount_def]
  exact Nat.card_le_card_of_injective _ (toVectorPartition_injective (l := l))

/-- A vector partition of the simple-root coordinates of {lean}`ζ` has total at most the height of
{lean}`ζ`, so a gap of {lean}`l` bounding the height also bounds that total. -/
private theorem gap_of_mem_vectorPartitions {l ζ : Fin n → ℤ}
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ∑ k : Fin (n - 1), prefixSum (k.val + 1) ζ ≤ l i - l ⟨i.val + 1, hi⟩)
    {d : PositiveInterval n → ℕ}
    (hd : d ∈ (intervalMatrix n).vectorPartitions fun k ↦ prefixSum (k.val + 1) ζ)
    (i : Fin n) (hi : i.val + 1 < n) : ∑ p, (d p : ℤ) ≤ l i - l ⟨i.val + 1, hi⟩ := by
  refine le_trans ?_ (hgap i hi)
  simpa [dotProduct] using
    Matrix.sum_le_dotProduct_of_mem_vectorPartitions (one_vecMul_intervalMatrix_pos n) hd

/-- *The quasi-Gelfand–Tsetlin limit.* Let {lean}`ζ` have total sum zero (an element of the root
lattice). If every adjacent gap $`l_i - l_{i+1}` of the top row is at least the height
$`\sum_k \sum_{i \le k} \zeta_i` of {lean}`ζ`, the patterns of top row {lean}`l` and weight
$`l - \zeta` correspond, through their row differences, to the vector partitions of the simple-root
coordinates of {lean}`ζ` by the columns of the interval matrix. -/
def rowWeightFiberEquivVectorPartitions (l ζ : Fin n → ℤ) (hζ : ∑ i, ζ i = 0)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ∑ k : Fin (n - 1), prefixSum (k.val + 1) ζ ≤ l i - l ⟨i.val + 1, hi⟩) :
    {P : GTPattern n // P.topRow = l ∧ P.rowWeight = l - ζ} ≃
      (intervalMatrix n).vectorPartitions fun k ↦ prefixSum (k.val + 1) ζ where
  toFun := toVectorPartition
  invFun d :=
    ⟨ofRowDifference l d.val (gap_of_mem_vectorPartitions hgap d.property),
      topRow_ofRowDifference _ _ _,
      (rowWeight_eq_sub_iff_rowDifference_mem (topRow_ofRowDifference _ _ _) hζ).2
        (by rw [rowDifference_ofRowDifference]; exact d.property)⟩
  left_inv P := toVectorPartition_injective <| Subtype.ext <|
    rowDifference_ofRowDifference _ _
      (gap_of_mem_vectorPartitions hgap (toVectorPartition P).property)
  right_inv d := Subtype.ext <| rowDifference_ofRowDifference _ _
    (gap_of_mem_vectorPartitions hgap d.property)

@[simp]
theorem coe_rowWeightFiberEquivVectorPartitions_apply (l ζ : Fin n → ℤ) (hζ : ∑ i, ζ i = 0)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ∑ k : Fin (n - 1), prefixSum (k.val + 1) ζ ≤ l i - l ⟨i.val + 1, hi⟩)
    (P : {P : GTPattern n // P.topRow = l ∧ P.rowWeight = l - ζ}) :
    (rowWeightFiberEquivVectorPartitions l ζ hζ hgap P : PositiveInterval n → ℕ) =
      P.val.rowDifference := (rfl)

/-- The inverse of {name}`TauCeti.GTPattern.rowWeightFiberEquivVectorPartitions` produces the
pattern with the prescribed row differences. -/
@[simp]
theorem rowDifference_rowWeightFiberEquivVectorPartitions_symm_apply (l ζ : Fin n → ℤ)
    (hζ : ∑ i, ζ i = 0)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ∑ k : Fin (n - 1), prefixSum (k.val + 1) ζ ≤ l i - l ⟨i.val + 1, hi⟩)
    (d : (intervalMatrix n).vectorPartitions fun k ↦ prefixSum (k.val + 1) ζ) :
    ((rowWeightFiberEquivVectorPartitions l ζ hζ hgap).symm d).val.rowDifference = d := by
  rw [← coe_rowWeightFiberEquivVectorPartitions_apply l ζ hζ hgap, Equiv.apply_symm_apply]

/-- *Weight multiplicities near the highest weight are vector partition counts.* For {lean}`ζ` of
total sum zero (an element of the root lattice), when every adjacent gap of {lean}`l` is at least
the height of {lean}`ζ`, the number of patterns of top row {lean}`l` and weight $`l - \zeta` is the
number of vector partitions of the simple-root coordinates of {lean}`ζ` by the columns of the
interval matrix. -/
theorem card_topRow_rowWeight_eq_vectorPartitionCount (l ζ : Fin n → ℤ) (hζ : ∑ i, ζ i = 0)
    (hgap : ∀ (i : Fin n) (hi : i.val + 1 < n),
      ∑ k : Fin (n - 1), prefixSum (k.val + 1) ζ ≤ l i - l ⟨i.val + 1, hi⟩) :
    Nat.card {P : GTPattern n // P.topRow = l ∧ P.rowWeight = l - ζ} =
      (intervalMatrix n).vectorPartitionCount fun k ↦ prefixSum (k.val + 1) ζ :=
  (Nat.card_congr (rowWeightFiberEquivVectorPartitions l ζ hζ hgap)).trans
    (vectorPartitionCount_def _ _).symm

section Kostant

variable {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {Φ : RootPairing ι R M N} [Finite ι] [Φ.IsCrystallographic]
  [Φ.IsReduced] {b : Φ.Base} {m : ℕ}

/-- *Weight multiplicities near the highest weight are Kostant partition counts.* Let {lean}`b` be a
base of Cartan type $`A_m`, with simple roots $`\alpha_k` labelled by {lean}`e`, and let {lean}`ζ`
have total sum zero (an element of the root lattice). When every adjacent gap of the top row
{lean}`l` of $`\operatorname{GL} (m + 1)` is at least the height of {lean}`ζ`, the number of
patterns of top row {lean}`l` and weight $`l - \zeta` is the number of ways of writing
$`\sum_k (\sum_{i \le k} \zeta_i) \alpha_k` as a sum of positive roots of {lean}`b`. -/
theorem card_topRow_rowWeight_eq_kostantPartition {e : Fin m ≃ b.support}
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = CartanMatrix.A m i j) (l ζ : Fin (m + 1) → ℤ)
    (hζ : ∑ i, ζ i = 0)
    (hgap : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
      ∑ k : Fin m, prefixSum (k.val + 1) ζ ≤ l i - l ⟨i.val + 1, hi⟩) :
    Nat.card {P : GTPattern (m + 1) // P.topRow = l ∧ P.rowWeight = l - ζ} =
      kostantPartition Φ b (∑ k, prefixSum (k.val + 1) ζ • Φ.root (e k)) := by
  rw [kostantPartition_eq_vectorPartitionCount_intervalMatrix he]
  exact card_topRow_rowWeight_eq_vectorPartitionCount l ζ hζ hgap

end Kostant

end GTPattern

end TauCeti
