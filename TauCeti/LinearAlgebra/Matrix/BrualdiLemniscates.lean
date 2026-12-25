/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.LinearAlgebra.Matrix.BrauerOvals
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.GroupTheory.Perm.Cycle.MapsTo
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Brualdi's lemniscates

A circuit of the directed graph of a square matrix $`A` (arcs $`i \to j` for $`i \ne j` with
$`A i j \ne 0`) is encoded as a cyclic permutation $`c` with $`A(i, c(i)) \ne 0` for every $`i` in
the support of $`c`. The matrix $`A` is _weakly irreducible_ when every index lies on such a
circuit.

The _Brualdi set_ {forward}`Matrix.brualdiSet` of $`A` is the union, over the circuits $`c` of $`A`,
of the lemniscate regions
$`\{z \mid \prod_{i \in \operatorname{supp}(c)} \|z - A(i, i)\| \le \prod_{i \in \operatorname{supp}(c)} r(i)\}`,
where $`r(i) = \sum_{k \ne i} \|A(i, k)\|` is the deleted row sum of row $`i`.

## Main definitions

* {forward}`Matrix.IsWeaklyIrreducible`: every index lies on a circuit of the directed graph of
  $`A`.
* {forward}`Matrix.brualdiSet`: the union of Brualdi's lemniscate regions over the circuits of $`A`.

## Main statements

* {forward}`Matrix.mem_brualdiSet_of_le_sum`: a point satisfying the weighted Geršgorin row
  inequalities of a weakly irreducible matrix for a nonzero nonnegative weight vector lies in its
  Brualdi set.
* {forward}`Matrix.spectrum_subset_brualdiSet`: *Brualdi's theorem*: every eigenvalue of a weakly
  irreducible square matrix over a normed field lies in its Brualdi set.
* {forward}`Matrix.brualdiSet_subset_brauerSet`: for every square matrix $`A`, the Brualdi set lies
  in the union of Brauer's ovals of Cassini
  {name (scope := "TauCeti.LinearAlgebra.Matrix.BrauerOvals")}`Matrix.brauerSet` of $`A`.

## References

* R. S. Varga, _Geršgorin-type eigenvalue inclusion theorems and their sharpness_,
  Electron. Trans. Numer. Anal. 12 (2001), 113–133, Theorem C, (2.7), and Theorem 1, (3.1).
* R. A. Brualdi, _Matrices, eigenvalues, and directed graphs_, Linear Multilinear Algebra 11
  (1982), 143–165.
-/

public section

open Finset Equiv

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n]

section Zero

variable [Zero K]

/-- A square matrix {lean}`A` is _weakly irreducible_ when every index lies on a circuit of its
directed graph: every $`i` lies in the support of a cyclic permutation $`c` with $`A(j, c(j)) \ne 0`
for every $`j` in the support of $`c`. -/
def IsWeaklyIrreducible (A : Matrix n n K) : Prop :=
  ∀ i, ∃ c : Perm n, c.IsCycle ∧ i ∈ c.supportFinset ∧ ∀ j ∈ c.supportFinset, A j (c j) ≠ 0

/-- Unfolding lemma for {name}`Matrix.IsWeaklyIrreducible`. -/
theorem isWeaklyIrreducible_iff {A : Matrix n n K} :
    A.IsWeaklyIrreducible ↔
      ∀ i, ∃ c : Perm n, c.IsCycle ∧ i ∈ c.supportFinset ∧ ∀ j ∈ c.supportFinset, A j (c j) ≠ 0 :=
  Iff.rfl

/-- In a weakly irreducible matrix, every row has a nonzero entry off the diagonal. -/
theorem IsWeaklyIrreducible.exists_ne_apply_ne_zero {A : Matrix n n K}
    (hA : A.IsWeaklyIrreducible) (i : n) : ∃ k, k ≠ i ∧ A i k ≠ 0 := by
  obtain ⟨c, -, hi, hc⟩ := isWeaklyIrreducible_iff.mp hA i
  exact ⟨c i, Perm.mem_supportFinset_iff.mp hi, hc i hi⟩

end Zero

section SeminormedAddCommGroup

variable [SeminormedAddCommGroup K]

/-- The Brualdi set of a square matrix {lean}`A`: the points $`z` with
$`\prod_{i \in \operatorname{supp}(c)} \|z - A(i, i)\| \le \prod_{i \in \operatorname{supp}(c)} r(i)`
for some cyclic permutation $`c` with $`A(i, c(i)) \ne 0` on its support (a circuit of the directed
graph of {lean}`A`), where $`r(i) = \sum_{k \ne i} \|A(i, k)\|` is the deleted row sum of row $`i`.
-/
def brualdiSet (A : Matrix n n K) : Set K :=
  {z | ∃ c : Perm n, c.IsCycle ∧ (∀ i ∈ c.supportFinset, A i (c i) ≠ 0) ∧
    ∏ i ∈ c.supportFinset, ‖z - A i i‖ ≤ ∏ i ∈ c.supportFinset, ∑ k ∈ univ.erase i, ‖A i k‖}

/-- A scalar belongs to {lean}`A.brualdiSet` iff it lies in the lemniscate region of some circuit
of {lean}`A`. -/
theorem mem_brualdiSet {A : Matrix n n K} {z : K} :
    z ∈ A.brualdiSet ↔ ∃ c : Perm n, c.IsCycle ∧ (∀ i ∈ c.supportFinset, A i (c i) ≠ 0) ∧
      ∏ i ∈ c.supportFinset, ‖z - A i i‖ ≤ ∏ i ∈ c.supportFinset, ∑ k ∈ univ.erase i, ‖A i k‖ :=
  Iff.rfl

/-- *Brualdi's lemniscates lie in Brauer's ovals*: for every square matrix {lean}`A`, the Brualdi
set of {lean}`A` lies in the union of its ovals of Cassini. -/
theorem brualdiSet_subset_brauerSet (A : Matrix n n K) : A.brualdiSet ⊆ A.brauerSet := by
  intro z hz
  obtain ⟨c, hc, -, hz⟩ := mem_brualdiSet.mp hz
  obtain ⟨i, hi, hle⟩ := Finset.exists_mul_le_mul_of_prod_le_prod
    (fun _ ha ↦ Perm.apply_mem_supportFinset.mpr ha) c.injective.injOn hc.nonempty_supportFinset
    (fun _ _ ↦ norm_nonneg _)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) hz
  exact mem_brauerSet.mpr ⟨i, c i, (Perm.mem_supportFinset_iff.mp hi).symm, hle⟩

/-- If a nonzero nonnegative weight vector $`v : n \to \mathbb{R}` satisfies the weighted Geršgorin
row inequality {lean}`∀ i, ‖z - A i i‖ * v i ≤ ∑ k ∈ univ.erase i, ‖A i k‖ * v k` at every row $`i`
of a weakly irreducible matrix {lean}`A`, then {lean}`z` lies in {lean}`A.brualdiSet`. -/
theorem mem_brualdiSet_of_le_sum {A : Matrix n n K} (hA : A.IsWeaklyIrreducible) {z : K}
    {v : n → ℝ} (hv : 0 ≤ v) (hv₀ : v ≠ 0)
    (h : ∀ i, ‖z - A i i‖ * v i ≤ ∑ k ∈ univ.erase i, ‖A i k‖ * v k) :
    z ∈ A.brualdiSet := by
  classical
  -- `s i` is a neighbour `k ≠ i` of `i` with `A i k ≠ 0` and `v k` maximal
  have hS (i : n) : {k ∈ univ.erase i | A i k ≠ 0}.Nonempty := by
    obtain ⟨k, hki, hk⟩ := hA.exists_ne_apply_ne_zero i
    exact ⟨k, mem_filter.mpr ⟨mem_erase.mpr ⟨hki, mem_univ k⟩, hk⟩⟩
  choose s hs hmax using fun i ↦ exists_max_image _ v (hS i)
  have hsi (i : n) : s i ≠ i ∧ A i (s i) ≠ 0 := by
    simpa only [mem_filter, mem_erase, mem_univ, and_true] using hs i
  have hrow (i : n) : ‖z - A i i‖ * v i ≤ (∑ k ∈ univ.erase i, ‖A i k‖) * v (s i) := by
    rw [sum_mul]
    refine (h i).trans (sum_le_sum fun k hk ↦ ?_)
    by_cases hAik : A i k = 0
    · simp [hAik]
    · exact mul_le_mul_of_nonneg_left (hmax i k (mem_filter.mpr ⟨hk, hAik⟩)) (norm_nonneg _)
  by_cases hB : ∀ i, v i ≠ 0 → v (s i) ≠ 0
  · -- the support of `v` is `s`-invariant, so it contains a circuit along `s`
    obtain ⟨c, hc, hcs⟩ := Set.MapsTo.exists_isCycle (s := {i | v i ≠ 0}) hB
      (fun i _ ↦ (hsi i).1) (Function.ne_iff.mp hv₀)
    have hcv : ∏ i ∈ c.supportFinset, v (s i) = ∏ i ∈ c.supportFinset, v i := by
      rw [← c.prod_comp _ v fun _ ha ↦ Perm.mem_supportFinset_iff.mpr ha]
      exact prod_congr rfl fun i hi ↦ by rw [(hcs i hi).2]
    refine mem_brualdiSet.mpr ⟨c, hc, fun i hi ↦ by rw [(hcs i hi).2]; exact (hsi i).2, ?_⟩
    have hprod := prod_le_prod₀ (s := c.supportFinset)
      (fun i _ ↦ mul_nonneg (norm_nonneg _) (hv i)) fun i _ ↦ hrow i
    rw [prod_mul_distrib, prod_mul_distrib, hcv] at hprod
    exact le_of_mul_le_mul_right hprod
      (prod_pos fun i hi ↦ lt_of_le_of_ne (hv i) (Ne.symm (hcs i hi).1))
  · -- some row gives `‖z - A i i‖ = 0`, and a circuit through `i` contains this factor
    push Not at hB
    obtain ⟨i, hvi, hvs⟩ := hB
    have hdi : ‖z - A i i‖ = 0 := by
      have := hrow i
      rw [hvs, mul_zero] at this
      exact le_antisymm (nonpos_of_mul_nonpos_left this (lt_of_le_of_ne (hv i) (Ne.symm hvi)))
        (norm_nonneg _)
    obtain ⟨c, hc, hic, hAc⟩ := isWeaklyIrreducible_iff.mp hA i
    refine mem_brualdiSet.mpr ⟨c, hc, hAc, ?_⟩
    rw [prod_eq_zero hic hdi]
    exact prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _

end SeminormedAddCommGroup

section NormedField

variable [NormedField K]

/-- *Brualdi's theorem*: every eigenvalue of a weakly irreducible square matrix {lean}`A` over a
normed field lies in the Brualdi set of {lean}`A`. The theorem is due to Brualdi (1982), as stated
in Varga 2001, Theorem C. -/
theorem spectrum_subset_brualdiSet {A : Matrix n n K} (hA : A.IsWeaklyIrreducible) :
    spectrum K A ⊆ A.brualdiSet := by
  intro μ hμ
  obtain ⟨x, hx0, hx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine mem_brualdiSet_of_le_sum hA (fun i ↦ norm_nonneg (x i)) ?_
    (norm_sub_diag_mul_le_of_mulVec_eq_smul hx)
  exact mt (fun h ↦ funext fun i ↦ norm_eq_zero.mp (congrFun h i)) hx0

end NormedField

end Matrix
