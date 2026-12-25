/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung.Quadratic
public import TauCeti.LowDimTopology.Plumbing.NegativeDefinite

import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cycles of rational curves

A *cycle* of $`n` rational curves $`S_0, \ldots, S_{n-1}` is a configuration in which each curve
meets the next one, cyclically, and there are no other intersections. We describe it by integer
_weights_ $`c_0, \ldots, c_{n-1}`. For $`n \ge 2` the weight is the self-intersection number,
$`S_i^2 = c_i`; for $`n = 1` the single curve is nodal and $`S_0^2 = c_0 + 2`. Such cycles are the
exceptional divisors of the minimal resolutions of the cusp singularities of Hilbert modular
surfaces, with weights $`c_i = -b_i` read off the period $`[b_0, \ldots, b_{d-1}]` of a
Hirzebruch–Jung continued fraction.

For $`n \ge 3` the curves are smooth and meet transversally once, so the intersection matrix is that
of the plumbing graph on the cycle graph. The two small cases are not simple graphs: for $`n = 2`
the two curves meet transversally in two points, and for $`n = 1` the single curve is a rational
curve with one ordinary double point, whose self-intersection is $`c_0 + 2`. All three cases are the
matrix $`\operatorname{diag}(c) + P + P^T`, where $`P` is the permutation matrix of the cyclic
rotation: the curve $`S_j` meets $`S_i` once for each occurrence of $`j` among the cyclic neighbours
$`i \pm 1`.

The self-pairing of this matrix is

$`x \cdot x = \sum_i (c_i + 2) x_i^2 - \sum_i (x_i - x_{i+1})^2`,

with indices taken cyclically. If every $`c_i \le -2` both sums have the sign that makes the form
negative semidefinite, and if moreover some $`c_i \le -3` it is negative definite, since a vector
with vanishing self-pairing is then constant along the cycle and vanishes at a curve with
$`c_i \le -3`. When the cycle is nonempty and every $`c_i = -2`, the sum $`Z = \sum_i S_i` of all
the curves is a nonzero vector with $`Z \cdot Z = 0`, so the form is degenerate. The period of a
reduced quadratic irrational always contains a digit at least $`3`
({name}`TauCeti.HirzebruchJung.IsReduced.exists_mem_hjPeriod_two_lt`), so the cycle read off any
number of repetitions of such a period is negative definite: the cycle contracts to a normal
singularity.

## Main definitions

* {forward_lean}`TauCeti.cycleIntersectionMatrix c`: the intersection matrix of a cycle of rational
  curves with weights $`c`.
* {forward_lean}`TauCeti.cyclePlumbing c`: the plumbing graph on the cycle graph with framings $`c`,
  whose intersection matrix is
  {forward_lean (ns := TauCeti.HirzebruchJung.IsReduced)}`cycleIntersectionMatrix c` once there are
  at least three curves.

## Main results

* {forward}`TauCeti.cycleIntersectionMatrix_singleton`,
  {forward}`TauCeti.cycleIntersectionMatrix_pair`: the nodal curve $`(c_0 + 2)` and the double edge
  $`\begin{pmatrix} c_0 & 2 \\ 2 & c_1 \end{pmatrix}`.
* {forward}`TauCeti.intersectionMatrix_cyclePlumbing`: for at least three curves, the plumbing graph
  on the cycle graph has intersection matrix
  {forward_lean (ns := TauCeti.HirzebruchJung.IsReduced)}`cycleIntersectionMatrix c`.
* {forward}`TauCeti.dotProduct_cycleIntersectionMatrix_mulVec`: the self-pairing as the dominance
  sum $`\sum_i (c_i + 2) x_i^2` minus the sum of squared cyclic differences.
* {forward}`TauCeti.dotProduct_cycleIntersectionMatrix_mulVec_one`: the sum $`Z` of all the curves
  has $`Z \cdot Z = \sum_i c_i + 2n`.
* {forward}`TauCeti.posSemidef_neg_cycleIntersectionMatrix`,
  {forward}`TauCeti.posDef_neg_cycleIntersectionMatrix`,
  {forward}`TauCeti.posDef_neg_cycleIntersectionMatrix_iff`: when every $`c_i \le -2` the cycle is
  negative semidefinite, it is negative definite if some $`c_i \le -3`, and for a nonempty cycle
  this condition is also necessary.
* {forward}`TauCeti.HirzebruchJung.IsReduced.posDef_neg_cycleIntersectionMatrix`: the cycle with
  weights $`-b_i` read off any number of repetitions of the period of a reduced quadratic irrational
  is negative definite.

## References

* F. Hirzebruch, _Hilbert modular surfaces_, Enseign. Math. 19 (1973), 183–281, §2.4.
* G. van der Geer, _Hilbert Modular Surfaces_, Springer, 1988, Chapter II.
-/

open scoped Matrix

public section

namespace TauCeti

open HirzebruchJung

/-- The intersection matrix of a cycle of rational curves $`S_0, \ldots, S_{n-1}` with weights
$`c_i`: the $`(i, j)` entry is $`c_i` if $`i = j`, plus $`1` for each occurrence of $`j` among the
cyclic neighbours $`i \pm 1`. For $`n \ge 3` this is $`c_i` on the diagonal and $`1` between
cyclically consecutive curves; for $`n = 2` the two curves meet twice and $`S_i^2 = c_i`; for
$`n = 1` the single nodal curve has self-intersection $`S_0^2 = c_0 + 2`, so its weight is not its
self-intersection. -/
def cycleIntersectionMatrix (c : List ℤ) : Matrix (Fin c.length) (Fin c.length) ℤ :=
  Matrix.of fun i j =>
    (if i = j then c[i] else 0) + (if finRotate _ i = j then 1 else 0) +
      (if finRotate _ j = i then 1 else 0)

theorem cycleIntersectionMatrix_apply (c : List ℤ) (i j : Fin c.length) :
    cycleIntersectionMatrix c i j =
      (if i = j then c[i] else 0) + (if finRotate _ i = j then 1 else 0) +
        (if finRotate _ j = i then 1 else 0) := (rfl)

/-- The intersection matrix of a cycle is symmetric. -/
theorem cycleIntersectionMatrix_isSymm (c : List ℤ) : (cycleIntersectionMatrix c).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cycleIntersectionMatrix_apply, eq_comm (a := i)]
  split_ifs <;> simp_all [add_comm]

/-- The intersection matrix of a cycle is Hermitian. -/
theorem isHermitian_cycleIntersectionMatrix (c : List ℤ) :
    (cycleIntersectionMatrix c).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (cycleIntersectionMatrix_isSymm c)

/-- The intersection numbers of a cycle $`\sum_j x_j S_j` with the curve $`S_i`:
$`c_i x_i + x_{i+1} + x_{i-1}`, with indices taken cyclically. -/
theorem cycleIntersectionMatrix_mulVec_apply (c : List ℤ) (x : Fin c.length → ℤ)
    (i : Fin c.length) :
    (cycleIntersectionMatrix c *ᵥ x) i =
      c[i] * x i + x (finRotate _ i) + x ((finRotate _).symm i) := by
  have hback : ∑ j, (if finRotate _ j = i then x j else 0) = x ((finRotate _).symm i) := by
    simp only [← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mulVec, dotProduct, cycleIntersectionMatrix_apply, add_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_add_distrib, hback, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- A single nodal rational curve of weight $`c_0` has self-intersection $`S_0^2 = c_0 + 2`. -/
@[simp]
theorem cycleIntersectionMatrix_singleton (a : ℤ) : cycleIntersectionMatrix [a] = !![a + 2] := by
  ext i j
  fin_cases i; fin_cases j
  simp [cycleIntersectionMatrix_apply]
  ring

/-- Two rational curves meeting transversally in two points. -/
@[simp]
theorem cycleIntersectionMatrix_pair (a b : ℤ) :
    cycleIntersectionMatrix [a, b] = !![a, 2; 2, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycleIntersectionMatrix_apply]

/-- The *plumbing graph of a cycle*: the cycle graph on {lean}`Fin c.length` with framings $`c_i`.
For at least three curves its intersection matrix is {lean}`TauCeti.cycleIntersectionMatrix c`
({forward}`TauCeti.intersectionMatrix_cyclePlumbing`); for one or two curves the cycle graph has no
loop or double edge, and the intersection matrix of the cycle is
{lean}`TauCeti.cycleIntersectionMatrix c` instead. -/
def cyclePlumbing (c : List ℤ) : PlumbingGraph (Fin c.length) where
  toSimpleGraph := SimpleGraph.cycleGraph c.length
  decidableAdj := inferInstance
  weight i := c[i]

@[simp]
theorem cyclePlumbing_toSimpleGraph (c : List ℤ) :
    (cyclePlumbing c).toSimpleGraph = SimpleGraph.cycleGraph c.length := (rfl)

@[simp]
theorem cyclePlumbing_weight (c : List ℤ) (i : Fin c.length) : (cyclePlumbing c).weight i = c[i] :=
  (rfl)

/-- For at least three curves, the cycle of rational curves is the plumbing graph on the cycle
graph. -/
theorem intersectionMatrix_cyclePlumbing {c : List ℤ} (hc : 3 ≤ c.length) :
    (cyclePlumbing c).intersectionMatrix = cycleIntersectionMatrix c := by
  ext i j
  simp only [PlumbingGraph.intersectionMatrix_apply, cyclePlumbing_weight,
    cycleIntersectionMatrix_apply, cyclePlumbing_toSimpleGraph, add_assoc]
  congr 1
  generalize c.length = m at hc i j ⊢
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  -- Adjacency in the cycle graph says that one index is the cyclic successor of the other.
  have hadj : (SimpleGraph.cycleGraph (n + 2)).Adj i j ↔
      finRotate _ j = i ∨ finRotate _ i = j := by
    simp only [SimpleGraph.cycleGraph_adj, finRotate_apply, sub_eq_iff_eq_add]
    grind
  -- The two neighbours of `i` are distinct because there are at least three curves.
  have hex : ¬(finRotate _ i = j ∧ finRotate _ j = i) := by
    rintro ⟨h₁, h₂⟩
    rw [Fin.ext_iff, Fin.coe_finRotate_eq_ite] at h₁ h₂
    have := i.isLt
    have := j.isLt
    split_ifs at h₁ h₂ <;> omega
  simp only [hadj]
  split_ifs <;> simp_all

/-! ### The self-pairing -/

/-- *The self-pairing of a cycle.* For a cycle $`\sum_i x_i S_i`, the self-intersection is the
dominance sum $`\sum_i (c_i + 2) x_i^2` minus the sum of the squared cyclic differences
$`(x_i - x_{i+1})^2`. -/
theorem dotProduct_cycleIntersectionMatrix_mulVec (c : List ℤ) (x : Fin c.length → ℤ) :
    x ⬝ᵥ (cycleIntersectionMatrix c *ᵥ x) =
      ∑ i, (c[i] + 2) * x i ^ 2 - ∑ i, (x i - x (finRotate _ i)) ^ 2 := by
  have hsq : ∑ i, x (finRotate _ i) ^ 2 = ∑ i, x i ^ 2 :=
    Equiv.sum_comp (finRotate _) fun i => x i ^ 2
  have hback : ∑ i, x i * x ((finRotate _).symm i) = ∑ i, x (finRotate _ i) * x i :=
    (Equiv.sum_comp (finRotate _) fun i => x i * x ((finRotate _).symm i)).symm.trans
      (by simp only [Equiv.symm_apply_apply])
  simp only [dotProduct, cycleIntersectionMatrix_mulVec_apply, mul_add, Finset.sum_add_distrib,
    hback]
  simp only [sub_sq, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsq,
    ← Finset.mul_sum]
  rw [← sub_eq_zero]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

/-- The sum $`Z = \sum_i S_i` of all the curves of a cycle has $`Z \cdot Z = \sum_i c_i + 2n`.
Combined with the adjunction values $`K \cdot S_i = -2 - c_i`, valid both for a smooth rational
curve and for a nodal one, this is the numerical identity $`Z \cdot Z + K \cdot Z = 0` behind the
arithmetic genus one of the cycle. -/
theorem dotProduct_cycleIntersectionMatrix_mulVec_one (c : List ℤ) :
    1 ⬝ᵥ (cycleIntersectionMatrix c *ᵥ 1) = c.sum + 2 * c.length := by
  rw [dotProduct_cycleIntersectionMatrix_mulVec]
  simp only [Pi.one_apply, one_pow, mul_one, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero,
    sub_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (c.length : ℤ)]
  congr 1
  simp

/-! ### Negative definiteness -/

/-- The pairing of the negated intersection form of a cycle, in the form used by
{name}`Matrix.posSemidef_iff_dotProduct_mulVec` and {name}`Matrix.posDef_iff_dotProduct_mulVec`. -/
private theorem star_dotProduct_neg_cycleIntersectionMatrix_mulVec (c : List ℤ)
    (x : Fin c.length → ℤ) :
    star x ⬝ᵥ (-cycleIntersectionMatrix c *ᵥ x) =
      ∑ i, (x i - x (finRotate _ i)) ^ 2 - ∑ i, (c[i] + 2) * x i ^ 2 := by
  rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial, dotProduct_cycleIntersectionMatrix_mulVec,
    neg_sub]

/-- Each term of the dominance sum is nonpositive when every $`c_i \le -2`. -/
private theorem dominance_term_nonpos {c : List ℤ} (h : ∀ a ∈ c, a ≤ -2) (x : Fin c.length → ℤ)
    (i : Fin c.length) : (c[i] + 2) * x i ^ 2 ≤ 0 := by
  have hi : c[i] ≤ -2 := h _ (List.getElem_mem _)
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- *A cycle with all weights at most $`-2` is negative semidefinite.* The hypothesis bounds the
weights $`c_i`, which are the self-intersections only for at least two curves. -/
theorem posSemidef_neg_cycleIntersectionMatrix {c : List ℤ} (h : ∀ a ∈ c, a ≤ -2) :
    (-cycleIntersectionMatrix c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_cycleIntersectionMatrix c).neg, fun x => ?_⟩
  rw [star_dotProduct_neg_cycleIntersectionMatrix_mulVec, sub_nonneg]
  exact (Finset.sum_nonpos fun i _ => dominance_term_nonpos h x i).trans
    (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- *A cycle with all weights at most $`-2`, one of them at most $`-3`, is negative definite.*
A vector with nonnegative self-pairing has vanishing cyclic differences, so it is
constant along the cycle, and it vanishes at a curve with $`c_i \le -3`. -/
theorem posDef_neg_cycleIntersectionMatrix {c : List ℤ} (h : ∀ a ∈ c, a ≤ -2)
    (h₃ : ∃ a ∈ c, a ≤ -3) : (-cycleIntersectionMatrix c).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_cycleIntersectionMatrix c).neg, fun x hx => ?_⟩
  rw [star_dotProduct_neg_cycleIntersectionMatrix_mulVec, sub_pos]
  have hterm := dominance_term_nonpos h x
  refine lt_of_le_of_ne ((Finset.sum_nonpos fun i _ => hterm i).trans
    (Finset.sum_nonneg fun i _ => sq_nonneg _)) fun heq => hx ?_
  -- Both sums vanish: the dominance sum is nonpositive and the sum of squares nonnegative.
  have hsq : ∑ i, (x i - x (finRotate _ i)) ^ 2 = 0 :=
    le_antisymm (heq ▸ Finset.sum_nonpos fun i _ => hterm i)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hdom : ∑ i, (c[i] + 2) * x i ^ 2 = 0 := heq.trans hsq
  -- So `x` is constant along the cycle ...
  have hconst := Fin.apply_eq_apply_of_forall_apply_finRotate_eq (x := x) fun i =>
    (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hsq i
        (Finset.mem_univ _)))).symm
  -- ... and vanishes at a curve of weight at most `-3`.
  obtain ⟨_, hmem, ha⟩ := h₃
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
  have h0 : x ⟨k, hk⟩ = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hterm i).mp hdom ⟨k, hk⟩
      (Finset.mem_univ _)
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp this).resolve_left (by simp only [Fin.getElem_fin]; omega))
  exact funext fun i => (hconst i ⟨k, hk⟩).trans h0

/-- *Negative definiteness of a cycle.* For a nonempty cycle with all weights $`c_i \le -2`, the
intersection form is negative definite exactly when some weight satisfies $`c_i \le -3`. When every
$`c_i = -2` the sum of all the curves is nonzero and has square zero. -/
theorem posDef_neg_cycleIntersectionMatrix_iff {c : List ℤ} (h : ∀ a ∈ c, a ≤ -2)
    (hc : c ≠ []) : (-cycleIntersectionMatrix c).PosDef ↔ ∃ a ∈ c, a ≤ -3 := by
  refine ⟨fun hpos => ?_, posDef_neg_cycleIntersectionMatrix h⟩
  by_contra! hall
  have h2 : c.sum = -2 * c.length := by
    rw [List.sum_eq_length_nsmul c (-2) fun a ha => by linarith [h a ha, hall a ha]]
    simp [mul_comm]
  have hone : (1 : Fin c.length → ℤ) ≠ 0 := by
    have : NeZero c.length := ⟨List.length_pos_iff.mpr hc |>.ne'⟩
    exact one_ne_zero
  have := hpos.dotProduct_mulVec_pos hone
  rw [Matrix.neg_mulVec, dotProduct_neg, star_trivial,
    dotProduct_cycleIntersectionMatrix_mulVec_one, h2] at this
  linarith

/-- For at least three curves, the plumbing of a cycle of curves of self-intersection at most
$`-2`, one of them at most $`-3`, is negative definite; here the weights are the
self-intersections. -/
theorem isNegativeDefinite_cyclePlumbing {c : List ℤ} (hc : 3 ≤ c.length) (h : ∀ a ∈ c, a ≤ -2)
    (h₃ : ∃ a ∈ c, a ≤ -3) : (cyclePlumbing c).IsNegativeDefinite := by
  rw [PlumbingGraph.isNegativeDefinite_iff, intersectionMatrix_cyclePlumbing hc]
  exact posDef_neg_cycleIntersectionMatrix h h₃

/-! ### Cycles of Hirzebruch–Jung periods -/

/-- *The cycle of a reduced quadratic irrational is negative definite.* For a reduced {lean}`w` and
any number {lean}`k` of repetitions, the cycle of rational curves with weights $`-b_i`, read off
{lean}`k` copies of the Hirzebruch–Jung period $`[b_0, \ldots, b_{d-1}]` of {lean}`w`, has negative
definite intersection form: every digit is at least $`2` and some digit is at least $`3`. When the
cycle has a single curve, its self-intersection is $`2 - b_0`. -/
theorem HirzebruchJung.IsReduced.posDef_neg_cycleIntersectionMatrix {F : Type*} [Field F]
    {v₁ v₂ : F →+* ℝ} {w : F} (hw : IsReduced v₁ v₂ w) (k : ℕ) :
    (-cycleIntersectionMatrix
      (List.replicate k ((hjPeriod v₁ w).map fun b => -b)).flatten).PosDef := by
  by_cases hk : k ≠ 0 ∧ hjPeriod v₁ w ≠ []
  · refine TauCeti.posDef_neg_cycleIntersectionMatrix (fun a ha => ?_) ?_
    · simp only [List.mem_flatten, List.mem_replicate] at ha
      obtain ⟨_, ⟨-, rfl⟩, ha⟩ := ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      linarith [hw.two_le_of_mem_hjPeriod hb]
    · obtain ⟨b, hb, h2⟩ := hw.exists_mem_hjPeriod_two_lt hk.2
      refine ⟨-b, ?_, by omega⟩
      simp only [List.mem_flatten, List.mem_replicate]
      exact ⟨_, ⟨hk.1, rfl⟩, List.mem_map_of_mem hb⟩
  -- Otherwise the cycle is empty, and the empty matrix is positive definite.
  have : IsEmpty (Fin (List.replicate k ((hjPeriod v₁ w).map fun b => -b)).flatten.length) := by
    rcases not_and_or.mp hk with hk | hp
    · simp [not_not.mp hk]
    · simp [not_not.mp hp]
  exact Matrix.PosDef.of_isEmpty _

end TauCeti
