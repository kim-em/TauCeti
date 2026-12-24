/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Arborescence
public import TauCeti.Combinatorics.WeightedDigraph.OutLaplacian
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Dynamics.ForwardOrbit
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The directed matrix-tree theorem

For a weight function $`w : V \to V \to R` on a finite vertex type, with values in a commutative
ring, delete the row and the column of a vertex $`r` from the out-degree Laplacian
{name}`TauCeti.outLaplacian` of $`w`. The determinant of the remaining matrix is the arborescence
sum {name}`TauCeti.arborescenceSum` of $`w` and $`r`: the sum, over the spanning arborescences
converging to $`r`, of the products of the weights of their arcs. No connectivity is assumed, and
loops cancel from both sides. More precisely, every entry in column $`j` of the adjugate of the
Laplacian is the arborescence sum at $`j`. Since the determinant of the Laplacian vanishes, the row
vector of arborescence sums is then a left null vector of the Laplacian; for a stochastic matrix
$`P` this says that the row vector of arborescence sums of $`P` is invariant under $`P`, the
algebraic identity behind the Markov chain tree theorem.

## Main results

* {forward}`TauCeti.det_submatrix_outLaplacian`: the directed matrix-tree theorem (Tutte), for the
  principal minors of the out-degree Laplacian.
* {forward}`TauCeti.adjugate_outLaplacian`: the adjugate form,
  $`\operatorname{adj}(L, i, j) = \operatorname{arborescenceSum}(w, j)`.
* {forward}`TauCeti.det_outLaplacian_add_const`: adding the constant $`c` to every entry of the
  Laplacian gives the determinant
  $`c \cdot \operatorname{card}(V) \cdot \sum_r \operatorname{arborescenceSum}(w, r)`, a single
  determinant recording the sum of the arborescence sums over all roots.
* {forward}`TauCeti.det_submatrix_diagonal_sub_of`: the principal minors of the in-degree Laplacian
  $`\operatorname{diagonal}(v \mapsto \sum_u w(u, v)) - \operatorname{of}(w)` are the arborescence
  sums of the transposed weights $`(u, v) \mapsto w(v, u)`, which count the spanning arborescences
  in which the root reaches every vertex.
* {forward}`TauCeti.arborescenceSum_vecMul_outLaplacian_eq_zero`: $`\tau L = 0` for the row vector
  $`\tau` of arborescence sums.
* {forward}`TauCeti.arborescenceSum_vecMul_of_mem_rowStochastic`: $`\tau P = \tau` for a
  row-stochastic matrix $`P`; {forward}`TauCeti.arborescenceSum_vecMul_of_sum_eq_one` and
  {forward}`TauCeti.arborescenceSum_vecMul_of_sum_eq_zero` state it for weights whose rows sum to
  $`1` or to $`0`.

## Implementation notes

Row $`v` of the reduced Laplacian is $`\sum_u w(v, u) \cdot (e(v) - e(u))`, where $`e(u)` is the
coordinate vector of $`u` among the vertices other than $`r`, and $`e(r) = 0`. Expanding the
determinant by multilinearity in the rows gives a sum over the functions $`p` from the vertices
other than $`r` to $`V` of $`\prod_v w(v, p(v))` times the determinant of the matrix with rows
$`e(v) - e(p(v))`. Extend $`p` by $`p(r) = r`. When $`p` is an arborescence, that matrix is block
triangular for the distance to the root, with identity blocks, so its determinant is $`1`. Otherwise
the indicator of the vertices that never reach the root is a nonzero vector in its kernel, so its
determinant is $`0`.

For the adjugate form, let $`B` be the Laplacian with row $`j` replaced by the coordinate vector of
$`i`, so that $`\operatorname{adj}(L, i, j) = \det B`. As the rows of the Laplacian sum to $`0`,
$`B` sends the all-ones vector to the coordinate vector of $`j`, and
$`\operatorname{adj}(B) \cdot B = \det B \cdot 1` then gives
$`\det B = \operatorname{adj}(B, j, j)`, which is the diagonal entry $`\operatorname{adj}(L, j, j)`,
the principal minor at $`j`. This works over every commutative ring directly, without passing to
indeterminate weights.

## References

* W. T. Tutte, _The dissection of equilateral triangles into equilateral triangles_,
  Proc. Cambridge Philos. Soc. 44 (1948), 463–482.
* R. P. Stanley, _Topics in Algebraic Combinatorics_, author's draft, version of 1 February
  2013, Chapter 10, Theorem 10.4 and the note after it, p. 193.
* R. Lyons and Y. Peres, _Probability on Trees and Networks_, Cambridge University Press, 2016,
  §4.4, p. 117 (the Markov chain tree theorem).
-/

public section

open Finset Function Matrix

namespace TauCeti

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

omit [Fintype V] in
variable (R) in
/-- The coordinate vector of a vertex {lean}`u` among the vertices other than {lean}`r`; it is $`0`
when $`u = r`. -/
private def coordVec (r u : V) (j : {v // v ≠ r}) : R :=
  if (j : V) = u then 1 else 0

/-- Pairing the coordinate vector of {lean}`u` with the restriction of $`f : V \to R` reads off
{lean}`f u`, and $`0` at the root. -/
private theorem sum_coordVec_mul (r u : V) (f : V → R) :
    ∑ j : {v // v ≠ r}, coordVec R r u j * f j = if u = r then 0 else f u := by
  simp only [coordVec]
  rw [← sum_subtype (univ.erase r) (by simp) fun j ↦ (if j = u then 1 else 0) * f j]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_erase, mem_univ, and_true]
  split_ifs <;> simp_all

/-- Each row of the reduced out-degree Laplacian is a weighted sum of differences of coordinate
vectors. -/
private theorem submatrix_outLaplacian_eq_of_sum (w : V → V → R) (r : V) :
    (outLaplacian w).submatrix ((↑) : {v // v ≠ r} → V) (↑) =
      of fun v : {v // v ≠ r} ↦ ∑ u, w v u • (coordVec R r v - coordVec R r u) := by
  ext v j
  simp only [submatrix_apply, outLaplacian_apply, of_apply, Finset.sum_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, coordVec, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    sum_ite_eq, mem_univ, ite_true]
  by_cases h : (j : V) = v
  · simp [h]
  · simp [h, Ne.symm h]

/-- The matrix with rows $`e(v) - e(p(v))` of a parent function {lean}`p` that is not an
arborescence has determinant $`0`: the indicator of the vertices that never reach {lean}`r` lies in
its kernel.
-/
private theorem det_of_not_isArborescence {r : V} {p : V → V} (hp : p r = r)
    (h : ¬IsArborescence r p) :
    (of fun v : {v // v ≠ r} ↦ coordVec R r v - coordVec R r (p v)).det = 0 := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v, ¬∃ k, p^[k] v = r := by
    simpa [isArborescence_def, hp] using h
  have hv₀r : v₀ ≠ r := by
    rintro rfl
    exact hv₀ ⟨0, rfl⟩
  let y : V → R := fun u ↦ if ∃ k, p^[k] u = r then 0 else 1
  refine det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := fun j ↦ y j)
    (i := ⟨v₀, hv₀r⟩) ?_ (by simp [y, hv₀])
  ext v
  have hy : y r = 0 := by simp [y, show ∃ k, p^[k] r = r from ⟨0, rfl⟩]
  have hvp : y v = y (p v) := by
    simp only [y, exists_iterate_eq_iff_exists_iterate_apply_eq v.property]
  simp only [mulVec, dotProduct, of_apply, Pi.sub_apply, sub_mul, sum_sub_distrib,
    sum_coordVec_mul, Pi.zero_apply]
  split_ifs with h₁ h₂ <;> simp_all

/-- The matrix with rows $`e(v) - e(p(v))` of an arborescence {lean}`p` converging to {lean}`r` has
determinant $`1`: it is block triangular for the distance to the root, with identity blocks. -/
private theorem det_of_isArborescence {r : V} {p : V → V} (h : IsArborescence r p) :
    (of fun v : {v // v ≠ r} ↦ coordVec R r v - coordVec R r (p v)).det = 1 := by
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq h.exists_iterate_eq
  set M := of fun v : {v // v ≠ r} ↦ coordVec R r v - coordVec R r (p v)
  have hM : M.BlockTriangular fun v ↦ OrderDual.toDual (d v) := by
    intro i j hij
    have hij' : d i < d j := OrderDual.toDual_lt_toDual.mp hij
    have hji : (j : V) ≠ i := fun he ↦ hij'.ne (by rw [he])
    have hjp : (j : V) ≠ p i := fun he ↦ (hij'.trans' (hd i i.property)).ne (by rw [he])
    simp [M, coordVec, hji, hjp]
  rw [hM.det]
  refine prod_eq_one fun a _ ↦ ?_
  have hblock : M.toSquareBlock (fun v ↦ OrderDual.toDual (d v)) a = 1 := by
    ext i j
    have hij : d i = d j := by simpa using i.property.trans j.property.symm
    have hjp : ((j : {v // v ≠ r}) : V) ≠ p i := fun he ↦ (hd i i.val.property).ne (by rw [hij, he])
    by_cases hji : i = j
    · subst hji
      simp [M, coordVec, hjp]
    · have hji' : ((j : {v // v ≠ r}) : V) ≠ i := fun he ↦ hji (by ext; exact he.symm)
      simp [M, coordVec, hji, hji', hjp]
  rw [hblock, det_one]

omit [Fintype V] in
/-- The parent function extending {lean}`p` from the vertices other than {lean}`r` by
$`r \mapsto r`. -/
private def extendRoot (r : V) (p : {v // v ≠ r} → V) : V → V :=
  fun v ↦ if h : v = r then r else p ⟨v, h⟩

omit [Fintype V] in
@[simp]
private theorem extendRoot_apply_coe (r : V) (p : {v // v ≠ r} → V) (v : {v // v ≠ r}) :
    extendRoot r p v = p v := by
  simp [extendRoot, v.property]

omit [Fintype V] in
private theorem extendRoot_apply_root (r : V) (p : {v // v ≠ r} → V) : extendRoot r p r = r := by
  simp [extendRoot]

omit [Fintype V] in
/-- A parent function fixing {lean}`r` is the extension of its restriction to the vertices other
than {lean}`r`. -/
private theorem extendRoot_restrict {r : V} {p : V → V} (hp : p r = r) :
    extendRoot r (fun v : {v // v ≠ r} ↦ p v) = p := by
  funext v
  by_cases hv : v = r
  · subst hv
    rw [extendRoot_apply_root, hp]
  · exact extendRoot_apply_coe r _ ⟨v, hv⟩

/-- *The directed matrix-tree theorem* (Tutte). Over a commutative ring, the determinant of the
out-degree Laplacian with the row and the column of {lean}`r` deleted is the arborescence sum at
{lean}`r`: the weighted sum of the spanning arborescences converging to {lean}`r`. -/
theorem det_submatrix_outLaplacian (w : V → V → R) (r : V) :
    ((outLaplacian w).submatrix ((↑) : {v // v ≠ r} → V) (↑)).det = arborescenceSum w r := by
  -- Expand the determinant by multilinearity in the rows.
  have hexp : ((outLaplacian w).submatrix ((↑) : {v // v ≠ r} → V) (↑)).det =
      ∑ p : {v // v ≠ r} → V, (∏ v : {v // v ≠ r}, w v (p v)) *
        (of fun v : {v // v ≠ r} ↦ coordVec R r v - coordVec R r (extendRoot r p v)).det := by
    rw [submatrix_outLaplacian_eq_of_sum]
    -- `Matrix.det` is `Matrix.detRowAlternating` evaluated on the rows of the matrix.
    refine ((detRowAlternating (R := R) (n := {v // v ≠ r})).toMultilinearMap.map_sum
      fun v u ↦ w v u • (coordVec R r v - coordVec R r u)).trans (sum_congr rfl fun p _ ↦ ?_)
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    simp only [extendRoot_apply_coe]
    rfl
  -- Each term is the weight of `p` if its extension is an arborescence, and `0` otherwise.
  have hterm (p : {v // v ≠ r} → V) :
      (of fun v : {v // v ≠ r} ↦ coordVec R r v - coordVec R r (extendRoot r p v)).det =
        if IsArborescence r (extendRoot r p) then 1 else 0 := by
    split_ifs with h
    · exact det_of_isArborescence h
    · exact det_of_not_isArborescence (extendRoot_apply_root r p) h
  rw [hexp, arborescenceSum_def]
  simp only [hterm, mul_ite, mul_one, mul_zero, ← sum_filter]
  -- Restriction to the vertices other than `r` identifies the arborescences converging to `r`
  -- with the functions on those vertices whose extension is an arborescence.
  refine sum_nbij' (extendRoot r) (fun p v ↦ p v) (fun p hp ↦ by simpa using hp)
    (fun p hp ↦ ?_) (fun p _ ↦ funext fun v ↦ extendRoot_apply_coe r p v) (fun p hp ↦ ?_)
    (fun p _ ↦ ?_)
  · simpa [extendRoot_restrict ((mem_filter.1 hp).2).apply_root] using hp
  · exact extendRoot_restrict ((mem_filter.1 hp).2).apply_root
  · simp [prod_subtype (univ.erase r) (p := (· ≠ r)) (by simp)]

/-- *The directed matrix-tree theorem, adjugate form.* Over a commutative ring, every entry in
column {lean}`j` of the adjugate of the out-degree Laplacian is the arborescence sum at {lean}`j`.
-/
theorem adjugate_outLaplacian (w : V → V → R) (i j : V) :
    (outLaplacian w).adjugate i j = arborescenceSum w j := by
  rw [adjugate_apply_eq_adjugate_apply_self_of_sum_eq_zero _ (fun k _ ↦ sum_outLaplacian_apply w k),
    adjugate_apply_self_eq_det_submatrix, det_submatrix_outLaplacian]

/-- Adding the constant {lean}`c` to every entry of the out-degree Laplacian on a nonempty vertex
type gives a matrix whose determinant is {lean}`c` times the number of vertices times the sum of the
arborescence sums over all roots. -/
theorem det_outLaplacian_add_const [Nonempty V] (w : V → V → R) (c : R) :
    (outLaplacian w + of fun _ _ ↦ c).det = c * Fintype.card V * ∑ r, arborescenceSum w r := by
  -- The constant matrix has rank one, and every entry of column `j` of the adjugate is the
  -- arborescence sum at `j`.
  have hc : (of fun _ _ ↦ c : Matrix V V R) = vecMulVec (fun _ ↦ c) fun _ ↦ 1 := by
    ext
    simp [vecMulVec_apply]
  rw [hc, det_add_vecMulVec, det_outLaplacian_eq_zero, zero_add]
  simp [dotProduct, mulVec, adjugate_outLaplacian, ← sum_mul, card_univ]
  ring

/-- *The directed matrix-tree theorem for diverging arborescences.* Over a commutative ring, the
determinant of the in-degree Laplacian {lean}`diagonal (fun v ↦ ∑ u, w u v) - of w` with the row and
the column of {lean}`r` deleted is the arborescence sum of the transposed weights
{lean}`fun u v ↦ w v u` at {lean}`r`: the weighted sum of the spanning arborescences in which
{lean}`r` reaches every vertex, an arc from $`p(v)` to $`v` having the weight $`w(p(v), v)`. -/
theorem det_submatrix_diagonal_sub_of (w : V → V → R) (r : V) :
    ((diagonal (fun v ↦ ∑ u, w u v) - of w).submatrix ((↑) : {v // v ≠ r} → V) (↑)).det =
      arborescenceSum (fun u v ↦ w v u) r := by
  rw [← transpose_outLaplacian_swap, ← transpose_submatrix, det_transpose,
    det_submatrix_outLaplacian]

/-- The row vector of arborescence sums is a left null vector of the out-degree Laplacian:
$`\sum_u \tau(u) \, L(u, v) = 0` for every $`v`, where
$`\tau(r) = \operatorname{arborescenceSum}(w, r)`. -/
theorem arborescenceSum_vecMul_outLaplacian_eq_zero (w : V → V → R) :
    arborescenceSum w ᵥ* outLaplacian w = 0 := by
  ext v
  have : Nonempty V := ⟨v⟩
  -- Every row of the adjugate is the vector of arborescence sums, and `adj L * L = det L • 1`.
  simpa [Matrix.mul_apply, adjugate_outLaplacian, vecMul, dotProduct] using
    congr_fun (congr_fun (adjugate_mul (outLaplacian w)) v) v

/-- For weights whose rows sum to $`1`, the row vector of arborescence sums is a left eigenvector
of the matrix of weights for the eigenvalue $`1`. -/
theorem arborescenceSum_vecMul_of_sum_eq_one {w : V → V → R} (h : ∀ v, ∑ u, w v u = 1) :
    arborescenceSum w ᵥ* of w = arborescenceSum w := by
  have := arborescenceSum_vecMul_outLaplacian_eq_zero w
  rwa [outLaplacian_of_sum_eq_one h, vecMul_sub, vecMul_one, sub_eq_zero, eq_comm] at this

/-- For a row-stochastic matrix {lean}`P`, the row vector $`\tau` of arborescence sums of {lean}`P`
satisfies $`\tau P = \tau`. -/
theorem arborescenceSum_vecMul_of_mem_rowStochastic [PartialOrder R] [IsOrderedRing R]
    {P : Matrix V V R} (hP : P ∈ rowStochastic R V) :
    arborescenceSum P ᵥ* P = arborescenceSum P :=
  arborescenceSum_vecMul_of_sum_eq_one (sum_row_of_mem_rowStochastic hP)

/-- For weights whose rows sum to $`0`, such as the generator of a continuous-time Markov chain,
the row vector of arborescence sums is a left null vector of the matrix of weights. -/
theorem arborescenceSum_vecMul_of_sum_eq_zero {w : V → V → R} (h : ∀ v, ∑ u, w v u = 0) :
    arborescenceSum w ᵥ* of w = 0 := by
  have := arborescenceSum_vecMul_outLaplacian_eq_zero w
  rwa [outLaplacian_of_sum_eq_zero h, vecMul_neg, neg_eq_zero] at this

end TauCeti
