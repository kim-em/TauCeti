/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.RingTheory.PowerSeries.Trunc
import scripts.DocRoles

set_option doc.verso true

/-!
# The linear recurrence satisfied by the traces of the powers of a matrix

Let $`A` be a $`d \times d` matrix over a commutative ring, write $`c_k` for the coefficients of
$`\det(1 - XA)`, i.e. {name}`Matrix.charpolyRev` $`A` and $`S_n = tr (A^n)` for the traces of its
powers, including the zeroth power sum $`S_0 = d`. Newton's identities and the recurrence of the
power sums are the two ranges of the single identity

$`S_m + c_1 S_{m-1} + \cdots + c_m S_0 = (d - m) c_m`,

valid in every degree $`m`: for $`1 \le m \le d` it is Newton's identity
$`S_m + c_1 S_{m-1} + \cdots + c_{m-1} S_1 + m c_m = 0`, and from $`m = d` on it says that the
sequence $`S` satisfies the linear recurrence of order $`d` whose coefficients are those of
$`\det(1 - X(A))`. The matrices themselves satisfy the same recurrence: from $`m = d` on,
$`A^m + c_1 A^{m-1} + \cdots + c_d A^{m-d} = 0`, a reversed form of the Cayley–Hamilton theorem.

For a graded family of endomorphisms $`f_i` of finite free modules $`V_i` and weights $`w_i`, such
as the signs $`(-1)^i` of a Lefschetz number, the weighted sums
$`N_m = \sum_i w_i \operatorname{tr}(f_i^m)` satisfy the linear recurrence whose coefficients are
those of the product $`\prod_i \det(1 - X f_i)`, from the total rank
$`\sum_i \operatorname{rank} V_i` on. Here $`N_0 = \sum_i w_i \operatorname{rank} V_i`, which for
the signs $`(-1)^i` is the Euler characteristic. This is how the product of all the characteristic
factors of Frobenius annihilates the alternating point-count sequence. Cancellations between the
factors may lower the minimal order of the recurrence, but never raise it.

## Main results

* {forward}`Matrix.sum_coeff_charpolyRev_smul_pow_eq_zero`: $`\sum_{k \le m} c_k A^{m - k} = 0` for
  $`d \le m`.
* {forward}`Matrix.sum_coeff_charpolyRev_mul_trace_pow`: $`\sum_{k \le m} c_k S_{m-k} = (d - m) c_m`
  for every $`m`.
* {forward}`Matrix.sum_coeff_charpolyRev_mul_trace_pow_eq_zero`: the recurrence
  $`\sum_{k \le m} c_k S_{m-k} = 0` for $`d \le m`.
* {forward}`LinearMap.sum_coeff_reverse_charpoly_mul_trace_pow`,
  {forward}`LinearMap.sum_coeff_reverse_charpoly_mul_trace_pow_eq_zero`: the same for an
  endomorphism of a finite free module.
* {forward}`LinearMap.sum_coeff_prod_reverse_charpoly_mul_sum_trace_pow_eq_zero`: the product
  $`\prod_i \det(1 - X f_i)` annihilates the weighted trace sums
  $`\sum_i w_i \operatorname{tr}(f_i^m)` from the total rank on.

## References

* J. S. Milne, _Lectures on étale cohomology_, Lemma 27.5 and Theorem 27.6, pp. 155–156.
* P. Deligne, _La conjecture de Weil. I_, Publ. Math. IHÉS 43 (1974), equation (1.5.3).
* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Oxford (1995), Ch. I,
  §2 (Newton's formulas).
-/

public section

open Polynomial Finset
open scoped PowerSeries

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- *The reversed Cayley–Hamilton theorem.* If $`c(k)` are the coefficients of $`\det(1 - X(A))`,
then $`\sum_{k \in \operatorname{range}(m + 1)} c(k) \cdot A^{m - k} = 0` for every {lean}`m` at
least the size of {lean}`A`. -/
theorem sum_coeff_charpolyRev_smul_pow_eq_zero (A : Matrix n n R) {m : ℕ}
    (hm : Fintype.card n ≤ m) :
    ∑ k ∈ range (m + 1), A.charpolyRev.coeff k • A ^ (m - k) = 0 := by
  nontriviality R
  set d := Fintype.card n
  -- Only the coefficients up to the dimension `d` survive.
  rw [← sum_subset (range_subset_range.mpr (by omega : d + 1 ≤ m + 1)) fun k _ hk ↦ by
    rw [coeff_charpolyRev_eq_zero A (by rw [mem_range] at hk; omega), zero_smul]]
  -- Reindex by `k ↦ d - k` and factor out `A ^ (m - d)`: what remains is `aeval A A.charpoly`.
  rw [← sum_range_reflect, ← mul_zero (A ^ (m - d)), ← aeval_self_charpoly A,
    aeval_eq_sum_range' (n := d + 1) (by rw [charpoly_natDegree_eq_dim]; omega), mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ d := by rw [mem_range] at hj; omega
  rw [show d + 1 - 1 - j = d - j by omega, coeff_charpolyRev_card_sub A hj, mul_smul_comm,
    ← pow_add, show m - d + j = m - (d - j) by omega]

/-- *Newton's identities with the zeroth power sum.* If $`c(k)` are the coefficients of
$`\det(1 - X(A))` for a $`d \times d` matrix {lean}`A`, then in every degree {lean}`m`,
$`\sum_{k \in \operatorname{range}(m + 1)} c(k) \operatorname{tr}(A^{m - k}) = (d - m) c(m)`, where
$`tr (A^0) = d`. For $`1 \le m \le d` this is Newton's identity
{name}`Matrix.mul_coeff_charpolyRev_eq_neg_sum`; from $`m = d` on both sides vanish
({forward}`Matrix.sum_coeff_charpolyRev_mul_trace_pow_eq_zero`). -/
theorem sum_coeff_charpolyRev_mul_trace_pow (A : Matrix n n R) (m : ℕ) :
    ∑ k ∈ range (m + 1), A.charpolyRev.coeff k * (A ^ (m - k)).trace =
      ((Fintype.card n : R) - m) * A.charpolyRev.coeff m := by
  have h := A.mul_coeff_charpolyRev_eq_neg_sum m
  have hrefl : ∑ k ∈ range m, A.charpolyRev.coeff k * (A ^ (m - k)).trace =
      ∑ j ∈ range m, A.charpolyRev.coeff (m - (j + 1)) * (A ^ (j + 1)).trace := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [show m - 1 - j = m - (j + 1) by omega, show m - (m - (j + 1)) = j + 1 by omega]
  rw [sum_range_succ, hrefl, Nat.sub_self, pow_zero, trace_one]
  linear_combination h

/-- *The linear recurrence of the traces of the powers.* If $`c(k)` are the coefficients of
$`\det(1 - X(A))` for a $`d \times d` matrix {lean}`A`, then the traces $`S j = tr (A^j)`, with
$`S(0) = d`, satisfy $`\sum_{k \in \operatorname{range}(m + 1)} c(k) S(m - k) = 0` for every
$`m \ge d`. -/
theorem sum_coeff_charpolyRev_mul_trace_pow_eq_zero (A : Matrix n n R) {m : ℕ}
    (hm : Fintype.card n ≤ m) :
    ∑ k ∈ range (m + 1), A.charpolyRev.coeff k * (A ^ (m - k)).trace = 0 := by
  rw [sum_coeff_charpolyRev_mul_trace_pow]
  rcases hm.eq_or_lt with rfl | hm
  · rw [sub_self, zero_mul]
  · rw [coeff_charpolyRev_eq_zero A hm, mul_zero]

end Matrix

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- *Newton's identities with the zeroth power sum* for an endomorphism {lean}`f` of a finite free
module of rank $`d`: if $`c(k)` are the coefficients of $`\det(1 - X(f))`, the reverse of the
characteristic polynomial, then
$`\sum_{k \in \operatorname{range}(m + 1)} c(k) \operatorname{tr}(f^{m - k}) = (d - m) c(m)` in
every degree {lean}`m`. -/
theorem sum_coeff_reverse_charpoly_mul_trace_pow (f : Module.End R M) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f.charpoly.reverse.coeff k * trace R M (f ^ (m - k)) =
      ((Module.finrank R M : R) - m) * f.charpoly.reverse.coeff m := by
  nontriviality R
  rw [charpoly_def, Matrix.reverse_charpoly, Module.finrank_eq_card_chooseBasisIndex]
  simp only [trace_eq_matrix_trace R (Module.Free.chooseBasis R M), ← LinearMap.toMatrix_pow]
  exact Matrix.sum_coeff_charpolyRev_mul_trace_pow _ m

/-- *The linear recurrence of the traces of the powers* of an endomorphism {lean}`f` of a finite
free module of rank $`d`: if $`c(k)` are the coefficients of $`\det(1 - X(f))`, then
$`\sum_{k \in \operatorname{range}(m + 1)} c(k) \operatorname{tr}(f^{m - k}) = 0` for every
$`m \ge d`. -/
theorem sum_coeff_reverse_charpoly_mul_trace_pow_eq_zero (f : Module.End R M) {m : ℕ}
    (hm : Module.finrank R M ≤ m) :
    ∑ k ∈ Finset.range (m + 1), f.charpoly.reverse.coeff k * trace R M (f ^ (m - k)) = 0 := by
  nontriviality R
  rw [sum_coeff_reverse_charpoly_mul_trace_pow]
  rcases hm.eq_or_lt with rfl | hm
  · rw [sub_self, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt
      (f.charpoly_natDegree ▸ hm)), mul_zero]

/-- *The product of the characteristic factors annihilates the weighted trace sums.* Let $`f_i` be
endomorphisms of finite free modules $`V_i`, for $`i` in a finite set {lean}`s`, and $`w_i` weights,
such as the signs $`(-1)^i` of a Lefschetz number. If $`c(k)` are the coefficients of
$`\prod_i \det(1 - X f_i)`, then the sums $`N(j) = \sum_i w_i \operatorname{tr}(f_i^j)`, with
$`N(0) = \sum_i w_i \operatorname{rank} V_i`, satisfy
$`\sum_{k \in \operatorname{range}(m + 1)} c(k) N(m - k) = 0` for every {lean}`m` at least the total
rank. -/
theorem sum_coeff_prod_reverse_charpoly_mul_sum_trace_pow_eq_zero {ι : Type*} (s : Finset ι)
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Module.Free R (V i)]
    [∀ i, Module.Finite R (V i)] (f : ∀ i, Module.End R (V i)) (w : ι → R) {m : ℕ}
    (hm : ∑ i ∈ s, Module.finrank R (V i) ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (∏ i ∈ s, (f i).charpoly.reverse).coeff k *
      ∑ i ∈ s, w i * trace R (V i) (f i ^ (m - k)) = 0 := by
  classical
  nontriviality R
  simp_rw [mul_sum, mul_left_comm _ (w _)]
  rw [sum_comm]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [← mul_sum, ← mul_prod_erase s _ hi]
  -- In power series, the sum is the `m`-th coefficient of `(P * mk N) * Q`, where `P` is the
  -- factor of `fᵢ`, whose recurrence kills the coefficients of `P * mk N` from `rank Vᵢ` on, and
  -- `Q` is the product of the other factors, of degree at most the rank of the other `Vⱼ`.
  set u : ℕ → R := fun j ↦ trace R (V i) (f i ^ j)
  have hcoeff (p : R[X]) (j : ℕ) : PowerSeries.coeff j ((p : R⟦X⟧) * PowerSeries.mk u) =
      ∑ k ∈ Finset.range (j + 1), p.coeff k * u (j - k) := by
    rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (p : R⟦X⟧) * PowerSeries.coeff b (PowerSeries.mk u))]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
  have hQ : (∏ j ∈ s.erase i, (f j).charpoly.reverse).natDegree ≤
      ∑ j ∈ s.erase i, Module.finrank R (V j) :=
    (natDegree_prod_le _ _).trans <| sum_le_sum fun j _ ↦
      (reverse_natDegree_le _).trans (charpoly_natDegree (f j)).le
  rw [← hcoeff, Polynomial.coe_mul, mul_right_comm, PowerSeries.coeff_mul_coe_eq_zero
    (fun j hj ↦ by rw [hcoeff]; exact sum_coeff_reverse_charpoly_mul_trace_pow_eq_zero (f i) hj)
    hQ ((add_sum_erase s (fun j ↦ Module.finrank R (V j)) hi).trans_le hm), mul_zero]

end LinearMap
