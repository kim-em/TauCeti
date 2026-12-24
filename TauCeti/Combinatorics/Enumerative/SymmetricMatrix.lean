/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.TwoLineArray
public import TauCeti.RingTheory.MvPowerSeries.Inverse
import TauCeti.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The generating function of symmetric matrices of natural numbers

For a finite linear order $`\sigma`, the symmetric $`\sigma \times \sigma` matrices of natural
numbers, counted by their column sums, have the generating function
$`\prod_i (1 - x_i)^{-1} \prod_{i<j} (1 - x_i x_j)^{-1}`: a symmetric matrix is determined by its
diagonal entries $`a_{ii}`, which add $`a_{ii}` to the $`i`-th column sum, and its entries $`a_{ij}`
above the diagonal, which add $`a_{ij}` to both the $`i`-th and the $`j`-th column sums. Through the
correspondence between matrices and two-line arrays ({name}`TauCeti.twoLineArrayEquivMatrix`), the
same series counts the two-line arrays that are unchanged, up to order, by swapping their lines, by
the multiplicities of their bottom letters. This is the matrix side of Littlewood's identity
$`\sum_\lambda s_\lambda(x) = \prod_i (1 - x_i)^{-1} \prod_{i<j} (1 - x_i x_j)^{-1}`, the sum over
all partitions: the Robinson--Schensted--Knuth correspondence matches these arrays with the
semistandard tableaux of the same content.

## Main statements

* {forward}`TauCeti.mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_isSymm`: the
  inverse of $`\prod_i (1 - x_i) \prod_{i<j} (1 - x_i x_j)` counts symmetric matrices of natural
  numbers by their column sums.
* {forward}`TauCeti.mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_twoLineArray`: it
  counts symmetric two-line arrays by the multiplicities of their bottom letters.

## References

* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Oxford University Press
  (1995), Chapter I, Section 5.
* D. E. Knuth, _Permutations, matrices, and generalized Young tableaux_, Pacific J. Math. 34
  (1970), 709--727.
* R. P. Stanley, _Enumerative Combinatorics_, Vol. 2, Cambridge University Press (1999),
  Section 7.13.
-/

public section

namespace TauCeti

open Finset MvPowerSeries
open Matrix (isSymmDiagUpperIndex isSymmDiagUpperIndex_eq_inl_iff isSymmDiagUpperIndex_eq_inr_iff)

variable {σ R : Type*} [LinearOrder σ] [CommRing R]

/-- The monomial contributed to the column sums of a symmetric matrix by one of its free entries:
$`x_i` for the diagonal entry at $`(i, i)`, and $`x_i x_j` for the entries at $`(i, j)` and
$`(j, i)`, where $`i < j`. -/
private noncomputable def symmWeight : σ ⊕ {p : σ × σ // p.1 < p.2} → σ →₀ ℕ
  | .inl i => Finsupp.single i 1
  | .inr p => Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1

variable [Fintype σ]

/-- The weight of a parameter at {lean}`j` counts the entries of column {lean}`j` it fills. -/
private theorem symmWeight_apply (k : σ ⊕ {p : σ × σ // p.1 < p.2}) (j : σ) :
    symmWeight k j = #{i | isSymmDiagUpperIndex i j = k} := by
  rcases k with a | ⟨⟨a, b⟩, hab⟩
  · by_cases h : a = j
    · subst h
      simp [symmWeight, isSymmDiagUpperIndex_eq_inl_iff, filter_eq']
    · simp [symmWeight, isSymmDiagUpperIndex_eq_inl_iff, Ne.symm h]
  · by_cases ha : a = j
    · subst ha
      simp [symmWeight, isSymmDiagUpperIndex_eq_inr_iff, hab.ne, filter_eq']
    · by_cases hb : b = j
      · subst hb
        simp [symmWeight, isSymmDiagUpperIndex_eq_inr_iff, hab.ne', filter_eq']
      · simp [symmWeight, isSymmDiagUpperIndex_eq_inr_iff, Ne.symm ha, Ne.symm hb]

/-- Column sums of the symmetric matrix with free parameters {lean}`m`. -/
private theorem sum_smul_symmWeight_apply (m : σ ⊕ {p : σ × σ // p.1 < p.2} → ℕ) (j : σ) :
    (∑ k, m k • symmWeight k) j = ∑ i, m (isSymmDiagUpperIndex i j) := by
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    symmWeight_apply, card_eq_sum_ones, mul_sum, sum_filter]
  rw [sum_comm]
  simp

/-- *The generating function of symmetric matrices of natural numbers*: a power series {lean}`g` in
the variables $`x_i`, $`i \in \sigma`, is the inverse of
$`\prod_i (1 - x_i) \prod_{i<j} (1 - x_i x_j)` exactly when its coefficient at $`t` is the number of
symmetric $`\sigma \times \sigma` matrices of natural numbers whose $`j`-th column sum is $`t_j` for
every $`j`. -/
theorem mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_isSymm
    {g : MvPowerSeries σ R} :
    g * ((∏ i, (1 - X i)) * ∏ p ∈ ({p | p.1 < p.2} : Finset (σ × σ)), (1 - X p.1 * X p.2)) = 1 ↔
      ∀ t, coeff t g = Nat.card {A : Matrix σ σ ℕ // A.IsSymm ∧ ∀ j, ∑ i, A i j = t j} := by
  have hprod : (∏ i, (1 - X i)) * ∏ p ∈ ({p | p.1 < p.2} : Finset (σ × σ)), (1 - X p.1 * X p.2) =
      ∏ k, (1 - monomial (symmWeight k) (1 : R)) := by
    rw [Fintype.prod_sum_type, prod_subtype ({p | p.1 < p.2} : Finset (σ × σ))
      (p := fun p => p.1 < p.2) (F := inferInstance) (fun p => by simp)]
    simp [symmWeight, X_def, monomial_mul_monomial]
  rw [hprod, mul_prod_one_sub_monomial_eq_one_iff (fun k => by cases k <;> simp [symmWeight])]
  refine forall_congr' fun t => ?_
  rw [Nat.card_congr (((Matrix.isSymmDiagUpperEquiv ℕ σ).symm.subtypeEquiv
    (q := fun A => ∀ j, ∑ i, A.val i j = t j)
    fun m => ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun A : Matrix σ σ ℕ => A.IsSymm)
      fun A => ∀ j, ∑ i, A i j = t j))]
  refine Finsupp.ext_iff.trans (forall_congr' fun j => ?_)
  simp only [sum_smul_symmWeight_apply, Matrix.coe_isSymmDiagUpperEquiv_symm_apply]

/-- *The generating function of symmetric two-line arrays*: a power series {lean}`g` in the
variables $`x_i`, $`i \in \sigma`, is the inverse of $`\prod_i (1 - x_i) \prod_{i<j} (1 - x_i x_j)`
exactly when its coefficient at $`t` is the number of two-line arrays over {lean}`σ` that are
unchanged, up to order, by swapping their lines, and in which each $`j` occurs $`t_j` times as a
bottom letter. -/
theorem mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_twoLineArray
    {g : MvPowerSeries σ R} :
    g * ((∏ i, (1 - X i)) * ∏ p ∈ ({p | p.1 < p.2} : Finset (σ × σ)), (1 - X p.1 * X p.2)) = 1 ↔
      ∀ t, coeff t g = Nat.card {ws : List (σ × σ) // (ws.map toLex).SortedLE ∧
        ws.Perm (ws.map Prod.swap) ∧ ∀ j, (ws.map Prod.snd).count j = t j} := by
  rw [mul_prod_one_sub_X_mul_prod_one_sub_X_mul_X_eq_one_iff_natCard_isSymm]
  refine forall_congr' fun t => ?_
  rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
    (fun ws : List (σ × σ) => (ws.map toLex).SortedLE) fun ws =>
      ws.Perm (ws.map Prod.swap) ∧ ∀ j, (ws.map Prod.snd).count j = t j).symm.trans
    (twoLineArrayEquivMatrix.subtypeEquiv fun ws => ?_))]
  rw [perm_map_swap_iff_isSymm_twoLineArrayEquivMatrix]
  simp only [count_map_snd_eq_sum_twoLineArrayEquivMatrix]

end TauCeti
