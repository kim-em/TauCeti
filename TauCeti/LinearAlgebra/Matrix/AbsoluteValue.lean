/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Int
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Entrywise absolute-value bounds for matrices

This file bounds the determinant, the entries of a product and the entries of the adjugate of a
matrix through entrywise bounds, starting with the $`\mathcal{l}^1` and ultrametric forms of
Hadamard's determinant bound.

For a square matrix $`A` and an absolute value $`\operatorname{abv}`, the absolute value of the
determinant is at most the product over the rows of the $`\mathcal{l}^1` norms of the rows:
$`\operatorname{abv}(\det A) \le \prod_i \sum_j \operatorname{abv}(A(i, j))`, and the same holds
with columns in place of rows. When $`\operatorname{abv}` is nonarchimedean
({name}`IsNonarchimedean` of $`\operatorname{abv}`), the ultrametric inequality on the Leibniz sum
replaces the $`\mathcal{l}^1` sum by an entrywise row or column bound: if
$`\operatorname{abv}(A(i, j)) \le b(i)` (or $`b(j)`), then
$`\operatorname{abv}(\det A) \le \prod_i b(i)` (or $`\prod_j b(j)`). For an arbitrary absolute
value, the same entrywise row or column bounds give
$`\operatorname{abv}(\det A) \le n! \cdot \prod_i b(i)`, one factor for each of the $`n!`
permutations.

The proof is the Leibniz expansion. Each permutation contributes one product
$`\prod_i \operatorname{abv}(A(i, \sigma(i)))`, and expanding the product of the row sums gives the
sum of $`\prod_i \operatorname{abv}(A(i, f(i)))` over _all_ maps $`f`, of which the permutations are
a part. In the nonarchimedean case, {name}`IsNonarchimedean.finset_image_add_of_nonempty` bounds
$`\operatorname{abv}(\det A)` by a single permutation term instead of the sum. These bounds
complement Mathlib's {name (scope := "Mathlib.LinearAlgebra.Matrix.AbsoluteValue")}`Matrix.det_le`,
which bounds the determinant by $`n! \cdot x^n` from a uniform entrywise bound $`x`; the factorial
row form keeps a separate bound for each row, and the $`\mathcal{l}^1` form is sharper when the rows
have very different sizes, as for the logarithmic embeddings of a family of units in the bound on
the regulator.

Over a linearly ordered commutative ring, the same entrywise reasoning bounds $`|\cdot|` of the
entries of a matrix product by the inner dimension times the product of the entrywise bounds, and of
the entries of an adjugate, which are determinants, through the factorial bound. Every finite matrix
is bounded entrywise, so multiplying a family of matrices by fixed factors on both sides keeps it
bounded entrywise.

## Main results

* {forward}`Matrix.abv_det_le_prod_sum_abv`:
  $`\operatorname{abv}(\det A) \le \prod_i \sum_j \operatorname{abv}(A(i, j))`, the row form.
* {forward}`Matrix.abv_det_le_prod_sum_abv'`:
  $`\operatorname{abv}(\det A) \le \prod_j \sum_i \operatorname{abv}(A(i, j))`, the column form.
* {forward}`Matrix.abs_det_le_prod_sum_abs` and {forward}`Matrix.abs_det_le_prod_sum_abs'`: the same
  bounds for $`|\cdot|` over a linearly ordered commutative ring.
* {forward}`Matrix.abv_det_le_prod_of_le` and {forward}`Matrix.abv_det_le_prod_of_le'`: for
  nonarchimedean $`\operatorname{abv}`, entrywise row bounds $`b(i)` or column bounds $`b(j)` give
  $`\operatorname{abv}(\det A) \le \prod_i b(i)` and $`\operatorname{abv}(\det A) \le \prod_j b(j)`.
* {forward}`Matrix.abv_det_le_one_of_isNonarchimedean`,
  {forward}`Matrix.abv_det_eq_one_of_mul_eq_one`: unit-ball determinant specializations for a
  nonarchimedean absolute value.
* {forward}`Matrix.abv_det_le_factorial_mul_of_forall_perm`: a bound on each permutation product
  gives the same bound on the determinant, multiplied by the factorial of the matrix size.
* {forward}`Matrix.abv_det_le_factorial_prod` and {forward}`Matrix.abv_det_le_factorial_prod'`: for
  any absolute value, entrywise row bounds $`b(i)` or column bounds $`b(j)` give
  $`\operatorname{abv}(\det A) \le n! \cdot \prod_i b(i)` and
  $`\operatorname{abv}(\det A) \le n! \cdot \prod_j b(j)`.
* {forward}`Matrix.abv_cramer_apply_le`: entrywise bounds $`M` on $`A` and $`M'` on $`b` give
  $`\operatorname{abv}(\operatorname{cramer}(A, b, i)) \le n! \cdot M^{n - 1} \cdot M'`.
* {forward}`Matrix.abs_mul_apply_le` and {forward}`Matrix.abs_adjugate_apply_le`: entrywise bounds
  on $`|\cdot|` for a product of two matrices and for the adjugate of a square matrix.
* {forward}`Matrix.abs_mulVec_le`: the entrywise triangle inequality $`|A v| \le |A| \, |v|`.
* {forward}`Matrix.abs_mul_apply_le_mul_apply`: entrywise bounds $`|A| \le P` and $`|B| \le Q` along
  a row and a column give $`|(A B)(i, j)| \le (P Q)(i, j)`.
* {forward}`Matrix.one_add_map_abs_nonneg` and {forward}`Matrix.abs_one_add_mulVec_le`: $`1 + |F|`
  is entrywise nonnegative, and $`|(1 + F) v| \le (1 + |F|) \, |v|`.
* {forward}`Matrix.map_abs_pow_mulVec_one_apply_le`: absolute row sums at most $`\alpha` bound the
  row sums of $`|A|^k` by $`\alpha^k`.
* {forward}`Matrix.exists_abs_apply_le` and {forward}`Matrix.exists_abs_mul_mul_apply_le`: a finite
  matrix is bounded entrywise, and fixed factors on both sides preserve the entrywise boundedness of
  a family of matrices.
-/

public section

open Equiv Finset

namespace Matrix

variable {R S : Type*} [CommRing R]
  [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- *Hadamard's bound, $`\mathcal{l}^1` column form.* The absolute value of a determinant is at most
the product of the $`\mathcal{l}^1` norms of the columns. -/
theorem abv_det_le_prod_sum_abv' (A : Matrix n n R) (abv : AbsoluteValue R S) :
    abv A.det ≤ ∏ j, ∑ i, abv (A i j) := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    exact prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abv.nonneg _
  calc
    abv A.det ≤ ∑ σ : Perm n, abv (Perm.sign σ • ∏ i, A (σ i) i) := by
      rw [det_apply]
      exact abv.sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, abv (A (σ i) i) :=
      sum_congr rfl fun σ _ => by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ f : n → n, ∏ i, abv (A (f i) i) :=
      sum_le_sum_of_injOn (⇑) (DFunLike.coe_injective.injOn) (subset_univ _)
        (fun _ _ => le_rfl) fun _ _ _ => prod_nonneg fun _ _ => abv.nonneg _
    _ = ∏ j, ∑ i, abv (A i j) := (Fintype.prod_sum fun j i => abv (A i j)).symm

/-- *Hadamard's bound, $`\mathcal{l}^1` row form.* The absolute value of a determinant is at most
the product of the $`\mathcal{l}^1` norms of the rows. -/
theorem abv_det_le_prod_sum_abv (A : Matrix n n R) (abv : AbsoluteValue R S) :
    abv A.det ≤ ∏ i, ∑ j, abv (A i j) := by
  simpa only [det_transpose, transpose_apply] using abv_det_le_prod_sum_abv' Aᵀ abv

/-- *Hadamard's bound, $`\mathcal{l}^1` column form, for $`|\cdot|`.* Over a linearly ordered
commutative ring, {lean}`|det A|` is at most the product of the $`\mathcal{l}^1` norms of the
columns of {lean}`A`. -/
theorem abs_det_le_prod_sum_abs' (A : Matrix n n S) : |A.det| ≤ ∏ j, ∑ i, |A i j| :=
  abv_det_le_prod_sum_abv' A AbsoluteValue.abs

/-- *Hadamard's bound, $`\mathcal{l}^1` row form, for $`|\cdot|`.* Over a linearly ordered
commutative ring, {lean}`|det A|` is at most the product of the $`\mathcal{l}^1` norms of the rows
of {lean}`A`.
-/
theorem abs_det_le_prod_sum_abs (A : Matrix n n S) : |A.det| ≤ ∏ i, ∑ j, |A i j| :=
  abv_det_le_prod_sum_abv A AbsoluteValue.abs

/-- *Ultrametric Hadamard bound, column form.* For a nonarchimedean absolute value {lean}`abv`, if
column $`j` of {lean}`A` is bounded entrywise in {lean}`abv` by $`b(j)`, then
{lean}`abv A.det ≤ ∏ j, b j`. -/
theorem abv_det_le_prod_of_le' (A : Matrix n n R) {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) {b : n → S} (hA : ∀ i j, abv (A i j) ≤ b j) :
    abv A.det ≤ ∏ j, b j := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
    · simp
    · exact prod_nonneg fun j _ ↦ (abv.nonneg (A i₀ j)).trans (hA i₀ j)
  rw [det_apply]
  obtain ⟨σ, -, hσ⟩ := habv.finset_image_add_of_nonempty _ (univ_nonempty (α := Perm n))
  refine hσ.trans ?_
  rw [abv.map_units_int_smul, abv.map_prod]
  gcongr with j
  exact hA (σ j) j

/-- *Ultrametric Hadamard bound, row form.* For a nonarchimedean absolute value {lean}`abv`, if row
$`i` of {lean}`A` is bounded entrywise in {lean}`abv` by $`b(i)`, then {lean}`abv A.det ≤ ∏ i, b i`.
-/
theorem abv_det_le_prod_of_le (A : Matrix n n R) {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) {b : n → S} (hA : ∀ i j, abv (A i j) ≤ b i) :
    abv A.det ≤ ∏ i, b i := by
  simpa only [det_transpose, transpose_apply] using
    abv_det_le_prod_of_le' Aᵀ habv fun i j => hA j i

/-- A square matrix with entries in the nonarchimedean unit ball has determinant in the unit
ball. -/
theorem abv_det_le_one_of_isNonarchimedean {A : Matrix n n R} {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) (hA : ∀ i j, abv (A i j) ≤ 1) :
    abv A.det ≤ 1 :=
  (A.abv_det_le_prod_of_le' habv hA).trans_eq prod_const_one

/-- If $`A \cdot B = 1` and both {lean}`A` and {lean}`B` have entries in the nonarchimedean unit
ball, then {lean}`abv A.det = 1`. -/
theorem abv_det_eq_one_of_mul_eq_one [Nontrivial R] {A B : Matrix n n R} {abv : AbsoluteValue R S}
    (habv : IsNonarchimedean abv) (hAB : A * B = 1) (hA : ∀ i j, abv (A i j) ≤ 1)
    (hB : ∀ i j, abv (B i j) ≤ 1) :
    abv A.det = 1 := by
  refine le_antisymm (A.abv_det_le_one_of_isNonarchimedean habv hA) ?_
  have hmul : abv A.det * abv B.det = 1 := by
    rw [← map_mul, ← det_mul, hAB, det_one, map_one]
  calc (1 : S) = abv A.det * abv B.det := hmul.symm
    _ ≤ abv A.det * 1 :=
      mul_le_mul_of_nonneg_left (B.abv_det_le_one_of_isNonarchimedean habv hB) (abv.nonneg _)
    _ = abv A.det := mul_one _

/-- A uniform bound on the absolute values of all permutation products bounds the determinant
by the same bound times the factorial of the matrix size. Unlike an entrywise bound, this can
retain correlations between the factors in each permutation product. -/
theorem abv_det_le_factorial_mul_of_forall_perm (A : Matrix n n R) (abv : AbsoluteValue R S)
    {B : S} (hA : ∀ σ : Perm n, ∏ i, abv (A (σ i) i) ≤ B) :
    abv A.det ≤ (Fintype.card n).factorial * B := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim A.det 0, map_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      ((prod_nonneg fun _ _ ↦ abv.nonneg _).trans (hA 1))
  calc
    abv A.det ≤ ∑ σ : Perm n, abv (Perm.sign σ • ∏ i, A (σ i) i) := by
      rw [det_apply]
      exact abv.sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, abv (A (σ i) i) :=
      sum_congr rfl fun σ _ ↦ by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Perm n, B := sum_le_sum fun σ _ ↦ hA σ
    _ = (Fintype.card n).factorial * B := by simp [Fintype.card_perm]

/-- *Factorial determinant bound, column form.* If column $`j` of {lean}`A` is bounded entrywise in
{lean}`abv` by $`b(j)`, then $`\operatorname{abv}(\det A) \le n! \cdot \prod_j b(j)`, where
{lean}`n` is the size of the matrix. This refines Mathlib's uniform
{name (scope := "Mathlib.LinearAlgebra.Matrix.AbsoluteValue")}`Matrix.det_le` to column-dependent
bounds. -/
theorem abv_det_le_factorial_prod' (A : Matrix n n R) (abv : AbsoluteValue R S) {b : n → S}
    (hA : ∀ i j, abv (A i j) ≤ b j) :
    abv A.det ≤ (Fintype.card n).factorial * ∏ j, b j :=
  abv_det_le_factorial_mul_of_forall_perm A abv fun σ ↦ by gcongr with j; exact hA (σ j) j

/-- *Factorial determinant bound, row form.* If row $`i` of {lean}`A` is bounded entrywise in
{lean}`abv` by $`b(i)`, then $`\operatorname{abv}(\det A) \le n! \cdot \prod_i b(i)`, where
{lean}`n` is the size of the matrix. This refines Mathlib's uniform
{name (scope := "Mathlib.LinearAlgebra.Matrix.AbsoluteValue")}`Matrix.det_le` to row-dependent
bounds. -/
theorem abv_det_le_factorial_prod (A : Matrix n n R) (abv : AbsoluteValue R S) {b : n → S}
    (hA : ∀ i j, abv (A i j) ≤ b i) :
    abv A.det ≤ (Fintype.card n).factorial * ∏ i, b i := by
  simpa only [det_transpose, transpose_apply] using
    abv_det_le_factorial_prod' Aᵀ abv fun i j ↦ hA j i

/-- *Cramer's rule with bounded entries.* If every entry of {lean}`A` has {lean}`abv` at most
{lean}`M` and every entry of {lean}`b` has {lean}`abv` at most {lean}`M'`, then every entry of
{lean}`cramer A b` has {lean}`abv` at most $`n! \cdot M^{n - 1} \cdot M'`, where {lean}`n` is the
size of the matrix. When {lean}`A` is invertible, the solution of $`A x = b` is
$`(\det A)^{-1} \cdot \operatorname{cramer}(A, b)`. -/
theorem abv_cramer_apply_le {A : Matrix n n R} {b : n → R} {abv : AbsoluteValue R S} {M M' : S}
    (hA : ∀ i j, abv (A i j) ≤ M) (hb : ∀ i, abv (b i) ≤ M') (i : n) :
    abv (cramer A b i) ≤ (Fintype.card n).factorial * (M ^ (Fintype.card n - 1) * M') := by
  rw [cramer_apply]
  -- Column `i` of `A.updateCol i b` is `b`; the other columns are those of `A`.
  refine (abv_det_le_factorial_prod' _ abv (b := fun j ↦ if j = i then M' else M)
    fun k j ↦ ?_).trans_eq ?_
  · by_cases h : j = i
    · simpa [h] using hb k
    · simpa [h] using hA k j
  · rw [Fintype.prod_eq_mul_prod_compl i, prod_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hj)]
    simp [card_compl, mul_comm M']

/-- The matrix $`1 + |F|` is entrywise nonnegative. -/
theorem one_add_map_abs_nonneg {T ι : Type*} [AddCommGroup T] [LinearOrder T]
    [IsOrderedAddMonoid T] [One T] [ZeroLEOneClass T] [DecidableEq ι]
    (F : Matrix ι ι T) (i j : ι) : 0 ≤ (1 + F.map abs) i j :=
  add_nonneg (zero_le_one_elem i j) (abs_nonneg _)

section OrderedRing

variable {T : Type*} [Ring T] [LinearOrder T] [IsOrderedRing T]

/-- The entrywise triangle inequality for a matrix–vector product: $`|A v| \le |A| |v|`, that is,
$`|(A v)(i)| \le \sum_j |A(i, j)| \, |v(j)|` for every {lean}`i`. -/
theorem abs_mulVec_le {l m : Type*} [Fintype m] (A : Matrix l m T) (v : m → T) :
    |A *ᵥ v| ≤ A.map abs *ᵥ |v| := fun i ↦ by
  simpa only [Pi.abs_apply, mulVec, dotProduct, map_apply, abs_mul] using
    abs_sum_le_sum_abs (fun j ↦ A i j * v j) univ

/-- The entrywise bound $`|(1 + F) v| \le (1 + |F|) \, |v|`. -/
theorem abs_one_add_mulVec_le (F : Matrix n n T) (v : n → T) :
    |(1 + F) *ᵥ v| ≤ (1 + F.map abs) *ᵥ |v| := by
  simp only [add_mulVec, one_mulVec]
  exact fun i ↦ (abs_add_le _ _).trans (add_le_add_right (abs_mulVec_le F v i) _)

/-- Entrywise bounds $`|A i k| \le P i k` along row {lean}`i` and $`|B k j| \le Q k j` along column
{lean}`j` bound the entry {lean}`|(A * B) i j|` by {lean}`(P * Q) i j`. -/
theorem abs_mul_apply_le_mul_apply {l m o : Type*} [Fintype m] {A P : Matrix l m T}
    {B Q : Matrix m o T} {i : l} {j : o} (hA : ∀ k, |A i k| ≤ P i k)
    (hB : ∀ k, |B k j| ≤ Q k j) : |(A * B) i j| ≤ (P * Q) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))

/-- Entrywise bounds $`|A i k| \le C` and $`|B k j| \le D` bound every entry of $`A \cdot B` by
$`m \cdot C \cdot D`, where {lean}`m` is the number of columns of {lean}`A`. -/
theorem abs_mul_apply_le {l m o : Type*} [Fintype m] {A : Matrix l m T} {B : Matrix m o T}
    {C D : T} (hA : ∀ i k, |A i k| ≤ C) (hB : ∀ k j, |B k j| ≤ D) (i : l) (j : o) :
    |(A * B) i j| ≤ Fintype.card m * (C * D) := by
  simpa [Matrix.mul_apply, Matrix.of_apply] using
    abs_mul_apply_le_mul_apply (P := Matrix.of fun _ _ ↦ C) (Q := Matrix.of fun _ _ ↦ D)
      (hA i) (fun k ↦ hB k j)

end OrderedRing

/-- If every absolute row sum {lean}`∑ j, |A i j|` of a square matrix {lean}`A` is at most
{lean}`α`, then every row sum of the {lean}`k`-th power of its entrywise absolute value $`|A|` is at
most $`\alpha^k`. -/
theorem map_abs_pow_mulVec_one_apply_le {T : Type*} [Ring T] [LinearOrder T]
    [IsStrictOrderedRing T] {A : Matrix n n T} {α : T} (hA : ∀ i, ∑ j, |A i j| ≤ α) (k : ℕ)
    (i : n) : (A.map abs ^ k *ᵥ 1) i ≤ α ^ k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have hα₀ : 0 ≤ α := (sum_nonneg fun j _ ↦ abs_nonneg (A i j)).trans (hA i)
    rw [pow_succ', ← mulVec_mulVec, pow_succ']
    generalize A.map abs ^ k *ᵥ 1 = u at ih ⊢
    simp only [mulVec, dotProduct, map_apply]
    calc ∑ j, |A i j| * u j ≤ ∑ j, |A i j| * α ^ k :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _)
      _ ≤ α * α ^ k := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (hA i) (pow_nonneg hα₀ k)

/-- A matrix with finitely many rows and columns is bounded entrywise in absolute value. -/
theorem exists_abs_apply_le {l m : Type*} [Finite l] [Finite m] (A : Matrix l m S) :
    ∃ C, ∀ i j, |A i j| ≤ C := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : l × m ↦ |A p.1 p.2|
  exact ⟨C, fun i j ↦ hC (i, j)⟩

/-- Multiplying by fixed matrices on both sides preserves the entrywise boundedness in absolute
value of a family of matrices. -/
theorem exists_abs_mul_mul_apply_le {ι l m o p : Type*} [Finite l] [Fintype m] [Fintype o]
    [Finite p] {F : ι → Matrix m o S} (P : Matrix l m S) (Q : Matrix o p S)
    (hF : ∃ C, ∀ x i j, |F x i j| ≤ C) : ∃ C, ∀ x i j, |(P * F x * Q) i j| ≤ C := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨c, hc⟩ := exists_abs_apply_le P
  obtain ⟨d, hd⟩ := exists_abs_apply_le Q
  exact ⟨_, fun x ↦ abs_mul_apply_le (abs_mul_apply_le hc (hC x)) hd⟩

/-- An entrywise bound {lean}`|A i j| ≤ C` bounds every entry of the adjugate of {lean}`A` by
$`n! \cdot (\max C 1)^n`, where {lean}`n` is the size of the matrix: each entry of the adjugate is
the determinant of {lean}`A` with one row replaced by a standard basis vector. -/
theorem abs_adjugate_apply_le {A : Matrix n n S} {C : S} (hA : ∀ i j, |A i j| ≤ C) (i j : n) :
    |adjugate A i j| ≤ (Fintype.card n).factorial * max C 1 ^ Fintype.card n := by
  rw [adjugate_apply]
  calc _ ≤ (Fintype.card n).factorial * ∏ _k : n, max C 1 :=
        abv_det_le_factorial_prod _ AbsoluteValue.abs fun k l ↦ ?_
    _ = _ := by rw [prod_const, card_univ]
  rw [AbsoluteValue.abs_apply, updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact (hA k l).trans (le_max_left _ _)

end Matrix
