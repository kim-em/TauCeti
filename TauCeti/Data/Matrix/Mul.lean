/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix products: positivity of powers, nonvanishing of factors and opposite rings

Over a strictly ordered semiring, once some power $`A^k` with $`k > 0` of an entrywise nonnegative
square matrix $`A` is strictly positive, every later power is strictly positive too: each row of
$`A` has a positive entry, so multiplying a strictly positive matrix by $`A` on the left keeps it
strictly positive. This is the form in which positivity propagates along the powers of a primitive
matrix. Positive entries also chain: if $`(A^a) i j` and $`(A^b) j k` are positive, so is
$`(A^{a + b}) i k`, which is how closed walks are concatenated in the period of an index.

If a product of matrices is nonzero, then the inner index type is nonempty and neither factor is
zero. Two nonzero matrices $`A` and $`B` have a common vector $`u` with $`A \cdot u \ne 0` and
$`u \cdot B \ne 0`: if $`u_1` and $`u_2` each work for one matrix only, then $`u_1 + u_2` works for
both. A submatrix of a product can be computed through part of the inner index, provided the
relevant rows of the left factor, or the relevant columns of the right factor, vanish off that part.
If no nonzero entry of a square matrix leaves a set of indices, the diagonal block on that set of
each power is the power of the diagonal block. Products of matrices respect gradings of their
indices: the identity matrix and a product of degree-preserving matrices are degree-preserving, and
a product of matrices intertwining square matrices intertwines them.

Submatrices of an outer product $`\operatorname{vecMulVec}(u, v)` are outer products of the
reindexed vectors. The outer product of two constant vectors is the constant matrix of their
product. An outer product has vanishing $`2 \times 2` minors; conversely, a matrix with vanishing
$`2 \times 2` minors and a unit entry is the outer product of a column and a rescaled row through
that entry.

A scalar acting on the right factor of an outer product {name}`Matrix.vecMulVec` of
{name}`Pi.single` at $`i` with value $`1` and $`v` may be pulled out to the left without any
commutativity, since the left factor has entries $`0` and $`1` only.

Transposing a product of rectangular matrices and passing to the opposite ring reverses the factors,
intertwines {name}`Matrix.mulVec` with {name}`Matrix.vecMul`, and commutes with entrywise ring
homomorphisms; transposition with {name}`MulOpposite.op` and with {name}`MulOpposite.unop` are
mutually inverse.

Sandwiching a matrix over an $`R`-algebra between two matrices with entries in $`R` gives entries
that are $`R`-linear combinations of the entries of the middle factor, so an $`R`-linear map applied
to the entries commutes with the sandwich; in particular this describes a scalar change of basis
$`P^T \cdot u \cdot Q^T` in coordinates. If $`U \cdot V = 1` over a commutative semiring, then the
images of the transposes along a ring homomorphism multiply to $`1` in the reverse order, and if
$`B \cdot A = 1`, then the images of $`B` and $`A` along a ring homomorphism cancel on vectors. Over
a commutative semiring, the sum $`\sum_p E(p) \cdot M \cdot E(p)` over a finite family of square
matrices depends on the family only through its entry covariance
$`\sum_p E(p)(a, b) \cdot E(p)(c, d)`. If a rectangular matrix $`U` intertwines $`f(a)` and $`g(a)`
for every entry $`a` of a list $`L`, then $`U` intertwines the ordered list products
$`\prod_{a \in L} f(a)` and $`\prod_{a \in L} g(a)`. A square matrix fixes a vector $`w` when its
columns at the indices where $`w` is nonzero are those of the identity matrix. Over a commutative
semiring, a cleared right inverse $`G' \cdot F = c \cdot 1` transports across a congruence
$`J^T \cdot G \cdot J = G'` with right inverse $`J \cdot K = 1` to
$`G \cdot (J \cdot F \cdot J^T) = c \cdot 1`, and a symmetric $`G` with $`K \cdot J = 1` and
$`G \cdot F = c \cdot 1` has cleared left inverse $`K \cdot F^T \cdot (G \cdot J) = c \cdot 1`.

## Main results

* {forward}`Matrix.mul_mul_mul_mul_of_mul_eq_one`: if $`A \cdot B = 1`, then
  $`A \cdot (B \cdot X \cdot A) \cdot B = X`.
* {forward}`Matrix.mul_apply_nonneg`: a product of entrywise nonnegative matrices is entrywise
  nonnegative.

* {forward}`Matrix.pow_apply_pos_of_le`: if $`A` is entrywise nonnegative and $`A^k` is strictly
  positive for some $`k > 0`, then so is $`A^m` for every $`m \ge k`.
* {forward}`Matrix.mul_apply_pos_of_pos`, {forward}`Matrix.pow_add_apply_pos`: for entrywise
  nonnegative matrices, positive entries $`A(i, j)` and $`B(j, k)` give a positive entry
  $`(A \cdot B)(i, k)`, and positive entries of $`A^a` and $`A^b` chain to a positive entry of
  $`A^{a + b}`.
* {forward}`Matrix.nonempty_of_mul_ne_zero`, {forward}`Matrix.left_ne_zero_of_mul_ne_zero`,
  {forward}`Matrix.right_ne_zero_of_mul_ne_zero`: if a matrix product is nonzero, then the inner
  index type is nonempty and neither factor is zero.
* {forward}`Matrix.exists_mulVec_ne_zero_and_vecMul_ne_zero`: for nonzero $`A` and $`B` some $`u`
  has $`A \cdot u \ne 0` and $`u \cdot B \ne 0`;
  {forward}`Matrix.exists_dotProduct_mulVec_mul_vecMul_ne_zero`: without zero divisors, some $`u`,
  $`v`, $`c` then give $`(v \cdot (A \cdot u)) \cdot (u \cdot B)(c) \ne 0`.
* {forward}`Matrix.submatrix_mul_of_injective`: a submatrix of a product is the product of
  submatrices through an injective inner reindexing whose range carries the relevant rows of the
  left factor.
* {forward}`Matrix.submatrix_mul_of_injective_right`: the same when the range carries the relevant
  columns of the right factor.
* {forward}`Matrix.submatrix_val_mul_of_forall`: the same through the inclusions of subtypes, when
  the relevant rows of the left factor vanish off the inner subtype.
* {forward}`Matrix.submatrix_val_pow_of_forall`: the diagonal block of a power on a set of indices
  that no nonzero entry leaves is the power of the diagonal block.
* {forward}`Matrix.eq_of_mul_apply_ne_zero`: a product of degree-preserving matrices is
  degree-preserving.
* {forward}`Matrix.eq_of_one_apply_ne_zero`: the identity matrix is degree-preserving.
* {forward}`Matrix.mul_mul_eq_mul_mul_of_mul_eq_mul`: if $`D_1 \cdot X = X \cdot D_2` and
  $`D_2 \cdot Y = Y \cdot D_3`, then $`D_1 \cdot (X \cdot Y) = X \cdot Y \cdot D_3`.
* {forward}`Matrix.mul_mul_of_mul_eq`: if $`M \cdot F = E` for rectangular matrices, then
  $`M \cdot (F \cdot X) = E \cdot X`.
* {forward}`Matrix.vecMulVec_single_one_smul`: $`e_i (r \cdot v)^T = r \cdot (e_i v^T)`, with $`e_i`
  the basis vector {name}`Pi.single` at $`i` with value $`1` and the outer product
  {name}`Matrix.vecMulVec`, for any scalar action, unlike {name}`Matrix.vecMulVec_smul`.
* {forward}`Matrix.submatrix_vecMulVec`: a submatrix of an outer product is the outer product of the
  reindexed vectors.
* {forward}`Matrix.vecMulVec_const_const`: the outer product of constant vectors is a constant
  matrix.
* {forward}`Matrix.map_vecMulVec`: a multiplicative map sends an outer product to the outer product
  of the images of the vectors.
* {forward}`Matrix.vecMulVec_apply_mul_vecMulVec_apply`: the $`2 \times 2` minors of an outer
  product vanish.
* {forward}`Matrix.eq_vecMulVec_of_isUnit_apply`: conversely, a matrix with vanishing $`2 \times 2`
  minors and a unit entry $`A(i, j)` is the outer product of its column $`j` and its row $`i`
  divided by $`A(i, j)`.
* {forward}`Matrix.transpose_mul_map_op`, {forward}`Matrix.transpose_mul_map_unop`,
  {forward}`Matrix.op_comp_mulVec`, {forward}`Matrix.transpose_map_op_map_ringHom_op`: transposing a
  product and passing to or from the opposite ring reverses the factors, intertwines
  {name}`Matrix.mulVec` with {name}`Matrix.vecMul`, and commutes with entrywise ring homomorphisms.
* {forward}`Matrix.map_algebraMap_mul_mul_map_algebraMap_apply`: the entries of
  $`F \cdot u \cdot G`, for $`F` and $`G` with entries in $`R` and $`u` over an $`R`-algebra, are
  $`\sum_q \sum_p (F(i, p) \cdot G(q, j)) \cdot u(p, q)`.
* {forward}`Matrix.transpose_map_algebraMap_mul_mul_transpose_map_algebraMap`: the same for the
  scalar change of basis $`P^T \cdot u \cdot Q^T`, as the matrix
  {name}`Matrix.of` $`(i, j) \mapsto \sum_c \sum_d (P(c, i) \cdot Q(j, d)) \cdot u(c, d)`.
* {forward}`Matrix.map_map_algebraMap_mul_mul_map_algebraMap`: an $`R`-linear map between
  $`R`-algebras (for instance an $`R`-algebra morphism) applied entrywise to $`F \cdot u \cdot G`,
  for $`F` and $`G` with entries in $`R`, only changes $`u`.
* {forward}`Matrix.map_mul_map_eq_one`: a left inverse stays one after an entrywise ring
  homomorphism.
* {forward}`Matrix.transpose_map_mul_transpose_map_eq_one_of_mul_eq_one`: if $`U \cdot V = 1`, then
  $`f(V^T) \cdot f(U^T) = 1`, with $`f` applied entrywise for a ring homomorphism $`f`.
* {forward}`Matrix.map_mulVec_map_mulVec_of_mul_eq_one`: if $`B \cdot A = 1`, then
  $`f(B) \cdot (f(A) \cdot z) = z`, with $`f` applied entrywise for a ring homomorphism $`f`.
* {forward}`Matrix.map_smul_mul_map_smul`: matrices of multiples of $`a` and of $`b` multiply to the
  matrix of multiples of $`a \cdot b`.
* {forward}`Matrix.sum_mul_mul_apply`: the entries of $`\sum_p E(p) \cdot M \cdot E(p)` through the
  entry covariance $`\sum_p E(p)(a, b) \cdot E(p)(c, d)` of the family $`E`.
* {forward}`Matrix.list_prod_map_mul_eq_mul_list_prod_map`: list products preserve rectangular
  intertwiners.
* {forward}`Matrix.mulVec_eq_self_of_forall`: $`A \cdot w = w` when the columns of $`A` at the
  indices where $`w` is nonzero are those of $`1`;
  {forward}`Matrix.mulVec_single_one_eq_single_one_iff`: $`A` fixes the basis vector $`e_j` exactly
  when its column $`j` is that of $`1`.
* {forward}`Matrix.mulVec_mulVec_eq_smul_of_mul_eq_smul`: if $`A \cdot F = c \cdot 1` for
  rectangular matrices $`A` and $`F` over a semiring, then $`A \cdot (F \cdot w) = c \cdot w`.
* {forward}`Matrix.mul_right_injective_of_mul_eq_one`: left multiplication by a matrix $`B` with a
  left inverse $`A \cdot B = 1` is injective over any semiring.
* {forward}`Matrix.mul_mul_mul_transpose_eq_smul_one`: transports a cleared right inverse
  $`G' \cdot F = c \cdot 1` across $`J^T \cdot G \cdot J = G'` with $`J \cdot K = 1` to
  $`G \cdot (J \cdot F \cdot J^T) = c \cdot 1`.
* {forward}`Matrix.mul_transpose_mul_mul_eq_smul_one`: gives the cleared left inverse
  $`K \cdot F^T \cdot (G \cdot J) = c \cdot 1` from $`G^T = G`, $`K \cdot J = 1`, and
  $`G \cdot F = c \cdot 1`.
-/

public section

open scoped Matrix

namespace Matrix

/-- If {lean}`A` is a left inverse of {lean}`B`, then multiplying by {lean}`A` on the left and
{lean}`B` on the right undoes the map $`X \mapsto B \cdot X \cdot A`. -/
theorem mul_mul_mul_mul_of_mul_eq_one {R m n : Type*} [Semiring R] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m R} {B : Matrix m n R} (h : A * B = 1) (X : Matrix n n R) :
    A * (B * X * A) * B = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul, Matrix.mul_assoc, h,
    Matrix.mul_one]

/-- A product of entrywise nonnegative matrices is entrywise nonnegative. -/
theorem mul_apply_nonneg {R m n o : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype n] {A : Matrix m n R} {B : Matrix n o R} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (i : m) (j : o) : 0 ≤ (A * B) i j := by
  rw [Matrix.mul_apply']
  exact dotProduct_nonneg_of_nonneg (hA i) (fun k ↦ hB k j)


/-- The outer product of constant vectors is the constant matrix of their product. -/
theorem vecMulVec_const_const {α m n : Type*} [Mul α] (a b : α) :
    vecMulVec (fun _ : m ↦ a) (fun _ : n ↦ b) = of (fun _ _ ↦ a * b) := by
  ext
  simp [vecMulVec_apply]

/-- A product identity $`M \cdot F = E` of rectangular matrices, applied to a further right factor
{lean}`X` in right-associated form: $`M \cdot (F \cdot X) = E \cdot X`. -/
theorem mul_mul_of_mul_eq {l m o q α : Type*} [NonUnitalSemiring α] [Fintype m] [Fintype o]
    {M : Matrix l m α} {F : Matrix m o α} {E : Matrix l o α} (h : M * F = E)
    (X : Matrix o q α) : M * (F * X) = E * X := by
  rw [← Matrix.mul_assoc, h]

variable {n : Type*} [Fintype n] [DecidableEq n]

section StrictOrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {A : Matrix n n R}

/-- If {lean}`A` is entrywise nonnegative and its power $`A^k`, for some $`k > 0`, is strictly
positive, then every power $`A^m` with $`m \ge k` is strictly positive. -/
theorem pow_apply_pos_of_le (hA : ∀ i j, 0 ≤ A i j) {k : ℕ} (hk : 0 < k)
    (hAk : ∀ i j, 0 < (A ^ k) i j) {m : ℕ} (hkm : k ≤ m) : ∀ i j, 0 < (A ^ m) i j := by
  -- Every row of `A` has a positive entry, since `A ^ k = A * A ^ (k - 1)` does.
  have hrow : ∀ i, ∃ l, 0 < A i l := fun i => by
    have h := hAk i i
    rw [← Nat.sub_add_cancel hk, pow_succ', Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨l, (hA i l).lt_of_ne' (left_ne_zero_of_mul hl)⟩
  induction m, hkm using Nat.le_induction with
  | base => exact hAk
  | succ m _ ih =>
    intro i j
    obtain ⟨l, hl⟩ := hrow i
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hA i l) (ih l j).le)
      ⟨l, Finset.mem_univ l, mul_pos hl (ih l j)⟩

/-- For entrywise nonnegative matrices, positive entries {lean}`A i j` and {lean}`B j k` give a
positive entry {lean}`(A * B) i k`. -/
theorem mul_apply_pos_of_pos {l m o : Type*} [Fintype m] {A : Matrix l m R} {B : Matrix m o R}
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) {i : l} {j : m} {k : o} (hij : 0 < A i j)
    (hjk : 0 < B j k) : 0 < (A * B) i k :=
  Finset.sum_pos' (fun l _ ↦ mul_nonneg (hA i l) (hB l k)) ⟨j, Finset.mem_univ j, mul_pos hij hjk⟩

/-- For an entrywise nonnegative square matrix, positive entries {lean}`(A ^ a) i j` and
{lean}`(A ^ b) j k` give a positive entry {lean}`(A ^ (a + b)) i k`: a walk of length {lean}`a` from
{lean}`i` to {lean}`j` followed by one of length {lean}`b` from {lean}`j` to {lean}`k`. -/
theorem pow_add_apply_pos (hA : ∀ i j, 0 ≤ A i j) {a b : ℕ} {i j k : n} (hij : 0 < (A ^ a) i j)
    (hjk : 0 < (A ^ b) j k) : 0 < (A ^ (a + b)) i k := by
  rw [pow_add]
  exact mul_apply_pos_of_pos (pow_apply_nonneg hA a) (pow_apply_nonneg hA b) hij hjk

end StrictOrderedSemiring

section NonUnitalNonAssocSemiring

variable {K : Type*} [NonUnitalNonAssocSemiring K] {m n p : Type*} [Fintype n]

/-- If a matrix product is nonzero, then the inner index type is nonempty. -/
theorem nonempty_of_mul_ne_zero {A : Matrix m n K} {B : Matrix n p K} (h : A * B ≠ 0) :
    Nonempty n := by
  by_contra hn
  have := not_nonempty_iff.mp hn
  exact h (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply])

/-- If a matrix product is nonzero, then its left factor is nonzero. -/
theorem left_ne_zero_of_mul_ne_zero {A : Matrix m n K} {B : Matrix n p K} (h : A * B ≠ 0) :
    A ≠ 0 := fun hA ↦ h (by simp [hA])

/-- If a matrix product is nonzero, then its right factor is nonzero. -/
theorem right_ne_zero_of_mul_ne_zero {A : Matrix m n K} {B : Matrix n p K} (h : A * B ≠ 0) :
    B ≠ 0 := fun hB ↦ h (by simp [hB])

/-- The rows {lean}`e₁` and columns {lean}`e₃` of a matrix product can be computed through the inner
indices {lean}`e₂` alone, when {lean}`e₂` is injective and the rows {lean}`e₁` of the left factor
vanish outside its range. For a bijective {lean}`e₂` this is {name}`Matrix.submatrix_mul`. -/
theorem submatrix_mul_of_injective {l o q : Type*} [Fintype o] (A : Matrix m n K)
    (B : Matrix n p K) (e₁ : l → m) (e₂ : o → n) (e₃ : q → p) (he₂ : Function.Injective e₂)
    (hA : ∀ i j, A (e₁ i) j ≠ 0 → j ∈ Set.range e₂) :
    (A * B).submatrix e₁ e₃ = A.submatrix e₁ e₂ * B.submatrix e₂ e₃ :=
  ext fun i k ↦ (Fintype.sum_of_injective e₂ he₂ _ _
    (fun j hj ↦ by simp [not_ne_iff.mp (mt (hA i j) hj)]) fun _ ↦ rfl).symm

/-- The rows {lean}`e₁` and columns {lean}`e₃` of a matrix product can be computed through the inner
indices {lean}`e₂` alone, when {lean}`e₂` is injective and the columns {lean}`e₃` of the right
factor vanish outside its range. This is the right-factor version of
{name}`Matrix.submatrix_mul_of_injective`. -/
theorem submatrix_mul_of_injective_right {l o q : Type*} [Fintype o] (A : Matrix m n K)
    (B : Matrix n p K) (e₁ : l → m) (e₂ : o → n) (e₃ : q → p) (he₂ : Function.Injective e₂)
    (hB : ∀ j k, B j (e₃ k) ≠ 0 → j ∈ Set.range e₂) :
    (A * B).submatrix e₁ e₃ = A.submatrix e₁ e₂ * B.submatrix e₂ e₃ :=
  ext fun i k ↦ (Fintype.sum_of_injective e₂ he₂ _ _
    (fun j hj ↦ by simp [not_ne_iff.mp (mt (hB j k) hj)]) fun _ ↦ rfl).symm

/-- The rows satisfying {lean}`r` of a matrix product can be computed through the inner indices
satisfying {lean}`s` alone, when the rows satisfying {lean}`r` of the left factor vanish at the
inner indices not satisfying {lean}`s`. This is {name}`Matrix.submatrix_mul_of_injective` for the
inclusions of subtypes. -/
theorem submatrix_val_mul_of_forall {l : Type*} {r : m → Prop} {s : n → Prop}
    [Fintype {j // s j}] (A : Matrix m n K) (B : Matrix n p K) (e : l → p)
    (hA : ∀ i j, r i → ¬s j → A i j = 0) :
    (A * B).submatrix (Subtype.val : {i // r i} → m) e =
      A.submatrix Subtype.val (Subtype.val : {j // s j} → n) * B.submatrix Subtype.val e :=
  submatrix_mul_of_injective A B _ _ e Subtype.val_injective fun i j hij ↦
    ⟨⟨j, by_contra fun hj ↦ hij (hA i j i.property hj)⟩, rfl⟩

/-- *Products preserve degrees.* If the nonzero entries $`A(i, j)` and $`B(j, k)` of two matrices
only join indices of the same degree, so do the nonzero entries of $`A \cdot B`. -/
theorem eq_of_mul_apply_ne_zero {G : Type*} {g₁ : m → G} {g₂ : n → G} {g₃ : p → G}
    {A : Matrix m n K} {B : Matrix n p K} (hA : ∀ i j, A i j ≠ 0 → g₂ j = g₁ i)
    (hB : ∀ j k, B j k ≠ 0 → g₃ k = g₂ j) (i : m) (k : p) (h : (A * B) i k ≠ 0) :
    g₃ k = g₁ i := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hB j k (right_ne_zero_of_mul hj), hA i j (left_ne_zero_of_mul hj)]

end NonUnitalNonAssocSemiring

section NonAssocSemiring

variable {R l m o : Type*} [NonAssocSemiring R] [Fintype m]

/-- For nonzero matrices {lean}`A` and {lean}`B`, some vector $`u` lies outside both the kernel of
{lean}`(A *ᵥ ·)` and that of {lean}`(· ᵥ* B)`. -/
theorem exists_mulVec_ne_zero_and_vecMul_ne_zero {A : Matrix l m R} {B : Matrix m o R}
    (hA : A ≠ 0) (hB : B ≠ 0) : ∃ u : m → R, A *ᵥ u ≠ 0 ∧ u ᵥ* B ≠ 0 := by
  obtain ⟨u₁, h₁⟩ : ∃ u, A *ᵥ u ≠ 0 := by
    by_contra! h
    exact hA (ext_iff_mulVec.2 fun u ↦ by rw [h, zero_mulVec])
  obtain ⟨u₂, h₂⟩ : ∃ u, u ᵥ* B ≠ 0 := by
    by_contra! h
    exact hB (ext_iff_vecMul.2 fun u ↦ by rw [h, vecMul_zero])
  by_cases h₁B : u₁ ᵥ* B = 0
  · by_cases h₂A : A *ᵥ u₂ = 0
    · exact ⟨u₁ + u₂, by rwa [mulVec_add, h₂A, add_zero], by rwa [add_vecMul, h₁B, zero_add]⟩
    · exact ⟨u₂, h₂A, h₂⟩
  · exact ⟨u₁, h₁, h₁B⟩

/-- Over a semiring without zero divisors, for nonzero matrices {lean}`A` and {lean}`B` there are
vectors $`u`, $`v` and a column $`c` with $`(v \cdot (A \cdot u)) \cdot (u \cdot B)(c) \ne 0`. -/
theorem exists_dotProduct_mulVec_mul_vecMul_ne_zero [NoZeroDivisors R] [Fintype l]
    {A : Matrix l m R} {B : Matrix m o R} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ (u : m → R) (v : l → R) (c : o), v ⬝ᵥ (A *ᵥ u) * (u ᵥ* B) c ≠ 0 := by
  classical
  obtain ⟨u, hu, huB⟩ := exists_mulVec_ne_zero_and_vecMul_ne_zero hA hB
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  obtain ⟨c, hc⟩ := Function.ne_iff.1 huB
  exact ⟨u, Pi.single i 1, c, mul_ne_zero (by rwa [single_one_dotProduct]) hc⟩

end NonAssocSemiring

section Semiring

variable {R : Type*} [Semiring R]

/-- If no nonzero entry of a square matrix {lean}`M` leads from an index satisfying {lean}`p` to an
index not satisfying {lean}`p`, then the diagonal block on {lean}`p` of $`M^k` is the {lean}`k`-th
power of the diagonal block of {lean}`M` on {lean}`p`. -/
theorem submatrix_val_pow_of_forall {p : n → Prop} [Fintype {i // p i}] {M : Matrix n n R}
    (hM : ∀ i j, p i → ¬p j → M i j = 0) (k : ℕ) :
    (M ^ k).submatrix (Subtype.val : {i // p i} → n) (Subtype.val : {i // p i} → n) =
      M.submatrix (Subtype.val : {i // p i} → n) (Subtype.val : {i // p i} → n) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, submatrix_one _ Subtype.val_injective]
  | succ k ih => rw [pow_succ', pow_succ', ← ih, submatrix_val_mul_of_forall M (M ^ k) _ hM]

end Semiring

section ZeroOne

variable {R m : Type*} [Zero R] [One R] [DecidableEq m]

/-- *The identity matrix preserves degrees.* The nonzero entries of $`1` only join indices of the
same degree. -/
theorem eq_of_one_apply_ne_zero {G : Type*} {g : m → G} (i k : m)
    (h : (1 : Matrix m m R) i k ≠ 0) : g k = g i := by
  obtain rfl : i = k := by_contra fun hik ↦ h (one_apply_ne hik)
  rfl

end ZeroOne

section NonUnitalSemiring

variable {R ν₁ ν₂ ν₃ : Type*} [NonUnitalSemiring R]

/-- A product of matrices intertwining square matrices intertwines them: if
$`D_1 \cdot X = X \cdot D_2` and $`D_2 \cdot Y = Y \cdot D_3`, then
$`D_1 \cdot (X \cdot Y) = X \cdot Y \cdot D_3`. This is the analogue of {name}`SemiconjBy.mul_left`
for rectangular matrices. -/
theorem mul_mul_eq_mul_mul_of_mul_eq_mul [Fintype ν₁] [Fintype ν₂] [Fintype ν₃]
    {D₁ : Matrix ν₁ ν₁ R} {D₂ : Matrix ν₂ ν₂ R} {D₃ : Matrix ν₃ ν₃ R} {X : Matrix ν₁ ν₂ R}
    {Y : Matrix ν₂ ν₃ R} (hX : D₁ * X = X * D₂) (hY : D₂ * Y = Y * D₃) :
    D₁ * (X * Y) = X * Y * D₃ := by
  rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, Matrix.mul_assoc]

end NonUnitalSemiring

section MulZeroOneClass

variable {α R m p : Type*} [MulZeroOneClass α] [SMulZeroClass R α] [DecidableEq m]

/-- A scalar on the right factor of an outer product with {lean}`(Pi.single i 1 : m → α)` may be
pulled out to the left. Unlike {name}`Matrix.vecMulVec_smul`, this needs no
{lean}`SMulCommClass R α α`, because the entries of {lean}`(Pi.single i 1 : m → α)` are $`0` and
$`1`; so it applies, for instance, to left multiplication in a noncommutative ring. -/
@[simp]
theorem vecMulVec_single_one_smul (r : R) (i : m) (v : p → α) :
    vecMulVec (Pi.single i (1 : α)) (r • v) = r • vecMulVec (Pi.single i (1 : α)) v := by
  ext a b
  rcases eq_or_ne a i with rfl | h
  · simp [vecMulVec_apply]
  · simp [vecMulVec_apply, h]

end MulZeroOneClass

/-- A submatrix of an outer product is the outer product of the reindexed vectors. -/
@[simp]
theorem submatrix_vecMulVec {α l m n o : Type*} [Mul α] (u : m → α) (v : n → α) (f : l → m)
    (g : o → n) : (vecMulVec u v).submatrix f g = vecMulVec (u ∘ f) (v ∘ g) := by
  ext
  simp [vecMulVec_apply]

/-- The entrywise image of an outer product under a multiplicative map is the outer product of the
images of the vectors. -/
@[simp]
theorem map_vecMulVec {F α β m n : Type*} [Mul α] [Mul β] [FunLike F α β] [MulHomClass F α β]
    (f : F) (u : m → α) (v : n → α) : (vecMulVec u v).map f = vecMulVec (f ∘ u) (f ∘ v) := by
  ext
  simp [vecMulVec_apply]

/-- The $`2 \times 2` minors of an outer product vanish. -/
theorem vecMulVec_apply_mul_vecMulVec_apply {α m n : Type*} [CommSemigroup α] (u : m → α)
    (v : n → α) (i k : m) (j l : n) :
    vecMulVec u v i j * vecMulVec u v k l = vecMulVec u v i l * vecMulVec u v k j := by
  simp only [vecMulVec_apply]
  ac_rfl

/-- A matrix whose $`2 \times 2` minors vanish and whose entry {lean}`A i j` is a unit is the outer
product of its column {lean}`j` and of its row {lean}`i` divided by {lean}`A i j`. -/
theorem eq_vecMulVec_of_isUnit_apply {α m n : Type*} [CommMonoid α] {A : Matrix m n α}
    (hA : ∀ i j k l, A i j * A k l = A i l * A k j) {i : m} {j : n} (h : IsUnit (A i j)) :
    A = vecMulVec (A.col j) ((↑h.unit⁻¹ : α) • A.row i) := by
  ext k l
  rw [vecMulVec_apply, col_apply, Pi.smul_apply, row_apply, smul_eq_mul, mul_left_comm,
    hA k j i l, mul_left_comm, h.val_inv_mul, mul_one]

section MulOpposite

variable {α m n p : Type*}

/-- Transposing a matrix and passing to the opposite ring, then transposing back and returning to
the ring, gives the original matrix. -/
@[simp]
theorem transpose_map_op_transpose_map_unop (M : Matrix m n α) :
    (Mᵀ.map MulOpposite.op)ᵀ.map MulOpposite.unop = M :=
  rfl

/-- Transposing a matrix over the opposite ring and returning to the ring, then transposing back
and passing to the opposite ring, gives the original matrix. -/
@[simp]
theorem transpose_map_unop_transpose_map_op (M : Matrix m n αᵐᵒᵖ) :
    (Mᵀ.map MulOpposite.unop)ᵀ.map MulOpposite.op = M :=
  rfl

/-- Transposing a product of matrices and passing to the opposite ring reverses the factors. -/
theorem transpose_mul_map_op [Mul α] [AddCommMonoid α] [Fintype n] (M : Matrix m n α)
    (N : Matrix n p α) :
    (M * N)ᵀ.map MulOpposite.op = Nᵀ.map MulOpposite.op * Mᵀ.map MulOpposite.op := by
  ext i j
  simp [Matrix.mul_apply]

/-- Transposing a product of matrices over the opposite ring and returning to the ring reverses the
factors. -/
theorem transpose_mul_map_unop [Mul α] [AddCommMonoid α] [Fintype n] (M : Matrix m n αᵐᵒᵖ)
    (N : Matrix n p αᵐᵒᵖ) :
    (M * N)ᵀ.map MulOpposite.unop = Nᵀ.map MulOpposite.unop * Mᵀ.map MulOpposite.unop := by
  ext i j
  simp [Matrix.mul_apply]

/-- Applying {name}`MulOpposite.op` to each coordinate intertwines matrix-vector multiplication by
{lean}`M` with vector-matrix multiplication by {lean}`Mᵀ.map MulOpposite.op`. -/
theorem op_comp_mulVec [NonUnitalNonAssocSemiring α] [Fintype n]
    (M : Matrix m n α) (v : n → α) :
    MulOpposite.op ∘ (M *ᵥ v) = (MulOpposite.op ∘ v) ᵥ* Mᵀ.map MulOpposite.op := by
  ext i
  simp [mulVec, vecMul, dotProduct]

/-- Applying {lean}`RingHom.op f` entrywise to {lean}`Mᵀ.map MulOpposite.op` commutes with
transposing and applying {name}`MulOpposite.op` entrywise. -/
theorem transpose_map_op_map_ringHom_op {β : Type*} [NonAssocSemiring α] [NonAssocSemiring β]
    (M : Matrix m n α) (f : α →+* β) :
    (Mᵀ.map MulOpposite.op).map (RingHom.op f) = (M.map f)ᵀ.map MulOpposite.op :=
  rfl

end MulOpposite

/-- The entries of a matrix over an {lean}`R`-algebra {lean}`A` sandwiched between two matrices over
{lean}`R` are {lean}`R`-linear combinations of its entries. -/
theorem map_algebraMap_mul_mul_map_algebraMap_apply {R A l m n o : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Fintype m] [Fintype n] (F : Matrix l m R) (u : Matrix m n A)
    (G : Matrix n o R) (i : l) (j : o) :
    (F.map (algebraMap R A) * u * G.map (algebraMap R A)) i j =
      ∑ q, ∑ p, (F i p * G q j) • u p q := by
  simp only [Matrix.mul_apply, map_apply, Finset.sum_mul, Algebra.smul_def, map_mul]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_assoc, ← Algebra.commutes (G q j), ← mul_assoc]

/-- The product of a matrix of {lean}`R`-multiples of {lean}`a` and a matrix of {lean}`R`-multiples
of {lean}`b`, in an {lean}`R`-algebra {lean}`A`, is the matrix of {lean}`R`-multiples of
$`a \cdot b` given by the product of the matrices of scalars. -/
theorem map_smul_mul_map_smul {R A l m n : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Fintype m] (F : Matrix l m R) (G : Matrix m n R) (a b : A) :
    F.map (· • a) * G.map (· • b) = (F * G).map (· • (a * b)) := by
  ext i j
  simp [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]

/-- The scalar change of basis $`P^T \cdot u \cdot Q^T` of a matrix {lean}`u` over an
{lean}`R`-algebra, with {lean}`P` and {lean}`Q` over {lean}`R`, in coordinates: its $`(i, j)` entry
is $`\sum_c \sum_d (P(c, i) \cdot Q(j, d)) \cdot u(c, d)`. -/
theorem transpose_map_algebraMap_mul_mul_transpose_map_algebraMap {R A l m n o : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [Fintype m] [Fintype n] (P : Matrix m l R)
    (u : Matrix m n A) (Q : Matrix o n R) :
    Pᵀ.map (algebraMap R A) * u * Qᵀ.map (algebraMap R A) =
      of fun i j ↦ ∑ c, ∑ d, (P c i * Q j d) • u c d := by
  ext i j
  rw [map_algebraMap_mul_mul_map_algebraMap_apply, of_apply, Finset.sum_comm]
  simp only [transpose_apply]

/-- Applying an {lean}`R`-linear map {lean}`ψ` between {lean}`R`-algebras entrywise to
$`P \cdot u \cdot Q`, for {lean}`P` and {lean}`Q` with entries in {lean}`R`, only changes the middle
factor {lean}`u`: the matrix analogue of {name}`LinearMap.map_algebraMap_mul` and
{name}`LinearMap.map_mul_algebraMap`. This covers in particular {lean}`R`-algebra morphisms. -/
theorem map_map_algebraMap_mul_mul_map_algebraMap {R C B F l m n o : Type*} [CommSemiring R]
    [Semiring C] [Algebra R C] [Semiring B] [Algebra R B] [FunLike F C B]
    [LinearMapClass F R C B] [Fintype m] [Fintype n] (ψ : F) (P : Matrix l m R)
    (u : Matrix m n C) (Q : Matrix n o R) :
    (P.map (algebraMap R C) * u * Q.map (algebraMap R C)).map ψ =
      P.map (algebraMap R B) * u.map ψ * Q.map (algebraMap R B) := by
  ext i j
  simp only [map_apply, map_algebraMap_mul_mul_map_algebraMap_apply, map_sum, map_smul]

omit [Fintype n] in
/-- A left inverse {lean}`B` of a rectangular matrix stays one after an entrywise ring homomorphism.
-/
theorem map_mul_map_eq_one {R S F m : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    [FunLike F R S] [RingHomClass F R S] [Fintype m] (B : Matrix n m R) {A : Matrix m n R}
    (f : F) (h : B * A = 1) : B.map f * A.map f = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero f) (map_one f)]

/-- If $`U \cdot V = 1` over a commutative semiring, then the entrywise images of the transposes
multiply to the identity in the reverse order: {lean}`Vᵀ.map f * Uᵀ.map f = 1`. -/
theorem transpose_map_mul_transpose_map_eq_one_of_mul_eq_one {R S : Type*} [CommSemiring R]
    [Semiring S] (f : R →+* S) {U V : Matrix n n R} (h : U * V = 1) :
    Vᵀ.map f * Uᵀ.map f = 1 := by
  rw [← Matrix.map_mul, ← transpose_mul, h, transpose_one,
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- If $`B \cdot A = 1`, then the entrywise images of {lean}`B` and {lean}`A` under a ring
homomorphism {lean}`f` still cancel on vectors: {lean}`B.map f *ᵥ (A.map f *ᵥ z) = z`. -/
theorem map_mulVec_map_mulVec_of_mul_eq_one {R S F m : Type*} [NonAssocSemiring R]
    [Semiring S] [FunLike F R S] [RingHomClass F R S] [Fintype m] (f : F) {A : Matrix m n R}
    {B : Matrix n m R} (hBA : B * A = 1) (z : n → S) : B.map f *ᵥ (A.map f *ᵥ z) = z := by
  rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero f) (map_one f), one_mulVec]

/-- The entries of {lean}`∑ p, E p * M * E p` through the entry covariance
$`\sum_p E(p)(a, b) \cdot E(p)(c, d)` of the family {lean}`E`. -/
theorem sum_mul_mul_apply {ι m R : Type*} [Fintype ι] [Fintype m] [CommSemiring R]
    (E : ι → Matrix m m R) (M : Matrix m m R) (a d : m) :
    (∑ p, E p * M * E p) a d = ∑ b, ∑ c, M b c * ∑ p, E p a b * E p c d := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  -- Reorder the sums over `(p, c, b)` to `(b, c, p)`: cycle to `(b, p, c)`, then swap `p` and `c`.
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      (mul_right_comm _ _ _).trans (mul_comm _ _)

section Semiring

variable {α m k R : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Semiring R]

/-- *List products preserve intertwiners.* If a rectangular matrix {lean}`U` intertwines $`f(a)` and
$`g(a)` for every entry $`a` of a list {lean}`L` ($`f(a) \cdot U = U \cdot g(a)`), then {lean}`U`
intertwines the ordered products {lean}`(L.map f).prod` and {lean}`(L.map g).prod`. -/
theorem list_prod_map_mul_eq_mul_list_prod_map (L : List α) (U : Matrix m k R)
    (f : α → Matrix m m R) (g : α → Matrix k k R) (h : ∀ a ∈ L, f a * U = U * g a) :
    (L.map f).prod * U = U * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih fun x hx => h x (.tail a hx),
      ← Matrix.mul_assoc, h a (.head t), Matrix.mul_assoc, ← List.prod_cons, ← List.map_cons]

end Semiring

section NonAssocSemiring

variable {R : Type*} [NonAssocSemiring R] {A : Matrix n n R}

/-- A matrix fixes a vector {lean}`w` when its columns at the indices where {lean}`w` is nonzero are
those of the identity matrix. -/
theorem mulVec_eq_self_of_forall {w : n → R}
    (h : ∀ k, w k ≠ 0 → ∀ i, A i k = (1 : Matrix n n R) i k) : A *ᵥ w = w := by
  conv_rhs => rw [← one_mulVec w]
  ext i
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : w k = 0
  · rw [hk, mul_zero, mul_zero]
  · rw [h k hk i]

/-- A matrix fixes the basis vector $`e_j` exactly when its column {lean}`j` is that of the identity
matrix. -/
theorem mulVec_single_one_eq_single_one_iff {j : n} :
    A *ᵥ Pi.single j 1 = Pi.single j 1 ↔ ∀ i, A i j = (1 : Matrix n n R) i j := by
  rw [mulVec_single_one, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [col_apply, Matrix.one_apply, Pi.single_apply]

end NonAssocSemiring

/-- Generic cleared-inverse pullback for rectangular matrices over a semiring: if
$`A \cdot F = c \cdot 1`, then {lean}`A *ᵥ (F *ᵥ w) = c • w`. -/
theorem mulVec_mulVec_eq_smul_of_mul_eq_smul {m n' R : Type*} [Fintype m] [Fintype n']
    [DecidableEq m] [Semiring R] {c : R} {A : Matrix m n' R} {F : Matrix n' m R}
    (hAF : A * F = c • 1) (w : m → R) :
    A *ᵥ (F *ᵥ w) = c • w := by
  rw [mulVec_mulVec, hAF, smul_mulVec, one_mulVec]

/-- Left multiplication by a matrix {lean}`B` with a left inverse $`A \cdot B = 1` is injective over
any semiring. This generalizes
{name (scope := "Mathlib.LinearAlgebra.Matrix.NonsingularInverse")}`Matrix.mul_right_injective_of_inv`
from commutative rings to semirings. -/
theorem mul_right_injective_of_mul_eq_one {l m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [Semiring R] {A : Matrix m n R} {B : Matrix n m R} (h : A * B = 1) :
    Function.Injective fun x : Matrix m l R ↦ B * x :=
  fun _ _ g ↦ by simpa only [← Matrix.mul_assoc, Matrix.one_mul, h] using congr(A * $g)

section CommSemiring

variable {m n R : Type*} [Fintype m] [CommSemiring R]

/-- Transport of a cleared right inverse across a congruence $`J^T \cdot G \cdot J = G'`: if
$`J \cdot K = 1`, $`J^T \cdot G \cdot J = G'`, and $`G' \cdot F = c \cdot 1`, then
$`G \cdot (J \cdot F \cdot J^T) = c \cdot 1`. -/
theorem mul_mul_mul_transpose_eq_smul_one [Fintype n] [DecidableEq m] [DecidableEq n]
    {G : Matrix m m R} {G' : Matrix n n R} {J : Matrix m n R} {K : Matrix n m R}
    {F : Matrix n n R} {c : R}
    (hJK : J * K = 1) (hG : Jᵀ * G * J = G') (hF : G' * F = c • 1) :
    G * (J * F * Jᵀ) = c • 1 := by
  have hKJ : Kᵀ * Jᵀ = 1 := by rw [← transpose_mul, hJK, transpose_one]
  calc G * (J * F * Jᵀ)
    _ = Kᵀ * Jᵀ * G * (J * F * Jᵀ) := by rw [hKJ, Matrix.one_mul]
    _ = Kᵀ * (Jᵀ * G * J * F) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = c • 1 := by rw [hG, hF, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hKJ]

/-- Cleared left inverse of a product $`G \cdot J` with a symmetric matrix {lean}`G`: if $`G^T = G`,
$`K \cdot J = 1`, and $`G \cdot F = c \cdot 1`, then $`K \cdot F^T \cdot (G \cdot J) = c \cdot 1`.
-/
theorem mul_transpose_mul_mul_eq_smul_one [DecidableEq m] [DecidableEq n]
    {G : Matrix m m R} {J : Matrix m n R} {K : Matrix n m R} {F : Matrix m m R} {c : R}
    (hG : Gᵀ = G) (hKJ : K * J = 1) (hF : G * F = c • 1) :
    K * Fᵀ * (G * J) = c • 1 := by
  have hFt : Fᵀ * G = c • 1 := by
    rw [← hG, ← transpose_mul, hF, transpose_smul, transpose_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fᵀ, hFt, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, hKJ]

end CommSemiring

/-- Scalar multiplication and subtraction commute with multiplying on the left by {lean}`X` and
on the right by {lean}`V`. -/
theorem smul_sub_mul_mul {R n k p r : Type*} [CommRing R] [Fintype n] [Fintype k]
    (X : Matrix p n R) (V : Matrix k r R) (E A : Matrix n k R) (s : R) :
    s • (X * E * V) - X * A * V = X * (s • E - A) * V := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

end Matrix
