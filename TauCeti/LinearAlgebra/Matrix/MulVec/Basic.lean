/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Span.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix-vector multiplication

Multiplying a vector by a matrix twice is multiplying it by the square of the matrix, so a
square-zero matrix annihilates every vector in two steps. This is the form in which the nilpotence
of a root operator reaches the vector it acts on.

Over an ordered semiring, multiplication by an entrywise nonnegative matrix is monotone and
preserves nonnegativity, a dot product with a vector of entries at least $`1` bounds each
coordinate of a nonnegative vector, and a matrix whose row $`i` is strictly positive sends a nonzero
nonnegative vector to one whose coordinate $`i` is strictly positive.

When row $`i` of a matrix vanishes off the diagonal, coordinate $`i` of a product with a vector only
sees coordinate $`i` of that vector. In particular such a matrix maps the coordinate hyperplane
$`\{v \mid v(i) = 0\}` into itself.

Subtracting a matrix from a constant diagonal matrix turns its eigenvector equation into a
homogeneous linear system, with no multiplicative identity needed. The coordinate differences
$`(W x + b)(i) - (W x + b)(j)` of an affine map are themselves an affine map of $`x`, with the
row differences $`W(i) - W(j)` as its matrix.

If a map multiplies the error with respect to a point $`z` by a matrix $`A`, its $`k`-th iterate
multiplies that error by $`A^k`; this is the error propagation of an affine iteration.

An eigenvector of a matrix is an eigenvector of each of its powers, with the eigenvalue in any
monoid of scalars whose action commutes with multiplication of the entries. So when $`X^m` is a
scalar matrix $`c \cdot 1`, every eigenvalue $`\nu` of $`X` satisfies $`\nu^m = c`. If
$`A B = \zeta \cdot (B A)`, then $`B` maps eigenvectors of $`A` to eigenvectors, multiplying the
eigenvalue by $`\zeta`.

For a matrix $`Q` and a multiplicative map $`\sigma`, the pairing $`(\sigma \circ x) \cdot (Q y)`
scales by $`\sigma(c) \cdot c` along a line. When $`\sigma` is also additive, such as a ring
endomorphism, this pairing is the $`\sigma`-sesquilinear form of $`Q`.

Since $`1 - A^k = (1 - A) (1 + A + \cdots + A^{k-1})`, the image of $`1 - A^k` lies in the image of
$`1 - A`, so every power of $`A` acts trivially on the quotient $`R^n / (1 - A) R^n`.

Casting the entries of an integer matrix and of an integer vector into a ring commutes with both
matrix-vector and vector-matrix multiplication. Consequently, by Cramer's rule, if an integer square
matrix $`B` has determinant $`\pm1`, the solution of $`B z = v` for an integer vector $`v` over any
commutative ring is the integer vector $`B^{-1} v`.

A matrix invariant under row and column reindexing sends vectors invariant under the column
permutation to vectors invariant under the row map.

A right null vector whose last coordinate is a unit lets the submatrix omitting the last column
reproduce every product $`A x`.

A $`2 \times 2` matrix acts linearly on pairs $`K \times K` by {forward}`Matrix.toLinProd` via
{name}`LinearEquiv.finTwoArrow`. Over a commutative ring without zero divisors, a $`2 \times 2`
matrix fixing two vectors whose determinant is nonzero is the identity.

When $`C = \rho \cdot g(M)` (with $`g` applied entrywise to $`M`) for a ring homomorphism $`g`, any
right kernel vector $`a` of $`M` transports to a right kernel vector $`g \circ a` of $`C`
({forward}`Matrix.mulVec_comp_eq_zero_of_eq_mul_map`).

An entrywise ring isomorphism $`\sigma : R_1 \simeq_{+*} R_2` intertwines {name}`Matrix.mulVecLin`
of $`M` with that of its entrywise image {name}`Matrix.map` under $`\sigma` via
{name}`LinearEquiv.piCongrRightₛₗ`
({forward}`Matrix.piCongrRightₛₗ_mulVecLin`).

## Main definitions

* {forward}`Matrix.toLinProd`: the linear action of a $`2 \times 2` matrix on $`K \times K`.

## Main results

* {forward}`Matrix.mulVec_mulVec_eq_zero_of_sq_eq_zero`: a square-zero matrix annihilates every
  vector in two multiplications.
* {forward}`Matrix.forall_mem_of_mulVec_eq_smul`: recover coordinates in an additive and
  multiplicative subset using a scaled left inverse with entries in that subset.
* {forward}`Matrix.mulVec_apply_eq_mul_of_forall_ne_eq_zero`: if row $`i` of $`A` vanishes off the
  diagonal, then $`(A v)(i) = A(i, i) \cdot v(i)`.
* {forward}`Matrix.image_diagonal_mulVec_univ_pi`: a diagonal matrix scales each factor of a product
  set by the corresponding diagonal entry.
* {forward}`Matrix.submatrix_mulVec_apply`: reindexing the rows of $`A` by $`e` reindexes the
  entries of $`A v` by $`e`.
* {forward}`Matrix.mulVec_snoc_zero`: multiplying $`A` by $`v` extended with a final $`0`
  ({name}`Fin.snoc`) gives the product of $`v` with the submatrix of $`A` omitting its last column.
* {forward}`Matrix.mulVec_comp_of_submatrix_eq`: multiplying an $`e_2`-invariant vector by an
  $`(e_1, e_2)`-invariant matrix yields an $`e_1`-invariant vector.
* {forward}`Matrix.diagonal_const_sub_mulVec_eq_zero_iff`: $`(a - A) v = 0` for a constant diagonal
  $`a` is the eigenvector equation $`A v = a \cdot v`.
* {forward}`Matrix.of_sub_mulVec_add_sub`: the coordinate differences
  $`(W x + b)(i) - (W x + b)(j)` are computed by the affine map with the rows $`W(i) - W(j)` and the
  offsets $`b(i) - b(j)`.
* {forward}`Matrix.pow_mulVec_eq_pow_smul`: if $`A v = \mu \cdot v`, then $`A^k v = \mu^k \cdot v`.
* {forward}`Matrix.iterate_sub_eq_pow_mulVec`: if $`f(y) - z = A (y - z)` for all $`y`, then
  $`f^k x - z = A^k (x - z)`.
* {forward}`Matrix.mulVec_pow_mulVec_of_mul_eq_smul_mul`: if $`A B = \zeta \cdot (B A)` and
  $`A v = \mu \cdot v`, then $`A (B^m v) = (\mu \zeta^m) \cdot B^m v`.
* {forward}`Matrix.pow_eq_of_pow_eq_smul_one_of_mulVec_eq_smul`: if $`X^m = c \cdot 1` and
  $`X v = \nu \cdot v` with $`v \ne 0`, then $`\nu^m = c`.
* {forward}`Matrix.mulVec_mono` and {forward}`Matrix.mulVec_nonneg`: multiplication by an entrywise
  nonnegative matrix is monotone and preserves nonnegativity.
* {forward}`Matrix.le_dotProduct_of_one_le`: a coordinate of a nonnegative vector is at most its dot
  product with a vector whose entries are at least $`1`.
* {forward}`Matrix.mulVec_pos`: if row $`i` of $`A` is strictly positive, then $`A` sends a nonzero
  nonnegative vector to one whose coordinate $`i` is strictly positive.
* {forward}`Matrix.submatrix_id_castSucc_mulVec_eq_of_mulVec_eq_zero`: a right null vector with unit
  last coordinate lets the submatrix omitting the last column reproduce $`A x`.
* {forward}`Matrix.comp_smul_dotProduct_mulVec_smul`:
  $`h(c(v), c(v)) = \sigma(c) \cdot c \cdot h(v, v)`.
* {forward}`Matrix.forall_mem_sup_span_singleton_mulVec_eq_self`: if $`A` fixes $`S` and $`x`, then
  $`A` fixes $`S \sqcup (R \cdot x)`.
* {forward}`Matrix.map_mulVecLin_pi_le_pi_iff`: $`A` maps the vectors with coordinates in an ideal
  $`I` on $`s` into those with coordinates in $`I` on $`t` exactly when $`A_{ab} \in I` for
  $`a \in t`, $`b \notin s`.
* {forward}`Matrix.range_mulVecLin_one_sub_pow_le`: $`(1 - A^k) R^n \subseteq (1 - A) R^n`.
* {forward}`Matrix.mk_pow_mulVec_quotient_range_one_sub` and
  {forward}`Matrix.mk_mulVec_quotient_range_one_sub`: the powers of $`A` act trivially on
  $`R^n / (1 - A) R^n`.
* {forward}`Matrix.map_intCast_mulVec` and {forward}`Matrix.map_intCast_vecMul`: casting integer
  entries commutes with matrix-vector and vector-matrix multiplication.
* {forward}`Matrix.map_intCast_mulVec_eq_intCast_iff`: Cramer's rule for an integer square matrix
  with unit determinant and an integer right-hand side.
* {forward}`Matrix.toLinProd_apply`: explicit coordinate formula for {forward}`Matrix.toLinProd`
  applied to $`M` and $`q`.
* {forward}`Matrix.toLinProd_finTwoArrowEquiv`: transport of {forward}`Matrix.toLinProd` along
  {name}`finTwoArrowEquiv`.
* {forward}`Matrix.eq_one_of_mulVec_eq_self_fin_two`: a $`2 \times 2` matrix fixing
  {forward_lean}`![b, c]` and {forward_lean}`![d, e]` with $`b \cdot e - c \cdot d \ne 0` is the
  identity.
* {forward}`Matrix.mulVec_comp_eq_zero_of_eq_mul_map`: if $`C = \rho \cdot g(M)` (with $`g` applied
  entrywise to $`M`) and $`M a = 0`, then $`C (g \circ a) = 0`.
* {forward}`Matrix.mulVec_algebraMap_smul`: mapping $`a \cdot x` into an $`R`-algebra scales
  $`M x` by {name}`algebraMap` (from $`R` to $`F`) of $`a`.
* {forward}`Matrix.map_mul_map_algebraMap_mulVec`: a matrix with entries in $`K` moves from the
  matrix side of $`\varphi(A g) \, x` to the vector.

## Provenance

{forward}`Matrix.mulVec_comp_eq_zero_of_eq_mul_map` is adapted from grh-lean
(https://github.com/lsernau/grh-lean at commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
Apache 2.0, Copyright 2026 Anthropic, PBC), file src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean
(the source's corresponding lemma), generalized to arbitrary semirings and
rectangular matrices.
-/

public section

open scoped Matrix Pointwise

namespace Matrix

variable {m n : Type*} [Fintype n]

/-- A column of ones on a nonempty row type acts injectively on vectors. -/
theorem mulVec_injective_const_one {R : Type*} [NonAssocSemiring R] [Nonempty m]
    [Subsingleton n] : Function.Injective (Matrix.of fun (_ : m) (_ : n) ↦ (1 : R)).mulVec := by
  intro v w h
  ext j
  let : Unique n := ⟨⟨j⟩, fun _ ↦ Subsingleton.elim _ _⟩
  simpa [mulVec, dotProduct, Subsingleton.elim j default] using congrFun h (Classical.arbitrary m)

/-- The rank-one matrix $`(e_i - e_j)(e_i - e_j)^T` sends {lean}`z` to $`(z_i - z_j)(e_i - e_j)`. -/
theorem vecMulVec_single_sub_single_mulVec {R : Type*} [CommRing R] [DecidableEq n]
    (i j : n) (z : n → R) :
    vecMulVec (Pi.single i 1 - Pi.single j 1) (Pi.single i 1 - Pi.single j 1) *ᵥ z =
      (z i - z j) • (Pi.single i 1 - Pi.single j 1 : n → R) := by
  rw [vecMulVec_mulVec, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  exact funext fun k ↦ mul_comm _ _

/-- A square-zero matrix annihilates every vector in two multiplications. -/
theorem mulVec_mulVec_eq_zero_of_sq_eq_zero [DecidableEq n] {R : Type*} [Semiring R]
    {M : Matrix n n R} (hM : M ^ 2 = 0) (v : n → R) : M *ᵥ M *ᵥ v = 0 := by
  rw [mulVec_mulVec, ← sq, hM, zero_mulVec]

/-- Recover coordinates in {lean}`S` using {lean}`B * A = h • 1`: if {lean}`h` is left cancellable
and commutes with the entries of {lean}`B`, then {lean}`A *ᵥ x = h • y` and membership of the
entries of {lean}`B` and {lean}`y` in {lean}`S` imply that the entries of {lean}`x` lie in
{lean}`S`. This applies in particular to subsemirings, with no assumption that the scalar is a unit
in the subsemiring.

This generalizes [New.Data.mem\_embValRing\_of\_dualPairing\_eq\_dualHook\_mul][source] in the file
[New/Determinant/AuxiliaryForms/SpanningForms.lean][SpanningForms] of lsernau/grh-lean.

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean#L463
[SpanningForms]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/SpanningForms.lean
-/
theorem forall_mem_of_mulVec_eq_smul {R : Type*} [Fintype m] [DecidableEq n] [Semiring R]
    (B : Matrix n m R) {A : Matrix m n R} {h : R} (hBA : B * A = h • 1) (hh : IsLeftRegular h)
    (hcomm : ∀ i j, Commute (B i j) h) {σ : Type*} [SetLike σ R] [AddSubmonoidClass σ R]
    [MulMemClass σ R] {S : σ} (hB : ∀ i j, B i j ∈ S) {x : n → R} {y : m → R}
    (hxy : A *ᵥ x = h • y) (hy : ∀ j, y j ∈ S) :
    ∀ i, x i ∈ S := by
  have hsmul : B *ᵥ (h • y) = h • (B *ᵥ y) := by
    funext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, (hcomm i j).eq, mul_assoc]
  have heq := congrArg (fun v ↦ B *ᵥ v) hxy
  rw [mulVec_mulVec_eq_smul_of_mul_eq_smul hBA, hsmul] at heq
  intro i
  have hi : x i = (B *ᵥ y) i := hh (congrFun heq i)
  rw [hi]
  exact mulVec_apply_mem hB hy i

section NonUnitalNonAssocSemiring

variable {R : Type*} [NonUnitalNonAssocSemiring R]

/-- If row {lean}`i` of {lean}`A` vanishes off the diagonal, then coordinate {lean}`i` of
{lean}`A *ᵥ v` is {lean}`A i i * v i`. -/
theorem mulVec_apply_eq_mul_of_forall_ne_eq_zero {A : Matrix n n R} {i : n}
    (h : ∀ j ≠ i, A i j = 0) (v : n → R) : (A *ᵥ v) i = A i i * v i := by
  simp only [mulVec, dotProduct]
  exact Fintype.sum_eq_single i fun j hj ↦ by rw [h j hj, zero_mul]

/-- Multiplying an {lean}`e₂`-invariant vector by an $`(e_1, e_2)`-invariant matrix yields an
{lean}`e₁`-invariant vector. -/
theorem mulVec_comp_of_submatrix_eq {M : Matrix m n R} {e₁ : m → m} {e₂ : n ≃ n}
    (hM : M.submatrix e₁ e₂ = M) {v : n → R} (hv : v ∘ e₂ = v) :
    (M *ᵥ v) ∘ e₁ = M *ᵥ v := by
  conv_rhs => rw [← hM, ← hv]
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- Reindexing the rows of a matrix by {lean}`e` reindexes the entries of its product with a vector.
-/
theorem submatrix_mulVec_apply {l o p : Type*} [Fintype p] (A : Matrix m o R) (e : l → m)
    (f : p → o) (v : p → R) (i : l) :
    (A.submatrix e f *ᵥ v) i = (A.submatrix id f *ᵥ v) (e i) :=
  (rfl)

/-- The image of a Cartesian product under a diagonal matrix is the product of the scaled sets. -/
theorem image_diagonal_mulVec_univ_pi [DecidableEq n] (d : n → R) (s : n → Set R) :
    (diagonal d).mulVec '' Set.univ.pi s = Set.univ.pi fun i ↦ d i • s i := by
  have hdiag : (diagonal d).mulVec = Pi.map fun i (y : R) ↦ d i • y :=
    funext fun _ ↦ funext fun _ ↦ mulVec_diagonal ..
  rw [hdiag, Set.piMap_image_univ_pi]
  simp only [Set.image_smul]

/-- Extending a vector by a last coordinate $`0` drops the last column from the product. -/
theorem mulVec_snoc_zero {k : ℕ} (A : Matrix m (Fin (k + 1)) R) (v : Fin k → R) :
    A *ᵥ Fin.snoc v 0 = A.submatrix id Fin.castSucc *ᵥ v := by
  ext i
  simp [mulVec, dotProduct, Fin.sum_univ_castSucc]

end NonUnitalNonAssocSemiring

section NonUnitalNonAssocRing

variable {R : Type*} [NonUnitalNonAssocRing R]

/-- The homogeneous system $`(a - A) v = 0` for a constant diagonal {lean}`a` is the eigenvector
equation $`A v = a \cdot v`. Unlike {name}`Matrix.diagonal_const_mulVec`, no multiplicative identity
is needed. -/
theorem diagonal_const_sub_mulVec_eq_zero_iff [DecidableEq n] (A : Matrix n n R) (a : R)
    (v : n → R) : (diagonal (fun _ => a) - A) *ᵥ v = 0 ↔ A *ᵥ v = a • v := by
  have h : (diagonal fun _ => a) *ᵥ v = a • v := by
    ext
    simp [mulVec_diagonal]
  rw [sub_mulVec, h, sub_eq_zero, eq_comm]

/-- The affine map with the rows $`W(i) - W(j)` and the offsets $`b(i) - b(j)` computes the
coordinate differences $`(W x + b)(i) - (W x + b)(j)` of the affine map {lean}`fun x ↦ W *ᵥ x + b`.
-/
theorem of_sub_mulVec_add_sub (W : Matrix m n R) (b : m → R) (x : n → R) (i : m) :
    (of fun j => W i - W j) *ᵥ x + (fun j => b i - b j) =
      fun j => (W *ᵥ x + b) i - (W *ᵥ x + b) j := by
  ext j
  simp only [Pi.add_apply, mulVec, of_apply, sub_dotProduct]
  abel

end NonUnitalNonAssocRing

/-- An eigenvector of a square matrix is an eigenvector of each of its powers, for the
corresponding power of the eigenvalue. The eigenvalue may lie in any monoid {lean}`S` whose action
commutes with multiplication in {lean}`R`, so {lean}`R` need not be commutative. -/
theorem pow_mulVec_eq_pow_smul [DecidableEq n] {R S : Type*} [Semiring R] [Monoid S]
    [DistribMulAction S R] [SMulCommClass S R R] {A : Matrix n n R} {v : n → R} {μ : S}
    (h : A *ᵥ v = μ • v) (k : ℕ) : (A ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, ← pow_succ']

/-- The iterates of {lean}`fun v ↦ A *ᵥ v` are multiplication by the powers of {lean}`A`. -/
@[simp]
theorem mulVec_iterate [DecidableEq n] {R : Type*} [Semiring R] (A : Matrix n n R) (k : ℕ) :
    (A *ᵥ ·)^[k] = (A ^ k *ᵥ ·) := by
  induction k with
  | zero => funext v; simp
  | succ k ih => funext v; rw [Function.iterate_succ_apply', ih, mulVec_mulVec, pow_succ']

/-- Pointwise form of {name}`Matrix.mulVec_iterate`. -/
theorem mulVec_iterate_apply [DecidableEq n] {R : Type*} [Semiring R] (A : Matrix n n R) (k : ℕ)
    (v : n → R) : (A *ᵥ ·)^[k] v = A ^ k *ᵥ v := by
  rw [mulVec_iterate]

/-- If a map {lean}`f` multiplies the error with respect to a point {lean}`z` by {lean}`A`, that is
{lean}`∀ y, f y - z = A *ᵥ (y - z)` for every $`y`, then its {lean}`k`-th iterate multiplies the
error by $`A^k`. This is the error propagation of a stationary affine iteration with fixed point
{lean}`z`.
-/
theorem iterate_sub_eq_pow_mulVec [DecidableEq n] {R : Type*} [Ring R] {f : (n → R) → n → R}
    {z : n → R} {A : Matrix n n R} (h : ∀ y, f y - z = A *ᵥ (y - z)) (k : ℕ) (x : n → R) :
    f^[k] x - z = A ^ k *ᵥ (x - z) :=
  (Function.Semiconj.iterate_right (f := (· - z)) h k x).trans (mulVec_iterate_apply _ _ _)

/-- *Twisted commutation shifts eigenvalues.* If $`A B = \zeta \cdot (B A)` and {lean}`v` is an
eigenvector of {lean}`A` with eigenvalue {lean}`μ`, then $`B^m v` is an eigenvector of {lean}`A`
with eigenvalue $`\mu \zeta^m`. -/
theorem mulVec_pow_mulVec_of_mul_eq_smul_mul [DecidableEq n] {R : Type*} [CommSemiring R]
    {A B : Matrix n n R} {ζ μ : R} (h : A * B = ζ • (B * A)) {v : n → R} (hv : A *ᵥ v = μ • v)
    (m : ℕ) : A *ᵥ (B ^ m *ᵥ v) = (μ * ζ ^ m) • (B ^ m *ᵥ v) := by
  rw [mulVec_mulVec, TauCeti.mul_pow_of_mul_eq_smul_mul h m, smul_mulVec, ← mulVec_mulVec, hv,
    mulVec_smul, smul_smul, mul_comm]

/-- If a power $`X^m` of a square matrix is the scalar matrix $`c \cdot 1`, every eigenvalue
{lean}`ν` of {lean}`X` satisfies $`\nu^m = c`. -/
theorem pow_eq_of_pow_eq_smul_one_of_mulVec_eq_smul {R : Type*} [CommRing R] [NoZeroDivisors R]
    [DecidableEq n] {X : Matrix n n R} {m : ℕ} {c ν : R} {x : n → R} (hX : X ^ m = c • 1)
    (hx : X *ᵥ x = ν • x) (hx0 : x ≠ 0) : ν ^ m = c := by
  have h := pow_mulVec_eq_pow_smul hx m
  rw [hX, smul_mulVec, one_mulVec] at h
  exact smul_left_injective R hx0 h.symm

/-- For a multiplicative map {lean}`σ`, the pairing $`h(x, y) = (\sigma \circ x) \cdot (Q y)` scales
by {lean}`σ c * c` along a line: $`h(c(v), c(v)) = \sigma(c) \cdot c \cdot h(v, v)`. When {lean}`σ`
is also additive, such as a ring endomorphism, $`h` is the {lean}`σ`-sesquilinear form of {lean}`Q`.
The left multiplications of {lean}`R` must commute ({lean}`SMulCommClass R R R`), but {lean}`R` need
not be commutative or unital. -/
theorem comp_smul_dotProduct_mulVec_smul {R F : Type*} [NonUnitalSemiring R]
    [SMulCommClass R R R] [FunLike F R R] [MulHomClass F R R] (Q : Matrix n n R) (σ : F) (c : R)
    (v : n → R) : (σ ∘ (c • v)) ⬝ᵥ (Q *ᵥ (c • v)) = σ c * c * ((σ ∘ v) ⬝ᵥ (Q *ᵥ v)) := by
  rw [TauCeti.map_comp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- If {lean}`A` fixes every vector of {lean}`S` and fixes {lean}`x`, then {lean}`A` fixes every
vector of $`S \sqcup (R \cdot x)`. -/
theorem forall_mem_sup_span_singleton_mulVec_eq_self {R : Type*} [CommSemiring R]
    {S : Submodule R (n → R)} {A : Matrix n n R} {x : n → R} (hS : ∀ s ∈ S, A *ᵥ s = s)
    (hx : A *ᵥ x = x) : ∀ s ∈ S ⊔ (R ∙ x), A *ᵥ s = s :=
  S.forall_mem_sup_span_singleton hS hx fun _ _ _ h₁ h₂ ↦ by simp [mulVec_add, mulVec_smul, h₁, h₂]

section QuotientRangeOneSub

variable [DecidableEq n] {R : Type*} [CommRing R]

/-- Since $`1 - A^k = (1 - A) (1 + A + \cdots + A^{k-1})`, the submodule $`(1 - A^k) R^n` lies in
$`(1 - A) R^n`. -/
theorem range_mulVecLin_one_sub_pow_le (A : Matrix n n R) (k : ℕ) :
    LinearMap.range (1 - A ^ k).mulVecLin ≤ LinearMap.range (1 - A).mulVecLin := by
  rw [← mul_neg_geom_sum, mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

/-- The powers of {lean}`A` act trivially on $`R^n / (1 - A) R^n`: $`A^j v - v \in (1 - A) R^n`. -/
@[simp]
theorem mk_pow_mulVec_quotient_range_one_sub (A : Matrix n n R) (j : ℕ) (v : n → R) :
    (QuotientAddGroup.mk (A ^ j *ᵥ v) :
        (n → R) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) = QuotientAddGroup.mk v := by
  rw [QuotientAddGroup.eq, neg_add_eq_sub, Submodule.mem_toAddSubgroup]
  -- `v - Aʲ v = (1 - Aʲ) v` lies in `(1 - Aʲ) Rⁿ ⊆ (1 - A) Rⁿ`.
  refine range_mulVecLin_one_sub_pow_le A j ⟨v, ?_⟩
  rw [mulVecLin_apply, sub_mulVec, one_mulVec]

/-- {lean}`A` acts trivially on $`R^n / (1 - A) R^n`: $`A v - v \in (1 - A) R^n`. -/
@[simp]
theorem mk_mulVec_quotient_range_one_sub (A : Matrix n n R) (v : n → R) :
    (QuotientAddGroup.mk (A *ᵥ v) :
        (n → R) ⧸ (LinearMap.range (1 - A).mulVecLin).toAddSubgroup) = QuotientAddGroup.mk v := by
  simpa using mk_pow_mulVec_quotient_range_one_sub A 1 v

end QuotientRangeOneSub

section IntCast

variable {R : Type*} [NonAssocRing R]

/-- Casting an integer matrix and an integer vector entrywise commutes with matrix-vector
multiplication. -/
theorem map_intCast_mulVec (A : Matrix m n ℤ) (v : n → ℤ) :
    A.map (Int.cast : ℤ → R) *ᵥ (fun j => (v j : R)) = fun i => ((A *ᵥ v) i : R) :=
  -- `RingHom.map_mulVec` for `Int.castRingHom R`, whose coercion is `Int.cast`.
  funext fun i => ((Int.castRingHom R).map_mulVec A v i).symm

/-- Casting an integer matrix entrywise commutes with matrix-vector multiplication on vectors
{lean}`fun j ↦ v j * p` with integer {lean}`v`: the result is $`i \mapsto (A v)(i) \cdot p`. -/
theorem map_intCast_mulVec_mul_const {R : Type*} [Ring R] (A : Matrix m n ℤ) (v : n → ℤ) (p : R) :
    A.map (Int.cast : ℤ → R) *ᵥ (fun j => (v j : R) * p) = fun i => ((A *ᵥ v) i : R) * p := by
  funext i
  simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]

/-- *Cramer's rule for unimodular integer matrices.* If an integer square matrix {lean}`B` has unit
determinant and {lean}`v` is an integer vector, then over any commutative ring the solution of
$`B z = v` is the integer vector $`B^{-1} v`. -/
theorem map_intCast_mulVec_eq_intCast_iff [DecidableEq n] {K : Type*} [CommRing K]
    {B : Matrix n n ℤ} (hB : IsUnit B.det) {v : n → ℤ} {z : n → K} :
    B.map (Int.cast : ℤ → K) *ᵥ z = (fun i => (v i : K)) ↔ z = fun j => ((B⁻¹ *ᵥ v) j : K) := by
  have hBK : IsUnit (B.map (Int.cast : ℤ → K)) := by
    rw [isUnit_iff_isUnit_det, ← Int.cast_det]
    exact hB.map (Int.castRingHom K)
  have hz : B.map (Int.cast : ℤ → K) *ᵥ (fun j => ((B⁻¹ *ᵥ v) j : K)) = fun i => (v i : K) := by
    rw [map_intCast_mulVec, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
  rw [← hz, (mulVec_injective_of_isUnit hBK).eq_iff]

omit [Fintype n] in
/-- Casting an integer vector and an integer matrix entrywise commutes with vector-matrix
multiplication. -/
theorem map_intCast_vecMul [Fintype m] (v : m → ℤ) (A : Matrix m n ℤ) :
    (fun i => (v i : R)) ᵥ* A.map (Int.cast : ℤ → R) = fun j => ((v ᵥ* A) j : R) :=
  -- `RingHom.map_vecMul` for `Int.castRingHom R`, whose coercion is `Int.cast`.
  funext fun j => ((Int.castRingHom R).map_vecMul A v j).symm

end IntCast

section OrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R] {A : Matrix m n R}
  {x y : n → R}

/-- Multiplication by an entrywise nonnegative matrix is monotone. -/
theorem mulVec_mono (hA : ∀ i j, 0 ≤ A i j) (hxy : x ≤ y) : A *ᵥ x ≤ A *ᵥ y := fun i =>
  dotProduct_le_dotProduct_of_nonneg_left hxy (hA i)

/-- An entrywise nonnegative matrix sends nonnegative vectors to nonnegative vectors. -/
theorem mulVec_nonneg (hA : ∀ i j, 0 ≤ A i j) (hx : 0 ≤ x) : 0 ≤ A *ᵥ x := fun i =>
  dotProduct_nonneg_of_nonneg (hA i) hx

/-- A coordinate of a nonnegative vector {lean}`x` is at most its dot product with a vector
{lean}`w` whose entries are at least $`1`. -/
theorem le_dotProduct_of_one_le {w : n → R} (hw : ∀ k, 1 ≤ w k) (hx : 0 ≤ x) (j : n) :
    x j ≤ w ⬝ᵥ x :=
  (le_mul_of_one_le_left (hx j) (hw j)).trans <|
    Finset.single_le_sum (f := fun k => w k * x k)
      (fun k _ => mul_nonneg (zero_le_one.trans (hw k)) (hx k)) (Finset.mem_univ j)

end OrderedSemiring

section StrictOrderedSemiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {A : Matrix m n R}
  {y : n → R}

/-- If row {lean}`i` of {lean}`A` is strictly positive, then for a nonzero nonnegative vector
{lean}`y` the coordinate {lean}`i` of {lean}`A *ᵥ y` is strictly positive. -/
theorem mulVec_pos {i : m} (hA : ∀ j, 0 < A i j) (hy : 0 ≤ y) (hy0 : y ≠ 0) :
    0 < (A *ᵥ y) i :=
  TauCeti.dotProduct_pos hA hy hy0

end StrictOrderedSemiring

section Ring

variable {n : ℕ} {R : Type*} [Ring R]

/-- If {lean}`A *ᵥ u = 0` and {lean}`u (Fin.last n)` is a unit, then the submatrix of {lean}`A`
omitting its last column sends
$`i \mapsto x(\operatorname{castSucc}(i)) - u(\operatorname{castSucc}(i)) \cdot u(\mathrm{last})^{-1} \cdot x(\mathrm{last})`
to {lean}`A *ᵥ x`. -/
theorem submatrix_id_castSucc_mulVec_eq_of_mulVec_eq_zero {m : Type*}
    (A : Matrix m (Fin (n + 1)) R) {u : Fin (n + 1) → R} (hu : A *ᵥ u = 0)
    (huunit : IsUnit (u (Fin.last n))) (x : Fin (n + 1) → R) :
    (A.submatrix id Fin.castSucc) *ᵥ (fun i => x i.castSucc -
      u i.castSucc * ((huunit.unit⁻¹ : Rˣ) : R) * x (Fin.last n)) = A *ᵥ x := by
  have hcol (i : m) : A i (Fin.last n) =
      -(∑ j : Fin n, A i j.castSucc * u j.castSucc) * ((huunit.unit⁻¹ : Rˣ) : R) := by
    have h := congrFun hu i
    simp only [mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc] at h
    calc A i (Fin.last n) = A i (Fin.last n) * u (Fin.last n) * ((huunit.unit⁻¹ : Rˣ) : R) := by
          rw [mul_assoc, huunit.mul_val_inv, mul_one]
      _ = _ := by rw [eq_neg_of_add_eq_zero_right h]
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Fin.sum_univ_castSucc, hcol, mul_sub,
    Finset.sum_sub_distrib, neg_mul, ← sub_eq_add_neg]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by simp only [mul_assoc]

end Ring

section ToLinProd

/-- The linear action of a $`2 \times 2` matrix {lean}`M` on $`K \times K`, defined by conjugating
{lean}`Matrix.toLin' M` along {name}`LinearEquiv.finTwoArrow`. -/
def toLinProd {K : Type*} [CommSemiring K] (M : Matrix (Fin 2) (Fin 2) K) :
    K × K →ₗ[K] K × K :=
  (LinearEquiv.finTwoArrow K K).conj (Matrix.toLin' M)

/-- Applying {lean}`toLinProd M` to a pair $`q : K \times K` computes the $`2 \times 2`
matrix-vector product coordinatewise. -/
@[simp]
theorem toLinProd_apply {K : Type*} [CommSemiring K] (M : Matrix (Fin 2) (Fin 2) K)
    (q : K × K) :
    toLinProd M q = (M 0 0 * q.1 + M 0 1 * q.2, M 1 0 * q.1 + M 1 1 * q.2) := by
  simp [toLinProd, LinearEquiv.conj_apply_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Applying {lean}`toLinProd M` commutes with {lean}`finTwoArrowEquiv K` and {lean}`M.mulVec`. -/
theorem toLinProd_finTwoArrowEquiv {K : Type*} [CommSemiring K]
    (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    toLinProd M (finTwoArrowEquiv K v) = finTwoArrowEquiv K (M *ᵥ v) := by
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp [toLinProd, LinearEquiv.conj_apply_apply, hv]

end ToLinProd

/-- Over a commutative ring without zero divisors, a $`2 \times 2` matrix fixing two vectors
{lean}`![b, c]` and {lean}`![d, e]` with $`b \cdot e - c \cdot d \ne 0` is the identity. -/
theorem eq_one_of_mulVec_eq_self_fin_two {R : Type*} [CommRing R] [NoZeroDivisors R]
    {N : Matrix (Fin 2) (Fin 2) R} {b c d e : R}
    (h₁ : N *ᵥ ![b, c] = ![b, c]) (h₂ : N *ᵥ ![d, e] = ![d, e]) (hdet : b * e - c * d ≠ 0) :
    N = 1 := by
  have e₁ := congrFun h₁ 0
  have e₂ := congrFun h₁ 1
  have e₃ := congrFun h₂ 0
  have e₄ := congrFun h₂ 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one]
    at e₁ e₂ e₃ e₄
  have h₀₀ : N 0 0 = 1 := mul_right_cancel₀ hdet (by linear_combination e * e₁ - c * e₃)
  have h₀₁ : N 0 1 = 0 := mul_right_cancel₀ hdet (by linear_combination b * e₃ - d * e₁)
  have h₁₀ : N 1 0 = 0 := mul_right_cancel₀ hdet (by linear_combination e * e₂ - c * e₄)
  have h₁₁ : N 1 1 = 1 := mul_right_cancel₀ hdet (by linear_combination b * e₄ - d * e₂)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀₀, h₀₁, h₁₀, h₁₁]

/-- If {lean}`C = ρ * M.map g` for a ring homomorphism {lean}`g : R →+* S` and {lean}`M *ᵥ a = 0`,
then {lean}`C *ᵥ (g ∘ a) = 0`. -/
theorem mulVec_comp_eq_zero_of_eq_mul_map {l R S : Type*} [Fintype m] [Semiring R] [Semiring S]
    {g : R →+* S} {M : Matrix m n R} {ρ : Matrix l m S} {C : Matrix l n S} {a : n → R}
    (hC : C = ρ * M.map g) (ha : M *ᵥ a = 0) :
    C *ᵥ (g ∘ a) = 0 := by
  have hma : M.map g *ᵥ (g ∘ a) = 0 :=
    funext fun i ↦ by simp [← g.map_mulVec, ha]
  rw [hC, ← mulVec_mulVec, hma, mulVec_zero]

section Algebra

variable {R F : Type*} [CommSemiring R] [CommSemiring F] [Algebra R F]

/-- Mapping a vector over {lean}`R` into an {lean}`R`-algebra {lean}`F` commutes with scaling by
$`a : R`, which then scales every matrix–vector product by {lean}`algebraMap R F a`. -/
theorem mulVec_algebraMap_smul (M : Matrix m n F) (a : R) (x : n → R) :
    (M *ᵥ fun j ↦ algebraMap R F ((a • x) j)) =
      algebraMap R F a • (M *ᵥ fun j ↦ algebraMap R F (x j)) := by
  rw [← mulVec_smul]
  congr 1
  funext j
  simp

/-- Moving a matrix {lean}`g` with entries in {lean}`K` across a ring homomorphism
{lean}`φ : S →+* F` compatible with $`K \to S` and $`K \to L \to F`: the image under {lean}`φ` of
$`A \cdot g` acts on {lean}`x` as the image of {lean}`A` acts on $`g x`. -/
theorem map_mul_map_algebraMap_mulVec {K L S l : Type*} [CommSemiring K] [CommSemiring L]
    [Semiring S] [Algebra K L] [Algebra K S] [Algebra L F] [Fintype m] (φ : S →+* F)
    (hφ : ∀ c : K, φ (algebraMap K S c) = algebraMap L F (algebraMap K L c))
    (A : Matrix l n S) (g : Matrix n m K) (x : m → L) :
    ((A * g.map (algebraMap K S)).map φ *ᵥ fun j ↦ algebraMap L F (x j)) =
      A.map φ *ᵥ fun j ↦ algebraMap L F ((g.map (algebraMap K L) *ᵥ x) j) := by
  have hg : (g.map (algebraMap K S)).map φ = (g.map (algebraMap K L)).map (algebraMap L F) := by
    ext i j
    simp [hφ]
  rw [Matrix.map_mul, hg, ← mulVec_mulVec]
  congr 1
  funext j
  exact (RingHom.map_mulVec (algebraMap L F) _ x j).symm

end Algebra


section PiCongrRight

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The entrywise {lean}`σ`-semilinear equivalence {name}`LinearEquiv.piCongrRightₛₗ` intertwines
{lean}`M.mulVecLin` and {lean}`(M.map σ).mulVecLin`. -/
theorem piCongrRightₛₗ_mulVecLin {R₁ R₂ m n : Type*} [CommSemiring R₁] [CommSemiring R₂]
    [Fintype n] (σ : R₁ ≃+* R₂) (M : Matrix m n R₁) (x : n → R₁) :
    LinearEquiv.piCongrRightₛₗ (fun _ : m ↦ σ.toSemilinearEquiv) (M.mulVecLin x) =
      (M.map σ).mulVecLin (LinearEquiv.piCongrRightₛₗ (fun _ : n ↦ σ.toSemilinearEquiv) x) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

end PiCongrRight

/-- A matrix {lean}`A : Matrix m n R` maps $`L_s(I) \subseteq R^n` into $`L_t(I) \subseteq R^m`
exactly when $`A_{ab} \in I` for $`a \in t` and $`b \notin s`, where $`L_s(I)` is the module of
vectors whose coordinates in {lean}`s` lie in {lean}`I`. -/
theorem map_mulVecLin_pi_le_pi_iff {R : Type*} [CommSemiring R] (A : Matrix m n R) {s : Set n}
    {t : Set m} {I : Ideal R} :
    (Submodule.pi s fun _ ↦ (I : Submodule R R)).map A.mulVecLin ≤
        Submodule.pi t (fun _ ↦ (I : Submodule R R)) ↔
      ∀ a ∈ t, ∀ b ∉ s, A a b ∈ I := by
  classical
  rw [Submodule.map_le_iff_le_comap]
  constructor
  · -- The basis vector `e_b` (`b ∉ s`) lies in `L_s(I)`; `A e_b` is the column `b` of `A`.
    intro h a ha b hb
    have hmem : (Pi.single b 1 : n → R) ∈ Submodule.pi s (fun _ ↦ (I : Submodule R R)) :=
      Submodule.mem_pi.mpr fun c hc ↦ by
        rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hc hb)]
        exact zero_mem _
    simpa using Submodule.mem_pi.mp (h hmem) a ha
  · -- `(A v)_a = ∑_b A_{ab} v_b`: `v_b ∈ I` for `b ∈ s`, and `A_{ab} ∈ I` for `a ∈ t`, `b ∉ s`.
    intro h v hv
    refine Submodule.mem_pi.mpr fun a ha ↦ ?_
    simp only [mulVecLin_apply, mulVec, dotProduct]
    refine Submodule.sum_mem I fun b _ ↦ ?_
    by_cases hb : b ∈ s
    · exact I.mul_mem_left _ (Submodule.mem_pi.mp hv b hb)
    · exact I.mul_mem_right _ (h a ha b hb)

end Matrix
