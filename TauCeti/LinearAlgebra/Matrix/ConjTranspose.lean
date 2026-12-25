/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.Algebra.Star.StarRingHom
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Star.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating the entries of a matrix

An entrywise star homomorphism and square submatrices commute with the star of square matrices, and
the star of a square block matrix is computed block by block.

Over a commutative star ring, conjugating the entries of a matrix is mapping it through the ring
homomorphism {name}`starRingEnd`, so lemmas about ring homomorphisms apply to it. The entries of an
integral matrix are fixed by conjugation, so over any star ring its conjugate transpose is its
transpose. Over any star semiring, a matrix $`x` pulling the sesquilinear form of Gram matrix $`A`
back to that of $`B` ($`\operatorname{star}(x) \cdot A \cdot x = B`) carries pairings for $`B` to
pairings for $`A`. For a diagonal form, an entry of the pairing
$`A^H \cdot \operatorname{diagonal}(d) \cdot B` is the weighted sum of the products of the entries
of $`A` and $`B`, and reindexing the rows of $`A` and $`B` along $`e` replaces the weights $`d` by
$`d \circ e`.

## Main results

* {forward}`Matrix.star_map`:
  $`\operatorname{map}(\operatorname{star}(M), f) = \operatorname{star}(\operatorname{map}(M, f))`
  for an entrywise star homomorphism $`f`.
* {forward}`Matrix.star_fromBlocks`:
  $`\operatorname{star}(\operatorname{fromBlocks}(A, B, C, D)) = \operatorname{fromBlocks}(\operatorname{star}(A), C^H, B^H, \operatorname{star}(D))`.
* {forward}`Matrix.star_submatrix`:
  $`\operatorname{star}(\operatorname{submatrix}(M, e, e)) = \operatorname{submatrix}(\operatorname{star}(M), e, e)`.
* {forward}`Matrix.map_star_eq_map_starRingEnd`:
  $`\operatorname{map}(M, \operatorname{star}) = \operatorname{map}(M, \operatorname{starRingEnd}(\alpha))`.
* {forward}`Matrix.conjTranspose_map_mul_mul`: a star-preserving ring map preserves matrix pairings.
* {forward}`Matrix.transpose_map_starRingEnd`:
  $`\operatorname{map}(M, \operatorname{starRingEnd}(\alpha))^T = M^H`.
* {forward}`Matrix.conjTranspose_map_intCast`: an integral matrix, viewed as a matrix over a star
  ring such as $`\mathbb{C}`, has $`X^H = X^T`.
* {forward}`Matrix.conjTranspose_zero_of_starMul` and
  {forward}`Matrix.conjTranspose_smul_one_of_starMul`: conjugate transpose fixes zero and conjugates
  scalar matrices using {name}`TauCeti.star_zero_of_starMul`.
* {forward}`Matrix.transpose_map_mul`, {forward}`Matrix.transpose_map_transpose_map`: for an
  entrywise map $`\sigma`, $`M \mapsto \operatorname{map}(M, \sigma)^T` reverses products when
  $`\sigma` is a non-unital ring homomorphism into a commutative non-unital semiring, and is an
  involution when $`\sigma` is.
* {forward}`Matrix.commute_transpose_iff`: over a commutative multiplication, two square matrices
  commute exactly when their transposes do.
* {forward}`Matrix.map_det_eq_det_of_transpose_map_eq`: over a commutative ring, a
  $`\sigma`-hermitian matrix has a $`\sigma`-fixed determinant, for a ring endomorphism $`\sigma`.
* {forward}`Matrix.conjTranspose_mul_diagonal_mul_apply`:
  $`(A^H \cdot \operatorname{diagonal}(d) \cdot B)(i, j) = \sum_k \operatorname{star}(A(k, i)) \cdot d(k) \cdot B(k, j)`.
* {forward}`Matrix.conjTranspose_reindex_mul_diagonal_mul_reindex`: reindexing the rows of $`A` and
  $`B` along $`e` carries the pairing through $`\operatorname{diagonal}(d)` to the pairing through
  $`\operatorname{diagonal}(d \circ e)`.
* {forward}`Matrix.conjTranspose_submatrix_id_mul_mul_submatrix_id`: selecting columns along
  $`e : q \to p` commutes with quadratic form conjugation:
  $`\operatorname{submatrix}(F, \operatorname{id}, e)^H \cdot G \cdot \operatorname{submatrix}(F, \operatorname{id}, e) = \operatorname{submatrix}(F^H \cdot G \cdot F, e, e)`.
* {forward}`Matrix.conjTranspose_submatrix_id_mul_mul`: selecting columns of the left factor along
  $`e : l \to n` selects the corresponding rows of $`A^H \cdot G \cdot W`:
  $`\operatorname{submatrix}(A, \operatorname{id}, e)^H \cdot G \cdot W = \operatorname{submatrix}(A^H \cdot G \cdot W, e, \operatorname{id})`.
* {forward}`Matrix.submatrix_conjTranspose_mul_self_sub_one`: selecting columns along an embedding
  commutes with the Gram defect $`F^H \cdot F - 1`.
* {forward}`Matrix.conjTranspose_submatrix_mul_submatrix_eq_of_iff`: the Gram matrix of a set of
  rows depends only on the set, not on its defining predicate.
* {forward}`Matrix.conjTranspose_mul_mul_mul_eq_of_commute`: if $`Y` commutes with $`J`, then
  $`Y^H B Y J = Y^H (B J) Y`.
* {forward}`Matrix.conjTranspose_mul_mul_mul_of_star_mul_mul_eq`: if
  $`\operatorname{star}(x) \cdot A \cdot x = B`, then $`(x F)^H A (x F') = F^H B F'`.
* {forward}`Matrix.conjTranspose_inv_mul_mul_mul_inv_mul`: for invertible $`x` with
  $`\operatorname{star}(x) \cdot A \cdot x = B`, $`(x^{-1} F)^H B (x^{-1} G) = F^H A G`.
* {forward}`Matrix.conjTranspose_inv_mul_mul`: for invertible $`x` with
  $`\operatorname{star}(x) \cdot A \cdot x = B`, $`(x^{-1} F)^H B = F^H A x`.
* {forward}`Matrix.transposeStarRingEquiv`: transpose as a star ring equivalence to the opposite.
* {forward}`Matrix.isStarOrtho_transpose_transpose_iff`: transposing two matrices preserves and
  reflects star orthogonality over commutative coefficients.
* {forward}`Matrix.conjTranspose_mul_inv_mul_mul_mul_inv`: for invertible $`b` with
  $`b^H \cdot B \cdot b = M^H \cdot A \cdot M`,
  $`(M \cdot b^{-1})^H \cdot A \cdot (M \cdot b^{-1}) = B`.
* {forward}`Matrix.IsHermitian.conjTranspose_mul_mul`,
  {forward}`Matrix.IsHermitian.conjTranspose_mul_mul_eq_one_of_eq_one`, and
  {forward}`Matrix.IsHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero`: conjugate transpose swaps
  the outer factors of a hermitian pairing $`X^H \cdot A \cdot Y`.
* {forward}`Matrix.conjTranspose_mul_mul_mul_conjTranspose_eq_one`: if $`J J' = 1` and $`L k = 1`,
  then $`k^H J` is a left inverse of $`J' L^H`.
* {forward}`Matrix.IsHermitian.diagonal_diag`: over a star additive monoid, the diagonal part
  $`\operatorname{diagonal}(\operatorname{diag}(A))` of a hermitian matrix $`A` is hermitian.
* {forward}`Matrix.IsHermitian.conjTranspose_mul_mul_eq_smul_conjTranspose`: if $`G_2` is Hermitian,
  $`G_2 \cdot C = T^H \cdot G_1`, and $`T \cdot C = c \cdot 1`, then
  $`C^H \cdot G_2 \cdot C = c \cdot G_1^H`.
-/

public section

namespace Matrix

/-- Conjugate transpose fixes the zero matrix under a multiplicative involution. -/
@[simp]
theorem conjTranspose_zero_of_starMul {R m n : Type*} [MulZeroClass R] [StarMul R] :
    (0 : Matrix m n R)ᴴ = 0 := by
  ext i j
  simp only [conjTranspose_apply, Matrix.zero_apply, TauCeti.star_zero_of_starMul]

/-- Under a multiplicative involution, the conjugate transpose of a scalar matrix conjugates
the scalar, without requiring the involution to preserve addition. -/
@[simp high] -- Before `conjTranspose_smul_non_comm` introduces the opposite scalar action.
theorem conjTranspose_smul_one_of_starMul {R n : Type*} [MulZeroOneClass R] [StarMul R]
    [DecidableEq n] (c : R) :
    (c • (1 : Matrix n n R))ᴴ = star c • (1 : Matrix n n R) := by
  ext i j
  by_cases h : i = j <;> simp [conjTranspose_apply, h, eq_comm, TauCeti.star_zero_of_starMul]

/-- *An entrywise star homomorphism commutes with the star of square matrices*: the {name}`star`
form of {name}`Matrix.conjTranspose_map`. -/
theorem star_map {n α β F : Type*} [Star α] [Star β] [FunLike F α β] [StarHomClass F α β] (f : F)
    (M : Matrix n n α) : (star M).map f = star (M.map f) :=
  conjTranspose_map f (map_star f)

/-- *The star of a square block matrix*: the {name}`star` form of
{name}`Matrix.fromBlocks_conjTranspose`. The off-diagonal blocks may be rectangular, so they are
conjugate transposed. -/
theorem star_fromBlocks {n m α : Type*} [Star α] (A : Matrix n n α) (B : Matrix n m α)
    (C : Matrix m n α) (D : Matrix m m α) :
    star (fromBlocks A B C D) = fromBlocks (star A) Cᴴ Bᴴ (star D) :=
  fromBlocks_conjTranspose A B C D

/-- *A square submatrix of the star is the star of the submatrix*: the {name}`star` form of
{name}`Matrix.conjTranspose_submatrix` for square submatrices of a square matrix. -/
@[simp]
theorem star_submatrix {l m α : Type*} [Star α] (M : Matrix m m α) (e : l → m) :
    star (M.submatrix e e) = (star M).submatrix e e :=
  conjTranspose_submatrix M e e

/-- Matrix transpose is a star ring equivalence to the opposite over commutative coefficients. -/
def transposeStarRingEquiv (n R : Type*) [Fintype n] [AddCommMonoid R] [CommMagma R] [Star R] :
    Matrix n n R ≃⋆+* (Matrix n n R)ᵐᵒᵖ where
  __ := transposeRingEquiv n R
  map_star' x := by
    -- The inherited function takes the multiplicative opposite of the transpose.
    change MulOpposite.op (star x)ᵀ = star (MulOpposite.op xᵀ)
    simp only [← MulOpposite.op_star, star_eq_conjTranspose,
      conjTranspose_transpose_eq_transpose_conjTranspose]

/-- The star ring equivalence acts by taking the opposite of the transpose. -/
@[simp]
theorem transposeStarRingEquiv_apply {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R]
    [Star R] (p : Matrix n n R) : transposeStarRingEquiv n R p = MulOpposite.op pᵀ :=
  -- The underlying function is inherited from `Matrix.transposeRingEquiv`.
  (rfl)

/-- The inverse star ring equivalence transposes the underlying matrix. -/
@[simp]
theorem transposeStarRingEquiv_symm_apply {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R]
    [Star R] (p : (Matrix n n R)ᵐᵒᵖ) : (transposeStarRingEquiv n R).symm p = p.unopᵀ :=
  -- The inverse function is inherited from `Matrix.transposeRingEquiv`.
  (rfl)

/-- Transposing both matrices over commutative coefficients preserves and reflects
star orthogonality. -/
@[simp]
theorem isStarOrtho_transpose_transpose_iff {n R : Type*} [Fintype n]
    [NonUnitalCommSemiring R] [StarRing R] (p q : Matrix n n R) :
    IsStarOrtho pᵀ qᵀ ↔ IsStarOrtho p q := by
  simpa only [transposeStarRingEquiv_apply, IsStarOrtho.op_iff] using
    IsStarOrtho.map_iff (f := transposeStarRingEquiv n R) (EquivLike.injective _) (p := p) (q := q)

variable {l m α : Type*} [CommSemiring α] [StarRing α]

/-- Conjugating the entries of a matrix is mapping it through the ring homomorphism
{lean}`starRingEnd α`, so that lemmas about ring homomorphisms, such as {name}`Matrix.map_mul` and
{name}`RingHom.map_det`, apply to it. -/
theorem map_star_eq_map_starRingEnd (M : Matrix l m α) : M.map star = M.map (starRingEnd α) := by
  ext
  exact (starRingEnd_apply _).symm

/-- The transpose of the entrywise conjugate of a matrix, written with the ring homomorphism
{lean}`starRingEnd α`, is its conjugate transpose. -/
@[simp]
theorem transpose_map_starRingEnd (M : Matrix l m α) : (M.map (starRingEnd α))ᵀ = Mᴴ := by
  ext
  simp [starRingEnd_apply]

/-- An integral matrix, viewed as a matrix over a star ring, has {lean}`Xᴴ = Xᵀ`. -/
@[simp]
theorem conjTranspose_map_intCast {R : Type*} [Ring R] [StarRing R] (X : Matrix l m ℤ) :
    (X.map ((↑) : ℤ → R))ᴴ = (X.map ((↑) : ℤ → R))ᵀ := by
  ext i j
  simp

/-- A ring homomorphism commuting with star preserves matrix pairings, applying it to the
form and both families of vectors. -/
theorem conjTranspose_map_mul_mul {n q r R S : Type*} [Fintype n] [NonAssocSemiring R]
    [StarRing R] [NonAssocSemiring S] [StarRing S] {f : R →+* S}
    (hf : ∀ a, f (star a) = star (f a)) (A : Matrix n n R)
    (F : Matrix n q R) (G : Matrix n r R) :
    (F.map f)ᴴ * A.map f * G.map f = (Fᴴ * A * G).map f := by
  rw [← conjTranspose_map f hf, ← Matrix.map_mul, ← Matrix.map_mul]

/-- The {lean}`σ`-twisted transpose reverses products:
$`((M N)^{\sigma})^T = (N^{\sigma})^T (M^{\sigma})^T`, where $`{}^{\sigma}` applies {lean}`σ` to
every entry, for $`\sigma : R \to T` in any type of non-unital ring homomorphisms into a commutative
non-unital semiring {lean}`T`. -/
theorem transpose_map_mul {m n R T S : Type*} [Fintype m] [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocCommSemiring T] [FunLike S R T] [NonUnitalRingHomClass S R T] (σ : S)
    (M : Matrix l m R) (N : Matrix m n R) : ((M * N).map σ)ᵀ = (N.map σ)ᵀ * (M.map σ)ᵀ := by
  rw [Matrix.map_mul, Matrix.transpose_mul]

/-- For an involution {lean}`σ`, the {lean}`σ`-twisted transpose is an involution on matrices. -/
@[simp]
theorem transpose_map_transpose_map {n R : Type*} {σ : R → R} (hσ : Function.Involutive σ)
    (M : Matrix l n R) : (((M.map σ)ᵀ).map σ)ᵀ = M := by
  rw [transpose_map, transpose_transpose]
  exact map_involutive hσ M

/-- Over a commutative multiplication, two square matrices commute exactly when their transposes
do, since transposition reverses products. -/
@[simp]
theorem commute_transpose_iff {n R : Type*} [Fintype n] [AddCommMonoid R] [CommMagma R]
    {A B : Matrix n n R} : Commute Aᵀ Bᵀ ↔ Commute A B := by
  rw [commute_iff_eq, commute_iff_eq, ← transpose_mul, ← transpose_mul, transpose_inj, eq_comm]

/-- Over a commutative ring, a square matrix that is {lean}`σ`-hermitian, $`(M^{\sigma})^T = M`, for
a ring endomorphism {lean}`σ`, has a {lean}`σ`-fixed determinant. -/
theorem map_det_eq_det_of_transpose_map_eq {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [FunLike S R R] [RingHomClass S R R] {σ : S} {M : Matrix n n R}
    (hM : (M.map σ)ᵀ = M) : σ M.det = M.det :=
  calc σ M.det
    _ = (M.map σ).det := by simpa using RingHom.map_det (σ : R →+* R) M
    _ = M.det := by rw [← det_transpose, hM]

section DiagonalForm

variable {k n p q R : Type*} [Fintype k] [DecidableEq k] [NonUnitalNonAssocSemiring R] [Star R]

/-- An entry of the pairing {lean}`Aᴴ * diagonal d * B` through a diagonal form is the weighted sum
{lean}`∑ k, star (A k i) * d k * B k j`. -/
theorem conjTranspose_mul_diagonal_mul_apply (A : Matrix k p R) (d : k → R) (B : Matrix k q R)
    (i : p) (j : q) : (Aᴴ * diagonal d * B) i j = ∑ l, star (A l i) * d l * B l j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, conjTranspose_apply]

/-- Reindexing the rows of {lean}`A` and {lean}`B` along $`e : k \simeq n`, and their columns along
{lean}`f` and {lean}`g`, carries the pairing through {lean}`diagonal d` to the reindexed pairing
through {lean}`diagonal (d ∘ e)`. -/
theorem conjTranspose_reindex_mul_diagonal_mul_reindex {p' q' : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix k p R) (B : Matrix k q R) (d : n → R) (e : k ≃ n) (f : p ≃ p')
    (g : q ≃ q') :
    (reindex e f A)ᴴ * diagonal d * reindex e g B = reindex f g (Aᴴ * diagonal (d ∘ e) * B) := by
  have hd : diagonal d = (diagonal (d ∘ e)).submatrix e.symm e.symm := by
    rw [submatrix_diagonal_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]
  rw [hd]
  simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]

end DiagonalForm

/-- Selecting columns along $`e : q \to p` commutes with quadratic form conjugation:
{lean}`(F.submatrix id e)ᴴ * G * F.submatrix id e = (Fᴴ * G * F).submatrix e e`. -/
theorem conjTranspose_submatrix_id_mul_mul_submatrix_id {n p q R : Type*} [Fintype n]
    [NonUnitalNonAssocSemiring R] [Star R] (F : Matrix n p R) (G : Matrix n n R) (e : q → p) :
    (F.submatrix id e)ᴴ * G * F.submatrix id e = (Fᴴ * G * F).submatrix e e := by
  rw [← submatrix_mul_equiv _ _ _ (Equiv.refl _), ← submatrix_mul_equiv _ _ _ (Equiv.refl _)]
  simp [conjTranspose_submatrix]

/-- Selecting columns of {lean}`A` along $`e : l \to n` before forming {lean}`Aᴴ * G * W` selects
the corresponding rows of {lean}`Aᴴ * G * W`:
{lean}`(A.submatrix id e)ᴴ * G * W = (Aᴴ * G * W).submatrix e id`. -/
theorem conjTranspose_submatrix_id_mul_mul {l m n p q R : Type*} [Fintype m] [Fintype p]
    [AddCommMonoid R] [Mul R] [Star R] (A : Matrix m n R) (G : Matrix m p R) (W : Matrix p q R)
    (e : l → n) :
    (A.submatrix id e)ᴴ * G * W = (Aᴴ * G * W).submatrix e id := by
  rw [← submatrix_mul_equiv _ _ _ (Equiv.refl _), ← submatrix_mul_equiv _ _ _ (Equiv.refl _)]
  simp [conjTranspose_submatrix]

/-- Selecting columns along an embedding $`e : q \hookrightarrow p` commutes with the Gram defect
from the identity: {lean}`(Fᴴ * F - 1).submatrix e e = (F.submatrix id e)ᴴ * F.submatrix id e - 1`.
-/
theorem submatrix_conjTranspose_mul_self_sub_one {n p q R : Type*} [Fintype n] [DecidableEq p]
    [DecidableEq q] [NonAssocSemiring R] [Sub R] [Star R] (F : Matrix n p R) (e : q ↪ p) :
    (Fᴴ * F - 1).submatrix e e = (F.submatrix id e)ᴴ * F.submatrix id e - 1 := by
  classical
  have h := conjTranspose_submatrix_id_mul_mul_submatrix_id F 1 e
  rw [Matrix.mul_one, Matrix.mul_one] at h
  simp only [submatrix_sub, Pi.sub_apply]
  rw [submatrix_one_embedding, h]

/-- The Gram matrix of a set of rows depends only on the set, not on its defining predicate. -/
theorem conjTranspose_submatrix_mul_submatrix_eq_of_iff {α n p : Type*}
    [NonUnitalNonAssocSemiring α] [Star α] {q r : n → Prop} [Fintype {i // q i}]
    [Fintype {i // r i}] (Z : Matrix n p α) (h : ∀ i, q i ↔ r i) :
    (Z.submatrix (Subtype.val : {i // q i} → n) id)ᴴ * Z.submatrix Subtype.val id =
      (Z.submatrix (Subtype.val : {i // r i} → n) id)ᴴ * Z.submatrix Subtype.val id := by
  let e : {i // q i} ≃ {i // r i} := Equiv.subtypeEquivRight h
  -- Since `Subtype.val ∘ e = Subtype.val`, the rows indexed by `q` are those indexed by `r`
  -- reindexed along `e`, by definition of `submatrix`.
  calc _ = (Z.submatrix (Subtype.val : {i // r i} → n) id)ᴴ.submatrix id e *
        (Z.submatrix (Subtype.val : {i // r i} → n) id).submatrix e id := rfl
    _ = _ := by rw [submatrix_mul_equiv, submatrix_id_id]

/-- If {lean}`Y` commutes with {lean}`J`, then $`Y^H B Y J = Y^H (B J) Y`. In particular a
similitude {lean}`Y` of {lean}`B` that commutes with {lean}`J` is a similitude of {lean}`B * J` with
the same multiplier. -/
theorem conjTranspose_mul_mul_mul_eq_of_commute {n α : Type*} [Fintype n] [Semiring α]
    [StarRing α] {Y J : Matrix n n α} (h : Commute Y J) (B : Matrix n n α) :
    Yᴴ * B * Y * J = Yᴴ * (B * J) * Y := by
  simp only [Matrix.mul_assoc, h.eq]

section NonUnitalSemiring

variable {n R : Type*} [Fintype n] [NonUnitalSemiring R] [StarRing R] {A : Matrix n n R}

/-- If {lean}`x` pulls the form of Gram matrix {lean}`A` back to the form of Gram matrix {lean}`B`,
that is {lean}`star x * A * x = B`, then the pairing for {lean}`A` of the families of vectors
$`x \cdot F` and $`x \cdot F'` is the pairing for {lean}`B` of the families {lean}`F` and
{lean}`F'`: $`(x F)^H A (x F') = F^H B F'`. Here {lean}`x` sends vectors on the side of {lean}`B` to
vectors on the side of {lean}`A`. For $`F' = F` this compares Gram matrices, and for $`B = A` an
isometry of {lean}`A` does not change them. -/
theorem conjTranspose_mul_mul_mul_of_star_mul_mul_eq {m' : Type*} {B x : Matrix n n R}
    (hx : star x * A * x = B) (F : Matrix n m R) (F' : Matrix n m' R) :
    (x * F)ᴴ * A * (x * F') = Fᴴ * B * F' := by
  rw [← hx]
  simp only [conjTranspose_mul, star_eq_conjTranspose, Matrix.mul_assoc]

end NonUnitalSemiring

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] {A : Matrix n n R}

/-- Pulling both families of vectors back by an invertible frame changes their pairing
from the pulled-back form {lean}`B` to the original form {lean}`A`. -/
theorem conjTranspose_inv_mul_mul_mul_inv_mul {q r : Type*} {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) (F : Matrix n q R) (G : Matrix n r R) :
    ((x : Matrix n n R)⁻¹ * F)ᴴ * B * ((x : Matrix n n R)⁻¹ * G) = Fᴴ * A * G := by
  rw [← conjTranspose_mul_mul_mul_of_star_mul_mul_eq hx]
  simp only [mul_nonsing_inv_cancel_left _ _ (isUnits_det_units x)]

/-- Pulling a family of vectors back by an invertible frame {lean}`x` with
{lean}`star x * A * x = B` turns its pairing with the pulled-back form {lean}`B` into its pairing
with the original form {lean}`A`, followed by {lean}`x`: $`(x^{-1} F)^H B = F^H A x`. -/
theorem conjTranspose_inv_mul_mul {q : Type*} {B : Matrix n n R} {x : GL n R}
    (hx : star (x : Matrix n n R) * A * x = B) (F : Matrix n q R) :
    ((x : Matrix n n R)⁻¹ * F)ᴴ * B = Fᴴ * A * (x : Matrix n n R) := by
  rw [← conjTranspose_inv_mul_mul_mul_inv_mul hx F (x : Matrix n n R),
    nonsing_inv_mul _ (isUnits_det_units x), Matrix.mul_one]

end CommRing

/-- If {lean}`b` is invertible and {lean}`bᴴ * B * b = Mᴴ * A * M`, then
{lean}`(M * b⁻¹)ᴴ * A * (M * b⁻¹) = B`. In particular, when $`B = A`, $`M \cdot b^{-1}` preserves
the sesquilinear form with Gram matrix {lean}`A`. -/
theorem conjTranspose_mul_inv_mul_mul_mul_inv {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [CommRing R] [StarRing R]
    {A : Matrix m m R} {B b : Matrix n n R} {M : Matrix m n R}
    (hb : IsUnit b.det) (h : bᴴ * B * b = Mᴴ * A * M) :
    (M * b⁻¹)ᴴ * A * (M * b⁻¹) = B := by
  have hx := conjTranspose_inv_mul_mul_mul_inv_mul (A := B) (B := Mᴴ * A * M)
    (x := (Matrix.isUnit_iff_isUnit_det b |>.mpr hb).unit)
    (by simp only [IsUnit.unit_spec, star_eq_conjTranspose]; exact h)
    (1 : Matrix n n R) (1 : Matrix n n R)
  simpa only [IsUnit.unit_spec, Matrix.mul_one, conjTranspose_one, Matrix.one_mul,
    conjTranspose_mul, Matrix.mul_assoc] using hx

/-- For a hermitian matrix {lean}`A`, the conjugate transpose of {lean}`Xᴴ * A * Y` is
{lean}`Yᴴ * A * X`. -/
theorem IsHermitian.conjTranspose_mul_mul {n m₁ m₂ R : Type*} [Fintype n] [Semiring R]
    [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian) (X : Matrix n m₁ R) (Y : Matrix n m₂ R) :
    (Xᴴ * A * Y)ᴴ = Yᴴ * A * X := by
  simp [Matrix.mul_assoc, hA.eq]

/-- For a hermitian matrix {lean}`A`, if {lean}`Xᴴ * A * Y = 1`, then {lean}`Yᴴ * A * X = 1`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_one_of_eq_one {n m R : Type*} [Fintype n]
    [DecidableEq m] [Semiring R] [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian)
    {X Y : Matrix n m R} (h : Xᴴ * A * Y = 1) : Yᴴ * A * X = 1 := by
  rw [← conjTranspose_one, ← h, hA.conjTranspose_mul_mul]

/-- For a hermitian matrix {lean}`A`, if {lean}`Xᴴ * A * Y = 0`, then {lean}`Yᴴ * A * X = 0`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_zero_of_eq_zero {n m₁ m₂ R : Type*} [Fintype n]
    [Semiring R] [StarRing R] {A : Matrix n n R} (hA : A.IsHermitian) {X : Matrix n m₁ R}
    {Y : Matrix n m₂ R} (h : Xᴴ * A * Y = 0) : Yᴴ * A * X = 0 := by
  rw [← conjTranspose_zero, ← h, hA.conjTranspose_mul_mul]

/-- If $`J J' = 1` and $`L k = 1`, then $`k^H J` is a left inverse of $`J' L^H`. -/
theorem conjTranspose_mul_mul_mul_conjTranspose_eq_one {n m R : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq m] [Semiring R] [StarRing R] {J J' : Matrix n n R}
    {k : Matrix n m R} {L : Matrix m n R} (hJJ' : J * J' = 1) (hLk : L * k = 1) :
    kᴴ * J * (J' * Lᴴ) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, hJJ', Matrix.one_mul, ← conjTranspose_mul, hLk,
    conjTranspose_one]

/-- The diagonal part {lean}`diagonal A.diag` of a hermitian matrix {lean}`A` is hermitian. -/
@[simp]
theorem IsHermitian.diagonal_diag {n α : Type*} [DecidableEq n] [AddMonoid α] [StarAddMonoid α]
    {A : Matrix n n α} (hA : A.IsHermitian) : (diagonal A.diag).IsHermitian :=
  isHermitian_diagonal_iff.2 fun i ↦ by
    rw [isSelfAdjoint_iff, diag_apply]
    exact hA.apply i i

/-- *Matrix pullback identity for an adjoint with $`T \cdot C = c \cdot 1`.*
If {lean}`G₂` is Hermitian over a commutative star semiring, {lean}`G₂ * C = Tᴴ * G₁`, and
$`T \cdot C = c \cdot 1`, then {lean}`Cᴴ * G₂ * C = c • G₁ᴴ`. -/
theorem IsHermitian.conjTranspose_mul_mul_eq_smul_conjTranspose
    {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R] [StarRing R] [DecidableEq m]
    {G₁ : Matrix m m R} {G₂ : Matrix n n R} (hG₂ : G₂.IsHermitian)
    {T : Matrix m n R} {C : Matrix n m R} {c : R}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) :
    Cᴴ * G₂ * C = c • G₁ᴴ := by
  have hCG : Cᴴ * G₂ = G₁ᴴ * T := by
    simpa only [conjTranspose_mul, hG₂.eq, conjTranspose_conjTranspose] using congrArg (·ᴴ) hGC
  rw [hCG, Matrix.mul_assoc, hTC, Matrix.mul_smul, Matrix.mul_one]

end Matrix
