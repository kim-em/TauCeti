/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Kronecker products: distributivity, entrywise maps, and block identities

The Kronecker product $`\otimes_R` of matrices with entries in two different $`R`-modules
distributes over addition in the left factor ({forward}`Matrix.add_kroneckerTMul'`); Mathlib states
this only when both factors have the same entry type. Entrywise application of a multiplicative map
commutes with $`\otimes_k`. Over a noncommutative semiring, the mixed-product property holds when
the entries of the two inner factors commute.

A Kronecker product $`\operatorname{single}(i, j, 1) \otimes_k X` is the block matrix carrying $`X`
in the block from $`j` to $`i` and zero elsewhere. Such block matrices multiply along chains: the
product of $`\operatorname{single}(a(t), b(t), 1) \otimes_k X(t)` over a chain in which each block
starts where the next one ends is the single block of the product of the $`X(t)`. Over a commutative
semiring, $`A \otimes_k B` acts factorwise on pure coordinate tensors
$`p \mapsto a(\operatorname{fst}(p)) \cdot b(\operatorname{snd}(p))`, and the corresponding bilinear
pairing factors as the product of the two factor pairings. Over a commutative semiring, the matrices
$`A \otimes_k 1` and $`1 \otimes_k B` commute, and their product is $`A \otimes_k B`.

## Main results

* {forward}`Matrix.add_kroneckerTMul'`:
  $`(A_1 + A_2) \otimes_R B = A_1 \otimes_R B + A_2 \otimes_R B`.
* {forward}`Matrix.map_kronecker`:
  $`\operatorname{map}(A \otimes_k B, f) = \operatorname{map}(A, f) \otimes_k \operatorname{map}(B, f)`
  for multiplicative $`f`.
* {forward}`Matrix.mul_kronecker_mul_of_commute`:
  $`(A B) \otimes_k (C D) = (A \otimes_k C)(B \otimes_k D)` over a noncommutative semiring when the
  entries of $`B` commute with those of $`C`.
* {forward}`Matrix.mul_mul_apply_eq_sum_kronecker_transpose`: entrywise expansion of
  $`A \cdot X \cdot B` as a sum weighted by $`A \otimes_k B^T`.
* {forward}`Matrix.dotProduct_one_kronecker_mulVec`: the pairing for $`1 \otimes_k A` is the sum of
  the pairings for $`A` on its blocks.
* {forward}`Matrix.one_kronecker_mulVec_apply`: entrywise evaluation of $`(1 \otimes_k A) \cdot w`.
* {forward}`Matrix.kronecker_mulVec_mul`: $`A \otimes_k B` acts on a product vector componentwise.
* {forward}`Matrix.kronecker_mulVec_apply`: $`A \otimes_k B` acts by $`B` along the second
  coordinate and then by $`A` along the first.
* {forward}`Matrix.sum_sum_kronecker`: the entry sum of $`A \otimes_k B` is the product of the entry
  sums.
* {forward}`Matrix.single_one_kronecker_mul_single_one_kronecker`: two block matrices multiply
  blockwise.
* {forward}`Matrix.list_prod_ofFn_single_kronecker`: the product of the block matrices along a
  chain.
* {forward}`Matrix.conjTranspose_kronecker_mul_kronecker_mul_kronecker`: the form
  $`B \otimes (A^{-1})^T`, for an invertible hermitian $`A`, on Kronecker products
  $`X \otimes (U A)^T` and $`Y \otimes (W A)^T` is $`(X^H B Y) \otimes (W A U^H)^T`;
  $`B \otimes (A^{-1})^T` is the Gram matrix of the maps from $`A` to $`B`.
* {forward}`Matrix.IsHermitian.kronecker`: the Kronecker product of hermitian matrices is hermitian.
* {forward}`Matrix.mul_dotProduct_kronecker_mulVec_mul`: the dot product of $`A \otimes_k B` on pure
  coordinate tensors $`p \mapsto a(\operatorname{fst}(p)) \cdot b(\operatorname{snd}(p))` factors.
* {forward}`Matrix.commute_kronecker_one_one_kronecker`: over a commutative semiring,
  $`A \otimes_k 1` and $`1 \otimes_k B` commute.
* {forward}`Matrix.kronecker_eq_kronecker_one_mul_one_kronecker`: over a semiring,
  $`A \otimes_k B = (A \otimes_k 1)(1 \otimes_k B)`.
* {forward}`Matrix.IsUpperTriangular.kronecker`: the Kronecker product of two upper triangular
  matrices is upper triangular for the lexicographic order.
* {forward}`Matrix.IsUpperTriangular.kronecker_one_add_one_kronecker`: the Kronecker sum of two
  upper triangular matrices is upper triangular for the lexicographic order.
* {forward}`TauCeti.diagonal_pairSigns`: the diagonal matrix of the product signs
  $`(r, c) \mapsto \varepsilon(r) \cdot \varepsilon'(c)` is the Kronecker product of the diagonal
  matrices of $`\varepsilon` and $`\varepsilon'`.

## Main definitions

* {forward_lean}`TauCeti.pairSigns ε ε'`: the signs
  $`(r, c) \mapsto \varepsilon(r) \cdot \varepsilon'(c)` on the entries of $`R \times C` matrices.
-/

public section

open scoped Kronecker

namespace Matrix

/-- Orthogonality in the first factor implies orthogonality for the tensor product form. -/
theorem kronecker_gram_eq_zero {R n i j m : Type*} [CommSemiring R] [StarMul R]
    [Fintype n] [Fintype m] {A : Matrix n n R} {U : Matrix n i R} {V : Matrix n j R}
    {a b : Type*} {B : Matrix m m R} {X : Matrix m a R} {Y : Matrix m b R} (h : Uᴴ * A * V = 0) :
    (U ⊗ₖ X)ᴴ * (A ⊗ₖ B) * (V ⊗ₖ Y) = 0 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, h, zero_kronecker]

/-- Left distributivity of $`\otimes_R` over $`+` when the two factors have different entry types.
Mathlib's {name}`Matrix.add_kroneckerTMul` asks for both factors to have the same entry type. -/
theorem add_kroneckerTMul' {R α β l m n p : Type*} [CommSemiring R] [AddCommMonoid α]
    [AddCommMonoid β] [Module R α] [Module R β] (A₁ A₂ : Matrix l m α) (B : Matrix n p β) :
    (A₁ + A₂) ⊗ₖₜ[R] B = A₁ ⊗ₖₜ[R] B + A₂ ⊗ₖₜ[R] B :=
  kroneckerMap_add_left _ TensorProduct.add_tmul _ _ _

/-- Entrywise application of a multiplicative map commutes with a Kronecker product. -/
@[simp]
theorem map_kronecker {R S l m n p F : Type*} [Mul R] [Mul S] [FunLike F R S]
    [MulHomClass F R S] (A : Matrix l m R) (B : Matrix n p R) (f : F) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f :=
  Matrix.ext fun ⟨i, k⟩ ⟨j, l⟩ ↦ map_mul f (A i j) (B k l)

/-- The mixed-product property {lean}`(A * B) ⊗ₖ (C * D) = (A ⊗ₖ C) * (B ⊗ₖ D)` over a
noncommutative semiring, when every entry of {lean}`B` commutes with every entry of {lean}`C`.
Mathlib's {name}`Matrix.mul_kronecker_mul` asks for a commutative semiring. -/
theorem mul_kronecker_mul_of_commute {R l m n l' m' n' : Type*} [NonUnitalSemiring R]
    [Fintype m] [Fintype m'] (A : Matrix l m R) (B : Matrix m n R) (C : Matrix l' m' R)
    (D : Matrix m' n' R) (h : ∀ i j k p, Commute (B i j) (C k p)) :
    (A * B) ⊗ₖ (C * D) = A ⊗ₖ C * B ⊗ₖ D := by
  ext ⟨i, k⟩ ⟨j, p⟩
  simp only [kronecker_apply, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc, ← mul_assoc (B s j), (h s j k r).eq, mul_assoc, mul_assoc]

/-- Entrywise expansion of a two-sided matrix product $`A \cdot X \cdot B` as a sum weighted by the
Kronecker product {lean}`A ⊗ₖ Bᵀ`. -/
theorem mul_mul_apply_eq_sum_kronecker_transpose {R m₁ m₂ n₁ n₂ : Type*} [CommSemiring R]
    [Fintype m₂] [Fintype n₂] (A : Matrix m₁ m₂ R) (X : Matrix m₂ n₂ R) (B : Matrix n₂ n₁ R)
    (p : m₁) (q : n₁) :
    (A * X * B) p q = ∑ k : m₂ × n₂, (A ⊗ₖ Bᵀ) (p, q) k * X k.1 k.2 := by
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul, kroneckerMap_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_right_comm _ _ _

/-- Pairing two vectors against $`1 \otimes_k A` sums the pairings against {lean}`A` on the blocks.
-/
theorem dotProduct_one_kronecker_mulVec {R m n n' : Type*} [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype n'] (A : Matrix n n' R)
    (x : m × n → R) (y : m × n' → R) :
    x ⬝ᵥ (((1 : Matrix m m R) ⊗ₖ A) *ᵥ y) =
      ∑ i, (fun j ↦ x (i, j)) ⬝ᵥ (A *ᵥ fun j ↦ y (i, j)) := by
  simp [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, Finset.sum_ite_eq]

/-- Entrywise evaluation of $`(1 \otimes_k A) \cdot w`: the $`(i_1, i_2)` entry applies {lean}`A` to
the slice $`w (i_1, \cdot)`. -/
theorem one_kronecker_mulVec_apply {R m n n' : Type*} [NonAssocSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n'] (A : Matrix n n' R)
    (w : m × n' → R) (i : m × n) :
    (((1 : Matrix m m R) ⊗ₖ A) *ᵥ w) i = ∑ y₂ : n', A i.snd y₂ * w (i.fst, y₂) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- A Kronecker product acts on a product vector componentwise:
$`\big((A \otimes_k B) \cdot (p \mapsto x(\operatorname{fst}(p)) \cdot y(\operatorname{snd}(p)))\big)(i, j) = (A \cdot x)(i) \cdot (B \cdot y)(j)`.
-/
theorem kronecker_mulVec_mul {R m n m' n' : Type*} [CommSemiring R] [Fintype n] [Fintype n']
    (A : Matrix m n R) (B : Matrix m' n' R) (x : n → R) (y : n' → R) :
    (A ⊗ₖ B) *ᵥ (fun p ↦ x p.1 * y p.2) = fun p ↦ (A *ᵥ x) p.1 * (B *ᵥ y) p.2 := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _

/-- A Kronecker product acts on a vector on $`m \times p` by applying {lean}`B` along the second
coordinate and then {lean}`A` along the first: {lean}`((A ⊗ₖ B) *ᵥ x) (i, k)` is $`A \cdot y` at
{lean}`i`, where $`y(j)` is $`(B \cdot x(j, \cdot))(k)`. This is the entrywise form of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.Matrix.Vec")}`Matrix.kronecker_mulVec_vec`. -/
theorem kronecker_mulVec_apply {R l m n p : Type*} [NonUnitalSemiring R] [Fintype m]
    [Fintype p] (A : Matrix l m R) (B : Matrix n p R) (x : m × p → R) (i : l) (k : n) :
    ((A ⊗ₖ B) *ᵥ x) (i, k) = (A *ᵥ fun j ↦ (B *ᵥ fun q ↦ x (j, q)) k) i := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.mul_sum,
    mul_assoc]

/-- The sum of the entries of a Kronecker product is the product of the sums of the entries of
the two factors. -/
theorem sum_sum_kronecker {R l m n p : Type*} [NonUnitalNonAssocSemiring R] [Fintype l]
    [Fintype m] [Fintype n] [Fintype p] (A : Matrix l m R) (B : Matrix n p R) :
    ∑ x, ∑ y, (A ⊗ₖ B) x y = (∑ i, ∑ j, A i j) * ∑ k, ∑ k', B k k' := by
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Finset.sum_mul_sum]

variable {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]

omit [Fintype l] [Fintype m] [DecidableEq m] in
/-- Two block matrices multiply blockwise when the first block ends where the second starts. Unlike
{name}`Matrix.mul_kronecker_mul`, this needs no commutativity: the entries of a matrix unit are
central. -/
theorem single_one_kronecker_mul_single_one_kronecker {l' l'' m' m'' : Type*} [DecidableEq l']
    [DecidableEq l''] [Fintype l'] [Fintype m'] (i : l) (j : l') (k : l'') (X : Matrix m m' R)
    (Y : Matrix m' m'' R) :
    (single i j (1 : R) ⊗ₖ X) * (single j k 1 ⊗ₖ Y) = single i k 1 ⊗ₖ (X * Y) := by
  ext ⟨i', a⟩ ⟨k', c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [single_apply, Matrix.mul_apply, ite_and]
  split_ifs <;> rfl

/-- *A product of block matrices along a chain.* If each block $`X(t)` sits in the block from
$`b(t)` to $`a(t)`, and each starts where the next one ends, then the product is the block of the
product of the $`X(t)`, from the start {lean}`b (Fin.last n)` of the last block to the end
{lean}`a 0` of the first.
-/
theorem list_prod_ofFn_single_kronecker {n : ℕ} (a b : Fin (n + 1) → l)
    (X : Fin (n + 1) → Matrix m m R) (h : ∀ i : Fin n, b i.castSucc = a i.succ) :
    (List.ofFn fun t ↦ single (a t) (b t) (1 : R) ⊗ₖ X t).prod =
      single (a 0) (b (Fin.last n)) 1 ⊗ₖ (List.ofFn X).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : b 0 = a (Fin.succ 0) := h 0
    -- Peel off the first block only, so that `ih` applies to the remaining chain.
    rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ a i.succ) (fun i ↦ b i.succ)
      (fun i ↦ X i.succ) (fun i ↦ h i.succ)]
    simp [h0, single_one_kronecker_mul_single_one_kronecker, List.ofFn_succ]

/-- Over a commutative semiring, the bilinear pairing of {lean}`A ⊗ₖ B` on pure coordinate tensors
factors as the product of the pairings for {lean}`A` and {lean}`B`. -/
theorem mul_dotProduct_kronecker_mulVec_mul {R l m n p : Type*} [CommSemiring R]
    [Fintype l] [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix l m R) (B : Matrix n p R) (u : l → R) (v : n → R) (a : m → R) (b : p → R) :
    (fun q ↦ u q.fst * v q.snd) ⬝ᵥ (A ⊗ₖ B) *ᵥ (fun q ↦ a q.fst * b q.snd) =
      (u ⬝ᵥ A *ᵥ a) * (v ⬝ᵥ B *ᵥ b) := by
  rw [kronecker_mulVec_mul]
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  exact mul_mul_mul_comm ..

/-- The Kronecker product of hermitian matrices is hermitian. -/
theorem IsHermitian.kronecker {R m n : Type*} [CommSemiring R] [StarRing R] {B : Matrix m m R}
    {C : Matrix n n R} (hB : B.IsHermitian) (hC : C.IsHermitian) : (B ⊗ₖ C).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hB.eq, hC.eq]

section Gram

variable {R n n' : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {A : Matrix n n R} {B : Matrix n' n' R}

/-- The form $`B \otimes (A^{-1})^T`, for an invertible hermitian {lean}`A`, applied on the left to
the Kronecker product $`X \otimes (U A)^T`, is $`(X^H B) \otimes (U^H)^T`. -/
theorem conjTranspose_kronecker_mul_kronecker [Fintype n'] (hA : A.IsHermitian) (hA' : IsUnit A)
    {a m₁ : Type*} (X : Matrix n' a R) (U : Matrix m₁ n R) :
    (X ⊗ₖ (U * A)ᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) = (Xᴴ * B) ⊗ₖ Uᴴᵀ := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul,
    conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul]
  -- `A⁻¹ (U A)ᴴ = A⁻¹ A Uᴴ = Uᴴ`.
  rw [conjTranspose_mul, hA.eq, ← Matrix.mul_assoc,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA'), Matrix.one_mul]

/-- The form $`B \otimes (A^{-1})^T`, for an invertible hermitian {lean}`A`, on the Kronecker
products $`X \otimes (U A)^T` and $`Y \otimes (W A)^T` is $`(X^H B Y) \otimes (W A U^H)^T`. -/
theorem conjTranspose_kronecker_mul_kronecker_mul_kronecker [Fintype n'] (hA : A.IsHermitian)
    (hA' : IsUnit A) {a b m₁ m₂ : Type*} (X : Matrix n' a R) (Y : Matrix n' b R)
    (U : Matrix m₁ n R) (W : Matrix m₂ n R) :
    (X ⊗ₖ (U * A)ᵀ)ᴴ * (B ⊗ₖ A⁻¹ᵀ) * (Y ⊗ₖ (W * A)ᵀ) = (Xᴴ * B * Y) ⊗ₖ (W * A * Uᴴ)ᵀ := by
  rw [conjTranspose_kronecker_mul_kronecker hA hA', ← mul_kronecker_mul, ← transpose_mul]

end Gram

end Matrix

namespace Matrix

/-- For general square matrices {lean}`A` and {lean}`B`, the Kronecker summands $`A \otimes I` and
$`I \otimes B` commute. The commutativity of {lean}`R` cannot be dropped: over
{forward_lean}`R = Matrix (Fin 2) (Fin 2) ℝ` with $`V = W = \operatorname{Fin}(1)`,
{forward_lean}`A = !![!![0, 1; 0, 0]]` and {forward_lean}`B = !![!![0, 0; 1, 0]]`, the two products
have single entries {lean}`!![1, 0; 0, 0]` and {lean}`!![0, 0; 0, 1]` respectively. -/
theorem commute_kronecker_one_one_kronecker {V W R : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] [CommSemiring R] (A : Matrix V V R) (B : Matrix W W R) :
    Commute (A ⊗ₖ (1 : Matrix W W R)) ((1 : Matrix V V R) ⊗ₖ B) := by
  simp only [Commute, SemiconjBy, ← mul_kronecker_mul, mul_one, one_mul]

/-- A Kronecker product of square matrices factors as {lean}`A ⊗ₖ B = (A ⊗ₖ 1) * (1 ⊗ₖ B)`. -/
theorem kronecker_eq_kronecker_one_mul_one_kronecker {V W R : Type*} [DecidableEq V]
    [DecidableEq W] [Fintype V] [Fintype W] [Semiring R] (A : Matrix V V R)
    (B : Matrix W W R) :
    A ⊗ₖ B = (A ⊗ₖ (1 : Matrix W W R)) * ((1 : Matrix V V R) ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.one_apply, ite_mul, mul_ite]

/-- The Kronecker product of two upper triangular matrices is upper triangular for the
lexicographic order on pairs of indices. -/
theorem IsUpperTriangular.kronecker {α m n : Type*} [MulZeroClass α] [Preorder m]
    [Preorder n] {A : Matrix m m α} {B : Matrix n n α} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) : (reindex toLex toLex (A ⊗ₖ B)).IsUpperTriangular := by
  intro i j (hji : j < i)
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply]
  rcases Prod.Lex.lt_iff.mp hji with h | ⟨-, h'⟩
  · exact mul_eq_zero_of_left (hA h) _
  · exact mul_eq_zero_of_right _ (hB h')

/-- The Kronecker sum {lean}`A ⊗ₖ 1 + 1 ⊗ₖ B` of two upper triangular matrices is upper triangular
for the lexicographic order on pairs of indices. -/
theorem IsUpperTriangular.kronecker_one_add_one_kronecker {α m n : Type*}
    [NonUnitalNonAssocSemiring α] [One α] [Preorder m] [Preorder n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m α} {B : Matrix n n α} (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (reindex toLex toLex
      (A ⊗ₖ (1 : Matrix n n α) + (1 : Matrix m m α) ⊗ₖ B)).IsUpperTriangular := by
  have h := (IsUpperTriangular.kronecker hA
      (blockTriangular_one (b := id) : (1 : Matrix n n α).IsUpperTriangular)).add
    (IsUpperTriangular.kronecker
      (blockTriangular_one (b := id) : (1 : Matrix m m α).IsUpperTriangular) hB)
  intro i j hij
  simpa [reindex_apply, submatrix_apply] using h hij

section

variable {R S a b c d e g : Type*} [CommSemiring R] [CommSemiring S]
  [Fintype a] [Fintype c] (f : R →+* S)

/-- Multiply a mapped Kronecker product with a transposed right factor on the left. -/
theorem kronecker_transpose_mul_map_kronecker (P : Matrix d a S) (X : Matrix a b R)
    (Q : Matrix c e S) (Y : Matrix c g R) :
    (P ⊗ₖ Qᵀ) * (X ⊗ₖ Y).map f = (P * X.map f) ⊗ₖ (Yᵀ.map f * Q)ᵀ := by
  rw [map_kronecker, ← mul_kronecker_mul, transpose_map, transpose_mul, transpose_transpose]

end

end Matrix

namespace TauCeti

open Matrix

variable {R C : Type*}

/-- For sign vectors {lean}`ε` on {lean}`R` and {lean}`ε'` on {lean}`C`, the signs
$`(r, c) \mapsto \varepsilon(r) \cdot \varepsilon'(c)` on the entries of $`R \times C` matrices: the
signs of the hermitian form on maps from a space of signs {lean}`ε'` to a space of signs {lean}`ε`,
the row index $`r \in R` being a coordinate of the target and the column index $`c \in C` a
coordinate of the source. -/
def pairSigns (ε : R → ℤˣ) (ε' : C → ℤˣ) (i : R × C) : ℤˣ := ε i.1 * ε' i.2

/-- The sign of {lean}`pairSigns ε ε'` at $`(r, c)` is {lean}`ε r * ε' c`. -/
@[simp]
theorem pairSigns_apply (ε : R → ℤˣ) (ε' : C → ℤˣ) (r : R) (c : C) :
    pairSigns ε ε' (r, c) = ε r * ε' c :=
  (rfl)

/-- Relabelling the rows along {lean}`f` and the columns along {lean}`g` relabels the pair signs. -/
@[simp]
theorem pairSigns_comp_prodMap {R' C' : Type*} (ε : R → ℤˣ) (ε' : C → ℤˣ) (f : R' → R)
    (g : C' → C) : pairSigns ε ε' ∘ Prod.map f g = pairSigns (ε ∘ f) (ε' ∘ g) :=
  (rfl)

/-- Transposing the indices exchanges the two sign vectors. -/
@[simp]
theorem pairSigns_swap (ε : R → ℤˣ) (ε' : C → ℤˣ) (p : R × C) :
    pairSigns ε' ε p.swap = pairSigns ε ε' p := by
  obtain ⟨i, j⟩ := p
  simp [mul_comm]

/-- Transposing the indices and reversing the column signs negates the pair sign. -/
theorem pairSigns_neg_swap (ε : R → ℤˣ) (ε' : C → ℤˣ) (p : R × C) :
    pairSigns (-ε') ε p.swap = -pairSigns ε ε' p := by
  rw [pairSigns_swap]
  obtain ⟨i, j⟩ := p
  simp

/-- The diagonal matrix of the signs {lean}`pairSigns ε ε'` is the Kronecker product of the diagonal
matrices of {lean}`ε` and of {lean}`ε'`. -/
theorem diagonal_pairSigns {A : Type*} [NonAssocRing A] [DecidableEq R] [DecidableEq C]
    (ε : R → ℤˣ) (ε' : C → ℤˣ) :
    diagonal (fun i ↦ ((pairSigns ε ε' i : ℤ) : A)) =
      diagonal (fun r ↦ ((ε r : ℤ) : A)) ⊗ₖ diagonal (fun c ↦ ((ε' c : ℤ) : A)) := by
  rw [diagonal_kronecker_diagonal]
  congr 1
  ext ⟨r, c⟩
  rw [pairSigns_apply, Units.val_mul, Int.cast_mul]

end TauCeti

namespace Matrix

open scoped Kronecker

/-- Kronecker product as a biadditive map. -/
def kroneckerAddMonoidHom {R m n : Type*}
    {m' n' : Type*} [NonUnitalNonAssocSemiring R] :
    Matrix m n R →+ Matrix m' n' R →+ Matrix (m × m') (n × n') R :=
  LinearMap.toAddMonoidHom'.comp
    (Matrix.kroneckerMapBilinear (LinearMap.mul ℕ R)).toAddMonoidHom

@[simp] theorem kroneckerAddMonoidHom_apply {R m n : Type*}
    {m' n' : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix m n R) (B : Matrix m' n' R) : kroneckerAddMonoidHom A B = A ⊗ₖ B := (rfl)

end Matrix
