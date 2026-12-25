/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Slice
import scripts.DocRoles

set_option doc.verso true

/-!
# Kronecker product of a finite family of matrices

This file defines {forward}`Matrix.kroneckerPi`, the Kronecker product of a finite family of
matrices $`A : \forall s : S, \operatorname{Matrix}(a(s), b(s), R)`, with entries
$`(\beta, \alpha) \mapsto \prod_s A(s, \beta(s), \alpha(s))`, and records its compatibility with
matrix multiplication, action and pairings on pure coordinate tensors, the identity matrix,
entrywise homomorphisms, transpose, conjugate transpose, single-factor coordinate updates and
slicing, and the binary Kronecker product $`\otimes_k`.

## Main definitions

* {forward}`Matrix.kroneckerPi`: the Kronecker product of a finite family of matrices indexed by
  $`S`.

## Main results

* {forward}`Matrix.kroneckerPi_apply`: entry formula for {forward}`Matrix.kroneckerPi`.
* {forward}`Matrix.kroneckerPi_mul`: {forward (full := Matrix.kroneckerPi)}`kroneckerPi` preserves
  matrix multiplication.
* {forward}`Matrix.kroneckerPi_mulVec_prod`: {forward (full := Matrix.kroneckerPi)}`kroneckerPi`
  acts factorwise on pure coordinate tensors.
* {forward}`Matrix.prod_dotProduct_kroneckerPi_mulVec_prod`: the corresponding pairing factors.
* {forward}`Matrix.kroneckerPi_one`: {forward (full := Matrix.kroneckerPi)}`kroneckerPi` of identity
  matrices is the identity matrix.
* {forward}`Matrix.kroneckerPi_diagonal`: {forward (full := Matrix.kroneckerPi)}`kroneckerPi` of
  diagonal matrices is diagonal.
* {forward}`Matrix.trace_kroneckerPi`: the trace of
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi` is the product of the factor traces.
* {forward}`Matrix.kroneckerPi_smul`: scalar multiples pull out of
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi` as the product of the scalars.
* {forward}`Matrix.map_kroneckerPi`: entrywise monoid homomorphisms push inside
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi`.
* {forward}`Matrix.transpose_kroneckerPi`: transpose pushes inside
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi`.
* {forward}`Matrix.conjTranspose_kroneckerPi`: conjugate transpose pushes inside
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi`.
* {forward}`Matrix.conjTranspose_kroneckerPi_mul_mul` and
  {forward}`Matrix.star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul`: sesquilinear triple
  products and Hermitian-form preservation factor coordinatewise through
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi`.
* {forward}`Matrix.kroneckerPi_submatrix`: taking a submatrix of each factor commutes with
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi`.
* {forward}`Matrix.kroneckerPi_unique`: over a {name}`Unique` index type,
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi` of $`A` is the submatrix of
  $`A(\operatorname{default})` along {name}`Equiv.piUnique`.
* {forward}`Matrix.reindex_kroneckerPi`: reindexing
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi` along {name}`Equiv.piCongrRight` pushes inside
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi`.
* {forward}`Matrix.mul_kroneckerPi_update_one_apply`,
  {forward}`Matrix.kroneckerPi_update_one_mul_apply`,
  {forward}`Matrix.mul_kroneckerPi_update_one_eq_slice_mul_apply`,
  {forward}`Matrix.kroneckerPi_update_one_mul_eq_mul_slice_apply`,
  {forward}`Matrix.mul_kroneckerPi_update_one_eq_iff_slice`,
  {forward}`Matrix.exists_kroneckerPi_ne_zero`, and
  {forward}`Matrix.exists_eq_smul_kroneckerPi_of_slice`: right/left multiplication and intertwining
  by a single-factor {forward (full := Matrix.kroneckerPi)}`kroneckerPi` equal to $`1` away from
  $`s_0` act entrywise and slicewise along the $`s_0`-th coordinate, and over a commutative group
  with zero {forward_lean}`[CommGroupWithZero R]` a matrix whose coordinate slices are scalar
  multiples of factors $`B(s)` is a scalar multiple of
  {forward_lean (ns := Matrix)}`kroneckerPi B`.
* {forward}`Matrix.reindex_kroneckerPi_finTwo`: reindexing a two-factor
  {forward (full := Matrix.kroneckerPi)}`kroneckerPi` by {name}`piFinTwoEquiv` recovers the binary
  Kronecker product $`A(0) \otimes_k A(1)`.
* {forward}`Matrix.kroneckerPi_mulVec_comp_funUnique` and
  {forward}`Matrix.star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique`: over a
  {name}`Unique` index type, {forward (full := Matrix.kroneckerPi)}`kroneckerPi` of $`A` acts and
  pairs as the single factor $`A(\operatorname{default})`.
* {forward}`PiTensorProduct.toMatrix_map`: in the product bases, the matrix of a tensor product of
  linear maps is the {forward (full := Matrix.kroneckerPi)}`kroneckerPi` of their matrices.

## Provenance

{forward}`Matrix.kroneckerPi`, {forward}`Matrix.kroneckerPi_mul`, {forward}`Matrix.kroneckerPi_one`,
and {forward}`Matrix.map_kroneckerPi` are adapted from
{forward (full := Matrix.kroneckerPi)}`kroneckerPi`,
{forward (full := Matrix.kroneckerPi_mul)}`kroneckerPi_mul`,
{forward (full := Matrix.kroneckerPi_one)}`kroneckerPi_one`, and the source's entrywise-map lemma in
grh/src/Lib/General/Groups/BesselGroups.lean
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/Groups/BesselGroups.lean) of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from {forward_lean}`[CommRing R]` and {lean}`Type`-valued index families to
{forward_lean}`[CommMonoid R]` / {forward_lean}`[CommMonoidWithZero R]` /
{forward_lean}`[CommSemiring R]`, {name}`MonoidHomClass` on $`F`, $`R`, $`R'`, and
universe-polymorphic $`a, b, c : S \to \operatorname{Type}*`, and extended with
{forward (full := Matrix.kroneckerPi_apply)}`kroneckerPi_apply`,
{forward (full := Matrix.transpose_kroneckerPi)}`transpose_kroneckerPi`,
{forward (full := Matrix.conjTranspose_kroneckerPi)}`conjTranspose_kroneckerPi`,
{forward (full := Matrix.reindex_kroneckerPi)}`reindex_kroneckerPi`, and
{forward (full := Matrix.reindex_kroneckerPi_finTwo)}`reindex_kroneckerPi_finTwo`.
-/

public section

open scoped Kronecker Matrix

namespace Matrix

variable {S : Type*} [Fintype S] {a b c : S → Type*}

/-- The Kronecker product of a finite family of matrices $`A(s)`: the entry at $`(\beta, \alpha)` is
the product over $`s` of the entries of $`A(s)` at $`(\beta s, \alpha s)`. -/
def kroneckerPi {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R) :
    Matrix (∀ s : S, a s) (∀ s : S, b s) R :=
  Matrix.of fun β α ↦ ∏ s : S, A s (β s) (α s)

/-- Each entry $`(\beta, \alpha)` of {lean}`kroneckerPi A` is the product over $`s` of the
corresponding entries $`A(s, \beta(s), \alpha(s))` of the factor matrices. -/
@[simp]
theorem kroneckerPi_apply {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R)
    (β : ∀ s : S, a s) (α : ∀ s : S, b s) :
    kroneckerPi A β α = ∏ s : S, A s (β s) (α s) := by
  rw [kroneckerPi, Matrix.of_apply]

/-- The Kronecker product of a finite family of matrix products is the product of their Kronecker
products. -/
theorem kroneckerPi_mul {R : Type*} [CommSemiring R] [DecidableEq S]
    [∀ s : S, Fintype (b s)] (A : ∀ s : S, Matrix (a s) (b s) R)
    (B : ∀ s : S, Matrix (b s) (c s) R) :
    kroneckerPi (fun s : S ↦ A s * B s) = kroneckerPi A * kroneckerPi B := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- A Kronecker product acts on a pure tensor by acting in each coordinate factor. -/
theorem kroneckerPi_mulVec_prod {R : Type*} [CommSemiring R] [DecidableEq S] [∀ s, Fintype (b s)]
    (A : ∀ s, Matrix (a s) (b s) R) (v : ∀ s, b s → R) :
    kroneckerPi A *ᵥ (fun j ↦ ∏ s, v s (j s)) = fun j ↦ ∏ s, (A s *ᵥ v s) (j s) := by
  classical
  funext j
  simp only [mulVec, dotProduct, kroneckerPi_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The pairing of two pure tensors for a Kronecker product of matrices is the product of
    the factor pairings. -/
theorem prod_dotProduct_kroneckerPi_mulVec_prod {R : Type*} [CommSemiring R] [DecidableEq S]
    [∀ s, Fintype (a s)] [∀ s, Fintype (b s)] (A : ∀ s, Matrix (a s) (b s) R)
    (u : ∀ s, a s → R) (v : ∀ s, b s → R) :
    (fun j ↦ ∏ s, u s (j s)) ⬝ᵥ (kroneckerPi A *ᵥ (fun j ↦ ∏ s, v s (j s))) =
      ∏ s, u s ⬝ᵥ (A s *ᵥ v s) := by
  classical
  rw [kroneckerPi_mulVec_prod]
  simp only [dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The Kronecker product of identity matrices is the identity matrix. -/
@[simp]
theorem kroneckerPi_one {R : Type*} [CommMonoidWithZero R] [∀ s : S, DecidableEq (a s)] :
    kroneckerPi (fun s : S ↦ (1 : Matrix (a s) (a s) R)) = 1 := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ,
    forall_const, ← funext_iff]

/-- The Kronecker product of diagonal matrices is diagonal, with diagonal entries given by the
product of the factor diagonal entries. -/
@[simp]
theorem kroneckerPi_diagonal {R : Type*} [CommMonoidWithZero R] [∀ s : S, DecidableEq (a s)]
    (d : ∀ s : S, a s → R) :
    kroneckerPi (fun s : S ↦ Matrix.diagonal (d s)) =
      Matrix.diagonal fun v : ∀ s : S, a s ↦ ∏ s : S, d s (v s) := by
  ext β α
  by_cases h : β = α
  · subst h
    simp [kroneckerPi_apply]
  · obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp h
    rw [Matrix.diagonal_apply_ne _ h, kroneckerPi_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [Matrix.diagonal_apply_ne _ hs₀])

/-- The trace of a Kronecker product of square matrices is the product of the factor traces. -/
@[simp]
theorem trace_kroneckerPi {R : Type*} [CommSemiring R] [DecidableEq S] [∀ s : S, Fintype (a s)]
    (A : ∀ s : S, Matrix (a s) (a s) R) :
    Matrix.trace (kroneckerPi A) = ∏ s : S, Matrix.trace (A s) := by
  simp only [Matrix.trace, Matrix.diag, kroneckerPi_apply, Fintype.prod_sum]

/-- Scalar multiples pull out of {name}`kroneckerPi` as the product of the scalars. -/
@[simp]
theorem kroneckerPi_smul {M R : Type*} [CommMonoid M] [CommMonoid R] [MulAction M R]
    [IsScalarTower M R R] (c : S → M) (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi (fun s : S ↦ c s • A s) = (∏ s : S, c s) • kroneckerPi A := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.smul_apply, Finset.prod_smul]

/-- Entrywise monoid homomorphisms push inside {name}`kroneckerPi`. -/
@[simp]
theorem map_kroneckerPi {R R' F : Type*} [CommMonoid R] [CommMonoid R']
    [FunLike F R R'] [MonoidHomClass F R R'] (A : ∀ s : S, Matrix (a s) (b s) R) (φ : F) :
    (kroneckerPi A).map φ = kroneckerPi fun s : S ↦ (A s).map φ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.map_apply, map_prod]

/-- Transpose pushes inside {name}`kroneckerPi`. -/
@[simp]
theorem transpose_kroneckerPi {R : Type*} [CommMonoid R] (A : ∀ s : S, Matrix (a s) (b s) R) :
    (kroneckerPi A)ᵀ = kroneckerPi fun s : S ↦ (A s)ᵀ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.transpose_apply]

/-- Conjugate transpose pushes inside {name}`kroneckerPi`. -/
@[simp]
theorem conjTranspose_kroneckerPi {R : Type*} [CommMonoid R] [StarMul R]
    (A : ∀ s : S, Matrix (a s) (b s) R) :
    (kroneckerPi A)ᴴ = kroneckerPi fun s : S ↦ (A s)ᴴ := by
  ext β α
  simp only [kroneckerPi_apply, Matrix.conjTranspose_apply, star_prod]

/-- A sesquilinear triple product of Kronecker products is the Kronecker product of the factor
triple products. -/
theorem conjTranspose_kroneckerPi_mul_mul {R : Type*} [CommSemiring R] [StarRing R]
    [DecidableEq S] [∀ s : S, Fintype (a s)]
    (A : ∀ s : S, Matrix (a s) (b s) R) (G : ∀ s : S, Matrix (a s) (a s) R)
    (B : ∀ s : S, Matrix (a s) (c s) R) :
    (kroneckerPi A)ᴴ * kroneckerPi G * kroneckerPi B =
      kroneckerPi fun s : S ↦ (A s)ᴴ * G s * B s := by
  rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul]

/-- If each factor $`A(s)` intertwines the Hermitian forms $`G(s)` and $`G'(s)`, then
{lean}`kroneckerPi A` intertwines {lean}`kroneckerPi G` and {lean}`kroneckerPi G'`. -/
theorem star_dotProduct_kroneckerPi_mulVec_of_conjTranspose_mul_mul {R : Type*}
    [CommSemiring R] [StarRing R] [DecidableEq S]
    [∀ s : S, Fintype (a s)] [∀ s : S, Fintype (b s)]
    {A : ∀ s : S, Matrix (a s) (b s) R} {G : ∀ s : S, Matrix (a s) (a s) R}
    {G' : ∀ s : S, Matrix (b s) (b s) R} (h : ∀ s, (A s)ᴴ * G s * A s = G' s)
    (v w : (∀ s : S, b s) → R) :
    star (kroneckerPi A *ᵥ v) ⬝ᵥ (kroneckerPi G *ᵥ (kroneckerPi A *ᵥ w)) =
      star v ⬝ᵥ (kroneckerPi G' *ᵥ w) := by
  rw [← Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec, conjTranspose_kroneckerPi_mul_mul]
  simp only [h]

/-- Taking a submatrix of each factor commutes with {name}`kroneckerPi`. -/
theorem kroneckerPi_submatrix {R : Type*} [CommMonoid R] {a' b' : S → Type*}
    (e : ∀ s : S, a' s → a s) (f : ∀ s : S, b' s → b s) (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi (fun s : S ↦ (A s).submatrix (e s) (f s)) =
      (kroneckerPi A).submatrix (fun T s ↦ e s (T s)) (fun T s ↦ f s (T s)) := by
  ext α β
  simp [kroneckerPi_apply]

/-- Over a {name}`Unique` index type {lean}`S`, {lean}`kroneckerPi A` is the submatrix of
{lean}`A default` along {name}`Equiv.piUnique`. -/
theorem kroneckerPi_unique {R : Type*} [CommMonoid R] [Unique S]
    (A : ∀ s : S, Matrix (a s) (b s) R) :
    kroneckerPi A = (A default).submatrix (Equiv.piUnique a) (Equiv.piUnique b) := by
  ext α β
  simp [kroneckerPi_apply]

/-- Reindexing the rows and columns of {lean}`kroneckerPi A` along {name}`Equiv.piCongrRight` is the
Kronecker product of the reindexed factor matrices. -/
theorem reindex_kroneckerPi {R : Type*} [CommMonoid R] {a' b' : S → Type*}
    (eₐ : ∀ s : S, a s ≃ a' s) (e_b : ∀ s : S, b s ≃ b' s)
    (A : ∀ s : S, Matrix (a s) (b s) R) :
    Matrix.reindex (Equiv.piCongrRight eₐ) (Equiv.piCongrRight e_b) (kroneckerPi A) =
      kroneckerPi fun s : S ↦ Matrix.reindex (eₐ s) (e_b s) (A s) := by
  ext β α
  simp [kroneckerPi_apply]

/-- Right-multiplying {lean}`T` by a Kronecker product that is $`1` away from a single factor
{lean}`s₀` acts only along the {lean}`s₀`-th column coordinate. -/
theorem mul_kroneckerPi_update_one_apply {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {a b : S → Type*} [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (M : Matrix (b s₀) (b s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (T * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (b s) (b s) R)) s₀ M)) i j =
      ∑ k : b s₀, T i (Function.update j s₀ k) * M k (j s₀) := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (Function.update j s₀)))]
  · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ Function.update_injective j s₀ h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [kroneckerPi_apply]
    rw [Finset.prod_eq_single s₀]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  · intro x _ hx
    have hne : ∃ s, s ≠ s₀ ∧ x s ≠ j s := by
      by_contra hall
      push Not at hall
      refine hx (Finset.mem_image.mpr ⟨x s₀, Finset.mem_univ _, funext fun s ↦ ?_⟩)
      by_cases hs : s = s₀
      · subst hs; simp
      · simp [hs, (hall s hs).symm]
    obtain ⟨s, hs, hxs⟩ := hne
    rw [kroneckerPi_apply, Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs, hxs]), mul_zero]

/-- Left-multiplying {lean}`T` by a Kronecker product that is $`1` away from a single factor
{lean}`s₀` acts only along the {lean}`s₀`-th row coordinate. -/
theorem kroneckerPi_update_one_mul_apply {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {a b : S → Type*} [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (L : Matrix (a s₀) (a s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T) i j =
      ∑ k : a s₀, L (i s₀) k * T (Function.update i s₀ k) j := by
  have h := mul_kroneckerPi_update_one_apply Tᵀ s₀ Lᵀ j i
  have hkr : (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L))ᵀ =
      kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ Lᵀ) := by
    rw [transpose_kroneckerPi]
    congr 1
    funext s
    simp only [Function.apply_update (fun s (M : Matrix (a s) (a s) R) ↦ Mᵀ), Matrix.transpose_one]
  have hmul : (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T) i j =
      (Tᵀ * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ Lᵀ)) j i := by
    rw [← hkr, ← Matrix.transpose_mul, Matrix.transpose_apply]
  rw [hmul, h]
  simp [mul_comm]

/-- Right-multiplying {lean}`T` by a Kronecker product equal to $`1` away from {lean}`s₀` agrees at
$`(i, j)` with right-multiplying the {lean}`s₀`-slice of {lean}`T` through $`(i, j)` by {lean}`M`,
evaluated at {lean}`(i s₀, j s₀)`. -/
theorem mul_kroneckerPi_update_one_eq_slice_mul_apply {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] {a b : S → Type*} [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (M : Matrix (b s₀) (b s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (T * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (b s) (b s) R)) s₀ M)) i j =
      ((Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c)) * M)
        (i s₀) (j s₀) := by
  rw [mul_kroneckerPi_update_one_apply, Matrix.mul_apply]
  simp

/-- Left-multiplying {lean}`T` by a Kronecker product equal to $`1` away from {lean}`s₀` agrees at
$`(i, j)` with left-multiplying the {lean}`s₀`-slice of {lean}`T` through $`(i, j)` by {lean}`L`,
evaluated at {lean}`(i s₀, j s₀)`. -/
theorem kroneckerPi_update_one_mul_eq_mul_slice_apply {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] {a b : S → Type*} [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S) (L : Matrix (a s₀) (a s₀) R)
    (i : ∀ s, a s) (j : ∀ s, b s) :
    (kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T) i j =
      (L * (Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c)))
        (i s₀) (j s₀) := by
  rw [kroneckerPi_update_one_mul_apply, Matrix.mul_apply]
  simp

/-- Intertwining single-factor Kronecker products (equal to $`1` away from {lean}`s₀`) on the right
by {lean}`M` and on the left by {lean}`L` is equivalent to every {lean}`s₀`-slice of {lean}`T`
intertwining {lean}`M` and {lean}`L`. -/
theorem mul_kroneckerPi_update_one_eq_iff_slice {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] {a b : S → Type*} [∀ s, Fintype (a s)] [∀ s, DecidableEq (a s)]
    [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
    (T : Matrix (∀ s, a s) (∀ s, b s) R) (s₀ : S)
    (M : Matrix (b s₀) (b s₀) R) (L : Matrix (a s₀) (a s₀) R) :
    T * kroneckerPi (Function.update (fun s ↦ (1 : Matrix (b s) (b s) R)) s₀ M) =
      kroneckerPi (Function.update (fun s ↦ (1 : Matrix (a s) (a s) R)) s₀ L) * T ↔
    ∀ (i : ∀ s, a s) (j : ∀ s, b s),
      (Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c)) * M =
        L * Matrix.of fun r c ↦ T (Function.update i s₀ r) (Function.update j s₀ c) := by
  constructor
  · intro h i j
    ext r c
    have hrc := congrFun (congrFun h (Function.update i s₀ r)) (Function.update j s₀ c)
    rw [mul_kroneckerPi_update_one_eq_slice_mul_apply,
      kroneckerPi_update_one_mul_eq_mul_slice_apply] at hrc
    simpa [Function.update_idem, Function.update_self] using hrc
  · intro h
    ext i j
    rw [mul_kroneckerPi_update_one_eq_slice_mul_apply,
      kroneckerPi_update_one_mul_eq_mul_slice_apply]
    exact congrFun (congrFun (h i j) (i s₀)) (j s₀)

/-- If every factor matrix $`B(s)` is nonzero over a nontrivial commutative monoid with zero and no
zero divisors, then {lean}`kroneckerPi B` has a nonzero entry. -/
theorem exists_kroneckerPi_ne_zero {S R : Type*} [Fintype S] [CommMonoidWithZero R]
    [NoZeroDivisors R] [Nontrivial R] {a b : S → Type*}
    {B : ∀ s : S, Matrix (a s) (b s) R} (hB : ∀ s, B s ≠ 0) :
    ∃ i j, kroneckerPi B i j ≠ 0 := by
  have hne : ∀ s, ∃ r k, B s r k ≠ 0 := fun s ↦ by
    by_contra h
    push Not at h
    exact hB s (Matrix.ext fun r k ↦ h r k)
  choose r₀ k₀ hBk using hne
  exact ⟨r₀, k₀, by
    rw [kroneckerPi_apply]
    exact Finset.prod_ne_zero_iff.mpr fun s _ ↦ hBk s⟩

/-- *Slice criterion for scalar multiples of a Kronecker product.* Over a commutative group with
zero {lean}`[CommGroupWithZero R]`, if every $`s_0`-slice of
{lean}`T : Matrix (∀ s, a s) (∀ s, b s) R` is a scalar multiple of $`B s_0`, then
$`T = c \cdot \operatorname{kroneckerPi}(B)` for some $`c : R`. -/
theorem exists_eq_smul_kroneckerPi_of_slice {S R : Type*} [Fintype S] [DecidableEq S]
    [CommGroupWithZero R] {a b : S → Type*}
    (B : ∀ s : S, Matrix (a s) (b s) R) (T : Matrix (∀ s, a s) (∀ s, b s) R)
    (hslice : ∀ (s₀ : S) (i : ∀ s, a s) (j : ∀ s, b s), ∃ c : R,
      (Matrix.of fun r k ↦ T (Function.update i s₀ r) (Function.update j s₀ k)) = c • B s₀) :
    ∃ c : R, T = c • kroneckerPi B := by
  by_cases hB : ∀ s, B s ≠ 0
  · obtain ⟨r₀, k₀, hprod_ne⟩ := exists_kroneckerPi_ne_zero hB
    rw [kroneckerPi_apply] at hprod_ne
    refine ⟨T r₀ k₀ * (∏ s : S, B s (r₀ s) (k₀ s))⁻¹, Matrix.ext fun i j ↦ ?_⟩
    have huniv := piecewise_mul_prod_eq_of_slice_eq_smul B T Finset.univ
      (fun s _ ↦ hslice s) r₀ k₀ i j
    simp only [Finset.piecewise_univ] at huniv
    simp only [Matrix.smul_apply, kroneckerPi_apply, smul_eq_mul]
    calc
      T i j = (T i j * ∏ s, B s (r₀ s) (k₀ s)) * (∏ s, B s (r₀ s) (k₀ s))⁻¹ :=
        (mul_inv_cancel_right₀ hprod_ne _).symm
      _ = (T r₀ k₀ * ∏ s, B s (i s) (j s)) * (∏ s, B s (r₀ s) (k₀ s))⁻¹ := by rw [huniv]
      _ = T r₀ k₀ * (∏ s, B s (r₀ s) (k₀ s))⁻¹ * ∏ s, B s (i s) (j s) := by ac_rfl
  · push Not at hB
    obtain ⟨s₀, hs₀⟩ := hB
    refine ⟨0, Matrix.ext fun i j ↦ ?_⟩
    obtain ⟨c, hc⟩ := hslice s₀ i j
    have h0 := congrFun (congrFun hc (i s₀)) (j s₀)
    simpa [hs₀] using h0

/-- Reindexing a two-factor {name}`kroneckerPi` (indexed by {lean}`Fin 2`) along
{name}`piFinTwoEquiv` recovers the binary Kronecker product {lean}`A 0 ⊗ₖ A 1`. -/
theorem reindex_kroneckerPi_finTwo {R : Type*} [CommMonoid R] {a b : Fin 2 → Type*}
    (A : ∀ s : Fin 2, Matrix (a s) (b s) R) :
    Matrix.reindex (piFinTwoEquiv a) (piFinTwoEquiv b) (kroneckerPi A) = A 0 ⊗ₖ A 1 := by
  ext ⟨i₀, i₁⟩ ⟨j₀, j₁⟩
  simp [Fin.prod_univ_two]

/-- Over a {name}`Unique` index type {lean}`S`, {lean}`kroneckerPi A` acts via
{lean}`Equiv.funUnique S _` as the single factor matrix {lean}`A default`. -/
theorem kroneckerPi_mulVec_comp_funUnique {R α β : Type*} [CommSemiring R] [Unique S] [Fintype β]
    (A : S → Matrix α β R) (v : β → R) :
    kroneckerPi A *ᵥ (v ∘ Equiv.funUnique S β) = (A default *ᵥ v) ∘ Equiv.funUnique S α := by
  ext x
  exact Fintype.sum_equiv (Equiv.funUnique S β) _ _ fun y ↦ by simp [kroneckerPi_apply]

/-- Over a {name}`Unique` index type {lean}`S`, the Hermitian pairing of {lean}`kroneckerPi A` on
vectors pulled back along {lean}`Equiv.funUnique S _` equals the single-factor pairing of
{lean}`A default`. -/
theorem star_comp_funUnique_dotProduct_kroneckerPi_mulVec_comp_funUnique {R α β : Type*}
    [CommSemiring R] [Star R] [Unique S] [Fintype α] [Fintype β]
    (A : S → Matrix α β R) (u : α → R) (v : β → R) :
    star (u ∘ Equiv.funUnique S α) ⬝ᵥ (kroneckerPi A *ᵥ (v ∘ Equiv.funUnique S β)) =
      star u ⬝ᵥ (A default *ᵥ v) := by
  rw [kroneckerPi_mulVec_comp_funUnique]
  exact comp_equiv_dotProduct_comp_equiv (star u) (A default *ᵥ v) (Equiv.funUnique S α)

end Matrix

namespace PiTensorProduct

variable {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R] {a b : S → Type*}
  [∀ s, Finite (a s)] [∀ s, Fintype (b s)] [∀ s, DecidableEq (b s)]
  {M N : S → Type*} [∀ s, AddCommMonoid (M s)] [∀ s, Module R (M s)] [∀ s, AddCommMonoid (N s)]
  [∀ s, Module R (N s)]

/-- *The matrix of a tensor product of linear maps is the Kronecker product of their matrices.*
In the product bases {name}`Basis.piTensorProduct`, the matrix of {lean}`PiTensorProduct.map f` is
{name}`Matrix.kroneckerPi` of the matrices of the $`f(s)`. This is the family version of
{name (scope := "Mathlib.LinearAlgebra.TensorProduct.Matrix")}`TensorProduct.toMatrix_map`. -/
theorem toMatrix_map (bM : ∀ s, Module.Basis (b s) R (M s)) (bN : ∀ s, Module.Basis (a s) R (N s))
    (f : ∀ s, M s →ₗ[R] N s) :
    LinearMap.toMatrix (Basis.piTensorProduct bM) (Basis.piTensorProduct bN)
        (map f) =
      Matrix.kroneckerPi fun s ↦ LinearMap.toMatrix (bM s) (bN s) (f s) := by
  ext β α
  simp [LinearMap.toMatrix_apply]

end PiTensorProduct
