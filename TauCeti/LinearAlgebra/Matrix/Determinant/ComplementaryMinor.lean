/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Jacobi's complementary-minor identity

Let $`A` and $`B` be mutually inverse square matrices, $`A \cdot B = 1`. Jacobi's theorem says that
a minor of $`A` is, up to sign and the factor $`\det A`, the _complementary_ minor of $`B`: the one
on the rows and the columns that the minor of $`A` leaves out, with the roles of rows and columns
exchanged.

The index bookkeeping is carried here by a splitting of the index type as a sum $`m \oplus p`
together with two permutations $`\sigma` and $`\tau`: the minor of $`A` sits on the rows $`\tau (p)`
and the columns $`\sigma (p)`, and its complementary minor of $`B` on the rows $`\sigma (m)` and the
columns $`\tau (m)`. The sign of the identity is then exactly the product of the signs of the two
permutations, with no further combinatorial factor, and no pair of index subsets has to be ordered.
Choosing the permutations to enumerate a subset and its complement in increasing order recovers the
classical statement for index sets.

## Why this file

Tau Ceti already has the $`h`--$`e` duality
{name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary")}`TauCeti.hsymmToeplitz_mul_esymmToeplitz`,
saying that the Toeplitz matrices of the complete homogeneous and the signed elementary symmetric
polynomials are inverse to one another. Jacobi's identity is what turns that duality into the dual
(transpose) Jacobi--Trudi formula, by matching a minor of one Toeplitz matrix with the complementary
minor of the other;
{name (scope := "TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.ToeplitzMinor")}`TauCeti.det_submatrix_hsymmToeplitz`
in {module -checked}`TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.ToeplitzMinor` is that
match.

The identity is independent of
{name (scope := "TauCeti.LinearAlgebra.Matrix.Determinant.SumElim")}`TauCeti.Matrix.det_sumElim_eq_det_mul`
in {module -checked}`TauCeti.LinearAlgebra.Matrix.Determinant.SumElim`, which compares the
determinant of a fixed family of rows followed by a varying one with a determinant of pairings; that
statement is about the Plücker coordinates of a subspace and of its orthogonal complement, and has
no inverse pair of matrices in it.

## Main results

* {forward}`Matrix.det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl`: *Jacobi's
  complementary-minor identity*, for an index type presented as a sum.
* {forward}`Matrix.GeneralLinearGroup.det_toBlocks₁₁`: the case of trivial permutations for an
  invertible matrix, $`\det g_{11} = \det (g^{-1})_{22} \cdot \det g`.
* {forward}`Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl`: the same
  identity for an arbitrary index type, split by a chosen equivalence with a sum.
* {forward}`Matrix.det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one`: the
  form the identity takes for a pair of inverse matrices of determinant one.
* {forward}`Matrix.det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv`:
  the form it takes for a matrix and its nonsingular inverse.
* {forward}`Matrix.sum_sign_mul_prod_eq_det_mul_det_submatrix_nonsing_inv`: the form it takes for a
  restricted Leibniz sum, the part of the Leibniz expansion of $`\det A` made of the permutations
  sending prescribed rows to prescribed columns.

## Restricted Leibniz sums

Fix rows $`f(i)` and columns $`h(i)` of a square matrix $`A`, indexed by a finite type $`k`, with
the rows distinct. The permutations $`\pi` with $`\pi(f(i)) = h(i)` for every $`i` contribute to the
Leibniz expansion of $`\det A` the terms $`\operatorname{sign}(\pi) \cdot \prod_x A(x, \pi(x))`;
dropping from each of them the prescribed factors $`A(f(i), h(i))` leaves the restricted Leibniz sum
$`\sum_{\pi(f(i)) = h(i)} \operatorname{sign}(\pi) \cdot \prod_{x \notin f(k)} A(x, \pi(x))`. Up to
the sign of one such permutation it is the complementary minor of $`A` on the rows and columns
outside $`f(k)` and $`h(k)`, so by Jacobi's identity it is $`\det A` times the minor of $`A^{-1}` on
the rows $`h(i)` and the columns $`f(j)`. This is the form in which determinantal correlations of
perfect matchings are read off an inverse Kasteleyn matrix. It is proved directly: the restricted
Leibniz sum is the determinant of $`A` with each row $`f(i)` replaced by the standard basis row at
$`h(i)`, a perturbation of $`A` of rank at most $`\operatorname{card} k`, and the generalized matrix
determinant lemma {name}`Matrix.det_add_mul` evaluates it. The determinant of the minor of $`A^{-1}`
vanishes when two of the columns $`h(i)` coincide, as does the restricted Leibniz sum, so the
columns need not be distinct.

## References

* C. G. J. Jacobi, _De formatione et proprietatibus determinantium_, Journal fuer die reine und
  angewandte Mathematik 22 (1841), 285-318.
* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 2, Example 3, and Section 3, formula (3.5), where the identity is applied to the
  Toeplitz matrices of $`h` and $`e`.
-/

public section

open Equiv

namespace Matrix

variable {m p n R : Type*} [CommRing R] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- *Jacobi's complementary-minor identity.* For mutually inverse matrices {lean}`A` and {lean}`B`
indexed by $`m \oplus p`, and permutations {lean}`σ`, {lean}`τ` of that index type, the minor of
{lean}`A` on the rows $`\tau (p)` and the columns $`\sigma (p)` is {lean}`det A` times the
complementary minor of {lean}`B`, the one on the rows $`\sigma (m)` and the columns $`\tau (m)`,
signed by {lean}`σ` and {lean}`τ`.

For {lean}`p` empty both sides read {lean}`det A * det B = 1`, and for {lean}`m` empty they read
{lean}`det A = det A`; the content is in between. -/
theorem det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl
    (A B : Matrix (m ⊕ p) (m ⊕ p) R) (hAB : A * B = 1) (σ τ : Perm (m ⊕ p)) :
    (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)).det := by
  -- Everything comes from one auxiliary matrix `Q`. In the columns that `τ` takes from `m` it
  -- repeats the corresponding columns of `B`; in the columns that `τ` takes from `p` it carries
  -- the standard basis vector at the matching `σ`-image. Read through `σ` and `τ`, the matrix `Q`
  -- is block triangular with an identity block, so its determinant is the minor of `B` on the
  -- rows `σ (m)` and the columns `τ (m)`, up to the two signs. Multiplying by `A` collapses the
  -- first group of columns, because `A * B = 1` there, and turns the second group into columns
  -- of `A`: read through `τ` on both sides, `A * Q` is block triangular the other way round, with
  -- determinant the complementary minor of `A` on the rows `τ (p)` and the columns `σ (p)`.
  -- Comparing the two evaluations of `det (A * Q) = det A * det Q` is the identity.
  classical
  set Q : Matrix (m ⊕ p) (m ⊕ p) R := of fun x y =>
    Sum.elim (fun _ : m => B x y) (fun i : p => if x = σ (Sum.inr i) then 1 else 0) (τ.symm y)
    with hQ
  -- Read through `σ` and `τ`, the matrix `Q` is block lower triangular.
  have hQblocks : Q.submatrix σ τ =
      fromBlocks (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)) 0
        (B.submatrix (⇑σ ∘ Sum.inr) (⇑τ ∘ Sum.inl)) 1 := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> simp [hQ, Matrix.one_apply]
  have hdetQ : Q.det = ((Perm.sign τ : ℤ) : R) *
      (((Perm.sign σ : ℤ) : R) * (B.submatrix (⇑σ ∘ Sum.inl) (⇑τ ∘ Sum.inl)).det) := by
    have hback : Q = ((Q.submatrix σ τ).submatrix ⇑σ.symm id).submatrix id ⇑τ.symm := by
      simp [submatrix_submatrix]
    rw [hback, det_permute', det_permute, hQblocks,
      det_fromBlocks_zero₁₂, det_one, mul_one, Perm.sign_symm, Perm.sign_symm]
  -- Multiplying by `A` collapses the columns carrying `B` and exposes columns of `A`.
  have hcol₁ : ∀ (x : m ⊕ p) (j : m),
      (A * Q) x (τ (Sum.inl j)) = if x = τ (Sum.inl j) then 1 else 0 := by
    intro x j
    have hcolQ : ∀ z : m ⊕ p, Q z (τ (Sum.inl j)) = B z (τ (Sum.inl j)) := by
      intro z; simp [hQ]
    simp only [Matrix.mul_apply, hcolQ]
    rw [← Matrix.mul_apply, hAB, Matrix.one_apply]
  have hcol₂ : ∀ (x : m ⊕ p) (i : p), (A * Q) x (τ (Sum.inr i)) = A x (σ (Sum.inr i)) := by
    intro x i
    have hcolQ : ∀ z : m ⊕ p, Q z (τ (Sum.inr i)) = if z = σ (Sum.inr i) then 1 else 0 := by
      intro z; simp [hQ]
    simp [Matrix.mul_apply, hcolQ]
  have hAQblocks : (A * Q).submatrix τ τ =
      fromBlocks 1 (A.submatrix (⇑τ ∘ Sum.inl) (⇑σ ∘ Sum.inr)) 0
        (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v <;> simp [hcol₁, hcol₂, Matrix.one_apply]
  have hdetA : (A.submatrix (⇑τ ∘ Sum.inr) (⇑σ ∘ Sum.inr)).det = A.det * Q.det := by
    have hdet := congrArg det hAQblocks
    rw [det_submatrix_equiv_self, det_mul, det_fromBlocks_zero₂₁,
      det_one, one_mul] at hdet
    exact hdet.symm
  -- The two evaluations of `det (A * Q)` meet.
  rw [hdetA, hdetQ]
  ring

/-- *Complementary minors of an invertible matrix.* The upper left block of {lean}`g` has
determinant $`\det g` times the determinant of the lower right block of $`g^{-1}`: the case of
trivial permutations of {name}`Matrix.det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl`. -/
theorem GeneralLinearGroup.det_toBlocks₁₁ (g : GL (m ⊕ p) R) :
    g.val.toBlocks₁₁.det = g⁻¹.val.toBlocks₂₂.det * g.val.det := by
  have h := det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl _ _ (Units.inv_mul g) 1 1
  simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, Function.id_comp, Units.val_one,
    Int.cast_one, one_mul] at h
  rw [toBlocks₁₁_eq_submatrix, toBlocks₂₂_eq_submatrix, h, mul_right_comm, ← det_mul,
    Units.inv_mul, det_one, one_mul]

/-- *Jacobi's complementary-minor identity* for an arbitrary index type {lean}`n`, split into two
groups of indices by an equivalence $`e : m \oplus p \simeq n`. -/
theorem det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (hAB : A * B = 1) (e : m ⊕ p ≃ n)
    (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (B.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det := by
  have hAB' : A.submatrix e e * B.submatrix e e = 1 := by
    rw [submatrix_mul_equiv A B _ e _, hAB, submatrix_one_equiv]
  have key := det_submatrix_inr_eq_sign_mul_det_mul_det_submatrix_inl (A.submatrix e e)
    (B.submatrix e e) hAB' (e.symm.permCongr σ) (e.symm.permCongr τ)
  simpa [submatrix_submatrix, Function.comp_def, Equiv.permCongr_apply] using key

/-- Jacobi's complementary-minor identity for a pair of inverse matrices of determinant one: a minor
of {lean}`A` and the complementary minor of {lean}`B` agree up to the signs of the two permutations.
-/
theorem det_submatrix_comp_inr_eq_sign_mul_det_submatrix_comp_inl_of_det_eq_one
    [Fintype n] [DecidableEq n] (A B : Matrix n n R) (hAB : A * B = 1) (hA : A.det = 1)
    (e : m ⊕ p ≃ n) (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) *
        (B.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det := by
  rw [det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl A B hAB e σ τ, hA, mul_one]

/-- Jacobi's complementary-minor identity written with the nonsingular inverse: for a matrix with
invertible determinant, a minor of the matrix is read off the complementary minor of its
inverse. -/
theorem det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv
    [Fintype n] [DecidableEq n] (A : Matrix n n R) (hA : IsUnit A.det) (e : m ⊕ p ≃ n)
    (σ τ : Perm n) :
    (A.submatrix (⇑τ ∘ ⇑e ∘ Sum.inr) (⇑σ ∘ ⇑e ∘ Sum.inr)).det =
      ((Perm.sign σ : ℤ) : R) * ((Perm.sign τ : ℤ) : R) * A.det *
        (A⁻¹.submatrix (⇑σ ∘ ⇑e ∘ Sum.inl) (⇑τ ∘ ⇑e ∘ Sum.inl)).det :=
  det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl A A⁻¹
    (mul_nonsing_inv A hA) e σ τ

/-- *Jacobi's identity for restricted Leibniz sums.* Let {lean}`A` be a square matrix with
invertible determinant, {lean}`f` a family of distinct rows and {lean}`h` a family of columns,
indexed by the same finite type. The sum, over the permutations $`\pi` sending every row $`f(i)` to
the column $`h(i)`, of $`\operatorname{sign}(\pi)` times the product of the entries $`A(x, \pi(x))`
at the rows $`x` outside the family {lean}`f`, is {lean}`det A` times the determinant of the minor
of $`A^{-1}` with rows $`h(i)` and columns $`f(j)`. -/
theorem sum_sign_mul_prod_eq_det_mul_det_submatrix_nonsing_inv [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (hA : IsUnit A.det) {k : Type*} [Fintype k] [DecidableEq k] (f h : k → n)
    (hf : Function.Injective f) :
    ∑ π : Perm n with ∀ i, π (f i) = h i,
        (Perm.sign π : R) * ∏ x ∈ (Finset.univ.image f)ᶜ, A x (π x) =
      A.det * (A⁻¹.submatrix h f).det := by
  -- `A + U * V` is `A` with each row `f i` replaced by the standard basis row at `h i`.
  set U : Matrix n k R := (1 : Matrix n n R).submatrix id f with hU
  set V : Matrix k n R := (1 : Matrix n n R).submatrix h id - A.submatrix f id with hV
  have hVU : 1 + V * A⁻¹ * U = A⁻¹.submatrix h f := by
    have h₁ : (1 : Matrix n n R).submatrix h id * A⁻¹ = A⁻¹.submatrix h id :=
      one_submatrix_mul h (Equiv.refl n) A⁻¹
    have h₂ : A.submatrix f id * A⁻¹ = (1 : Matrix n n R).submatrix f id := by
      rw [← submatrix_id_id A⁻¹, ← submatrix_mul _ _ f id id Function.bijective_id,
        mul_nonsing_inv _ hA]
    have h₃ (B : Matrix k n R) : B * U = B.submatrix id f :=
      mul_submatrix_one (Equiv.refl n) f B
    rw [hV, Matrix.sub_mul, h₁, h₂, h₃]
    ext i j
    simp [Matrix.one_apply, hf.eq_iff]
  have hrow (i : k) : (A + U * V) (f i) = Pi.single (h i) 1 := by
    ext y
    simp [hU, hV, Matrix.mul_apply, Matrix.one_apply, hf.eq_iff, Pi.single_apply, eq_comm]
  have hrow' (x : n) (hx : x ∉ Finset.univ.image f) : (A + U * V) x = A x := by
    have hx' : ∀ i, x ≠ f i := fun i hi => hx (by simp [hi])
    ext y
    simp [hU, hV, Matrix.mul_apply, hx']
  -- In the Leibniz expansion of `det (A + U * V)`, the rows `f i` select the permutations with
  -- `π (f i) = h i`, and the other rows contribute their entries of `A`.
  rw [← hVU, ← det_add_mul U V hA, ← det_transpose, det_apply', Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.prod_mul_prod_compl (Finset.univ.image f), Finset.prod_image hf.injOn]
  simp only [transpose_apply, hrow, Pi.single_apply]
  rw [Finset.prod_congr rfl fun x hx => congrFun (hrow' x (Finset.mem_compl.1 hx)) (π x),
    Finset.prod_boole]
  split_ifs <;> simp_all

end Matrix
