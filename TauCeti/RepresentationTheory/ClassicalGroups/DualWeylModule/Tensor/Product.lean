/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-place tensor embeddings and tensor compounds for dual Weyl modules

Let $`\Phi` be a finite index type (of places), $`N, N', N'' : \Phi \to \mathbb{N}`, and
$`\mu : \Phi \to \operatorname{YoungDiagram}`. Taking the Kronecker product
{name}`Matrix.kroneckerPi` of the one-place tensor embeddings
{name}`TauCeti.DualWeylModule.tensorEmbedding` and tensor compounds
{name}`TauCeti.DualWeylModule.tensorCompound` yields the multi-place objects
{forward (full := TauCeti.DualWeylModule.prodTensorEmbedding)}`prodTensorEmbedding` and
{forward (full := TauCeti.DualWeylModule.prodTensorCompound)}`prodTensorCompound`.

This lifts the integral tensor model of
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Basic` to arbitrary
finite families of places: base change, integrality ($`\iota^H = \iota^T`), identity submatrix on
semistandard rows, vector injectivity, functoriality of
{forward (full := TauCeti.DualWeylModule.prodTensorCompound)}`prodTensorCompound` (identity,
multiplicativity, transpose, base change), and intertwining
$`\iota \cdot S(g) = \Lambda(g) \cdot \iota` with multi-place Schur matrices.

## Main definitions

* {forward}`TauCeti.DualWeylModule.prodEvalVector`: entrywise product of the one-place evaluation
  vectors $`\operatorname{evalVector}(\mu(\tau), h\mu(\tau), x(\tau))`.
* {forward}`TauCeti.DualWeylModule.prodTensorEmbedding`: Kronecker product of the one-place tensor
  embeddings $`\operatorname{tensorEmbedding}(R, N(\tau), \mu(\tau))`.
* {forward}`TauCeti.DualWeylModule.prodTensorCompound`: Kronecker product of the one-place tensor
  compounds $`\operatorname{tensorCompound}(\mu(\tau), g(\tau))`.

## Main results

* {forward}`TauCeti.DualWeylModule.prodTensorEmbedding_def`,
  {forward}`TauCeti.DualWeylModule.prodTensorEmbedding_apply`,
  {forward}`TauCeti.DualWeylModule.prodTensorEmbedding_map`,
  {forward}`TauCeti.DualWeylModule.conjTranspose_prodTensorEmbedding`: defining formula, entry
  formula, base change, and integrality ($`\iota^H = \iota^T`).
* {forward}`TauCeti.DualWeylModule.submatrix_prodTensorEmbedding_ofBoundedSSYT`,
  {forward}`TauCeti.DualWeylModule.leftInverse_comp_ofBoundedSSYT_prodTensorEmbedding_mulVec`, and
  {forward}`TauCeti.DualWeylModule.prodTensorEmbedding_mulVec_injective`: the semistandard rows of
  {forward (full := TauCeti.DualWeylModule.prodTensorEmbedding)}`prodTensorEmbedding` form the
  identity matrix, giving a canonical left inverse and injectivity of
  {forward (full := TauCeti.DualWeylModule.prodTensorEmbedding)}`prodTensorEmbedding` on vectors.
* {forward}`TauCeti.DualWeylModule.prodEvalVector_def`,
  {forward}`TauCeti.DualWeylModule.prodEvalVector_apply`,
  {forward}`TauCeti.DualWeylModule.prodEvalVector_map`,
  {forward}`TauCeti.DualWeylModule.prodEvalVector_one`, and
  {forward}`TauCeti.DualWeylModule.prodTensorEmbedding_mulVec_prodEvalVector_apply`: defining
  formula, entry formula, base change, value at the identity matrices (the coordinate vector of the
  highest weight tableaux), and action of
  {forward (full := TauCeti.DualWeylModule.prodTensorEmbedding)}`prodTensorEmbedding` on product
  evaluation vectors.
* {forward}`TauCeti.DualWeylModule.prodTensorCompound_def`,
  {forward}`TauCeti.DualWeylModule.prodTensorCompound_apply`,
  {forward}`TauCeti.DualWeylModule.prodTensorCompound_map`,
  {forward}`TauCeti.DualWeylModule.prodTensorCompound_one`,
  {forward}`TauCeti.DualWeylModule.prodTensorCompound_mul`,
  {forward}`TauCeti.DualWeylModule.transpose_prodTensorCompound`: defining formula, entry formula,
  base change, identity, multiplicativity, and transpose compatibility for
  {forward (full := TauCeti.DualWeylModule.prodTensorCompound)}`prodTensorCompound`.
* {forward}`TauCeti.DualWeylModule.prodTensorEmbedding_mul_kroneckerPi_schurMatrix`: intertwining
  $`\iota \cdot S(g) = \Lambda(g) \cdot \iota` for rectangular families $`g`.

## References

* K. Akin, D. A. Buchsbaum, and J. Weyman, _Schur functors and Schur complexes_, Adv. Math.
  *44* (1982), 207–278.

Adapted from the file TensorModel.lean (under src/Lib/GLn/SchurModule) (the source's filling matrix,
the source's minors matrix, the source's lemma on multiplying the filling matrix by a Schur matrix)
in [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' N'' : Φ → ℕ}

variable (R N) in
/-- The multi-place tensor embedding $`\iota`, defined as the Kronecker product of the one-place
tensor embeddings $`\operatorname{tensorEmbedding}(R, N(\tau), \mu(\tau))`. -/
noncomputable def prodTensorEmbedding (μ : Φ → YoungDiagram) :
    Matrix (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ)

/-- Defining formula for {name}`prodTensorEmbedding`. -/
theorem prodTensorEmbedding_def (μ : Φ → YoungDiagram) :
    prodTensorEmbedding R N μ = kroneckerPi fun τ ↦ tensorEmbedding R (N τ) (μ τ) :=
  (rfl)

/-- Entry formula for {name}`prodTensorEmbedding`. -/
@[simp]
theorem prodTensorEmbedding_apply (μ : Φ → YoungDiagram)
    (S : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) (U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodTensorEmbedding R N μ S U = ∏ τ : Φ, tensorEmbedding R (N τ) (μ τ) (S τ) (U τ) :=
  kroneckerPi_apply _ S U

/-- Base change of {name}`prodTensorEmbedding` along any ring homomorphism {lean}`φ : R →+* S`. -/
@[simp]
theorem prodTensorEmbedding_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram) :
    (prodTensorEmbedding R N μ).map φ = prodTensorEmbedding S N μ := by
  rw [prodTensorEmbedding, map_kroneckerPi]
  simp only [prodTensorEmbedding, tensorEmbedding_map]

/-- The entries of {name}`prodTensorEmbedding` are integers, so its conjugate transpose equals its
transpose over every commutative star ring. -/
@[simp]
theorem conjTranspose_prodTensorEmbedding [StarRing R] (μ : Φ → YoungDiagram) :
    (prodTensorEmbedding R N μ)ᴴ = (prodTensorEmbedding R N μ)ᵀ := by
  simp only [prodTensorEmbedding, conjTranspose_kroneckerPi, transpose_kroneckerPi,
    conjTranspose_tensorEmbedding]

/-- Restricting the rows of {name}`prodTensorEmbedding` to the semistandard tableaux gives the
identity matrix. -/
@[simp]
theorem submatrix_prodTensorEmbedding_ofBoundedSSYT (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    (prodTensorEmbedding R N μ).submatrix
        (fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
          fun τ ↦ ColumnStrictFilling.ofBoundedSSYT (T τ)) id = 1 := by
  ext T U
  have h (τ : Φ) : tensorEmbedding R (N τ) (μ τ) (ColumnStrictFilling.ofBoundedSSYT (T τ)) (U τ) =
      (1 : Matrix (BoundedSSYT (N τ) (μ τ)) (BoundedSSYT (N τ) (μ τ)) R) (T τ) (U τ) :=
    congrFun (congrFun (submatrix_tensorEmbedding_ofBoundedSSYT (R := R) (N := N τ) (μ := μ τ))
      (T τ)) (U τ)
  simp only [submatrix_apply, id_eq, prodTensorEmbedding_apply, h, Matrix.one_apply,
    Finset.prod_boole, Finset.mem_univ, forall_const, ← funext_iff]

/-- Restricting $`\operatorname{prodTensorEmbedding}(R, N, \mu) \cdot u` to the semistandard rows
recovers $`u`. -/
theorem leftInverse_comp_ofBoundedSSYT_prodTensorEmbedding_mulVec [DecidableEq Φ]
    (μ : Φ → YoungDiagram) :
    Function.LeftInverse
      (fun v : (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) → R ↦
        v ∘ fun (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) τ ↦
          ColumnStrictFilling.ofBoundedSSYT (T τ))
      (prodTensorEmbedding R N μ).mulVec := by
  classical
  intro u
  have h₁ := submatrix_mulVec_equiv (prodTensorEmbedding R N μ) u
    (fun (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) τ ↦
      ColumnStrictFilling.ofBoundedSSYT (T τ)) (Equiv.refl _)
  simp only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id,
    submatrix_prodTensorEmbedding_ofBoundedSSYT, one_mulVec] at h₁
  exact h₁.symm

/-- The multi-place tensor embedding is injective on vectors. -/
theorem prodTensorEmbedding_mulVec_injective [DecidableEq Φ] (μ : Φ → YoungDiagram) :
    Function.Injective (prodTensorEmbedding R N μ).mulVec :=
  (leftInverse_comp_ofBoundedSSYT_prodTensorEmbedding_mulVec μ).injective

/-- The *product evaluation vector* of a family of matrices {lean}`x` with
$`n(\tau) \ge \operatorname{colLen}(\mu(\tau), 0)` columns: the entrywise product over $`\tau` of
the one-place evaluation vectors $`\operatorname{evalVector}(\mu(\tau), h\mu(\tau), x(\tau))`. -/
noncomputable def prodEvalVector {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) → R :=
  fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ)

/-- Defining formula for {name}`prodEvalVector`. -/
theorem prodEvalVector_def {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodEvalVector μ hμ x = fun T ↦ ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ) :=
  (rfl)

/-- Entry formula for {name}`prodEvalVector`. -/
@[simp]
theorem prodEvalVector_apply {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R)
    (T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodEvalVector μ hμ x T = ∏ τ : Φ, evalVector (μ τ) (hμ τ) (x τ) (T τ) :=
  (rfl)

/-- *Base change of product evaluation vectors.* The product evaluation vector of the image of
{lean}`x` under a homomorphism of commutative rings {lean}`φ : R →+* S` is the image of the product
evaluation vector of {lean}`x`. -/
@[simp]
theorem prodEvalVector_map {S : Type*} [CommRing S] {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (φ : R →+* S)
    (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodEvalVector μ hμ (fun τ ↦ (x τ).map φ) = φ ∘ prodEvalVector μ hμ x := by
  funext T
  simp only [Function.comp_apply, prodEvalVector_apply, evalVector_map, map_prod]

/-- The product evaluation vector of the family of identity matrices is the coordinate vector of
the family of highest weight tableaux. -/
@[simp]
theorem prodEvalVector_one (μ : Φ → YoungDiagram) [DecidableEq (∀ τ, BoundedSSYT (N τ) (μ τ))]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    prodEvalVector μ hμ (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) =
      Pi.single (fun τ ↦ BoundedSSYT.highestWeight (μ τ) (hμ τ)) 1 := by
  classical
  funext T
  simp only [prodEvalVector_apply, evalVector_one_eq_single_highestWeight, Pi.single_apply,
    Finset.prod_boole, Finset.mem_univ, forall_const, ← funext_iff]

/-- Action of {name}`prodTensorEmbedding` on a product evaluation vector: the {lean}`S`-entry is the
product over $`\tau` of the evaluated bideterminants of {lean}`fun τ => (S τ).filling` at $`x \tau`,
whenever each $`\mu \tau` has at most $`n \tau` rows. -/
theorem prodTensorEmbedding_mulVec_prodEvalVector_apply [DecidableEq Φ] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R)
    (S : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) :
    (prodTensorEmbedding R N μ *ᵥ prodEvalVector μ hμ x) S =
      ∏ τ : Φ, MvPolynomial.eval (fun p ↦ x τ p.1 p.2)
        (bideterminant R (μ τ) (hμ τ) (S τ).filling) := by
  rw [prodTensorEmbedding_def, prodEvalVector_def, kroneckerPi_mulVec_prod]
  exact Finset.prod_congr rfl fun τ _ ↦ tensorEmbedding_mulVec_evalVector_apply (hμ τ) (x τ) (S τ)

/-- The multi-place tensor compound $`\Lambda(g)`, defined as the Kronecker product of the one-place
tensor compounds $`\operatorname{tensorCompound}(\mu(\tau), g(\tau))`. -/
noncomputable def prodTensorCompound (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    Matrix (∀ τ : Φ, ColumnStrictFilling (N' τ) (μ τ))
      (∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ tensorCompound (μ τ) (g τ)

/-- Defining formula for {name}`prodTensorCompound`. -/
theorem prodTensorCompound_def (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorCompound μ g = kroneckerPi fun τ ↦ tensorCompound (μ τ) (g τ) :=
  (rfl)

/-- Entry formula for {name}`prodTensorCompound`. -/
@[simp]
theorem prodTensorCompound_apply (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (S : ∀ τ : Φ, ColumnStrictFilling (N' τ) (μ τ))
    (T : ∀ τ : Φ, ColumnStrictFilling (N τ) (μ τ)) :
    prodTensorCompound μ g S T = ∏ τ : Φ, tensorCompound (μ τ) (g τ) (S τ) (T τ) :=
  kroneckerPi_apply _ S T

/-- Base change of {name}`prodTensorCompound` along any ring homomorphism {lean}`φ : R →+* S`. -/
@[simp]
theorem prodTensorCompound_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorCompound μ (fun τ ↦ (g τ).map φ) = (prodTensorCompound μ g).map φ := by
  simp only [prodTensorCompound, tensorCompound_map, map_kroneckerPi]

/-- The multi-place tensor compound of the identity family is the identity matrix. -/
@[simp]
theorem prodTensorCompound_one (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (ColumnStrictFilling (N τ) (μ τ))] :
    prodTensorCompound μ (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) = 1 := by
  classical
  simp only [prodTensorCompound, tensorCompound_one, kroneckerPi_one]

/-- Multiplicativity of {name}`prodTensorCompound` on rectangular families. -/
@[simp]
theorem prodTensorCompound_mul [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N'' τ)) (Fin (N' τ)) R)
    (h : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorCompound μ (fun τ ↦ g τ * h τ) = prodTensorCompound μ g * prodTensorCompound μ h := by
  simp only [prodTensorCompound, tensorCompound_mul, kroneckerPi_mul]

/-- Transpose compatibility for {name}`prodTensorCompound`. -/
@[simp]
theorem transpose_prodTensorCompound (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodTensorCompound μ g)ᵀ = prodTensorCompound μ (fun τ ↦ (g τ)ᵀ) := by
  simp only [prodTensorCompound, transpose_kroneckerPi, tensorCompound_transpose]

/-- *Intertwining of {name}`prodTensorEmbedding` with multi-place Schur matrices*:
$`\iota \cdot S(g) = \Lambda(g) \cdot \iota` for every family of rectangular matrices {lean}`g`. -/
theorem prodTensorEmbedding_mul_kroneckerPi_schurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodTensorEmbedding R N' μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) =
      prodTensorCompound μ g * prodTensorEmbedding R N μ := by
  simp only [prodTensorEmbedding, prodTensorCompound, ← kroneckerPi_mul,
    tensorEmbedding_mul_schurMatrix]

end DualWeylModule

end TauCeti
