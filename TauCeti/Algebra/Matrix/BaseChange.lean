/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `matrixEquivTensor` is the whole content of `TauCeti.Algebra.matrixBaseChangeAlgEquiv` below,
-- whose statement also needs `Matrix`, the `⊗[R]` notation and the `S`-algebra structure on
-- `S ⊗[R] Matrix n n R`; this Mathlib file supplies all of them.
public import Mathlib.RingTheory.MatrixAlgebra
-- `TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv` is one of the four steps of
-- `TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`, and a compiled definition may not refer to a
-- privately imported one, hence the public import. It re-exports
-- `Mathlib.RingTheory.TensorProduct.Maps`, hence `Algebra.TensorProduct.congr`, used in the same
-- body, which is why that is not imported again here.
public import TauCeti.Algebra.TensorProduct.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Finrank
-- `AlgHom.fromBlocks`, the block-diagonal representation, appears in the statement of
-- `TauCeti.Algebra.matrixBaseChangeAlgEquiv_map_fromBlocks`.
public import TauCeti.Data.Matrix.Block
-- `Matrix.BlockTriangular` appears in the statement of
-- `TauCeti.Algebra.blockTriangular_matrixBaseChangeAlgEquiv_map`.
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of a matrix algebra

Extending scalars along an algebra map $`R \to S` of commutative semirings turns matrices over $`R`
into matrices over $`S`, entrywise: {forward}`TauCeti.Algebra.matrixBaseChangeAlgEquiv` is the
$`S`-algebra isomorphism
$`S \otimes_R \operatorname{Matrix}(n, n, R) \simeq_{S\text{-alg}} \operatorname{Matrix}(n, n, S)`.

Mathlib's {name}`matrixEquivTensor` is this isomorphism read as an $`R`-algebra isomorphism; the
content here is that it is $`S`-linear, which is the form base change is used in. Mathlib's
Kronecker version {name}`Matrix.kroneckerTMulAlgEquiv` is the two-sided statement and does not
specialize to this one without reindexing.

Both directions are characterized on generators by the {tactic}`simp` lemmas
{forward}`TauCeti.Algebra.matrixBaseChangeAlgEquiv_tmul` and
{forward}`TauCeti.Algebra.matrixBaseChangeAlgEquiv_symm_single`, so the definition need never be
unfolded. The isomorphism is natural in $`S`: an $`R`-algebra map $`S \to S'` acts on the matrices
entrywise ({forward}`TauCeti.Algebra.matrixBaseChangeAlgEquiv_rTensor`). Base change of the
block-diagonal representation {name}`AlgHom.fromBlocks` of $`\rho_1` and $`\rho_2` is block
diagonal with the base changes of $`\rho_1` and $`\rho_2` as blocks
({forward}`TauCeti.Algebra.matrixBaseChangeAlgEquiv_map_fromBlocks`), and base change of a
representation with block-triangular image is block triangular
({forward}`TauCeti.Algebra.blockTriangular_matrixBaseChangeAlgEquiv_map`).

The same statement with an arbitrary, possibly noncommutative, coefficient algebra $`A` in place of
$`R` is {forward}`TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`: an $`S`-algebra isomorphism from
$`S \otimes_R \operatorname{Matrix}(n, n, A)` to $`\operatorname{Matrix}(n, n, S \otimes_R A)`. It
is _not_ a generalization of the first equivalence, whose target {forward_lean}`Matrix n n S` is
$`\operatorname{Matrix}(n, n, S \otimes_R R)` only up to {name}`Algebra.TensorProduct.rid`; and it
is the first equivalence, applied to the scalar matrices, that makes the second one go through.

The dimension calculation {forward}`TauCeti.Algebra.finrank_eq_sq_of_algEquiv_matrix` recovers the
square dimension of a $`K`-algebra from a matrix presentation after scalar extension. The extension
algebra may be any nontrivial commutative $`K`-algebra; it need not be a field.
-/

public section

namespace TauCeti

open scoped TensorProduct

namespace Algebra

variable (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
  (n : Type*) [Fintype n] [DecidableEq n]

/-- *Extending scalars turns matrices over {lean}`R` into matrices over {lean}`S`*:
{lean}`S ⊗[R] Matrix n n R ≃ₐ[S] Matrix n n S`, entrywise.

Mathlib's {name}`matrixEquivTensor` is this isomorphism read as an {lean}`R`-algebra isomorphism;
the content here is that it is {lean}`S`-linear. -/
def matrixBaseChangeAlgEquiv : S ⊗[R] Matrix n n R ≃ₐ[S] Matrix n n S :=
  AlgEquiv.ofCommutes (e := (matrixEquivTensor n R S).symm.toRingEquiv) fun s ↦ by
    simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
      Matrix.map_one]

@[simp]
theorem matrixBaseChangeAlgEquiv_tmul (s : S) (M : Matrix n n R) :
    matrixBaseChangeAlgEquiv R S n (s ⊗ₜ M) = s • M.map (algebraMap R S) := by
  simp [matrixBaseChangeAlgEquiv]

@[simp]
theorem matrixBaseChangeAlgEquiv_symm_single (i j : n) (x : S) :
    (matrixBaseChangeAlgEquiv R S n).symm (Matrix.single i j x) = x ⊗ₜ Matrix.single i j 1 := by
  simp [matrixBaseChangeAlgEquiv]

variable {R S n} in
/-- Extending scalars to matrices is natural in the commutative algebra: for an {lean}`R`-algebra
map $`\varphi : S \to S'`, applying {lean}`φ` to the scalar factor of {lean}`S ⊗[R] Matrix n n R`
applies it to the entries of the corresponding matrix over {lean}`S`. -/
@[simp]
theorem matrixBaseChangeAlgEquiv_rTensor {S' : Type*} [CommSemiring S'] [Algebra R S']
    (φ : S →ₐ[R] S') (x : S ⊗[R] Matrix n n R) :
    matrixBaseChangeAlgEquiv R S' n (φ.toLinearMap.rTensor _ x) =
      (matrixBaseChangeAlgEquiv R S n x).map φ := by
  induction x using TensorProduct.inductionOn with
  | tmul s M => ext i j; simp
  | add x y hx hy => simp [hx, hy, Matrix.map_add]

variable {R} in
/-- *Scalar extension commutes with block sums*: after extending scalars to {lean}`S`, the
block-diagonal representation {lean}`AlgHom.fromBlocks ρ₁ ρ₂` is block diagonal, with the scalar
extensions of {lean}`ρ₁` and {lean}`ρ₂` as its blocks. -/
@[simp]
theorem matrixBaseChangeAlgEquiv_map_fromBlocks {A : Type*} [Semiring A] [Algebra R A]
    {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂] [DecidableEq n₁] [DecidableEq n₂]
    (ρ₁ : A →ₐ[R] Matrix n₁ n₁ R) (ρ₂ : A →ₐ[R] Matrix n₂ n₂ R) (x : S ⊗[R] A) :
    matrixBaseChangeAlgEquiv R S (n₁ ⊕ n₂)
        (Algebra.TensorProduct.map (AlgHom.id R S) (ρ₁.fromBlocks ρ₂) x) =
      Matrix.fromBlocks
        (matrixBaseChangeAlgEquiv R S n₁ (Algebra.TensorProduct.map (AlgHom.id R S) ρ₁ x)) 0 0
        (matrixBaseChangeAlgEquiv R S n₂ (Algebra.TensorProduct.map (AlgHom.id R S) ρ₂ x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s r => simp [Matrix.fromBlocks_map, Matrix.fromBlocks_smul]
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.fromBlocks_add, add_zero]

variable {R S n} in
/-- *Scalar extension preserves block-triangular image*: if every matrix $`\rho a` is block
triangular for $`b : n \to \alpha`, then so is every matrix of the extension of {lean}`ρ` to
{lean}`S`. Upper triangular image is the case $`b = \operatorname{id}`. -/
theorem blockTriangular_matrixBaseChangeAlgEquiv_map {A : Type*} [Semiring A] [Algebra R A]
    {α : Type*} [LT α] {b : n → α} (ρ : A →ₐ[R] Matrix n n R) (hρ : ∀ a, (ρ a).BlockTriangular b)
    (x : S ⊗[R] A) :
    (matrixBaseChangeAlgEquiv R S n
      (Algebra.TensorProduct.map (AlgHom.id R S) ρ x)).BlockTriangular b := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    intro i j hij
    simp [hρ a hij]
  | add x y hx hy => simpa using hx.add hy

variable (A : Type*) [Semiring A] [Algebra R A]

/-- *Base change commutes with forming a matrix algebra*:
{lean}`S ⊗[R] Matrix n n A ≃ₐ[S] Matrix n n (S ⊗[R] A)`, entrywise, for an arbitrary and possibly
noncommutative coefficient algebra {lean}`A`.

The four steps are Mathlib's {name}`matrixEquivTensor`, splitting off the scalar matrices as
{lean}`Matrix n n A ≃ₐ[R] A ⊗[R] Matrix n n R`; the distributivity
{name}`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv` of base change over $`\otimes`;
{name}`TauCeti.Algebra.matrixBaseChangeAlgEquiv` on the scalar factor; and {name}`matrixEquivTensor`
again, backwards, over {lean}`S`. -/
def matrixCoeffBaseChangeAlgEquiv : S ⊗[R] Matrix n n A ≃ₐ[S] Matrix n n (S ⊗[R] A) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S)) (matrixEquivTensor n R A)).trans
    ((TensorProduct.baseChangeTensorAlgEquiv R S A (Matrix n n R)).trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S ⊗[R] A))
          (matrixBaseChangeAlgEquiv R S n)).trans
        (matrixEquivTensor n S (S ⊗[R] A)).symm))

@[simp]
theorem matrixCoeffBaseChangeAlgEquiv_tmul_apply (s : S) (M : Matrix n n A) (i j : n) :
    matrixCoeffBaseChangeAlgEquiv R S n A (s ⊗ₜ M) i j = s ⊗ₜ[R] M i j := by
  classical
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hM hN => simp [TensorProduct.tmul_add, hM, hN]
  | h_std_basis p q a =>
    simp [matrixCoeffBaseChangeAlgEquiv, Matrix.single_apply, apply_ite (s ⊗ₜ[R] ·)]

@[simp]
theorem matrixCoeffBaseChangeAlgEquiv_symm_single (i j : n) (s : S) (a : A) :
    (matrixCoeffBaseChangeAlgEquiv R S n A).symm (Matrix.single i j (s ⊗ₜ a)) =
      s ⊗ₜ Matrix.single i j a :=
  (matrixCoeffBaseChangeAlgEquiv R S n A).symm_apply_eq.mpr <| by
    ext p q
    simp [Matrix.single_apply, apply_ite (s ⊗ₜ[R] ·)]

/-- If scalar extension of a {lean}`K`-algebra to a nontrivial commutative {lean}`K`-algebra
{lean}`L` is an $`n \times n` matrix algebra over {lean}`L`, then its dimension over {lean}`K` is
$`n^2`.

Neither finite-dimensionality of {lean}`A` nor a field structure on {lean}`L` needs to be assumed.
-/
theorem finrank_eq_sq_of_algEquiv_matrix (K : Type*) [Field K] (A : Type*) [Ring A]
    [Algebra K A] (L : Type*) [CommRing L] [Nontrivial L] [Algebra K L]
    {n : ℕ} (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin n) (Fin n) L) :
    Module.finrank K A = n ^ 2 := by
  rw [← Module.finrank_baseChange (R := L) (S := K) (M' := A), e.toLinearEquiv.finrank_eq]
  simp [Module.finrank_matrix, sq]

end Algebra

end TauCeti
