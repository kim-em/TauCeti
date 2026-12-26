/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Product
import Mathlib.Analysis.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Kronecker.TensorCoordinates
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Multi-place Gram matrices and Weyl kernels for dual Weyl modules

Let $`\Phi` be a finite index type (of places), $`N, N' : \Phi \to \mathbb{N}`, and
$`\mu : \Phi \to \operatorname{YoungDiagram}`. Taking the Kronecker product
{name}`Matrix.kroneckerPi` of the one-place Gram matrices {name}`TauCeti.DualWeylModule.gramMatrix`
yields the multi-place Gram matrix
{forward (full := TauCeti.DualWeylModule.prodGramMatrix)}`prodGramMatrix`, together with the
multi-place Weyl kernel {forward (full := TauCeti.DualWeylModule.prodWeylKernel)}`prodWeylKernel`.

This lifts the integral Gram matrix theory of
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic` to arbitrary finite
families of places: base change, the factorization $`G = \iota^T \cdot \iota` via
{forward_lean (ns := TauCeti.DualWeylModule)}`prodTensorEmbedding`, symmetry, positive definiteness
over ordered star rings, transpose adjointness $`G \cdot S(g) = S(g^T)^T \cdot G`, and the kernel
expansion $`K(x, y) = \operatorname{ev}_x \cdot (G \cdot \operatorname{ev}_y)`.

## Main definitions

* {forward}`TauCeti.DualWeylModule.prodGramMatrix`: Kronecker product of the one-place Gram matrices
  $`\operatorname{gramMatrix}(R, N(\tau), \mu(\tau))`.
* {forward}`TauCeti.DualWeylModule.prodWeylKernel`: product over $`\tau` of the one-place Weyl
  kernels $`\operatorname{weylKernel}(\mu(\tau), h_\mu(\tau), x(\tau), y(\tau))`.

## Main results

* {forward}`TauCeti.DualWeylModule.prodGramMatrix_def`,
  {forward}`TauCeti.DualWeylModule.prodGramMatrix_apply`,
  {forward}`TauCeti.DualWeylModule.prodGramMatrix_map`,
  {forward}`TauCeti.DualWeylModule.prodGramMatrix_apply_mem`,
  {forward}`TauCeti.DualWeylModule.algebraMap_prodGramMatrix_mem`,
  {forward}`TauCeti.DualWeylModule.prodGramMatrix_unique`,
  {forward}`TauCeti.DualWeylModule.prodGramMatrix_eq_transpose_mul_self`,
  {forward}`TauCeti.DualWeylModule.isSymm_prodGramMatrix`,
  {forward}`TauCeti.DualWeylModule.transpose_prodGramMatrix`,
  {forward}`TauCeti.DualWeylModule.posDef_prodGramMatrix`,
  {forward}`TauCeti.DualWeylModule.posDef_prodGramMatrix_complex`, and
  {forward}`TauCeti.DualWeylModule.posDef_map_prodGramMatrix`: entry formula, base change,
  integrality of the entries, the case of a single place, factorization $`G = \iota^T \cdot \iota`,
  symmetry, and positive definiteness over any commutative star ring with translation-invariant
  partial order satisfying {forward_lean}`0 < star x * x` for $`x \ne 0`, in particular over
  $`\mathbb{C}` (also for the rational matrix mapped to $`\mathbb{C}`).
* {forward}`TauCeti.DualWeylModule.kroneckerPi_schurMatrix_unique`: over a single place, the
  Kronecker product of Schur matrices is the one-place Schur matrix, reindexed.
* {forward}`TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_schurMatrix`: transpose
  adjointness $`G \cdot S(g) = S(g^T)^T \cdot G` for rectangular families $`g`.
* {forward}`TauCeti.DualWeylModule.prodWeylKernel_def`,
  {forward}`TauCeti.DualWeylModule.prodWeylKernel_map`,
  {forward}`TauCeti.DualWeylModule.prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec`,
  {forward}`TauCeti.DualWeylModule.span_range_prodEvalVector_map_eq_top`,
  {forward}`TauCeti.DualWeylModule.span_range_algebraMap_prodEvalVector_eq_top`, and
  {forward}`TauCeti.DualWeylModule.prodGramMatrix_eq_iff`: defining formula, base change, kernel
  expansion $`K(x, y) = \operatorname{ev}_x \cdot (G \cdot \operatorname{ev}_y)`, spanning by
  product evaluation vectors, and uniqueness of
  {forward (full := TauCeti.DualWeylModule.prodGramMatrix)}`prodGramMatrix` over infinite integral
  domains.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., AMS (2003).
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_, Springer (2009),
  ch. 5.
* K. Akin, D. A. Buchsbaum, and J. Weyman, _Schur functors and Schur complexes_, Adv. Math.
  *44* (1982), 207–278.

Adapted from
[src/Lib/GLn/SchurModule/Basic.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/Basic.lean)
(the source's lemma expanding the Weyl kernel via the Weyl Gram matrix) and
[src/Lib/GLn/SchurModule/WeylKernel.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/GLn/SchurModule/WeylKernel.lean)
(the source's factorization lemma for the filling matrix, the source's symmetry lemma for the Weyl
Gram matrix, the source's positive-definiteness lemma for the Weyl Gram matrix, the source's lemma
on multiplying the Weyl Gram matrix by Schur matrices) in [grh-lean](https://github.com/lsernau/grh-lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' : Φ → ℕ}

variable (R N) in
/-- The multi-place Gram matrix $`G`, defined as the Kronecker product of the one-place Gram
matrices $`\operatorname{gramMatrix}(R, N(\tau), \mu(\tau))`. -/
noncomputable def prodGramMatrix (μ : Φ → YoungDiagram) :
    Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ)

/-- Defining formula for {name}`prodGramMatrix`. -/
theorem prodGramMatrix_def (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ) :=
  (rfl)

/-- Entry formula for {name}`prodGramMatrix`. -/
@[simp]
theorem prodGramMatrix_apply (μ : Φ → YoungDiagram)
    (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodGramMatrix R N μ T U = ∏ τ : Φ, gramMatrix R (N τ) (μ τ) (T τ) (U τ) :=
  kroneckerPi_apply _ T U

/-- Base change of {name}`prodGramMatrix` along any ring homomorphism {lean}`φ : R →+* S`. -/
@[simp]
theorem prodGramMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (μ : Φ → YoungDiagram) :
    (prodGramMatrix R N μ).map φ = prodGramMatrix S N μ := by
  rw [prodGramMatrix, map_kroneckerPi]
  simp only [prodGramMatrix, gramMatrix_map]

/-- The entries of {name}`prodGramMatrix` lie in every subring of {lean}`R`. -/
theorem prodGramMatrix_apply_mem {S : Type*} [SetLike S R] [SubringClass S R] (s : S)
    (μ : Φ → YoungDiagram) (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodGramMatrix R N μ T U ∈ s := by
  rw [← prodGramMatrix_map (Int.castRingHom R), map_apply, eq_intCast]
  exact intCast_mem s _

/-- The entries of the rational {name}`prodGramMatrix`, mapped to a $`\mathbb{Q}`-algebra, lie in
every subring. -/
theorem algebraMap_prodGramMatrix_mem {A S : Type*} [CommRing A] [Algebra ℚ A] [SetLike S A]
    [SubringClass S A] (s : S) (μ : Φ → YoungDiagram) (T U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    algebraMap ℚ A (prodGramMatrix ℚ N μ T U) ∈ s := by
  rw [← map_apply (f := algebraMap ℚ A), prodGramMatrix_map]
  exact prodGramMatrix_apply_mem s μ T U

/-- Over a single place, {name}`prodGramMatrix` is the one-place Gram matrix, reindexed along
{name}`Equiv.piUnique`. -/
theorem prodGramMatrix_unique [Unique Φ] (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = (gramMatrix R (N default) (μ default)).submatrix
      (Equiv.piUnique fun τ ↦ BoundedSSYT (N τ) (μ τ))
      (Equiv.piUnique fun τ ↦ BoundedSSYT (N τ) (μ τ)) :=
  kroneckerPi_unique _

/-- Over a single place, the Kronecker product of the Schur matrices
$`\operatorname{schurMatrix}(\mu(\tau), z(\tau))` is the one-place Schur matrix of
{lean}`z default`, reindexed along {name}`Equiv.piUnique`. -/
theorem kroneckerPi_schurMatrix_unique [Unique Φ] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (kroneckerPi fun τ ↦ schurMatrix (μ τ) (z τ)) =
      (schurMatrix (μ default) (z default)).submatrix
        (Equiv.piUnique fun τ ↦ BoundedSSYT (N' τ) (μ τ))
        (Equiv.piUnique fun τ ↦ BoundedSSYT (N τ) (μ τ)) :=
  kroneckerPi_unique _

/-- *Factorization of the multi-place Gram matrix*: $`G = \iota^T \cdot \iota`. -/
theorem prodGramMatrix_eq_transpose_mul_self [DecidableEq Φ] (μ : Φ → YoungDiagram) :
    prodGramMatrix R N μ = (prodTensorEmbedding R N μ)ᵀ * prodTensorEmbedding R N μ := by
  ext T U
  simp only [prodGramMatrix_apply, gramMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
    prodTensorEmbedding_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The multi-place Gram matrix is symmetric. -/
theorem isSymm_prodGramMatrix (μ : Φ → YoungDiagram) : (prodGramMatrix R N μ).IsSymm := by
  simp only [Matrix.IsSymm, prodGramMatrix, transpose_kroneckerPi, transpose_gramMatrix]

/-- Transpose of {name}`prodGramMatrix` is itself. -/
@[simp]
theorem transpose_prodGramMatrix (μ : Φ → YoungDiagram) :
    (prodGramMatrix R N μ)ᵀ = prodGramMatrix R N μ :=
  isSymm_prodGramMatrix μ

/-- *The multi-place Gram matrix is positive definite* over every commutative star ring with a
translation-invariant partial order in which {forward_lean}`0 < star x * x` for every nonzero $`x`.
-/
theorem posDef_prodGramMatrix [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] (μ : Φ → YoungDiagram) (h : ∀ x : R, x ≠ 0 → 0 < star x * x) :
    (prodGramMatrix R N μ).PosDef := by
  classical
  rw [prodGramMatrix_eq_transpose_mul_self, ← conjTranspose_prodTensorEmbedding]
  exact PosDef.conjTranspose_mul_self_of_star_mul_self_pos h _
    (prodTensorEmbedding_mulVec_injective μ)

/-- *The multi-place Gram matrix is positive definite over $`\mathbb{C}`.* -/
theorem posDef_prodGramMatrix_complex (μ : Φ → YoungDiagram) :
    (prodGramMatrix ℂ N μ).PosDef :=
  posDef_prodGramMatrix μ fun _ hx ↦ star_mul_self_pos (isRegular_iff_ne_zero.mpr hx)

/-- The rational {name}`prodGramMatrix`, mapped to $`\mathbb{C}`, is positive definite. -/
theorem posDef_map_prodGramMatrix (μ : Φ → YoungDiagram) :
    ((prodGramMatrix ℚ N μ).map (algebraMap ℚ ℂ)).PosDef := by
  rw [prodGramMatrix_map]
  exact posDef_prodGramMatrix_complex μ

/-- *Transpose adjointness for the multi-place Gram matrix*:
$`G \cdot S(g) = S(g^T)^T \cdot G` for every family of rectangular matrices {lean}`g`. -/
theorem prodGramMatrix_mul_kroneckerPi_schurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodGramMatrix R N' μ * kroneckerPi (fun τ ↦ schurMatrix (μ τ) (g τ)) =
      (kroneckerPi fun τ ↦ schurMatrix (μ τ) (g τ)ᵀ)ᵀ * prodGramMatrix R N μ := by
  simp only [prodGramMatrix, transpose_kroneckerPi, ← kroneckerPi_mul, gramMatrix_mul_schurMatrix]

/-- The multi-place Weyl kernel $`K(x, y)`, defined as the product over $`\tau` of the one-place
Weyl kernels $`\operatorname{weylKernel}(\mu(\tau), h_\mu(\tau), x(\tau), y(\tau))`. -/
noncomputable def prodWeylKernel {n : Φ → ℕ} (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) : R :=
  ∏ τ : Φ, weylKernel (μ τ) (hμ τ) (x τ) (y τ)

/-- Defining formula for {name}`prodWeylKernel`. -/
theorem prodWeylKernel_def {n : Φ → ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ x y = ∏ τ : Φ, weylKernel (μ τ) (hμ τ) (x τ) (y τ) := by
  rw [prodWeylKernel]

/-- Base change of {name}`prodWeylKernel` along any ring homomorphism {lean}`φ : R →+* S`. -/
@[simp]
theorem prodWeylKernel_map {S : Type*} [CommRing S] (φ : R →+* S) {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ (fun τ ↦ (x τ).map φ) (fun τ ↦ (y τ).map φ) =
      φ (prodWeylKernel μ hμ x y) := by
  simp only [prodWeylKernel, map_prod, weylKernel_map]

/-- *The multi-place Gram matrix expands the multi-place Weyl kernel*:
$`K(x, y) = \operatorname{ev}_x \cdot (G \cdot \operatorname{ev}_y)` whenever each $`\mu \tau` has
at most $`n \tau` rows. -/
theorem prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec [DecidableEq Φ] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    (x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R) :
    prodWeylKernel μ hμ x y =
      prodEvalVector μ hμ x ⬝ᵥ (prodGramMatrix R N μ *ᵥ prodEvalVector μ hμ y) := by
  rw [prodGramMatrix, prodEvalVector_def, prodEvalVector_def,
    prod_dotProduct_kroneckerPi_mulVec_prod, prodWeylKernel]
  exact Finset.prod_congr rfl fun τ _ ↦
    weylKernel_eq_dotProduct_gramMatrix_mulVec (hμ τ) (x τ) (y τ)

/-- For a ring homomorphism {lean}`φ : R →+* K` into a field with infinite image, the product
evaluation vectors
{lean}`fun x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R ↦ prodEvalVector μ hμ fun τ ↦ (x τ).map φ`
at the images of families of {lean}`R`-valued matrices span
{lean}`(∀ τ, BoundedSSYT (N τ) (μ τ)) → K`, whenever each $`\mu \tau` has at most $`n \tau` rows. -/
theorem span_range_prodEvalVector_map_eq_top {K : Type*} [Field K] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) (φ : R →+* K)
    (hφ : (Set.range φ).Infinite) :
    Submodule.span K (Set.range fun x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R ↦
      prodEvalVector μ hμ fun τ ↦ (x τ).map φ) = ⊤ := by
  simpa only [prodEvalVector_def] using span_range_prod_coordinates_eq_top
    (fun τ (x : Matrix (Fin (N τ)) (Fin (n τ)) R) ↦ evalVector (μ τ) (hμ τ) (x.map φ))
    fun τ ↦ span_range_evalVector_map_eq_top (hμ τ) φ hφ

/-- Over the fraction field of an infinite integral domain {lean}`R`, the images of the product
evaluation vectors {lean}`fun x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R ↦ prodEvalVector μ hμ x`
span {lean}`(∀ τ, BoundedSSYT (N τ) (μ τ)) → FractionRing R`, whenever each $`\mu \tau` has at most
$`n \tau` rows. -/
theorem span_range_algebraMap_prodEvalVector_eq_top [IsDomain R] [Infinite R] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    Submodule.span (FractionRing R) (Set.range fun
        x : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R ↦
        algebraMap R (FractionRing R) ∘ prodEvalVector μ hμ x) = ⊤ := by
  simpa only [prodEvalVector_map] using span_range_prodEvalVector_map_eq_top (N := N) μ hμ _
    (Set.infinite_range_of_injective (IsFractionRing.injective R (FractionRing R)))

/-- *Uniqueness of the multi-place Gram matrix.* Over an infinite integral domain, for instance
$`\mathbb{Z}`, {lean}`prodGramMatrix R N μ` is the unique matrix {lean}`A` satisfying
{lean}`∀ x y, prodWeylKernel μ hμ x y = prodEvalVector μ hμ x ⬝ᵥ (A *ᵥ prodEvalVector μ hμ y)` for
all families of matrices $`x, y`, whenever each $`\mu \tau` has at most $`n \tau` rows. -/
theorem prodGramMatrix_eq_iff [DecidableEq Φ] [IsDomain R] [Infinite R] {n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {A : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R} :
    prodGramMatrix R N μ = A ↔
      ∀ x y : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (n τ)) R,
        prodWeylKernel μ hμ x y = prodEvalVector μ hμ x ⬝ᵥ (A *ᵥ prodEvalVector μ hμ y) := by
  refine ⟨fun h x y ↦ h ▸ prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec μ hμ x y, fun h ↦ ?_⟩
  exact Matrix.eq_of_dotProduct_mulVec_eq_of_span_range_comp (IsFractionRing.injective R _)
    (span_range_algebraMap_prodEvalVector_eq_top μ hμ) fun x y ↦ by
      rw [← prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec μ hμ x y, h x y]

end DualWeylModule

end TauCeti
