/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Decompositions of a module into a finite product

Let $`M` be a module and $`A : \iota \to \mathrm{Type}^*` a finite family of modules. Linear maps
$`J k : A k \to M` and $`p k : M \to A k` with

$`p k \circ J k = id`, $`p k \circ J l = 0` for $`k \ne l`, and $`\sum_k J k \circ p k = id`

({forward}`LinearMap.IsPiDecomposition` $`J` $`p`) exhibit $`M` as the direct sum of the images of
the $`J k`, with projections $`p k`. The coordinate inclusions and projections of $`\Pi k, A k` are
the model ({forward}`LinearMap.isPiDecomposition_single_proj`), and every such decomposition
identifies $`M` with $`\Pi k, A k`, by $`u \mapsto (p k u)_k` with inverse
$`x \mapsto \sum_k J k (x k)` ({forward}`LinearEquiv.ofPiDecomposition`). Reindexing by a bijection
gives a decomposition again ({forward}`LinearMap.IsPiDecomposition.comp_equiv`). The even part
$`\Omega^{\mathrm{even}} = \bigoplus_k \Omega^{2k}` of the differential forms is the geometric
example: it is how the bundle of all even-degree terms of a complex is decomposed.

Relative to such decompositions of $`M` and $`M'`, a map assembled from blocks $`f k : A k \to B k`
as $`\sum_k J' k \circ f k \circ p k` is the conjugate of the componentwise map
{name}`LinearMap.piMap` of $`f` ({forward}`LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition`),
also through the decompositions reindexed by a bijection
({forward}`LinearEquiv.symm_comp_piMap_comp_ofPiDecomposition_comp_equiv`). So compositions,
exactness and homology of block-diagonal maps reduce to those of their blocks: composition by
{name (scope := "TauCeti.LinearAlgebra.Pi.Map")}`LinearEquiv.symm_comp_piMap_comp_comp_symm_comp_piMap_comp`
and homology by
{name (scope := "TauCeti.LinearAlgebra.Pi.Map")}`LinearEquiv.finrank_ker_symm_comp_piMap_comp_quotient_range`,
both in {module -checked}`TauCeti.LinearAlgebra.Pi.Map`, and exactness by
{name (scope := "TauCeti.Algebra.Exact.Basic")}`LinearEquiv.symm_comp_comp_exact_iff_exact` followed
by {name (scope := "TauCeti.Algebra.Exact.Pi")}`LinearMap.exact_piMap_iff`. These are the algebraic
steps that identify the cohomology and the exactness of a complex folded into a two-periodic one,
$`\Omega^{\mathrm{even}} \to \Omega^{\mathrm{odd}} \to \Omega^{\mathrm{even}}`, with those of the
original complex.
-/

public section

open Function LinearMap

section Decomposition

variable {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] {M : Type*} [AddCommMonoid M]
  [Module R M] {A : ι → Type*} [∀ k, AddCommMonoid (A k)] [∀ k, Module R (A k)]

namespace LinearMap

/-- *A decomposition of a module into a finite product.* The maps $`J k : A k \to M` and
$`p k : M \to A k` satisfy $`p k \circ J k = id`, $`p k \circ J l = 0` for $`k \ne l` and
$`\sum_k J k \circ p k = id`: {lean}`M` is the direct sum of the images of the $`J k`, with
projections $`p k`. -/
structure IsPiDecomposition (J : ∀ k, A k →ₗ[R] M) (p : ∀ k, M →ₗ[R] A k) : Prop where
  /-- Each {lean}`p k` is a left inverse of {lean}`J k`. -/
  comp_self : ∀ k, p k ∘ₗ J k = LinearMap.id
  /-- The projection {lean}`p k` kills the image of {lean}`J l` for $`l \ne k`. -/
  comp_of_ne : ∀ k l, k ≠ l → p k ∘ₗ J l = 0
  /-- The images of the $`J k` span {lean}`M`. -/
  sum_comp : ∑ k, J k ∘ₗ p k = LinearMap.id

variable (R A) in
/-- The coordinate inclusions and projections decompose {lean}`Π k, A k`. -/
theorem isPiDecomposition_single_proj [DecidableEq ι] :
    IsPiDecomposition (single R A) (proj (R := R) (φ := A)) where
  comp_self := proj_comp_single_same R A
  comp_of_ne := proj_comp_single_ne R A
  sum_comp := LinearMap.ext fun x ↦ by simp [LinearMap.sum_apply, Finset.univ_sum_single]

/-- Reindexing a decomposition by a bijection $`\sigma : \iota' \simeq \iota` gives a decomposition.
-/
theorem IsPiDecomposition.comp_equiv {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k}
    (h : IsPiDecomposition J p) {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι) :
    IsPiDecomposition (fun k ↦ J (σ k)) (fun k ↦ p (σ k)) where
  comp_self k := h.comp_self (σ k)
  comp_of_ne _ _ hkl := h.comp_of_ne _ _ (σ.injective.ne hkl)
  sum_comp := (Equiv.sum_comp σ fun k ↦ J k ∘ₗ p k).trans h.sum_comp

end LinearMap

namespace LinearEquiv

variable {J : ∀ k, A k →ₗ[R] M} {p : ∀ k, M →ₗ[R] A k}

/-- *The identification of a decomposed module with a finite product.* A decomposition
{lean}`LinearMap.IsPiDecomposition J p` identifies {lean}`M` with {lean}`Π k, A k`, by
$`u \mapsto (p k u)_k`, with inverse $`x \mapsto \sum_k J k (x k)`. -/
def ofPiDecomposition (h : IsPiDecomposition J p) : M ≃ₗ[R] ∀ k, A k :=
  LinearEquiv.ofLinearMap (LinearMap.pi p) (∑ k, J k ∘ₗ LinearMap.proj k)
    (by
      classical
      refine LinearMap.pi_ext fun l y ↦ funext fun k ↦ ?_
      -- Only the term of index `l` of `∑ j, J j (Pi.single l y j)` is nonzero.
      have hsum : ∑ j, J j (Pi.single l y j) = J l y :=
        (Finset.sum_eq_single l (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)).trans
          (by simp)
      rcases eq_or_ne k l with rfl | hkl
      · simpa [LinearMap.sum_apply, hsum] using LinearMap.congr_fun (h.comp_self k) y
      · simpa [LinearMap.sum_apply, hsum, Pi.single_eq_of_ne hkl] using
          LinearMap.congr_fun (h.comp_of_ne k l hkl) y)
    (LinearMap.ext fun u ↦ by simpa [LinearMap.sum_apply] using LinearMap.congr_fun h.sum_comp u)

variable {h : IsPiDecomposition J p}

@[simp]
theorem ofPiDecomposition_apply (u : M) (k : ι) : ofPiDecomposition h u k = p k u :=
  (rfl)

@[simp]
theorem ofPiDecomposition_symm_apply (x : ∀ k, A k) :
    (ofPiDecomposition h).symm x = ∑ k, J k (x k) := by
  simp [ofPiDecomposition, LinearMap.sum_apply]

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] {B : ι → Type*}
  [∀ k, AddCommMonoid (B k)] [∀ k, Module R (B k)] {J' : ∀ k, B k →ₗ[R] M'}
  {p' : ∀ k, M' →ₗ[R] B k} {h' : IsPiDecomposition J' p'}

/-- *Block-diagonal maps.* Relative to decompositions of {lean}`M` and {lean}`M'`, the conjugate of
the componentwise map {lean}`LinearMap.piMap f` is the map {lean}`∑ k, J' k ∘ f k ∘ p k` assembled
from the blocks $`f k : A k \to B k`. -/
theorem symm_comp_piMap_comp_ofPiDecomposition (f : ∀ k, A k →ₗ[R] B k) :
    (ofPiDecomposition h').symm.toLinearMap ∘ₗ LinearMap.piMap f ∘ₗ
        (ofPiDecomposition h).toLinearMap =
      ∑ k, J' k ∘ₗ f k ∘ₗ p k := by
  ext u
  simp [LinearMap.sum_apply]

/-- *Reindexed block-diagonal maps.* Relative to the decompositions of {lean}`M` and {lean}`M'`
reindexed by a bijection $`\sigma : \iota' \simeq \iota`, the conjugate of the componentwise map of
the reindexed blocks $`f(\sigma(k))` is again the map {lean}`∑ k, J' k ∘ f k ∘ p k`. -/
theorem symm_comp_piMap_comp_ofPiDecomposition_comp_equiv {ι' : Type*} [Fintype ι']
    (σ : ι' ≃ ι) (f : ∀ k, A k →ₗ[R] B k) :
    (ofPiDecomposition (h'.comp_equiv σ)).symm.toLinearMap ∘ₗ
        (LinearMap.piMap fun k ↦ f (σ k)) ∘ₗ (ofPiDecomposition (h.comp_equiv σ)).toLinearMap =
      ∑ k, J' k ∘ₗ f k ∘ₗ p k := by
  rw [symm_comp_piMap_comp_ofPiDecomposition]
  exact Equiv.sum_comp σ fun k ↦ J' k ∘ₗ f k ∘ₗ p k

end LinearEquiv

end Decomposition
