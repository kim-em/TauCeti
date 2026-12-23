/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.Matrix.LDL
import scripts.DocRoles

set_option doc.verso true

/-!
# Block-triangular Gram–Schmidt orthonormalization for matrices

For an $`n \times k` matrix $`X` over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`
({forward_lean}`[RCLike 𝕜]`) with linearly independent columns ({name}`Function.Injective` for
{name}`Matrix.mulVec` of $`X`) and a column weight $`wt : k \to \alpha` valued in a preorder
$`\alpha`, normalizing the positive-definite Gram matrix $`X^\mathsf{H} X` in a linear order
refining $`wt` produces an invertible $`k \times k` matrix $`b : \operatorname{GL} k \mathbb{k}`
that is block upper triangular for $`wt` ({name}`Units.val` of $`b` is
{name}`Matrix.BlockTriangular` for $`wt`, i.e. $`b_{ij} = 0` whenever
$`\operatorname{wt}(j) < \operatorname{wt}(i)`) and renders the columns of $`X b` orthonormal
($`(X b)^\mathsf{H} (X b) = 1`).

## Main results

* {forward}`Matrix.exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective`: if
  {forward_lean}`(X : Matrix n k 𝕜)` has injective {name}`Matrix.mulVec` of $`X` and
  $`wt : k \to \alpha` is a column weight into a preorder, there is
  $`b : \operatorname{GL} k \mathbb{k}` with {name}`Units.val` of $`b` is
  {name}`Matrix.BlockTriangular` for $`wt` and $`(X b)^\mathsf{H} (X b) = 1`.

## Provenance

Adapted from the source's orthonormal-multiplication theorem in
[grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean][PolarDecomposition]
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC), which builds on Mathlib's {name}`LDL.lowerInv` and
{name (scope := "Mathlib.Order.Extension.Well")}`IsWellFounded.wellOrderExtension`. Here the result
is generalized from $`\mathbb{C}` to {forward_lean}`[RCLike 𝕜]`, from left-invertibility to
injectivity of {name}`Matrix.mulVec` of $`X`, and from a linear order to any
{forward_lean}`[Preorder α]`, using
{name}`Matrix.PosDef.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one` with a lexicographic
order refinement combining the strict-predecessor count and a {name}`Fin` tie-breaker.

[PolarDecomposition]: https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean
-/

public section

namespace Matrix

open scoped ComplexOrder

variable {𝕜 n k α : Type*} [RCLike 𝕜] [Fintype n] [Fintype k] [DecidableEq k] [Preorder α]

/-- *Block-triangular Gram–Schmidt orthonormalization.* If {lean}`X : Matrix n k 𝕜` over
$`\mathbb{R}` or $`\mathbb{C}` has injective {lean}`X.mulVec` and $`wt : k \to \alpha` is a column
weight into a preorder, then there is an invertible $`b : \operatorname{GL} k \mathbb{k}`, block
upper triangular for {lean}`wt`, such that the columns of $`X b` are orthonormal:
$`(X b)^\mathsf{H} (X b) = 1`. -/
theorem exists_blockTriangular_conjTranspose_mul_self_eq_one_of_injective (wt : k → α)
    {X : Matrix n k 𝕜} (hX : Function.Injective X.mulVec) :
    ∃ b : GL k 𝕜, b.val.BlockTriangular wt ∧ (X * b.val)ᴴ * (X * b.val) = 1 := by
  classical
  -- Refine the preorder `wt` to a linear order on `k` via `(strict-predecessor count, Fin index)`.
  let rank : k → ℕ := fun i ↦ (Finset.univ.filter fun j : k ↦ wt j < wt i).card
  let e : k ≃ Fin (Fintype.card k) := Fintype.equivFin k
  let key : k → ℕ ×ₗ Fin (Fintype.card k) := fun i ↦ toLex (rank i, e i)
  have hkey_inj : Function.Injective key := fun i j h ↦
    e.injective (congrArg (fun p ↦ (ofLex p).2) h)
  let _ : LinearOrder k := LinearOrder.lift' key hkey_inj
  have h_lt_iff (i j : k) : i < j ↔ key i < key j := Iff.rfl
  obtain ⟨P, hP_tri, hP⟩ :=
    (PosDef.conjTranspose_mul_self X hX).exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
  have h_orth : (X * P)ᴴ * (X * P) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc]
    convert (by simpa only [Matrix.mul_assoc] using hP)
  have h_tri : P.BlockTriangular wt := by
    intro i j hij
    have hrank : rank j < rank i := by
      refine Finset.card_lt_card ⟨fun l hl ↦ ?_, fun hsub ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans hij
      · have hj : j ∈ Finset.univ.filter fun l : k ↦ wt l < wt i := by simp [hij]
        have := hsub hj
        simp at this
    have h_lt : j < i := (h_lt_iff j i).mpr (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hrank))
    exact hP_tri h_lt
  have h_inv : (X * P)ᴴ * X * P = 1 := by rw [Matrix.mul_assoc, h_orth]
  refine ⟨Units.mkOfMulEqOne P _ (mul_eq_one_symm h_inv), ?_, ?_⟩
  · simpa only [Units.val_mkOfMulEqOne] using h_tri
  · simpa only [Units.val_mkOfMulEqOne] using h_orth

end Matrix
