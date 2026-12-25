/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Data.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels of complementary corners of inverse block matrices

Let $`M` on $`m \oplus n` by $`p \oplus q` and $`N` on $`p \oplus q` by $`m \oplus n` be matrices
over a commutative semiring, with the finite index types $`m`, $`n`, $`p` and $`q`. If
$`N \cdot M = 1` and $`x` lies in the kernel of the corner $`M_{12}` of $`M` (rows $`m`, columns
$`q`), then $`M_{22} x` lies in the kernel of the complementary corner $`N_{12}` of $`N` (rows $`p`,
columns $`n`), and $`N_{22}(M_{22} x) = x`. If also $`M \cdot N = 1`, the two kernels are linearly
equivalent.

## Main definitions

* {forward}`Matrix.kerToBlocks₁₂Equiv`: the linear equivalence $`x \mapsto M_{22} x` of the two
  kernels.

## Main statements

* {forward}`Matrix.toBlocks₂₂_mulVec_mem_ker`,
  {forward}`Matrix.toBlocks₂₂_mulVec_toBlocks₂₂_mulVec`: if $`N \cdot M = 1`, $`M_{22}` maps the
  kernel of $`M_{12}` into the kernel of $`N_{12}`, and $`N_{22}` is a left inverse there.
* {forward}`Matrix.coe_kerToBlocks₁₂Equiv_apply`,
  {forward}`Matrix.coe_kerToBlocks₁₂Equiv_symm_apply`: the equivalence and its inverse are
  $`x \mapsto M_{22} x` and $`y \mapsto N_{22} y`.

## References

* S. H. Kulkarni, _The null space theorem_, Linear Algebra Appl. 472 (2015), 97–105,
  Theorem 1.1.
-/

public section

namespace Matrix

variable {m n p q R : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q] [CommSemiring R]

omit [Fintype p] [DecidableEq m] [DecidableEq n] in
/-- If $`N \cdot M = 1` and $`M_{12} x = 0`, then $`M_{22} x` lies in the kernel of $`N_{12}`. -/
theorem toBlocks₂₂_mulVec_mem_ker (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hNM : N * M = 1) {x : q → R}
    (hx : x ∈ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    M.toBlocks₂₂ *ᵥ x ∈ LinearMap.ker N.toBlocks₁₂.mulVecLin := by
  have h₁₂ : N.toBlocks₁₁ * M.toBlocks₁₂ + N.toBlocks₁₂ * M.toBlocks₂₂ = 0 := by
    rw [← toBlocks₁₂_mul, hNM, toBlocks₁₂_one]
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  have := congrArg (· *ᵥ x) h₁₂
  simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, zero_mulVec] using this

omit [Fintype p] [DecidableEq m] [DecidableEq n] in
/-- If $`N \cdot M = 1` and $`M_{12} x = 0`, then $`N_{22}(M_{22} x) = x`. -/
theorem toBlocks₂₂_mulVec_toBlocks₂₂_mulVec (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hNM : N * M = 1) {x : q → R}
    (hx : x ∈ LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    N.toBlocks₂₂ *ᵥ (M.toBlocks₂₂ *ᵥ x) = x := by
  have h₂₂ : N.toBlocks₂₁ * M.toBlocks₁₂ + N.toBlocks₂₂ * M.toBlocks₂₂ = 1 := by
    rw [← toBlocks₂₂_mul, hNM, toBlocks₂₂_one]
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx
  have := congrArg (· *ᵥ x) h₂₂
  simpa only [add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, one_mulVec] using this

/-- If $`M \cdot N = 1` and $`N \cdot M = 1`, then $`x \mapsto M_{22} x` is a linear equivalence
from the kernel of the corner $`M_{12}` onto the kernel of the complementary corner $`N_{12}`, with
inverse $`y \mapsto N_{22} y`. -/
def kerToBlocks₁₂Equiv (M : Matrix (m ⊕ n) (p ⊕ q) R) {N : Matrix (p ⊕ q) (m ⊕ n) R}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    LinearMap.ker M.toBlocks₁₂.mulVecLin ≃ₗ[R] LinearMap.ker N.toBlocks₁₂.mulVecLin :=
  LinearEquiv.ofLinearMap
    (M.toBlocks₂₂.mulVecLin.restrict fun _ hx => by
      rw [mulVecLin_apply]
      exact M.toBlocks₂₂_mulVec_mem_ker hNM hx)
    (N.toBlocks₂₂.mulVecLin.restrict fun _ hy => by
      rw [mulVecLin_apply]
      exact N.toBlocks₂₂_mulVec_mem_ker hMN hy)
    (LinearMap.ext fun y => Subtype.ext <| by
      simpa using N.toBlocks₂₂_mulVec_toBlocks₂₂_mulVec hMN y.property)
    (LinearMap.ext fun x => Subtype.ext <| by
      simpa using M.toBlocks₂₂_mulVec_toBlocks₂₂_mulVec hNM x.property)

/-- The equivalence {name}`Matrix.kerToBlocks₁₂Equiv` sends {lean}`x` to $`M_{22} x`. -/
@[simp]
theorem coe_kerToBlocks₁₂Equiv_apply (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1)
    (x : LinearMap.ker M.toBlocks₁₂.mulVecLin) :
    (kerToBlocks₁₂Equiv M hMN hNM x : n → R) = M.toBlocks₂₂ *ᵥ (x : q → R) := by
  rw [kerToBlocks₁₂Equiv, LinearEquiv.coe_ofLinearMap, LinearMap.coe_restrict_apply,
    mulVecLin_apply]

/-- The inverse of {name}`Matrix.kerToBlocks₁₂Equiv` sends {lean}`y` to $`N_{22} y`. -/
@[simp]
theorem coe_kerToBlocks₁₂Equiv_symm_apply (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1)
    (y : LinearMap.ker N.toBlocks₁₂.mulVecLin) :
    ((kerToBlocks₁₂Equiv M hMN hNM).symm y : q → R) = N.toBlocks₂₂ *ᵥ (y : n → R) := by
  rw [kerToBlocks₁₂Equiv, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    LinearMap.coe_restrict_apply, mulVecLin_apply]

end Matrix
