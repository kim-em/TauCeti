/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import scripts.DocRoles

set_option doc.verso true

/-!
# Kronecker products, conjugates and signs of orthonormal integral adelic matrices

An adelic matrix $`M = (M_{\infty}, M_f)` over a CM field $`E` is orthonormal and integral
({name}`TauCeti.IsOrthoIntegral`) if $`M_{\infty}^{H} M_{\infty} = 1` and the entries of $`M_f` are
integral finite adeles. This file shows that the property is stable under Kronecker products and
entrywise complex conjugation, and that it holds for the pair $`(\operatorname{diag}(s), 1)` of a
sign vector $`s`, the form $`x^{*} J x` that the frame $`x` of a hermitian space pulls back at the
infinite and at the finite places.

## Main results

* {forward}`TauCeti.IsOrthoIntegral.kronecker`: the Kronecker product of two orthonormal integral
  adelic matrices is orthonormal and integral.
* {forward}`TauCeti.IsOrthoIntegral.map_star`: the entrywise conjugate of an orthonormal integral
  adelic matrix is orthonormal and integral.
* {forward}`TauCeti.isOrthoIntegral_diagonal_intCast`: for a sign vector $`s`, the pair
  $`(\operatorname{diag}(s), 1)` is orthonormal and integral.

## References

{forward}`TauCeti.IsOrthoIntegral.kronecker` follows the source's lemma
New.Exchange.IsOrthoIntegral.kronecker in
[src/Lib/Weil/MixedModel/AdaptedSplitting.lean][AdaptedSplitting] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), which takes the Kronecker product with the conjugate of the
second factor; here the two operations are separate.

[AdaptedSplitting]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/AdaptedSplitting.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {l m n o : Type*}

namespace IsOrthoIntegral

/-- *Kronecker products*: the Kronecker product of two orthonormal and integral adelic matrices
is orthonormal and integral. -/
theorem kronecker [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq o]
    {M : Matrix l m (InfiniteAdeleRing E) × Matrix l m 𝔸ᶠ[E]}
    {N : Matrix n o (InfiniteAdeleRing E) × Matrix n o 𝔸ᶠ[E]} (hM : IsOrthoIntegral M)
    (hN : IsOrthoIntegral N) : IsOrthoIntegral (M.1 ⊗ₖ N.1, M.2 ⊗ₖ N.2) where
  conjTranspose_mul_self := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hM.conjTranspose_mul_self,
      hN.conjTranspose_mul_self, one_kronecker_one]
  mem_integralAdeles i j :=
    mul_mem (hM.mem_integralAdeles i.1 j.1) (hN.mem_integralAdeles i.2 j.2)

/-- *Conjugates*: the entrywise complex conjugate of an orthonormal and integral adelic matrix
is orthonormal and integral. -/
theorem map_star [Fintype m] [DecidableEq n]
    {M : Matrix m n (InfiniteAdeleRing E) × Matrix m n 𝔸ᶠ[E]} (hM : IsOrthoIntegral M) :
    IsOrthoIntegral (M.1.map star, M.2.map star) where
  conjTranspose_mul_self := by
    -- `(M_∞.map star)ᴴ (M_∞.map star) = M_∞ᵀ M_∞ᴴᵀ` is the transpose of `M_∞ᴴ M_∞`.
    rw [← transpose_conjTranspose, conjTranspose_conjTranspose,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      hM.conjTranspose_mul_self, transpose_one]
  mem_integralAdeles i j :=
    IsCMField.star_mem_integralAdeles_iff.2 (hM.mem_integralAdeles i j)

end IsOrthoIntegral

/-- *Signs*: for a sign vector $`s : n \to \mathbb{Z}^x`, the pair $`(\operatorname{diag}(s), 1)` is
orthonormal and integral. -/
theorem isOrthoIntegral_diagonal_intCast [Fintype n] [DecidableEq n] (s : n → ℤˣ) :
    IsOrthoIntegral
      ((diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)), (1 : Matrix n n 𝔸ᶠ[E])) where
  conjTranspose_mul_self := (diagonal_intCast_units_mem_unitary s).1
  mem_integralAdeles := IsOrthoIntegral.one.mem_integralAdeles

end TauCeti
