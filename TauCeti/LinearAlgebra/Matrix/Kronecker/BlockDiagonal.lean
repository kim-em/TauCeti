/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kronecker products with block-diagonal matrices

Identities for matrices of the form $`\operatorname{blockDiagonal}(u) \otimes A`, mapping vectors
from $`(m' \times o) \times n'` to $`(m \times o) \times n` by applying $`u(k)` on the $`m'`-factor
at each block $`k : o` and $`A` on the $`n'`-factor.

## Main results

* {forward}`Matrix.blockDiagonal_kronecker_mulVec`: over any nonunital commutative semiring, the
  slice of $`(\operatorname{blockDiagonal}(u) \otimes A) \cdot \psi` at $`x = (h', k)` is
  $`A \cdot \sum_{h} u(k)(h', h) \cdot (l \mapsto \psi((h, k), l))`.
* {forward}`Matrix.blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one`: when
  $`\forall k,\ u(k) \cdot u'(k) = 1`,
  $`(\operatorname{blockDiagonal}(u) \otimes A) \cdot (\operatorname{blockDiagonal}(u') \otimes A')`
  cancels the block-diagonal factors and simplifies to $`1 \otimes (A \cdot A')`.
* {forward}`Matrix.mul_blockDiagonal_kronecker_mul_apply`: when $`\forall k,\ u(k) \cdot u'(k) = 1`,
  the $`(i, j)` entry of
  $`(P \cdot (\operatorname{blockDiagonal}(u) \otimes A)) \cdot ((\operatorname{blockDiagonal}(u') \otimes A') \cdot S)`
  cancels $`u` and $`u'` and reduces to the blockwise pairing
  $`\sum_{x : m \times o} (l \mapsto P(i, (x, l))) \cdot ((A \cdot A') \cdot (l \mapsto S((x, l), j)))`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean][ElementaryDivisorTheorem]
({lit}`section Edgewise`: the source's edgewise multiplication lemma, the source's edgewise
matrix-vector lemma, the source's pairing lemma for near inverses), generalized from
{name}`CommRing` and $`\operatorname{GL}(H, O)` to {forward_lean}`[NonUnitalCommSemiring R]` /
{forward_lean}`[CommSemiring R]`, rectangular block matrices, arbitrary one-sided inverse pairs
$`\forall k,\ u(k) \cdot u'(k) = 1`, and distinct outer index types $`E`, $`E'`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ElementaryDivisorTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean
-/

public section

open scoped Kronecker

namespace Matrix

section NonUnitalCommSemiring

variable {R o : Type*} [NonUnitalCommSemiring R] [DecidableEq o]

/-- The slice of {lean}`(blockDiagonal u ⊗ₖ A) *ᵥ ψ` at $`x = (h', k)` is {lean}`A` applied to the
linear combination of the slices $`\psi ((h, k), \cdot)` with coefficients $`u(k)(h', h)`. -/
theorem blockDiagonal_kronecker_mulVec {m m' n n' : Type*} [Fintype m'] [Fintype o] [Fintype n']
    (u : o → Matrix m m' R) (A : Matrix n n' R) (ψ : (m' × o) × n' → R) (x : m × o) :
    (fun l : n ↦ ((blockDiagonal u ⊗ₖ A) *ᵥ ψ) (x, l)) =
      A *ᵥ ∑ h : m', u x.2 x.1 h • fun l : n' ↦ ψ ((h, x.2), l) := by
  ext l
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Finset.mul_sum,
    Finset.sum_comm (γ := n'), mul_left_comm, mul_assoc]

end NonUnitalCommSemiring

section CommSemiring

variable {R o : Type*} [CommSemiring R] [DecidableEq o]

/-- When $`u(k) \cdot u'(k) = 1` for every block $`k : o`, multiplying {lean}`blockDiagonal u ⊗ₖ A`
by {lean}`blockDiagonal u' ⊗ₖ A'` cancels the block-diagonal factors and leaves
$`1 \otimes (A \cdot A')`. -/
theorem blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one
    {m m' n n' n'' : Type*} [Fintype m'] [DecidableEq m] [Fintype o] [Fintype n']
    {u : o → Matrix m m' R} {u' : o → Matrix m' m R} (hu : ∀ k, u k * u' k = 1)
    (A : Matrix n n' R) (A' : Matrix n' n'' R) :
    (blockDiagonal u ⊗ₖ A) * (blockDiagonal u' ⊗ₖ A') =
      (1 : Matrix (m × o) (m × o) R) ⊗ₖ (A * A') := by
  rw [← mul_kronecker_mul, ← blockDiagonal_mul]
  simp only [hu, ← Pi.one_def, blockDiagonal_one]

/-- When $`u(k) \cdot u'(k) = 1` for every block $`k : o`, the $`(i, j)` entry of
{lean}`(P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)` cancels the block-diagonal
factors and sums the $`(A \cdot A')`-pairings of the rows of {lean}`P` with the columns of {lean}`S`
across all $`x : m \times o`. -/
theorem mul_blockDiagonal_kronecker_mul_apply {m m' n n' n'' E E' : Type*} [Fintype m]
    [DecidableEq m] [Fintype m'] [Fintype o] [Fintype n] [Fintype n'] [Fintype n'']
    {u : o → Matrix m m' R} {u' : o → Matrix m' m R} (hu : ∀ k, u k * u' k = 1)
    (A : Matrix n n' R) (A' : Matrix n' n'' R) (P : Matrix E ((m × o) × n) R)
    (S : Matrix ((m × o) × n'') E' R) (i : E) (j : E') :
    ((P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S)) i j =
      ∑ x : m × o, (fun l : n ↦ P i (x, l)) ⬝ᵥ ((A * A') *ᵥ fun l : n'' ↦ S (x, l) j) := by
  have hprod : (P * (blockDiagonal u ⊗ₖ A)) * ((blockDiagonal u' ⊗ₖ A') * S) =
      P * (((1 : Matrix (m × o) (m × o) R) ⊗ₖ (A * A')) * S) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (blockDiagonal u ⊗ₖ A),
      blockDiagonal_kronecker_mul_blockDiagonal_kronecker_of_mul_eq_one hu A A']
  rw [hprod, Matrix.mul_apply]
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    dotProduct_one_kronecker_mulVec (A * A') (fun y ↦ P i y) (fun y ↦ S y j)

end CommSemiring

end Matrix
