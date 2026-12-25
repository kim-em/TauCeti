/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Block.Kernel
import Mathlib.LinearAlgebra.Dimension.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# The nullity theorem

Let $`M` on $`m \oplus n` by $`p \oplus q` and $`N` on $`p \oplus q` by $`m \oplus n` be inverse to
each other over a commutative domain, with the finite index types $`m`, $`n`, $`p` and $`q`. The
kernel of the corner $`M_{12}` of $`M` (rows $`m`, columns $`q`) is linearly equivalent to the
kernel of the complementary corner $`N_{12}` of $`N` (rows $`p`, columns $`n`)
({name}`Matrix.kerToBlocks₁₂Equiv`). So the two corners have the same nullity.

## Main statements

* {forward}`Matrix.rank_toBlocks₁₂_add_card`: the nullity theorem,
  $`\operatorname{rank} M_{12} + |n| = \operatorname{rank} N_{12} + |q|`.

## References

* S. H. Kulkarni, _The null space theorem_, Linear Algebra Appl. 472 (2015), 97–105,
  Theorem 1.1.
* G. Strang, T. Nguyen, _The interplay of ranks of submatrices_, SIAM Rev. 46 (2004), 637–646.
-/

public section

open Module

namespace Matrix

variable {m n p q R : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q] [CommRing R] [IsDomain R]

/-- *The nullity theorem.* Let {lean}`M` on $`m \oplus n` by $`p \oplus q` and {lean}`N` on
$`p \oplus q` by $`m \oplus n` be inverse to each other over a commutative domain, with the finite
index types {lean}`m`, {lean}`n`, {lean}`p` and {lean}`q`. Then the corner $`M_{12}` (rows
{lean}`m`, columns {lean}`q`) and the complementary corner $`N_{12}` (rows {lean}`p`, columns
{lean}`n`) have the same nullity:
$`\operatorname{rank} M_{12} + |n| = \operatorname{rank} N_{12} + |q|`. -/
theorem rank_toBlocks₁₂_add_card (M : Matrix (m ⊕ n) (p ⊕ q) R)
    {N : Matrix (p ⊕ q) (m ⊕ n) R} (hMN : M * N = 1) (hNM : N * M = 1) :
    M.toBlocks₁₂.rank + Fintype.card n = N.toBlocks₁₂.rank + Fintype.card q := by
  have h := (kerToBlocks₁₂Equiv M hMN hNM).finrank_eq
  have hM := M.toBlocks₁₂.mulVecLin.finrank_range_add_finrank_ker
  have hN := N.toBlocks₁₂.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at hM hN
  omega

end Matrix
