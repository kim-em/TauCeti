/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Translates of rows and columns under a matrix representation

A group homomorphism $`\pi` from $`G` to $`\operatorname{GL}(n, k)` moves a column $`z` to
$`\pi(a) z` and a row $`x` to $`x \pi(a)^{-1}`. Two translates of a column agree exactly when
$`\pi(a^{-1} b)` fixes the column, and two translates of a row agree exactly when $`\pi(a^{-1} b)`
fixes the row; so the translates of a vector are indexed by the cosets of its stabiliser.

## Main results

* {forward}`MonoidHom.vecMul_inv_eq_vecMul_inv_iff`:
  $`x \pi(a)^{-1} = x \pi(b)^{-1} \leftrightarrow x \pi(a^{-1} b) = x`.
* {forward}`MonoidHom.mulVec_eq_mulVec_iff`:
  $`\pi(a) z = \pi(b) z \leftrightarrow \pi(a^{-1} b) z = z`.

## Provenance

These lemmas supply the stabiliser bookkeeping of grh-lean's lemma on the squared norm of a sum of
tensor products (equal to a cardinality times a sum) and lemma bounding the real part of a sum of
additive characters of dot products (https://github.com/lsernau/grh-lean at commit
[72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC, file
[src/New/Spanning/SecondMoment/PositiveType.lean][PositiveType]), where the row translates are
expressed with the inverse transpose map on general linear groups defined in that project.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PositiveType]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/SecondMoment/PositiveType.lean
-/

public section

open Matrix

namespace MonoidHom

variable {G : Type*} [Group G]

variable {n k : Type*} [Fintype n] [DecidableEq n] [Semiring k]

/-- The translates $`x \pi(a)^{-1}` of a row agree exactly when $`\pi(a^{-1} b)` fixes the row. -/
theorem vecMul_inv_eq_vecMul_inv_iff (π : G →* GL n k) (x : n → k) (a b : G) :
    x ᵥ* (π a⁻¹ : Matrix n n k) = x ᵥ* (π b⁻¹ : Matrix n n k) ↔
      x ᵥ* (π (a⁻¹ * b) : Matrix n n k) = x := by
  have hvm (v : n → k) (g h : G) :
      v ᵥ* (π g : Matrix n n k) ᵥ* (π h : Matrix n n k) = v ᵥ* (π (g * h) : Matrix n n k) := by
    rw [vecMul_vecMul, map_mul, Units.val_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [hvm] using congrArg (· ᵥ* (π b : Matrix n n k)) h
  · simpa [hvm, h] using congrArg (· ᵥ* (π b⁻¹ : Matrix n n k)) h

/-- The translates $`\pi(a) z` of a column agree exactly when $`\pi(a^{-1} b)` fixes the column. -/
theorem mulVec_eq_mulVec_iff (π : G →* GL n k) (z : n → k) (a b : G) :
    (π a : Matrix n n k) *ᵥ z = (π b : Matrix n n k) *ᵥ z ↔
      (π (a⁻¹ * b) : Matrix n n k) *ᵥ z = z := by
  have hmv (v : n → k) (g h : G) :
      (π g : Matrix n n k) *ᵥ (π h : Matrix n n k) *ᵥ v = (π (g * h) : Matrix n n k) *ᵥ v := by
    rw [mulVec_mulVec, map_mul, Units.val_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [hmv] using (congrArg ((π a⁻¹ : Matrix n n k) *ᵥ ·) h).symm
  · simpa [hmv, h] using (congrArg ((π a : Matrix n n k) *ᵥ ·) h).symm

end MonoidHom
