/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite rank in {lean}`ℕ∞` of a matrix

Over a semiring with the strong rank condition, a matrix with a finite column index type or a
finite row index type has finite rank in {lean}`ℕ∞`. These facts follow from the Mathlib bounds
{name}`Matrix.eRank_le_card_width` and {name}`Matrix.eRank_le_card_height`.

## Main statements

* {forward}`Matrix.eRank_ne_top_of_finite_width`: {name}`Matrix.eRank` of $`A` is not $`\top` when
  the column index type is finite.
* {forward}`Matrix.eRank_ne_top_of_finite_height`: {name}`Matrix.eRank` of $`A` is not $`\top` when
  the row index type is finite.
-/

public section

namespace Matrix

variable {m n R : Type*} [Semiring R] [StrongRankCondition R]

/-- A matrix with a finite column index type has finite rank in {lean}`ℕ∞`. -/
theorem eRank_ne_top_of_finite_width [Finite n] (A : Matrix m n R) : A.eRank ≠ ⊤ :=
  ((eRank_le_card_width A).trans_lt ENat.card_lt_top_of_finite).ne

/-- A matrix with a finite row index type has finite rank in {lean}`ℕ∞`. -/
theorem eRank_ne_top_of_finite_height [Finite m] (A : Matrix m n R) : A.eRank ≠ ⊤ :=
  ((eRank_le_card_height A).trans_lt ENat.card_lt_top_of_finite).ne

end Matrix
