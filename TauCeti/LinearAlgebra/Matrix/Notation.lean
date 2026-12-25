/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
import scripts.DocRoles

set_option doc.verso true

/-!
# Entrywise equality of matrices written with {forward_lean}`!![a, b; c, d]` notation

This file complements {module}`Mathlib.LinearAlgebra.Matrix.Notation`.

## Main results

* {forward}`Matrix.of_fin_two_eq_iff`: two $`2 \times 2` matrices written entrywise as
  {forward_lean}`!![a, b; c, d]` are equal exactly when their four entries are.
-/

public section

namespace Matrix

/-- Two $`2 \times 2` matrices written entrywise are equal exactly when their entries are. -/
theorem of_fin_two_eq_iff {α : Type*} {a b c d a' b' c' d' : α} :
    !![a, b; c, d] = !![a', b'; c', d'] ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp [and_assoc]

end Matrix
