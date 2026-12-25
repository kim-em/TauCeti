/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
import TauCeti.Data.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The signed cyclic permutation matrix exchanges the corners

For a ring $`A` and $`n : \mathbb{N}`, the left corner matrix $`L(a, y) = [[a, y], [0, 1]]` and the
right corner matrix $`R(b, p) = [[1, p], [0, b]]` in $`\operatorname{GL}(n + 1, A)` are the matrices
whose last row, respectively first column, is the standard one. Conjugation
$`x \mapsto \sigma^{-1} x \sigma` by the elementary signed cyclic permutation matrix $`\sigma` =
{forward_lean}`TauCeti.signedCycleGL n` moves the upper left $`n \times n` block to the lower right,
so it carries $`L(a, 0)` to $`R(a, 0)`
({forward}`TauCeti.signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL`). This is how Bass, Milnor
and Serre exchange the two corners when they compare standard forms (§9).

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for
  $`\operatorname{SL}_n` ($`n \ge 3`) and $`\operatorname{Sp}_{2n}` ($`n \ge 2`)*, Publ. Math. IHÉS
  *33* (1967), §9.
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*} [Ring A] {n : ℕ}

/-! ### Conjugation by the signed cyclic permutation matrix -/

/-- The conjugation $`x \mapsto \sigma^{-1} x \sigma` by the signed cyclic permutation matrix
$`\sigma` moves the stabilization $`a \oplus 1` to $`1 \oplus a`. -/
theorem signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL (a : GL (Fin n) A) :
    (signedCycleGL n)⁻¹ * leftCornerGL a 0 * signedCycleGL n = rightCornerGL a 0 := by
  ext k l
  rw [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply]
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [Fin.succ_ne_zero, Fin.neg_one_eq_last, Fin.succ_sub_one_eq_castSucc]

end TauCeti
