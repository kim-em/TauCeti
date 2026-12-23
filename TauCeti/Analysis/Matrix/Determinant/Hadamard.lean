/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import scripts.DocRoles

set_option doc.verso true

/-!
# Hadamard's inequality for $`Z^{\mathsf{H}} Z`

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, for a rectangular matrix $`Z` the real part of
$`\det(Z^{\mathsf{H}} Z)` is at most the product of the squared column norms of $`Z`. The bound is
{name}`Matrix.PosSemidef.re_det_le_prod_re_diag` applied to the positive-semidefinite matrix
$`Z^{\mathsf{H}} Z`, whose diagonal entries are those squared column norms.

## Main results

* {forward}`Matrix.re_det_conjTranspose_mul_self_le_prod`: Hadamard's inequality
  $`\operatorname{re}(\det(Z^{\mathsf{H}} Z)) \le \prod_j \sum_i \|Z_{i j}\|^2`.

## References

Adapted from the private lemma bounding the real part of a Gram determinant by the product of
squared column norms in [src/New/OneLift/ComparisonOperator/LineCoordinates.lean][LineCoordinates]
of {url}`https://github.com/leanprover-community/riemann-hypothesis` at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0), which descends from
{url}`https://github.com/lsernau/grh-lean`. Here it is generalised from $`\mathbb{C}` to
{forward_lean}`[RCLike 𝕜]` and derived from {name}`Matrix.PosSemidef.re_det_le_prod_re_diag`.

[LineCoordinates]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/OneLift/ComparisonOperator/LineCoordinates.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- *Hadamard's inequality* for {lean}`Zᴴ * Z`: the real part of its determinant is at most the
product over the columns of {lean}`Z` of their squared norms. -/
theorem re_det_conjTranspose_mul_self_le_prod {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Z : Matrix m n 𝕜) :
    RCLike.re (Zᴴ * Z).det ≤ ∏ j, ∑ i, ‖Z i j‖ ^ 2 := by
  refine (posSemidef_conjTranspose_mul_self Z).re_det_le_prod_re_diag.trans_eq ?_
  simp [Matrix.mul_apply, RCLike.conj_mul]

end Matrix
