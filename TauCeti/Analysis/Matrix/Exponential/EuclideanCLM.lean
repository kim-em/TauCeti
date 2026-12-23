/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.EuclideanLin
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential of a matrix as an operator on Euclidean space

The operator {name}`Matrix.toEuclideanCLM` applied to $`\exp M` of the exponential of a square
matrix $`M` over $`\mathbb{R}` or $`\mathbb{C}` is the exponential of the operator
{name}`Matrix.toEuclideanCLM` applied to $`M` ({forward}`Matrix.toEuclideanCLM_exp`):
{name}`Matrix.toEuclideanCLM` is a continuous algebra homomorphism, so it commutes with the
exponential series.

The operator {name}`Matrix.toEuclideanCLM` applied to $`M` is the continuous linear map of the
$`\mathcal{l}^2` matrix action {name}`Matrix.toLpLin` applied to $`2`, $`2` and $`M`
({forward}`Matrix.toEuclideanCLM_eq_toContinuousLinearMap_toLpLin`), which links it to the operators
of rectangular matrices.

## Main results

* {forward}`Matrix.toEuclideanCLM_exp`:
  $`\operatorname{toEuclideanCLM}(\exp M) = \exp(\operatorname{toEuclideanCLM}(M))`.
* {forward}`Matrix.toEuclideanCLM_eq_toContinuousLinearMap_toLpLin`:
  $`\operatorname{toEuclideanCLM}(M) = \operatorname{toContinuousLinearMap}(\operatorname{toLpLin}(2, 2)(M))`.
-/

public section

open NormedSpace

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- *The operator of a matrix exponential.* The operator on Euclidean space of the exponential
of a square matrix is the exponential of its operator. -/
theorem toEuclideanCLM_exp (M : Matrix n n 𝕜) :
    toEuclideanCLM (n := n) (𝕜 := 𝕜) (exp M) = exp (toEuclideanCLM (n := n) (𝕜 := 𝕜) M) := by
  open scoped Matrix.Norms.L2Operator in
  let +nondep : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ 𝕜 _
  exact map_exp _ continuous_toEuclideanCLM M

/-- The operator of a square matrix on Euclidean space is the continuous linear map of its
$`\mathcal{l}^2` matrix action $`\operatorname{toLpLin}(2, 2)`. -/
theorem toEuclideanCLM_eq_toContinuousLinearMap_toLpLin (M : Matrix n n 𝕜) :
    toEuclideanCLM (n := n) (𝕜 := 𝕜) M = LinearMap.toContinuousLinearMap (toLpLin 2 2 M) := by
  ext x i
  simp [toLpLin_apply]

end Matrix
