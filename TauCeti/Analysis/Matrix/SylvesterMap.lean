/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The matrix Sylvester map as a Sylvester operator

The Sylvester map {name}`Matrix.sylvesterMap` of $`A` and $`B`, sending $`X` to
$`A \cdot X - X \cdot B`, on $`m \times n` matrices over a complete nontrivially normed field is the
matrix form of the Sylvester operator {name}`ContinuousLinearMap.sylvester` on continuous linear
maps between the $`\mathcal{l}^p` spaces on $`n` and on $`m`: sending a matrix to the operator it
defines intertwines the two.

## Main results

* {forward}`Matrix.toContinuousLinearMap_toLpLin_sylvesterMap`: the operator of
  $`\operatorname{sylvesterMap}(A, B, X)` is the Sylvester operator of the operators of $`A` and
  $`B`, applied to the operator of $`X`.
-/

public section

open scoped ENNReal

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The Sylvester map on matrices is the matrix form of the Sylvester operator: for every
$`p \in [1, \infty]`, the operator on $`\mathcal{l}^p` of $`A \cdot X - X \cdot B` is
{name}`ContinuousLinearMap.sylvester` of $`A` and $`B` applied to the operator of {lean}`X`, where
{lean}`A`, {lean}`B` and {lean}`X` also denote the operators of these matrices. -/
theorem toContinuousLinearMap_toLpLin_sylvesterMap (A : Matrix m m 𝕜) (B : Matrix n n 𝕜)
    (X : Matrix m n 𝕜) :
    LinearMap.toContinuousLinearMap (toLpLin p p (sylvesterMap A B X)) =
      (LinearMap.toContinuousLinearMap (toLpLin p p A)).sylvester
        (LinearMap.toContinuousLinearMap (toLpLin p p B))
        (LinearMap.toContinuousLinearMap (toLpLin p p X)) := by
  ext v : 1
  simp [toLpLin_mul_same]

end Matrix
