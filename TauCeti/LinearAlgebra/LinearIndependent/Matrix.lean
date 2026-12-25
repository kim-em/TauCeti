/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear independence of matrix rows from linear combinations

If the linear combinations $`i \mapsto \sum_{j} C(i, j) \cdot x(j)` formed from a matrix
{forward_lean}`(C : Matrix ι κ R)` and a finite family $`x : \kappa \to M` are $`R`-linearly
independent, then the rows {name}`Matrix.row` $`C` of $`C` are $`R`-linearly independent
({forward}`LinearIndependent.row_of_sum_smul`).

## Main results

* {forward}`LinearIndependent.row_of_sum_smul`: linear independence of
  $`i \mapsto \sum_{j} C(i, j) \cdot x(j)` implies {name}`LinearIndependent` $`R`
  ({name}`Matrix.row` $`C`).
-/

public section

namespace LinearIndependent

/-- If the linear combinations $`i \mapsto \sum_{j} C(i, j) \cdot x(j)` in an {lean}`R`-module
{lean}`M` are {lean}`R`-linearly independent, then the rows of {lean}`C` are {lean}`R`-linearly
independent. -/
theorem row_of_sum_smul {ι κ R M : Type*} [Fintype κ] [Semiring R] [AddCommMonoid M] [Module R M]
    {C : Matrix ι κ R} {x : κ → M}
    (hy : LinearIndependent R fun i ↦ ∑ j, C i j • x j) :
    LinearIndependent R C.row :=
  LinearIndependent.of_comp (Fintype.linearCombination R x)
    (by simpa [Function.comp_def, Fintype.linearCombination_apply] using hy)

end LinearIndependent
