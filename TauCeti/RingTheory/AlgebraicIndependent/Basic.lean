/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear combinations of algebraically independent families

If the linear combinations $`i \mapsto \sum_j C_{ij} \cdot x_j` formed from a matrix
$`C : \operatorname{Matrix}(\iota, \kappa, R)` in an $`R`-algebra $`A` are algebraically independent
over $`R`, then the rows of $`C` are $`R`-linearly independent
({forward}`AlgebraicIndependent.linearIndependent_row`).

## Main results

* {forward}`AlgebraicIndependent.linearIndependent_row`: algebraic independence of
  $`i \mapsto \sum_j C_{ij} \cdot x_j` implies
  $`\operatorname{LinearIndependent}(R, \operatorname{row}(C))`.
-/

public section

namespace AlgebraicIndependent

/-- If the linear combinations $`i \mapsto \sum_j C_{ij} \cdot x_j` in an {lean}`R`-algebra
{lean}`A` are algebraically independent over {lean}`R`, then the rows of {lean}`C` are
{lean}`R`-linearly independent. -/
theorem linearIndependent_row {ι κ R A : Type*} [Fintype κ] [CommRing R] [CommRing A]
    [Algebra R A] {C : Matrix ι κ R} {x : κ → A}
    (hy : AlgebraicIndependent R fun i ↦ ∑ j, C i j • x j) :
    LinearIndependent R C.row :=
  hy.linearIndependent.row_of_sum_smul

end AlgebraicIndependent
