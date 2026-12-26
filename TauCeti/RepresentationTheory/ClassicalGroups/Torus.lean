/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The diagonal torus in the standard representation

The *diagonal torus* {name}`TauCeti.diagonalTorus` (applied to $`k` and $`n`) of
$`\operatorname{GL}(n, k)`, the subgroup of invertible diagonal matrices, is built in
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic`, where its three
descriptions — as the range of {name}`Matrix.GeneralLinearGroup.diagonal`, by diagonality of the
matrix, and as its own centralizer — are proved. What is recorded here is its action on the
coordinate lines $`k \cdot e_i` of the standard representation: every torus element scales $`e_i` by
its $`i`-th diagonal entry ({forward}`TauCeti.stdRep_apply_basisFun_of_mem_diagonalTorus`), so each
line is stable ({forward}`TauCeti.map_stdRep_span_basisFun`).

Over a general $`k` these lines are not yet the _weight spaces_ of the torus: that identification
needs the coordinate characters to be pairwise distinct, and it fails outright when the torus is
trivial, as it is over $`\mathbb{F}_2` ({name}`TauCeti.diagonalTorus_eq_bot`).

## Main statements

* {forward}`TauCeti.map_stdRep_span_basisFun`: the coordinate lines of the standard representation
  are stable under the diagonal torus.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
-/

public section

open Matrix

universe u

namespace TauCeti

variable {k : Type u} [CommRing k] {n : ℕ}

/-- An element of the diagonal torus scales the standard basis vector $`e_i` by its $`(i, i)` matrix
entry, the {lean}`i`-th coordinate character of the torus read off
{name}`Matrix.GeneralLinearGroup.diagonal` through {name}`TauCeti.diagonalTorusEquiv`. This is an
eigen-relation rather than an eigenvector statement: over the zero ring $`e_i` itself vanishes. -/
theorem stdRep_apply_basisFun_of_mem_diagonalTorus {g : GL (Fin n) k}
    (hg : g ∈ diagonalTorus k n) (i : Fin n) :
    stdRep k n g (Pi.basisFun k (Fin n) i) =
      (g : Matrix (Fin n) (Fin n) k) i i • Pi.basisFun k (Fin n) i := by
  obtain ⟨t, rfl⟩ := mem_diagonalTorus_iff_exists_diagGL.mp hg
  rw [stdRep_diagGL_apply_basisFun, GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply_eq]

/-- Each coordinate line of the standard representation is stable under the diagonal torus, a
torus element acting on it by the invertible scalar given by its {lean}`i`-th diagonal entry. -/
theorem map_stdRep_span_basisFun {g : GL (Fin n) k} (hg : g ∈ diagonalTorus k n) (i : Fin n) :
    Submodule.map (stdRep k n g) (Submodule.span k {Pi.basisFun k (Fin n) i}) =
      Submodule.span k {Pi.basisFun k (Fin n) i} := by
  rw [Submodule.map_span, Set.image_singleton, stdRep_apply_basisFun_of_mem_diagonalTorus hg i]
  exact Submodule.span_singleton_smul_eq (isUnit_apply_of_isDiag
    (mem_diagonalTorus_iff.mp hg) i) _

end TauCeti
