/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bilinear forms of matrices under permutation representations

Precomposing a bilinear form on the free module $`R[I]` with the linearized monoid actions
{name}`Representation.ofMulAction` of $`g \in \Gamma` and of $`h \in \Delta` (both acting on $`I`)
corresponds to reindexing its matrix in the standard basis {name}`MonoidAlgebra.basis` of $`R[I]`
by $`(g \cdot \cdot)` on rows and $`(h \cdot \cdot)` on columns. In particular, a matrix invariant
under the action of $`g` on rows and $`h` on columns yields a bilinear form preserved by these
linearized actions of $`g` and $`h`. This holds for monoid actions over any commutative
semiring, without assuming that the action maps are bijective.

## Main results

* {forward}`LinearMap.BilinForm.toMatrix_comp_ofMulAction`: the matrix of a bilinear form
  precomposed with {name}`Representation.ofMulAction` is the submatrix reindexed by the actions.
* {forward}`Matrix.toBilin_comp_ofMulAction`: precomposing the bilinear form {name}`Matrix.toBilin`
  of a matrix $`A` in the standard basis {name}`MonoidAlgebra.basis` with
  {name}`Representation.ofMulAction` gives the bilinear form of the {name}`Matrix.submatrix` of
  $`A` reindexed by $`(g \cdot \cdot)` and $`(h \cdot \cdot)`.
* {forward}`Matrix.toBilin_comp_ofMulAction_eq_self_iff`: precomposing {name}`Matrix.toBilin` with
  {name}`Representation.ofMulAction` fixes the form if and only if the matrix is invariant under the
  corresponding index actions.
* {forward}`Matrix.toBilin_ofMulAction`: pointwise invariance of the bilinear form
  {name}`Matrix.toBilin` of $`A` in the standard basis under {name}`Representation.ofMulAction`
  when $`A (g \cdot i) (h \cdot j) = A i j`.
-/

public section

open MonoidAlgebra Representation

variable {R Γ Δ I : Type*} [CommSemiring R] [Monoid Γ] [MulAction Γ I]
  [Monoid Δ] [MulAction Δ I] [Fintype I] [DecidableEq I]

namespace LinearMap.BilinForm

/-- Precomposing a bilinear form on $`R[I]` with linearized monoid actions reindexes its matrix in
the standard basis by the actions on rows and columns. -/
@[simp]
theorem toMatrix_comp_ofMulAction (B : LinearMap.BilinForm R R[I]) (g : Γ) (h : Δ) :
    (B.comp (ofMulAction R Γ I g) (ofMulAction R Δ I h)).toMatrix (MonoidAlgebra.basis I R) =
      (B.toMatrix (MonoidAlgebra.basis I R)).submatrix (g • ·) (h • ·) := by
  ext i j
  simp [MonoidAlgebra.basis_apply]

end LinearMap.BilinForm

namespace Matrix

/-- Precomposing {lean}`Matrix.toBilin (MonoidAlgebra.basis I R) A` with linearized monoid actions
gives the bilinear form of the reindexed matrix {lean}`A.submatrix (g • ·) (h • ·)`. -/
@[simp]
theorem toBilin_comp_ofMulAction (A : Matrix I I R) (g : Γ) (h : Δ) :
    (toBilin (MonoidAlgebra.basis I R) A).comp
        (ofMulAction R Γ I g) (ofMulAction R Δ I h) =
      toBilin (MonoidAlgebra.basis I R) (A.submatrix (g • ·) (h • ·)) := by
  apply (LinearMap.BilinForm.toMatrix (MonoidAlgebra.basis I R)).injective
  simp

/-- Precomposing {lean}`Matrix.toBilin (MonoidAlgebra.basis I R) A` with linearized monoid actions
fixes the bilinear form if and only if {lean}`A` is invariant under the corresponding action on rows
and columns. -/
theorem toBilin_comp_ofMulAction_eq_self_iff (A : Matrix I I R) (g : Γ) (h : Δ) :
    (toBilin (MonoidAlgebra.basis I R) A).comp
        (ofMulAction R Γ I g) (ofMulAction R Δ I h) =
      toBilin (MonoidAlgebra.basis I R) A ↔
    ∀ i j, A (g • i) (h • j) = A i j := by
  simp only [toBilin_comp_ofMulAction, EmbeddingLike.apply_eq_iff_eq, ← Matrix.ext_iff,
    Matrix.submatrix_apply]

/-- A matrix invariant under the action of {lean}`g` on its row indices and {lean}`h` on its column
indices induces a bilinear form preserved by {lean}`ofMulAction R Γ I g` and
{lean}`ofMulAction R Δ I h`. The action maps need not be bijective. -/
theorem toBilin_ofMulAction (A : Matrix I I R) {g : Γ} {h : Δ}
    (hact : ∀ i j, A (g • i) (h • j) = A i j) (x y : R[I]) :
    toBilin (MonoidAlgebra.basis I R) A
        (ofMulAction R Γ I g x) (ofMulAction R Δ I h y) =
      toBilin (MonoidAlgebra.basis I R) A x y := by
  rw [← LinearMap.BilinForm.comp_apply, (toBilin_comp_ofMulAction_eq_self_iff A g h).mpr hact]

end Matrix
