/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormal bases of a bilinear form

A basis $`b` is orthonormal for a bilinear form $`B` when the matrix of $`B` in $`b` is the
identity, $`\operatorname{toMatrix}_2(b, b, B) = 1`. This file records the two facts that make such
a basis useful without an inner-product-space structure:

* the coordinates of a vector are its pairings with the basis,
  $`\operatorname{repr}_b(x)(i) = B(x, b(i))`
  ({forward}`LinearMap.BilinForm.repr_apply_eq_apply_basis`);
* the matrix of a $`B`-adjoint is the transpose: if $`B(f(x), y) = B(x, g(y))`, then
  $`(\operatorname{toMatrix}(b, b, f))^\top = \operatorname{toMatrix}(b, b, g)`
  ({forward}`LinearMap.IsAdjointPair.transpose_toMatrix`, the case $`J = J' = 1` of
  {name}`isAdjointPair_toLinearMap₂`).

Such bases exist for every positive definite symmetric bilinear form on a finite-dimensional real
vector space ({forward}`LinearMap.BilinForm.exists_basis_toMatrix₂_eq_one`): this is the case of no
negative squares of Sylvester's normal form
({name}`LinearMap.BilinForm.exists_basis_toMatrix_eq_diagonal_ite_lt_sigNeg`).
In such a basis, endomorphisms preserving $`B` have orthogonal matrices, and a group of
endomorphisms closed under $`B`-adjoints becomes a transpose-stable group of matrices.
-/

public section

open Module Matrix

namespace LinearMap.BilinForm

section CommRing

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {B : LinearMap.BilinForm R M} {b : Basis ι R M}

/-- In a basis in which {lean}`B` has the identity matrix, {lean}`B` pairs two basis vectors to $`1`
or $`0`. -/
theorem apply_basis_basis_of_toMatrix₂_eq_one (hb : LinearMap.toMatrix₂ b b B = 1)
    (i j : ι) : B (b i) (b j) = if i = j then 1 else 0 := by
  rw [← LinearMap.toMatrix₂_apply b b B i j, hb, Matrix.one_apply]

/-- In a basis in which {lean}`B` has the identity matrix, the {lean}`i`-th coordinate of {lean}`x`
is {lean}`B x (b i)`. -/
theorem repr_apply_eq_apply_basis (hb : LinearMap.toMatrix₂ b b B = 1) (x : M) (i : ι) :
    b.repr x i = B x (b i) := by
  calc b.repr x i = ∑ j, b.repr x j * B (b j) (b i) := by
        simp [apply_basis_basis_of_toMatrix₂_eq_one hb]
    _ = B x (b i) := by
        conv_rhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

end CommRing

/-- *Orthonormal bases.* A positive definite symmetric bilinear form on a finite-dimensional
real vector space has a basis in which its matrix is the identity. -/
theorem exists_basis_toMatrix₂_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hpos : B.toQuadraticMap.PosDef) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, LinearMap.toMatrix₂ b b B = 1 := by
  -- This is Sylvester's normal form with no negative squares.
  obtain ⟨e, he⟩ := exists_basis_toMatrix_eq_diagonal_ite_lt_sigNeg hB
    (hB.isRefl.nondegenerate_iff_separatingLeft.2 (separatingLeft_of_anisotropic hpos.anisotropic))
  simp only [QuadraticForm.sigNeg_eq_zero_of_posDef hpos, Nat.not_lt_zero, ite_false,
    Matrix.diagonal_one] at he
  exact ⟨e, he⟩

end LinearMap.BilinForm

namespace LinearMap.IsAdjointPair

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]
  {B : LinearMap.BilinForm R M} {b : Basis ι R M} {f g : Module.End R M}

/-- *Adjoints are transposes in an orthonormal basis.* If $`B(f(x), y) = B(x, g(y))` for all $`x`
and $`y`, and {lean}`B` has the identity matrix in the basis {lean}`b`, then the matrix of {lean}`g`
in {lean}`b` is the transpose of that of {lean}`f`. -/
theorem transpose_toMatrix (h : LinearMap.IsAdjointPair B B f g)
    (hb : LinearMap.toMatrix₂ b b B = 1) :
    (LinearMap.toMatrix b b f)ᵀ = LinearMap.toMatrix b b g := by
  rw [← Matrix.toLinearMap₂_toMatrix₂ b b B, hb, ← Matrix.toLin_toMatrix b b f,
    ← Matrix.toLin_toMatrix b b g] at h
  simpa [Matrix.IsAdjointPair] using (isAdjointPair_toLinearMap₂ b b _ _ _ _).1 h

end LinearMap.IsAdjointPair
