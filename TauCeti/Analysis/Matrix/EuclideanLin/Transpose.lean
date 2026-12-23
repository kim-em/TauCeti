/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.EuclideanLin
import scripts.DocRoles

set_option doc.verso true

/-!
# Moving a matrix across the inner product of Euclidean space

The linear map of a matrix $`L` on Euclidean space has the adjoint given by the conjugate transpose
$`L^H` ({name}`Matrix.toEuclideanLin_conjTranspose_eq_adjoint`), so $`L` moves across the inner
product as $`L^H`: $`\langle a, L u \rangle = \langle L^H a, u \rangle`. For a real matrix
$`L^H = L^T`.

## Main results

* {forward}`Matrix.inner_toEuclideanLin_eq_inner_conjTranspose`:
  $`\langle a, L u \rangle = \langle L^H a, u \rangle`.
* {forward}`Matrix.inner_toEuclideanLin_eq_inner_transpose`:
  $`\langle a, L u \rangle = \langle L^T a, u \rangle` for a real matrix.
* {forward}`Matrix.adjoint_toEuclideanLin_eq_toEuclideanLin_transpose`: the adjoint of the map of a
  real matrix $`L` is the map of $`L^T`.
* {forward}`Matrix.norm_toEuclideanLin_sq_sub_norm_sq`:
  $`\|L u\|^2 - \|u\|^2 = \operatorname{re} \langle (L^H L - 1) u, u \rangle`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A matrix {lean}`L` moves across the inner product of Euclidean space as its conjugate transpose:
$`\langle a, L u \rangle = \langle L^H a, u \rangle`. -/
theorem inner_toEuclideanLin_eq_inner_conjTranspose (L : Matrix m n 𝕜)
    (a : EuclideanSpace 𝕜 m) (u : EuclideanSpace 𝕜 n) :
    ⟪a, L.toEuclideanLin u⟫_𝕜 = ⟪Lᴴ.toEuclideanLin a, u⟫_𝕜 := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- A real matrix {lean}`L` moves across the inner product of Euclidean space as its transpose:
$`\langle a, L u \rangle = \langle L^T a, u \rangle`. -/
theorem inner_toEuclideanLin_eq_inner_transpose (L : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (u : EuclideanSpace ℝ n) :
    ⟪a, L.toEuclideanLin u⟫_ℝ = ⟪Lᵀ.toEuclideanLin a, u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_inner_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The adjoint of the Euclidean map of a real matrix {lean}`L` is the map of its transpose $`L^T`.
-/
@[simp]
theorem adjoint_toEuclideanLin_eq_toEuclideanLin_transpose (L : Matrix m n ℝ) :
    LinearMap.adjoint L.toEuclideanLin = Lᵀ.toEuclideanLin := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]

omit [DecidableEq m] in
/-- The defect $`\|L u\|^2 - \|u\|^2` of a matrix from an isometry is the quadratic form of
{lean}`Lᴴ * L - 1` at {lean}`u`. -/
theorem norm_toEuclideanLin_sq_sub_norm_sq (L : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    ‖L.toEuclideanLin u‖ ^ 2 - ‖u‖ ^ 2 = RCLike.re ⟪(Lᴴ * L - 1).toEuclideanLin u, u⟫_𝕜 := by
  classical
  have h := congrArg RCLike.re (L.inner_toEuclideanLin_toEuclideanLin 1 u)
  simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, inner_self_eq_norm_sq] at h
  rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, toLpLin_one,
    LinearMap.id_apply, inner_self_eq_norm_sq, h, inner_re_symm]

end Matrix
