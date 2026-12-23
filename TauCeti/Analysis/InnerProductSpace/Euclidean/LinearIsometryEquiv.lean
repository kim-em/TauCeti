/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# The matrix of a linear isometry equivalence of real Euclidean spaces

Write $`a_{ki} = (A e_i)_k` for the matrix of a linear isometry equivalence $`A` of real Euclidean
spaces in the standard bases $`e_i`. Since $`A` preserves inner products, $`a` is an orthogonal
matrix: its transpose is the matrix of $`A^{-1}`, and its columns and its rows are orthonormal. The
columns are orthonormal already when $`A` is only a linear isometry. These are the coordinate
identities used when a rotation of $`\mathbb{R}^n` acts on tensors written in the standard basis,
such as the coefficients of a metric.

## Main results

* {forward}`LinearIsometryEquiv.apply_single_apply_eq_symm_apply_single`:
  $`a_{ki} = (A^{-1} e_k)_i`, the transpose of $`a` is the matrix of $`A^{-1}`.
* {forward}`LinearIsometry.sum_apply_single_mul_apply_single`: the columns of $`a` are orthonormal,
  $`\Sigma_k a_{ki} a_{kj} = \delta_{ij}`; this needs only a linear isometry, not an equivalence.
* {forward}`LinearIsometryEquiv.sum_apply_single_mul_apply_single_transpose`: the rows of $`a` are
  orthonormal, $`\Sigma_i a_{ki} a_{li} = \delta_{kl}`.
-/

public section

namespace LinearIsometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The columns of the matrix $`a_{ki} = (A e_i)_k` of a linear isometry {lean}`A` of real Euclidean
spaces are orthonormal: $`\sum_k a_{ki} a_{kj} = \langle A e_i, A e_j \rangle = \delta_{ij}`. -/
theorem sum_apply_single_mul_apply_single
    (A : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ κ) (i j : ι) :
    ∑ k, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single j 1) k =
      if i = j then 1 else 0 := by
  have h := A.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [PiLp.inner_apply, EuclideanSpace.inner_single_left, PiLp.single_apply] at h
  simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end LinearIsometry

namespace LinearIsometryEquiv

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The matrix $`a_{ki} = (A e_i)_k` of a linear isometry equivalence {lean}`A` of real Euclidean
spaces has transpose the matrix of $`A^{-1}`:
$`a_{ki} = \langle A e_i, e_k \rangle = \langle e_i, A^{-1} e_k \rangle`. -/
theorem apply_single_apply_eq_symm_apply_single [DecidableEq κ]
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (i : ι) (k : κ) :
    A (EuclideanSpace.single i 1) k = A.symm (EuclideanSpace.single k 1) i := by
  have h := A.inner_map_eq_flip (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  simpa only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul, conj_trivial] using h

/-- The rows of the matrix $`a_{ki} = (A e_i)_k` of a linear isometry equivalence {lean}`A` of real
Euclidean spaces are orthonormal: $`\Sigma_i a_{ki} a_{li} = \delta_{kl}`, as the rows of $`a` are
the columns of the matrix of $`A^{-1}`
({name}`LinearIsometryEquiv.apply_single_apply_eq_symm_apply_single`). -/
theorem sum_apply_single_mul_apply_single_transpose [DecidableEq κ]
    (A : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (k l : κ) :
    ∑ i, A (EuclideanSpace.single i 1) k * A (EuclideanSpace.single i 1) l =
      if k = l then 1 else 0 := by
  simp only [A.apply_single_apply_eq_symm_apply_single _ k,
    A.apply_single_apply_eq_symm_apply_single _ l]
  exact A.symm.toLinearIsometry.sum_apply_single_mul_apply_single k l

end LinearIsometryEquiv
