/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.BilinearForm.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# Real orthonormal bases and sesquilinear complexification

For a finite real orthonormal basis $`e` of a real inner product space $`V`, the coordinate bilinear
form {name}`Matrix.toLinearMapₛₗ₂` of the identity matrix $`1`, for {name}`starRingEnd`
$`\mathbb{R}` and the basis {name}`OrthonormalBasis.toBasis` of $`e` (written e.toBasis) on both
sides making $`e` orthonormal is the inner product {name}`innerₗ` $`V`
({forward}`OrthonormalBasis.toLinearMapₛₗ₂_real`), and the
Hermitian form {name}`Matrix.toLinearMapₛₗ₂` of the identity matrix $`1`, for {name}`starRingEnd`
$`\mathbb{C}` and the basis {name}`Module.Basis.baseChange` $`\mathbb{C}` of
{name}`OrthonormalBasis.toBasis` of $`e` (written e.toBasis.baseChange ℂ) on both sides making its
complexified basis orthonormal is the sesquilinear complexification
{name}`LinearMap.BilinForm.sesqComplexification` of {name}`innerₗ` $`V` (written (innerₗ
V).sesqComplexification) ({forward}`OrthonormalBasis.toLinearMapₛₗ₂_baseChange_complex`).

## Main results

* {forward}`OrthonormalBasis.toLinearMapₛₗ₂_real`: {name}`OrthonormalBasis.toBasis` of $`e` (written
  e.toBasis) has coordinate bilinear form {name}`innerₗ` $`V`.
* {forward}`OrthonormalBasis.toLinearMapₛₗ₂_baseChange_complex`: {name}`Module.Basis.baseChange` to
  $`\mathbb{C}` of {name}`OrthonormalBasis.toBasis` of $`e` (written e.toBasis.baseChange ℂ) has
  coordinate Hermitian form {name}`LinearMap.BilinForm.sesqComplexification` of {name}`innerₗ` $`V`
  (written (innerₗ V).sesqComplexification).
-/

public section

namespace OrthonormalBasis

open scoped RealInnerProductSpace

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype I] [DecidableEq I] (e : OrthonormalBasis I ℝ V)

/-- *A real orthonormal basis is orthonormal for {lean}`innerₗ V`.* -/
theorem toLinearMapₛₗ₂_real :
    Matrix.toLinearMapₛₗ₂ (starRingEnd ℝ) e.toBasis e.toBasis (1 : Matrix I I ℝ) = innerₗ V := by
  refine LinearMap.ext_basis e.toBasis e.toBasis fun i j ↦ ?_
  rw [Matrix.toLinearMapₛₗ₂_apply_basis, Matrix.one_apply, innerₗ_apply_apply,
    OrthonormalBasis.coe_toBasis, e.inner_eq_ite]

/-- *A complexified real orthonormal basis is orthonormal for
{lean}`LinearMap.BilinForm.sesqComplexification (innerₗ V)`.* -/
theorem toLinearMapₛₗ₂_baseChange_complex :
    Matrix.toLinearMapₛₗ₂ (starRingEnd ℂ) (e.toBasis.baseChange ℂ) (e.toBasis.baseChange ℂ)
        (1 : Matrix I I ℂ) =
      LinearMap.BilinForm.sesqComplexification (innerₗ V) := by
  refine LinearMap.ext_basis (e.toBasis.baseChange ℂ) (e.toBasis.baseChange ℂ) fun i j ↦ ?_
  rw [Matrix.toLinearMapₛₗ₂_apply_basis, Matrix.one_apply, Module.Basis.baseChange_apply,
    Module.Basis.baseChange_apply, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
    map_one, one_mul, one_mul, innerₗ_apply_apply, OrthonormalBasis.coe_toBasis, e.inner_eq_ite]
  split_ifs <;> simp

end OrthonormalBasis
