/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv
import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Constant-coefficient elliptic operators as the Laplacian in linear coordinates

Let $`A` be a constant $`n \times n` coefficient matrix whose quadratic form satisfies
$`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` with $`0 < \lambda`. This file shows that
the operator $`u \mapsto \sum_{ij} A_{ij} \partial_i \partial_j u` is the Laplacian after a linear
change of variables whose stretching is controlled by $`\lambda` and $`\Lambda`, so that $`C^2`
solutions of $`\sum_{ij} A_{ij} \partial_i \partial_j u = 0` become harmonic functions in the new
coordinates. This reduces questions about constant-coefficient elliptic equations, such as decay
estimates on balls, to the corresponding questions for harmonic functions. The same holds for the
gradient of a solution, so that its decay on balls also follows from that of harmonic functions.

## The argument

Only the symmetric part $`S` of $`A` enters the operator, because the second derivative of $`u` is
symmetric. Let $`T = \sqrt{S}`, the positive square root of the positive definite matrix $`S`. By
the chain rule
$`\Delta (u \circ T) = \left(\sum_{ij} (T T^T)_{ij} \partial_i \partial_j u\right) \circ T`
({name}`TauCeti.laplacian_comp_toEuclideanCLE_apply`), and $`T T^T = S`. Since
$`\|T y\|^2 = y^T A y`, the map $`T` stretches lengths by at most $`\sqrt{\Lambda}` and its inverse
by at most $`1 / \sqrt{\lambda}`.

## Main declarations

* {forward}`TauCeti.PDE.exists_continuousLinearEquiv_laplacian_comp_eq`: an elliptic
  constant-coefficient operator is the Laplacian after a linear change of variables with controlled
  condition number, in which its quadratic form is the squared Euclidean norm.
* {forward}`TauCeti.PDE.harmonicOnNhd_comp_of_sum_smul_fderiv_fderiv_eq_zero`: after such a change
  of variables, a $`C^2` solution on an open set becomes a harmonic function.
* {forward}`TauCeti.PDE.harmonicOnNhd_gradient_comp_of_sum_smul_fderiv_fderiv_eq_zero`: so does the
  gradient of a scalar $`C^2` solution.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.1 (reduction of a constant-coefficient operator to the Laplacian by a linear change
  of variables).
-/

public section

open InnerProductSpace Laplacian Matrix
open scoped Gradient Topology MatrixOrder

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- *A constant-coefficient operator is the Laplacian in suitable linear coordinates.* Let {lean}`A`
be a square matrix whose quadratic form satisfies
$`\lambda \|\xi\|^2 \le \xi^T A \xi \le \Lambda \|\xi\|^2` with $`0 < \lambda`. Then there is a
continuous linear automorphism $`e` of {lean}`EuclideanSpace ℝ ι`, with $`\|e y\|^2 = y^T A y`, so
that $`\|e^{-1} x\| \le \|x\| / \sqrt{\lambda}` and $`\|e y\| \le \sqrt{\Lambda} \|y\|`, such that

$`\Delta (u \circ e)(y) = \sum_{ij} A_{ij} \partial_i \partial_j u(e(y))`

for every $`u` twice continuously differentiable near $`e(y)`. So $`u` solves
$`\sum_{ij} A_{ij} \partial_i \partial_j u = 0` exactly when $`u \circ e` is harmonic, and on the
Fourier side the symbol $`\xi^T A \xi` of the operator becomes $`\|e \xi\|^2`. One can take $`e` to
be the square root of the symmetric part of {lean}`A`; only the symmetric part matters, since the
second derivative of $`u` is symmetric. -/
theorem exists_continuousLinearEquiv_laplacian_comp_eq {A : Matrix ι ι ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hA : ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ ι, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) :
    ∃ e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι, (∀ y, ‖e y‖ ^ 2 = A.toQuadraticForm' y) ∧
      (∀ x, ‖e.symm x‖ ≤ (√lam)⁻¹ * ‖x‖) ∧ (∀ y, ‖e y‖ ≤ √Lam * ‖y‖) ∧
      ∀ (u : EuclideanSpace ℝ ι → F) (y : EuclideanSpace ℝ ι), ContDiffAt ℝ 2 u (e y) →
        Δ (u ∘ e) y = ∑ i, ∑ j, A i j •
          fderiv ℝ (fderiv ℝ u) (e y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  set S := coefficientSymmetricPart A
  have hSq : ∀ ξ : EuclideanSpace ℝ ι, S.toQuadraticForm' ξ = A.toQuadraticForm' ξ :=
    toQuadraticForm'_coefficientSymmetricPart A
  have hS : S.PosDef := by
    refine Matrix.PosDef.of_toQuadraticForm' (coefficientSymmetricPart_isSymm A) fun x hx => ?_
    have h := hA (WithLp.toLp 2 x)
    have hx' : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.2 (by simpa using hx)
    have := hSq (WithLp.toLp 2 x)
    rw [this]
    nlinarith [sq_pos_of_pos hx']
  -- `T = √S` is symmetric, invertible, and `Tᵀ T = T Tᵀ = S`.
  set T := CFC.sqrt S
  have hT : T.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hTT : T * T = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hTt : Tᵀ = T := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hT.isHermitian.eq
  have hdet : T.det ≠ 0 := by
    have : T.det = √S.det := by simpa using hS.posSemidef.det_sqrt
    rw [this]
    exact (Real.sqrt_pos.2 hS.det_pos).ne'
  set e := T.toEuclideanCLE hdet
  have hnorm : ∀ y, ‖e y‖ ^ 2 = A.toQuadraticForm' y := fun y => by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin T 1 y
    rw [Matrix.toEuclideanCLE_apply, ← real_inner_self_eq_norm_sq, ← hSq, ← hTT]
    simpa [Matrix.toQuadraticForm'_apply, EuclideanSpace.inner_eq_star_dotProduct, hTt,
      dotProduct_comm] using h
  refine ⟨e, hnorm, fun x => ?_, fun y => ?_, fun u y hu => ?_⟩
  · exact e.norm_symm_apply_le_inv_sqrt_mul_norm hlam (fun y => (hnorm y).symm ▸ hA y) x
  · exact (Real.le_sqrt_of_sq_le ((hnorm y).le.trans (hA' y))).trans_eq
      (by rw [Real.sqrt_mul_sq, abs_norm])
  · -- Only the symmetric part of `A` enters, because the second derivative is symmetric.
    have hsymm := hu.isSymmSndFDerivAt (by simp)
    rw [laplacian_comp_toEuclideanCLE_apply, hTt, hTT]
    simp only [S, coefficientSymmetricPart_apply, div_eq_mul_inv, add_mul, add_smul,
      Finset.sum_add_distrib]
    set H := fderiv ℝ (fderiv ℝ u) (e y)
    rw [Finset.sum_comm (f := fun i j => (A j i * 2⁻¹) • H (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsymm (EuclideanSpace.single j 1), ← add_smul]
    ring_nf

variable {A : Matrix ι ι ℝ}

/-- *Solutions become harmonic after the change of variables.* If {lean}`e` is a continuous linear
automorphism with
$`\Delta (u \circ e) = \left(\sum_{ij} A_{ij} \partial_i \partial_j u\right) \circ e` for every
{lean}`u` that is $`C^2` at the relevant point, as provided by
{name}`exists_continuousLinearEquiv_laplacian_comp_eq`, then a $`C^2` solution of
$`\sum_{ij} A_{ij} \partial_i \partial_j u = 0` on an open set {lean}`s` becomes harmonic on
{lean}`e ⁻¹' s`. -/
theorem harmonicOnNhd_comp_of_sum_smul_fderiv_fderiv_eq_zero
    {e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι}
    (he : ∀ (u : EuclideanSpace ℝ ι → F) (y : EuclideanSpace ℝ ι), ContDiffAt ℝ 2 u (e y) →
      Δ (u ∘ e) y = ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ u) (e y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {s : Set (EuclideanSpace ℝ ι)} (hs : IsOpen s) {u : EuclideanSpace ℝ ι → F}
    (hu : ContDiffOn ℝ 2 u s)
    (hLu : ∀ x ∈ s, ∑ i, ∑ j, A i j •
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) :
    HarmonicOnNhd (u ∘ e) (e ⁻¹' s) := by
  intro y hy
  refine ⟨(hu.contDiffAt (hs.mem_nhds hy)).comp y e.contDiff.contDiffAt, ?_⟩
  filter_upwards [(hs.preimage e.continuous).mem_nhds hy] with z hz
  rw [he u z (hu.contDiffAt (hs.mem_nhds hz)), hLu _ hz, Pi.zero_apply]

/-- *The gradient of a solution becomes harmonic after the change of variables.* If {lean}`e` is a
continuous linear automorphism with
$`\Delta (u \circ e) = \left(\sum_{ij} A_{ij} \partial_i \partial_j u\right) \circ e` for every
scalar {lean}`u` that is $`C^2` at the relevant point, as provided by
{name}`exists_continuousLinearEquiv_laplacian_comp_eq`, and {lean}`u` is a scalar $`C^2` solution of
$`\sum_{ij} A_{ij} \partial_i \partial_j u = 0` on an open set {lean}`s`, then $`\nabla u \circ e`
is harmonic on {lean}`e ⁻¹' s`: it is the image of the gradient of the harmonic $`u \circ e` under
the adjoint of $`e^{-1}`. -/
theorem harmonicOnNhd_gradient_comp_of_sum_smul_fderiv_fderiv_eq_zero
    {e : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι}
    (he : ∀ (u : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι), ContDiffAt ℝ 2 u (e y) →
      Δ (u ∘ e) y = ∑ i, ∑ j, A i j •
        fderiv ℝ (fderiv ℝ u) (e y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    {s : Set (EuclideanSpace ℝ ι)} (hs : IsOpen s) {u : EuclideanSpace ℝ ι → ℝ}
    (hu : ContDiffOn ℝ 2 u s)
    (hLu : ∀ x ∈ s, ∑ i, ∑ j, A i j •
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0) :
    HarmonicOnNhd (∇ u ∘ e) (e ⁻¹' s) := by
  have hh := (harmonicOnNhd_comp_of_sum_smul_fderiv_fderiv_eq_zero he hs hu hLu).gradient
  intro y hy
  refine (harmonicAt_congr_nhds ?_).2 ((hh y hy).comp_CLM
    (ContinuousLinearMap.adjoint (e.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)))
  filter_upwards [(hs.preimage e.continuous).mem_nhds hy] with z hz
  have hdz : DifferentiableAt ℝ u (e z) :=
    (hu.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hz)
  refine ext_inner_right ℝ fun v => ?_
  rw [Function.comp_apply, Function.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_gradient_left, inner_gradient_left, fderiv_comp z hdz e.differentiableAt, e.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    e.apply_symm_apply]

end PDE

end TauCeti
