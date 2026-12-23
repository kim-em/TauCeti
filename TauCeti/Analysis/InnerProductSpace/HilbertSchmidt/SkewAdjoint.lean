/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert–Schmidt norms of skew-adjoint operators in dimensions two and three

In dimensions two and three a skew-adjoint operator is described by a single scalar or a single
vector, and its Hilbert–Schmidt norm is $`\sqrt{2}` times the size of that datum:

* In an oriented Euclidean plane, every skew-adjoint operator is a multiple $`c J` of the quarter
  turn $`J` ({name}`Orientation.sub_adjoint_eq_neg_trace_smul_rightAngleRotation`), and
  $`\|c J\|_{HS}^2 = 2 c^2` ({forward}`Orientation.sq_hilbertSchmidtNorm_smul_rightAngleRotation`),
  since $`J` is an isometry of a space of dimension two.
* In Euclidean three-space, every skew-adjoint operator is the cross product
  $`v \mapsto \omega \times v` with a vector $`\omega`
  ({name}`TauCeti.sub_adjoint_apply_eq_euclideanCrossProduct`), and
  $`\|v \mapsto \omega \times v\|_{HS}^2 = 2 \|\omega\|^2`
  ({forward}`TauCeti.sq_hilbertSchmidtNorm_eq_of_apply_eq_euclideanCrossProduct`), by Lagrange's
  identity $`\|\omega \times v\|^2 = \|\omega\|^2 \|v\|^2 - \langle \omega, v \rangle^2` summed over
  an orthonormal basis.

For the derivative $`A = \nabla u` of a vector field, $`A - A^\dagger` is the vorticity tensor, and
these identities compare its Hilbert–Schmidt norm with the scalar vorticity
$`\omega = \partial_1 u_2 - \partial_2 u_1` in the plane and with the vorticity vector
$`\omega = \operatorname{curl}(u)` in space.

## Main results

* {forward}`Orientation.hilbertSchmidtNorm_rightAngleRotation`: $`\|J\|_{HS} = \sqrt{2}`.
* {forward}`Orientation.sq_hilbertSchmidtNorm_smul_rightAngleRotation`: $`\|c J\|_{HS}^2 = 2 c^2`.
* {forward}`TauCeti.sq_hilbertSchmidtNorm_eq_of_apply_eq_euclideanCrossProduct`: if
  $`A v = \omega \times v` for every $`v`, then $`\|A\|_{HS}^2 = 2 \|\omega\|^2`.
-/

public section

open ContinuousLinearMap Module
open scoped InnerProductSpace Matrix

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
  (o : Orientation ℝ E (Fin 2))

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

local notation "J" => (o.rightAngleRotation : E →L[ℝ] E)

/-- The quarter turn of an oriented plane has Hilbert–Schmidt norm $`\sqrt{2}`. -/
@[simp]
theorem hilbertSchmidtNorm_rightAngleRotation :
    (J).hilbertSchmidtNorm = √2 := by
  rw [← (J).comp_id, hilbertSchmidtNorm_isometry_comp _ fun x ↦ by simp, hilbertSchmidtNorm_id,
    (Fact.out : finrank ℝ E = 2), Nat.cast_ofNat]

/-- The squared Hilbert–Schmidt norm of a multiple of the quarter turn of an oriented plane:
$`\|c J\|_{HS}^2 = 2 c^2`. -/
theorem sq_hilbertSchmidtNorm_smul_rightAngleRotation (c : ℝ) :
    (c • J).hilbertSchmidtNorm ^ 2 = 2 * c ^ 2 := by
  rw [hilbertSchmidtNorm_smul, hilbertSchmidtNorm_rightAngleRotation, mul_pow, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt zero_le_two, mul_comm]

end Orientation

namespace TauCeti

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- *The Hilbert–Schmidt norm of an infinitesimal rotation of $`\mathbb{R}^3`.* If
$`A v = \omega \times v` for every $`v`, then $`\|A\|_{HS}^2 = 2 \|\omega\|^2`. -/
theorem sq_hilbertSchmidtNorm_eq_of_apply_eq_euclideanCrossProduct {A : ℝ³ →L[ℝ] ℝ³} {ω : ℝ³}
    (h : ∀ v, A v = euclideanCrossProduct ω v) : A.hilbertSchmidtNorm ^ 2 = 2 * ‖ω‖ ^ 2 := by
  rw [A.sq_hilbertSchmidtNorm_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [h, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cross_apply]
  ring

end TauCeti
