/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Deriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Spatial derivatives of symbols in a direction

The coordinate spatial derivatives $`\partial_{x_j}` of a symbol
({name}`TauCeti.Symbol.spatialDeriv`) combine into the spatial derivative in an arbitrary direction
$`v`, $`\partial_{x, v} a = \sum_j v_j \partial_{x_j} a`
({forward}`TauCeti.Symbol.lineSpatialDeriv`). It is a symbol of the same order, whose coefficient at
$`(x, \xi)` is the derivative of $`y \mapsto a(y, \xi)` at $`x` in the direction $`v`
({forward}`TauCeti.Symbol.coefficient_lineSpatialDeriv`); along a basis vector it is
$`\partial_{x_j} a` ({forward}`TauCeti.Symbol.lineSpatialDeriv_single`). It preserves estimates
uniform in the position ({forward}`TauCeti.Symbol.IsUniform.lineSpatialDeriv`).
-/

public section

noncomputable section

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-- The spatial derivative $`\partial_{x, v} a = \sum_j v_j \partial_{x_j} a` of a symbol in the
direction {lean}`v`, again a symbol of order {lean}`m`. -/
def lineSpatialDeriv (v : CoordinateSpace n) : Symbol n V W m →ₗ[ℂ] Symbol n V W m :=
  ∑ j, ((v j : ℝ) : ℂ) • spatialDeriv j

theorem lineSpatialDeriv_apply (v : CoordinateSpace n) (a : Symbol n V W m) :
    lineSpatialDeriv v a = ∑ j, ((v j : ℝ) : ℂ) • spatialDeriv j a := by
  simp only [lineSpatialDeriv, LinearMap.sum_apply, LinearMap.smul_apply]

/-- $`\partial_{x, v} a(x, \xi)` is the derivative of $`y \mapsto a(y, \xi)` at {lean}`x` in the
direction {lean}`v`. -/
@[simp]
theorem coefficient_lineSpatialDeriv (v : CoordinateSpace n) (a : Symbol n V W m)
    (x ξ : CoordinateSpace n) :
    (lineSpatialDeriv v a).coefficient (x, ξ) = fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x v := by
  simp only [lineSpatialDeriv_apply, coefficient_sum, Finset.sum_apply, coefficient_smul,
    Pi.smul_apply]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    fderiv_coefficient_single, Complex.coe_smul]

/-- Along the {lean}`j`-th basis vector $`e_j`, $`\partial_{x, e_j} a` is the coordinate derivative
$`\partial_{x_j} a`. -/
@[simp]
theorem lineSpatialDeriv_single (j : Fin n) (a : Symbol n V W m) :
    lineSpatialDeriv (EuclideanSpace.single j 1) a = spatialDeriv j a := by
  refine Symbol.ext (funext fun ⟨x, ξ⟩ ↦ ?_)
  rw [coefficient_lineSpatialDeriv, fderiv_coefficient_single]

theorem IsUniform.lineSpatialDeriv {a : Symbol n V W m} (ha : a.IsUniform)
    (v : CoordinateSpace n) : (lineSpatialDeriv v a).IsUniform := by
  rw [lineSpatialDeriv_apply]
  exact IsUniform.sum fun j _ ↦ (ha.spatialDeriv j).smul _

end Symbol

end TauCeti
