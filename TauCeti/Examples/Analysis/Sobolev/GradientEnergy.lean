/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.FDeriv.Hessian.Energy
import scripts.DocRoles

set_option doc.verso true

/-!
# The solenoidal gradient-energy identity fails for gradient fields

The solenoidal identity
$`\|\nabla u\|^2_{L^2} = \tfrac{1}{2} \|\nabla u - (\nabla u)^\dagger\|^2_{L^2}` of
{name (scope := "TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy")}`TauCeti.IsSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two`
needs $`\operatorname{div}(u) = 0`. Here and below, the $`L^2` norm of an operator field is the
$`L^2` norm of its pointwise Hilbert–Schmidt norm, $`\|A\|^2_{L^2} = \int \|A(x)\|_{HS}^2 \, d\mu`.
For the gradient field $`u = \nabla\varphi` of a nonzero compactly supported $`C^2` function
$`\varphi`, whose derivative is the Hessian $`D^2\varphi`:

* the right side $`\tfrac{1}{2} \|D^2\varphi - (D^2\varphi)^\dagger\|^2_{L^2}` is zero, because
  $`D^2\varphi` is self-adjoint ({name}`ContDiffAt.isSelfAdjoint_hessianOperator`);
* the left side $`\|D^2\varphi\|^2_{L^2}` is positive when $`E` has positive dimension and $`\mu` is
  positive on open sets and finite on compact sets
  ({name}`ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_pos`). For an additive Haar
  measure it equals $`\|\Delta\varphi\|^2_{L^2}`
  ({name (scope := "TauCeti.Analysis.InnerProductSpace.Laplacian.HessianEnergy")}`ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_eq_integral_laplacian_sq`).

Hence {forward}`ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two`: the
identity fails for every such $`\varphi`, and
{forward (full := TauCeti.Examples.GradientEnergy.exists_integral_sq_hilbertSchmidtNorm_hessianOperator_ne)}`exists_integral_sq_hilbertSchmidtNorm_hessianOperator_ne`
exhibits one, a smooth bump function.
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace TauCeti.Examples.GradientEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
  [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {φ : E → ℝ}

/-- *The solenoidal identity fails for gradient fields.* On a space of positive dimension, with a
measure {lean}`μ` positive on open sets and finite on compact sets, every nonzero compactly
supported $`C^2` function {lean}`φ` has
$`\int \|D^2\varphi\|_{HS}^2 \, d\mu \ne \tfrac{1}{2} \int \|D^2\varphi - (D^2\varphi)^\dagger\|_{HS}^2 \, d\mu`,
with pointwise Hilbert–Schmidt norms: the right side vanishes and the left side is positive. -/
theorem _root_.ContDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hne : φ ≠ 0) :
    ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ ≠
      (∫ x, (hessianOperator φ x - adjoint (hessianOperator φ x)).hilbertSchmidtNorm ^ 2 ∂μ) /
        2 := by
  simpa [fun x ↦ (hφ.contDiffAt (x := x)).isSelfAdjoint_hessianOperator.adjoint_eq] using
    (hφ.integral_sq_hilbertSchmidtNorm_hessianOperator_pos hc hne).ne'

/-- A concrete gradient field violating the solenoidal identity: on a space of positive dimension,
with a measure {lean}`μ` positive on open sets and finite on compact sets, a smooth bump function
$`\varphi` has
$`\int \|D^2\varphi\|_{HS}^2 \, d\mu \ne \tfrac{1}{2} \int \|D^2\varphi - (D^2\varphi)^\dagger\|_{HS}^2 \, d\mu`,
with pointwise Hilbert–Schmidt norms.
-/
theorem exists_integral_sq_hilbertSchmidtNorm_hessianOperator_ne :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ x, (hessianOperator φ x).hilbertSchmidtNorm ^ 2 ∂μ ≠
        (∫ x, (hessianOperator φ x - adjoint (hessianOperator φ x)).hilbertSchmidtNorm ^ 2 ∂μ) /
          2 := by
  let f : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hne : (f : E → ℝ) ≠ 0 := fun h ↦ by
    simpa [f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] using
      congrFun h 0
  exact ⟨f, f.contDiff, f.hasCompactSupport,
    f.contDiff.integral_sq_hilbertSchmidtNorm_hessianOperator_ne_sub_adjoint_div_two
      f.hasCompactSupport hne⟩

end TauCeti.Examples.GradientEnergy
