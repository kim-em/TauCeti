/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Trace.Continuous
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The divergence of an operator field

On a finite-dimensional real inner product space $`E`, the divergence of an operator field
$`\sigma : E \to (E \to E)`, a map sending each point of $`E` to a continuous $`\mathbb{R}`-linear
map from $`E` to $`E` at $`x` is the trace
$`\operatorname{traceL}(\operatorname{fderiv}(\mathbb{R}, \sigma, x)) = \sum_i (\partial_{e_i} \sigma)(x) e_i`
of its derivative, for any orthonormal basis $`e_i`
({name}`ContinuousLinearMap.traceL_apply_eq_sum`). In coordinates it is the row divergence
$`(\operatorname{Div} \sigma)_i = \sum_j \partial_j \sigma_{ij}`, as in the momentum equation of a
continuum, $`\operatorname{Div} \sigma + f = 0`.

This file computes its components. Along a constant vector $`a`, the divergence of $`\sigma` is the
divergence
$`\operatorname{trace}_{\mathbb{R}}(\operatorname{fderiv}(\mathbb{R}, y \mapsto \sigma(y)^\dagger a, x))`
of the vector field $`\sigma^\dagger a` ({forward}`DifferentiableAt.inner_traceL_fderiv`). For a
field of self-adjoint operators, such as a stress, this is
$`(\operatorname{Div} \sigma) \cdot a = \operatorname{div}(\sigma(a))`
({forward}`DifferentiableAt.inner_traceL_fderiv_of_isSelfAdjoint`), which lets a divergence theorem
for vector fields be applied to $`\sigma a`. For such a field and a vector field $`v`, the product
rule reads
$`\operatorname{div}(\sigma v) = (\operatorname{Div} \sigma) \cdot v + \operatorname{tr}(\sigma D v)`
({forward}`DifferentiableAt.trace_fderiv_clm_apply_of_isSelfAdjoint`, a case of
{forward}`DifferentiableAt.trace_fderiv_clm_apply` for arbitrary fields); this is the pointwise
identity behind the work of a stress against a velocity.

The divergence is covariant under a rigid motion $`T(x) = O(x) + c` with $`O` a linear isometric
equivalence: the operator field $`y \mapsto O \sigma(O^{-1} (y - c)) O^{-1}` has divergence
$`O((\operatorname{Div} \sigma)(x))` at $`T(x)`, with no regularity assumption on $`\sigma`
({forward}`LinearIsometryEquiv.traceL_fderiv_rigidMotion`).
-/

public section

open ContinuousLinearMap TauCeti
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {σ : E → E →L[ℝ] E} {x : E}

/-- For an operator field differentiable at {lean}`x`, the component of its divergence along a
constant vector {lean}`a` is the divergence of the vector field $`\sigma^\dagger a`:
$`(\operatorname{Div} \sigma) \cdot a = \operatorname{div}(\sigma^\dagger a)`.
-/
theorem DifferentiableAt.inner_traceL_fderiv (hσ : DifferentiableAt ℝ σ x) (a : E) :
    ⟪traceL (fderiv ℝ σ x), a⟫_ℝ =
      LinearMap.trace ℝ E (fderiv ℝ (fun y => adjoint (σ y) a) x) := by
  have hderiv : HasFDerivAt (fun y => adjoint (σ y) a)
      ((ContinuousLinearMap.apply ℝ E a).comp (adjointRealCLM.comp (fderiv ℝ σ x))) x :=
    (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x hσ.hasFDerivAt.clm_adjoint
  rw [hderiv.fderiv, traceL_apply, sum_inner,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  simp [adjoint_inner_right]

/-- For an operator field that is self-adjoint near {lean}`x` and differentiable at {lean}`x`, the
component of its divergence along a constant vector {lean}`a` is the divergence of the vector field
{lean}`σ a`: $`(\operatorname{Div} \sigma) \cdot a = \operatorname{div}(\sigma(a))`. -/
theorem DifferentiableAt.inner_traceL_fderiv_of_isSelfAdjoint (hσ : DifferentiableAt ℝ σ x)
    (hsa : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (σ y)) (a : E) :
    ⟪traceL (fderiv ℝ σ x), a⟫_ℝ = LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y a) x) := by
  have hadj : (fun y => σ y a) =ᶠ[𝓝 x] fun y => adjoint (σ y) a :=
    hsa.mono fun y hy => by simp only [← star_eq_adjoint, hy.star_eq]
  rw [hadj.fderiv_eq, hσ.inner_traceL_fderiv]

/-- *Product rule for the divergence.* For an operator field {lean}`σ` and a vector field {lean}`v`,
both differentiable at {lean}`x`, the divergence of the vector field $`\sigma v` is
$`\operatorname{div}(\sigma v) = (\operatorname{Div} \sigma^\dagger) \cdot v + \operatorname{tr}(\sigma D v)`.
-/
theorem DifferentiableAt.trace_fderiv_clm_apply (hσ : DifferentiableAt ℝ σ x) {v : E → E}
    (hv : DifferentiableAt ℝ v x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y (v y)) x) =
      ⟪traceL (fderiv ℝ (fun y => adjoint (σ y)) x), v x⟫_ℝ +
        LinearMap.trace ℝ E (σ x ∘L fderiv ℝ v x) := by
  have h := hσ.clm_adjoint.inner_traceL_fderiv (v x)
  simp only [adjoint_adjoint] at h
  rw [h, fderiv_clm_apply hσ hv, fderiv_clm_apply hσ (differentiableAt_const (v x))]
  simp [add_comm]

/-- *Product rule for the divergence of a self-adjoint field.* For an operator field {lean}`σ` that
is self-adjoint near {lean}`x` and a vector field {lean}`v`, both differentiable at {lean}`x`, the
divergence of the vector field $`\sigma v` is
$`\operatorname{div}(\sigma v) = (\operatorname{Div} \sigma) \cdot v + \operatorname{tr}(\sigma D v)`.
-/
theorem DifferentiableAt.trace_fderiv_clm_apply_of_isSelfAdjoint (hσ : DifferentiableAt ℝ σ x)
    (hsa : ∀ᶠ y in 𝓝 x, IsSelfAdjoint (σ y)) {v : E → E} (hv : DifferentiableAt ℝ v x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => σ y (v y)) x) =
      ⟪traceL (fderiv ℝ σ x), v x⟫_ℝ + LinearMap.trace ℝ E (σ x ∘L fderiv ℝ v x) := by
  have hadj : (fun y => adjoint (σ y)) =ᶠ[𝓝 x] σ :=
    hsa.mono fun y hy => by simp only [← star_eq_adjoint, hy.star_eq]
  rw [hσ.trace_fderiv_clm_apply hv, hadj.fderiv_eq]

/-- *Covariance of the divergence of an operator field.* For a linear isometric equivalence
{lean}`O` between finite-dimensional spaces, the transported field
$`y \mapsto O \sigma(O^{-1} (y - c)) O^{-1}` has divergence
{lean}`O (TauCeti.traceL (fderiv ℝ σ x))` at {lean}`O x + c`. No regularity of {lean}`σ` is needed.
-/
theorem LinearIsometryEquiv.traceL_fderiv_rigidMotion {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (O : E ≃ₗᵢ[ℝ] F) (σ : E → E →L[ℝ] E) (c : F)
    (x : E) :
    traceL (fderiv ℝ (fun y => O.conjStarAlgEquiv (σ (O.symm (y - c)))) (O x + c)) =
      O (traceL (fderiv ℝ σ x)) := by
  let e := O.toContinuousLinearEquiv
  have hσ : (fun y => O.conjStarAlgEquiv (σ (O.symm (y - c)))) =
      fun y => e.arrowCongr e (σ (e.symm (y - c))) := by
    funext y
    ext ν
    simp [e]
  have h := e.fderiv_comp_comp_symm_sub (e.arrowCongr e) σ c x
  simp only [e, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  -- Compute both traces as sums over an orthonormal basis `b` and its image under `O⁻¹`.
  let b := stdOrthonormalBasis ℝ F
  rw [hσ, h, ContinuousLinearMap.traceL_apply_eq_sum _ b,
    ContinuousLinearMap.traceL_apply_eq_sum _ (b.map O.symm), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
