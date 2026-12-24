/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.GraphFlattening.Direction
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave
import TauCeti.Analysis.PDE.Incompressible.StationaryEuler
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: shear, strain and Beltrami flows

Three families of explicit velocity fields, the first with a $`C^1` profile, solve the
incompressible Euler equations $`\partial_t u + (u\cdot\nabla)u + \nabla p = 0`,
$`\operatorname{div}(u) = 0` pointwise. None of them has finite energy unless it vanishes, so they
test the pointwise (classical) form of the equations, the sign conventions for vorticity, and the
interplay between the convective term $`(u\cdot\nabla)u = \nabla u (u)`, the pressure and the
Laplacian.

*Shear flows.* For orthogonal vectors $`v` and $`w` and a profile $`g : \mathbb{R} \to \mathbb{R}`,
the field $`u(x) = g(\langle v, x\rangle)\, w` moves each hyperplane orthogonal to $`v` rigidly in
the direction $`w`; on $`\mathbb{R}^2` with $`v = e_2` and $`w = e_1` it is $`u = (g(x_2), 0)`.

* The convective term, written with {name}`fderiv`, vanishes for every $`g`
  ({forward}`TauCeti.fderiv_comp_inner_smul_apply_self_eq_zero`); where $`u` is not differentiable
  this only reflects the default value $`0` of {name}`fderiv`. Where $`g` is differentiable, $`u` is
  divergence-free ({forward}`TauCeti.trace_fderiv_comp_inner_smul_eq_zero`). So for $`g` of class
  $`C^1`, $`u` with zero pressure is a classical stationary Euler solution.
* For unit vectors $`w` and $`v`, its vorticity
  $`\partial_1u_2 - \partial_2u_1 = \langle \nabla u\, w, v\rangle - \langle \nabla u\, v, w\rangle`
  in the frame $`(w, v)` is $`-g'(\langle v, x\rangle)`
  ({forward}`TauCeti.inner_fderiv_comp_inner_smul_sub`); on $`\mathbb{R}^2`, $`\omega = -g'(x_2)`.
* Its flow map is $`X(\alpha, t) = \alpha + t\, g(\langle v, \alpha\rangle)\, w`, on $`\mathbb{R}^2`
  the map $`(\alpha_1 + t g(\alpha_2), \alpha_2)`
  ({forward}`TauCeti.hasDerivAt_add_mul_comp_inner_smul`). Its Jacobian
  ({forward}`TauCeti.hasFDerivAt_add_mul_comp_inner_smul`) has determinant $`1` for every $`t`
  ({forward}`TauCeti.det_fderiv_add_mul_comp_inner_smul`), but is unbounded in $`t` wherever
  $`g' \ne 0` ({forward}`TauCeti.tendsto_norm_fderiv_add_mul_comp_inner_smul`). On $`\mathbb{R}^2`
  the time-$`t` flow map is the shear
  {name (scope := "TauCeti.Analysis.Calculus.PlaneShear")}`TauCeti.planeShear` along $`t\,g` of
  {lean}`EuclideanSpace ℝ (Fin 2)`, up to the order of the coordinates.

*Bernoulli pressure.* If the antisymmetric part of $`\nabla u` annihilates $`u`, then
$`(u\cdot\nabla)u = (\nabla u)^\dagger u = \nabla(\|u\|^2 / 2)`, so $`u` with the pressure
$`p = -\|u\|^2 / 2` satisfies the stationary Euler momentum equation
$`(u\cdot\nabla)u + \nabla p = 0`
({name}`TauCeti.fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero`); it solves the
incompressible Euler equations if also $`\operatorname{div}(u) = 0`. This covers the two remaining
families.

*Strain flows.* A self-adjoint linear field $`u = L` is irrotational and satisfies the stationary
Euler momentum equation with $`p = -\|L x\|^2 / 2`
({name}`ContinuousLinearMap.fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero`); it is
incompressible exactly when $`L` has trace zero. On $`\mathbb{R}^3` the strain field
{forward_lean}`TauCeti.strainField γ₁ γ₂`,
$`u = (-\gamma_1x_1, -\gamma_2x_2, (\gamma_1 + \gamma_2)x_3)`, is linear
({forward}`TauCeti.strainField_eq_toEuclideanCLM`), trace-free and self-adjoint
({forward}`TauCeti.trace_fderiv_strainField_eq_zero`,
{forward}`TauCeti.isSelfAdjoint_fderiv_strainField`), and since $`\Delta u = 0` it solves the
Navier–Stokes equations $`(u\cdot\nabla)u + \nabla p = \nu\Delta u` for every viscosity $`\nu`, with
$`p = -\tfrac{1}{2}(\gamma_1^2x_1^2 + \gamma_2^2x_2^2 + (\gamma_1 + \gamma_2)^2x_3^2)`
({forward}`TauCeti.fderiv_strainField_apply_self_add_gradient_eq_smul_laplacian`).

*Beltrami flows.* The Arnold–Beltrami–Childress field {forward_lean}`TauCeti.abcField A B C`,
$`u = (A \sin x_3 + C \cos x_2, B \sin x_1 + A \cos x_3, C \sin x_2 + B \cos x_1)`, is its own curl:
the antisymmetric part of its derivative is $`\nabla u\, h - (\nabla u)^\dagger h = u \times h`
({forward}`TauCeti.fderiv_abcField_sub_adjoint_apply`). It is divergence-free
({forward}`TauCeti.trace_fderiv_abcField_eq_zero`), and with $`p = -\|u\|^2 / 2` it is a stationary
Euler solution ({forward}`TauCeti.fderiv_abcField_apply_self_add_gradient_eq_zero`). It also
satisfies $`\Delta u = -u` ({forward}`TauCeti.laplacian_abcField`), and a divergence-free stationary
Euler solution with $`\Delta u = -\mu u` decays into a Navier–Stokes solution
$`(e^{-\nu\mu t} u, e^{-2\nu\mu t} p)`
({name}`TauCeti.deriv_add_fderiv_add_gradient_eq_smul_laplacian_of_laplacian_eq_neg_smul`); for the
ABC field this is {forward}`TauCeti.deriv_add_fderiv_abcField_add_gradient_eq_smul_laplacian`.

## References

* A. J. Majda, A. L. Bertozzi, _Vorticity and Incompressible Flow_, Cambridge University Press,
  2002, Chapters 1 and 2.
* T. Dombre, U. Frisch, J. M. Greene, M. Hénon, A. Mehr, A. M. Soward, *Chaotic streamlines in
  the ABC flows*, J. Fluid Mech. 167 (1986), 353–391.
-/

public section

open Filter Real WithLp
open scoped Gradient InnerProductSpace Laplacian Matrix

namespace TauCeti

section Shear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → ℝ} {v w : E}

/-- *The convective term of a shear flow vanishes.* If {lean}`⟪v, w⟫_ℝ = 0`, the shear flow
$`u(y) = g(\langle v, y\rangle)\, w` satisfies $`(u\cdot\nabla)u = 0`, where $`\nabla u` is
$`\operatorname{fderiv}(\mathbb{R}, u)`, for every function {lean}`g`. At points where $`u` is not
differentiable this only reflects the default value $`0` of {name}`fderiv`. For {lean}`g` of class
$`C^1`, $`u` with zero pressure is a classical stationary solution of the Euler equations. -/
theorem fderiv_comp_inner_smul_apply_self_eq_zero (hvw : ⟪v, w⟫_ℝ = 0) (x : E) :
    fderiv ℝ (fun y ↦ g ⟪v, y⟫_ℝ • w) x (g ⟪v, x⟫_ℝ • w) = 0 := by
  have h := fderiv_comp_inner (fun s ↦ g s • w) v x
  simp [h, hvw]

/-- *A shear flow is divergence-free.* If {lean}`⟪v, w⟫_ℝ = 0` and {lean}`g` is differentiable at
{lean}`⟪v, x⟫_ℝ`, the shear flow {lean}`fun y ↦ g ⟪v, y⟫_ℝ • w` has trace-free derivative at
{lean}`x`. -/
theorem trace_fderiv_comp_inner_smul_eq_zero [FiniteDimensional ℝ E] (hvw : ⟪v, w⟫_ℝ = 0) {x : E}
    (hg : DifferentiableAt ℝ g ⟪v, x⟫_ℝ) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ g ⟪v, y⟫_ℝ • w) x) = 0 := by
  rw [trace_fderiv_smul_const (χ := fun y ↦ g ⟪v, y⟫_ℝ)
    (hg.comp x (innerSL ℝ v).differentiableAt) w, fderiv_comp_inner]
  simp [hvw]

/-- *The vorticity of a shear flow.* If {lean}`⟪v, w⟫_ℝ = 0` and {lean}`g` is differentiable at
{lean}`⟪v, x⟫_ℝ`, the antisymmetric part of the derivative of $`u(y) = g(\langle v, y\rangle)\, w`
satisfies
$`\langle \nabla u\, w, v\rangle - \langle \nabla u\, v, w\rangle = -\|v\|^2 \|w\|^2 g'(\langle v, x\rangle)`.
For unit vectors this is the vorticity $`\partial_1u_2 - \partial_2u_1 = -g'` in the frame
$`(w, v)`. -/
theorem inner_fderiv_comp_inner_smul_sub (hvw : ⟪v, w⟫_ℝ = 0) {x : E}
    (hg : DifferentiableAt ℝ g ⟪v, x⟫_ℝ) :
    ⟪fderiv ℝ (fun y ↦ g ⟪v, y⟫_ℝ • w) x w, v⟫_ℝ - ⟪fderiv ℝ (fun y ↦ g ⟪v, y⟫_ℝ • w) x v, w⟫_ℝ =
      -(‖v‖ ^ 2 * ‖w‖ ^ 2 * deriv g ⟪v, x⟫_ℝ) := by
  rw [(hg.hasDerivAt.smul_const w).hasFDerivAt_comp_inner.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left, hvw,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  ring

/-- *The flow map of a shear flow.* If {lean}`⟪v, w⟫_ℝ = 0`, the curve
{lean}`fun t ↦ α + (t * g ⟪v, α⟫_ℝ) • w` starting at {lean}`α` is an integral curve of the shear
flow $`u(y) = g(\langle v, y\rangle)\, w`: its velocity at time {lean}`t` is $`u` evaluated at its
position. No regularity of {lean}`g` is needed. -/
theorem hasDerivAt_add_mul_comp_inner_smul (hvw : ⟪v, w⟫_ℝ = 0) (α : E) (t : ℝ) :
    HasDerivAt (fun s ↦ α + (s * g ⟪v, α⟫_ℝ) • w)
      (g ⟪v, α + (t * g ⟪v, α⟫_ℝ) • w⟫_ℝ • w) t := by
  have h : ⟪v, α + (t * g ⟪v, α⟫_ℝ) • w⟫_ℝ = ⟪v, α⟫_ℝ := by
    simp [inner_add_right, inner_smul_right, hvw]
  rw [h]
  simpa using ((hasDerivAt_id t).mul_const (g ⟪v, α⟫_ℝ)).smul_const w |>.const_add α

/-- *The Jacobian of the flow map of a shear flow.* If {lean}`g` is differentiable at
{lean}`⟪v, α⟫_ℝ`, the derivative at {lean}`α` of the time-{lean}`t` flow map
$`y \mapsto y + t\, g(\langle v, y\rangle)\, w` is the identity plus the rank-one map
$`h \mapsto \langle v, h\rangle \cdot (t\, g'(\langle v, \alpha\rangle)) \cdot w`. -/
theorem hasFDerivAt_add_mul_comp_inner_smul {α : E} (hg : DifferentiableAt ℝ g ⟪v, α⟫_ℝ) (t : ℝ) :
    HasFDerivAt (fun y ↦ y + (t * g ⟪v, y⟫_ℝ) • w)
      (1 + (innerSL ℝ v).smulRight ((t * deriv g ⟪v, α⟫_ℝ) • w)) α :=
  (hasFDerivAt_id α).fun_add
    ((hg.hasDerivAt.const_mul t).smul_const w).hasFDerivAt_comp_inner

/-- *The flow of a shear flow preserves volume.* If {lean}`⟪v, w⟫_ℝ = 0` and {lean}`g` is
differentiable at {lean}`⟪v, α⟫_ℝ`, the time-{lean}`t` flow map
$`y \mapsto y + t\, g(\langle v, y\rangle)\, w` has Jacobian determinant $`1` at {lean}`α`. -/
theorem det_fderiv_add_mul_comp_inner_smul (hvw : ⟪v, w⟫_ℝ = 0) {α : E}
    (hg : DifferentiableAt ℝ g ⟪v, α⟫_ℝ) (t : ℝ) :
    LinearMap.det (fderiv ℝ (fun y ↦ y + (t * g ⟪v, y⟫_ℝ) • w) α : E →ₗ[ℝ] E) = 1 := by
  by_cases hfin : FiniteDimensional ℝ E
  · have hγ := (hg.hasDerivAt.const_mul t).hasFDerivAt_comp_inner
    simpa only [ContinuousLinearMap.det, funext (shearAlong_def _ w)] using
      det_fderiv_shearAlong (ν := w) hγ.differentiableAt (by simp [hγ.fderiv, hvw])
  · exact LinearMap.det_eq_one_of_not_module_finite hfin _

/-- *The deformation of a shear flow grows without bound.* If {lean}`v` and {lean}`w` are nonzero
and {lean}`g` has nonzero derivative at {lean}`⟪v, α⟫_ℝ`, the Jacobian of the time-$`t` flow map
$`y \mapsto y + t\, g(\langle v, y\rangle)\, w` at {lean}`α` tends to infinity in norm as
$`t \to \infty`. -/
theorem tendsto_norm_fderiv_add_mul_comp_inner_smul (hv : v ≠ 0) (hw : w ≠ 0) {α : E}
    (hg : DifferentiableAt ℝ g ⟪v, α⟫_ℝ) (hg' : deriv g ⟪v, α⟫_ℝ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖fderiv ℝ (fun y ↦ y + (t * g ⟪v, y⟫_ℝ) • w) α‖) atTop atTop := by
  set c := |deriv g ⟪v, α⟫_ℝ| * ‖v‖ * ‖w‖
  have hc : 0 < c := by positivity
  refine tendsto_atTop_mono (fun t ↦ ?_)
    (tendsto_atTop_add_const_right _ (-1) (tendsto_id.const_mul_atTop hc))
  rw [(hasFDerivAt_add_mul_comp_inner_smul hg t).fderiv]
  set D : E →L[ℝ] E := 1 + (innerSL ℝ v).smulRight ((t * deriv g ⟪v, α⟫_ℝ) • w)
  -- `D v = v + a` for the vector `a = ‖v‖² t g' w`, of norm `‖v‖ c |t|`.
  set a : E := (‖v‖ ^ 2 * (t * deriv g ⟪v, α⟫_ℝ)) • w
  have hDv : D v = v + a := by
    simp [D, a, smul_smul]
  have ha : ‖a‖ = ‖v‖ * (c * |t|) := by
    simp only [a, c, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    ring
  have hle : ‖a‖ ≤ ‖D‖ * ‖v‖ + ‖v‖ :=
    calc ‖a‖ = ‖D v - v‖ := by rw [hDv, add_sub_cancel_left]
      _ ≤ ‖D v‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ ‖D‖ * ‖v‖ + ‖v‖ := by gcongr; exact D.le_opNorm v
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hct : c * |t| ≤ ‖D‖ + 1 := le_of_mul_le_mul_left (by rw [← ha]; linarith) hv'
  have : c * t ≤ c * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hc.le
  simp only [id]
  linarith

end Shear

section Strain

/-- The *strain field* on $`\mathbb{R}^3` with rates {lean}`γ₁`, {lean}`γ₂`. In the usual numbering
$`x_1, x_2, x_3` of the coordinates (here {lean}`x 0`, {lean}`x 1`, {lean}`x 2`) it is
$`u = (-\gamma_1x_1, -\gamma_2x_2, (\gamma_1 + \gamma_2)x_3)`. -/
def strainField (γ₁ γ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-γ₁ * x 0, -γ₂ * x 1, (γ₁ + γ₂) * x 2]

/-- The coordinates of the strain field. -/
@[simp]
theorem strainField_apply (γ₁ γ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    strainField γ₁ γ₂ x = !₂[-γ₁ * x 0, -γ₂ * x 1, (γ₁ + γ₂) * x 2] :=
  (rfl)

/-- The strain field is the continuous linear map given by the diagonal matrix
$`\operatorname{diag}(-\gamma_1, -\gamma_2, \gamma_1 + \gamma_2)` acting on $`\mathbb{R}^3`. -/
theorem strainField_eq_toEuclideanCLM (γ₁ γ₂ : ℝ) :
    strainField γ₁ γ₂ =
      ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![-γ₁, -γ₂, γ₁ + γ₂])) := by
  funext x
  ext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- *The strain flow is irrotational*: its derivative is self-adjoint. -/
theorem isSelfAdjoint_fderiv_strainField (γ₁ γ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    IsSelfAdjoint (fderiv ℝ (strainField γ₁ γ₂) x) := by
  rw [strainField_eq_toEuclideanCLM, ContinuousLinearMap.fderiv]
  exact (Matrix.isHermitian_diagonal _).isSelfAdjoint.map _

/-- *The strain flow is divergence-free*: its derivative has trace
$`-\gamma_1 - \gamma_2 + (\gamma_1 + \gamma_2) = 0`. -/
theorem trace_fderiv_strainField_eq_zero (γ₁ γ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ (strainField γ₁ γ₂) x) = 0 := by
  rw [strainField_eq_toEuclideanCLM, ContinuousLinearMap.fderiv,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [ContinuousLinearMap.coe_coe, ← strainField_eq_toEuclideanCLM]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_left]
  ring

/-- *The strain flow solves the Navier–Stokes equations.* On $`\mathbb{R}^3`, the stationary
velocity $`u = (-\gamma_1x_1, -\gamma_2x_2, (\gamma_1 + \gamma_2)x_3)` with pressure
$`p = -\tfrac{1}{2}(\gamma_1^2x_1^2 + \gamma_2^2x_2^2 + (\gamma_1 + \gamma_2)^2x_3^2)` satisfies
$`(u\cdot\nabla)u + \nabla p = \nu\Delta u` for every viscosity {lean}`ν`; both sides vanish, since
$`\Delta u = 0`. -/
theorem fderiv_strainField_apply_self_add_gradient_eq_smul_laplacian (γ₁ γ₂ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (strainField γ₁ γ₂) x (strainField γ₁ γ₂ x) +
      ∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        -((γ₁ ^ 2 * y 0 ^ 2 + γ₂ ^ 2 * y 1 ^ 2 + (γ₁ + γ₂) ^ 2 * y 2 ^ 2) / 2)) x =
      ν • Δ (strainField γ₁ γ₂) x := by
  have hp : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      -((γ₁ ^ 2 * y 0 ^ 2 + γ₂ ^ 2 * y 1 ^ 2 + (γ₁ + γ₂) ^ 2 * y 2 ^ 2) / 2)) =
      fun y ↦ -(‖strainField γ₁ γ₂ y‖ ^ 2 / 2) := by
    funext y
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_three]
    ring
  rw [hp, strainField_eq_toEuclideanCLM, ContinuousLinearMap.laplacian, Pi.zero_apply, smul_zero]
  exact ContinuousLinearMap.fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero _
    ((Matrix.isHermitian_diagonal _).isSelfAdjoint.map _) x

end Strain

section Beltrami

/-- The *Arnold–Beltrami–Childress (ABC) field* on $`\mathbb{R}^3` with amplitudes {lean}`A`,
{lean}`B`, {lean}`C`. In the usual numbering $`x_1, x_2, x_3` of the coordinates (here {lean}`x 0`,
{lean}`x 1`, {lean}`x 2`) it is
$`u = (A \sin x_3 + C \cos x_2, B \sin x_1 + A \cos x_3, C \sin x_2 + B \cos x_1)`. It is a Beltrami
field: it equals its own curl. -/
noncomputable def abcField (A B C : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[A * sin (x 2) + C * cos (x 1), B * sin (x 0) + A * cos (x 2), C * sin (x 1) + B * cos (x 0)]

/-- The coordinates of the ABC field. -/
@[simp]
theorem abcField_apply (A B C : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    abcField A B C x =
      !₂[A * sin (x 2) + C * cos (x 1), B * sin (x 0) + A * cos (x 2),
        C * sin (x 1) + B * cos (x 0)] :=
  (rfl)

/-- The ABC field is a sum of three plane waves along the coordinate axes. -/
private theorem abcField_eq (A B C : ℝ) :
    abcField A B C =
      (fun x ↦ sin ⟪EuclideanSpace.single 2 1, x⟫_ℝ • A • EuclideanSpace.single 0 1 +
          cos ⟪EuclideanSpace.single 2 1, x⟫_ℝ • A • EuclideanSpace.single 1 1) +
        (fun x ↦ sin ⟪EuclideanSpace.single 0 1, x⟫_ℝ • B • EuclideanSpace.single 1 1 +
          cos ⟪EuclideanSpace.single 0 1, x⟫_ℝ • B • EuclideanSpace.single 2 1) +
        fun x ↦ sin ⟪EuclideanSpace.single 1 1, x⟫_ℝ • C • EuclideanSpace.single 2 1 +
          cos ⟪EuclideanSpace.single 1 1, x⟫_ℝ • C • EuclideanSpace.single 0 1 := by
  funext x
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left] <;> ring

/-- The ABC field is smooth. -/
theorem contDiff_abcField (A B C : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (abcField A B C) := by
  rw [abcField_eq]
  exact ((contDiff_sin_inner_smul_add_cos_inner_smul _ _ _).add
    (contDiff_sin_inner_smul_add_cos_inner_smul _ _ _)).add
    (contDiff_sin_inner_smul_add_cos_inner_smul _ _ _)

/-- *The Jacobian matrix of the ABC field*, in coordinates indexed from $`0`. -/
theorem hasFDerivAt_abcField (A B C : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (abcField A B C)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        !![0, -C * sin (x 1), A * cos (x 2);
          B * cos (x 0), 0, -A * sin (x 2);
          -B * sin (x 0), C * cos (x 1), 0]) x := by
  rw [abcField_eq]
  refine (((hasFDerivAt_sin_inner_smul_add_cos_inner_smul _ _ _ x).add
    (hasFDerivAt_sin_inner_smul_add_cos_inner_smul _ _ _ x)).add
    (hasFDerivAt_sin_inner_smul_add_cos_inner_smul _ _ _ x)).congr_fderiv ?_
  ext h i
  fin_cases i <;>
    simp [EuclideanSpace.inner_single_left, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- *The derivative of the ABC field*, in coordinates indexed from $`0`. -/
theorem fderiv_abcField_apply (A B C : ℝ) (x h : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (abcField A B C) x h =
      !₂[-C * sin (x 1) * h 1 + A * cos (x 2) * h 2, B * cos (x 0) * h 0 - A * sin (x 2) * h 2,
        -B * sin (x 0) * h 0 + C * cos (x 1) * h 1] := by
  rw [(hasFDerivAt_abcField A B C x).fderiv]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]

/-- *The ABC field is divergence-free.* -/
theorem trace_fderiv_abcField_eq_zero (A B C : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (fderiv ℝ (abcField A B C) x) = 0 := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [Fin.sum_univ_three, fderiv_abcField_apply, EuclideanSpace.inner_single_left]

/-- *The ABC field is its own curl.* The antisymmetric part of its derivative acts by the cross
product with the field itself: $`\nabla u\, h - (\nabla u)^\dagger h = u \times h`, so the vorticity
vector of $`u` is $`u`. -/
theorem fderiv_abcField_sub_adjoint_apply (A B C : ℝ) (x h : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (abcField A B C) x h - ContinuousLinearMap.adjoint (fderiv ℝ (abcField A B C) x) h =
      toLp 2 (ofLp (abcField A B C x) ⨯₃ ofLp h) := by
  refine ext_inner_right ℝ fun k ↦ ?_
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  simp [fderiv_abcField_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, cross_apply]
  ring

/-- *The ABC field is an eigenfield of the Laplacian*: $`\Delta u = -u`. -/
theorem laplacian_abcField (A B C : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (abcField A B C) x = -abcField A B C x := by
  have hadd {f₁ f₂ f₃ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
      (h₁ : ContDiffAt ℝ 2 f₁ x) (h₂ : ContDiffAt ℝ 2 f₂ x) (h₃ : ContDiffAt ℝ 2 f₃ x) :
      Δ (f₁ + f₂ + f₃) x = Δ f₁ x + Δ f₂ x + Δ f₃ x := by
    have h₁₂ : ContDiffAt ℝ 2 (f₁ + f₂) x := h₁.add h₂
    rw [h₁₂.laplacian_add h₃, h₁.laplacian_add h₂]
  have hw (a b v : EuclideanSpace ℝ (Fin 3)) :
      ContDiffAt ℝ 2 (fun y ↦ sin ⟪v, y⟫_ℝ • a + cos ⟪v, y⟫_ℝ • b) x :=
    (contDiff_sin_inner_smul_add_cos_inner_smul a b v).contDiffAt
  rw [abcField_eq, hadd (hw _ _ _) (hw _ _ _) (hw _ _ _)]
  simp only [laplacian_sin_inner_smul_add_cos_inner_smul, Pi.add_apply,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1, one_pow, neg_smul, one_smul]
  abel

/-- *The ABC field is a stationary Euler flow.* With the Bernoulli pressure $`p = -\|u\|^2 / 2` it
satisfies $`(u\cdot\nabla)u + \nabla p = 0`, since its curl is parallel to it. -/
theorem fderiv_abcField_apply_self_add_gradient_eq_zero (A B C : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (abcField A B C) x (abcField A B C x) +
        ∇ (fun y ↦ -(‖abcField A B C y‖ ^ 2 / 2)) x = 0 := by
  refine fderiv_apply_self_add_gradient_neg_norm_sq_div_two_eq_zero
    ((contDiff_abcField A B C (n := 1)).differentiable one_ne_zero x) ?_
  rw [← sub_eq_zero, fderiv_abcField_sub_adjoint_apply, cross_self, toLp_zero]

/-- *The decaying ABC flow solves the Navier–Stokes equations.* For every viscosity {lean}`ν`, the
velocity $`U(t) = e^{-\nu t} u` with pressure $`P(t) = -e^{-2\nu t} \|u\|^2 / 2`, where $`u` is the
ABC field, satisfies $`\partial_t U + (U\cdot\nabla)U + \nabla P = \nu\Delta U`; it is
divergence-free by {name}`TauCeti.trace_fderiv_abcField_eq_zero`. -/
theorem deriv_add_fderiv_abcField_add_gradient_eq_smul_laplacian (A B C ν t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun s ↦ exp (-(ν * s)) • abcField A B C x) t +
        fderiv ℝ (fun y ↦ exp (-(ν * t)) • abcField A B C y) x
          (exp (-(ν * t)) • abcField A B C x) +
        ∇ (fun y ↦ exp (-(2 * ν * t)) * -(‖abcField A B C y‖ ^ 2 / 2)) x =
      ν • Δ (fun y ↦ exp (-(ν * t)) • abcField A B C y) x := by
  simpa using deriv_add_fderiv_add_gradient_eq_smul_laplacian_of_laplacian_eq_neg_smul
    (μ := 1) (contDiff_abcField A B C).contDiffAt
    (fderiv_abcField_apply_self_add_gradient_eq_zero A B C x)
    (by rw [laplacian_abcField, neg_smul, one_smul]) ν t

end Beltrami

end TauCeti
