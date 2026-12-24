/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Liouville flow rescales the form and its primitive

Let $`Z` be a complete $`C^1` Liouville vector field of a two-form $`\sigma`,
$`L_Z \sigma = \sigma`, with flow $`\psi`. Then $`\psi_t^* \sigma = e^t \sigma` for every time $`t`
({forward}`TauCeti.IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`): the flow rescales
$`\sigma`, and is conformally symplectic when $`\sigma` is symplectic. If moreover $`\alpha` is a
primitive of $`\sigma` whose Liouville field is $`Z`, $`d\alpha = \sigma` and
$`\iota_Z \sigma = \alpha`, then also $`\psi_t^* \alpha = e^t \alpha`
({forward}`TauCeti.mpullback_globalFlow_eq_exp_smul_of_interior_eq`): the flow rescales the
primitive, so that it is an exact conformal symplectomorphism when $`\sigma` is symplectic.

Near a hypersurface $`\Sigma` of contact type, such as the boundary of a Liouville domain, the flow
sweeps out a family of hypersurfaces $`\psi_t(\Sigma)` whose characteristic foliations are conjugate
under $`\psi_t`, because $`\psi_t` multiplies the symplectic form by a constant; this is how almost
existence of closed characteristics near $`\Sigma` yields closed characteristics on $`\Sigma`
itself. On the cylindrical end of the completion of a Liouville domain, swept out from the boundary
by the flow, the identity $`\psi_t^* \alpha = e^t \alpha` says that $`\alpha` has the form
$`e^t \alpha|_{\Sigma}` of a symplectization.

Without completeness the same identities hold wherever the maximal flow $`\varphi` of $`Z` is
defined: $`(\varphi_t^* \sigma)_x = e^t \sigma_x` and $`(\varphi_t^* \alpha)_x = e^t \alpha_x`
whenever $`\varphi_t(x)` is defined
({forward}`TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul`,
{forward}`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`). These describe the Liouville
flow near a hypersurface of contact type when the Liouville field is not complete. Near such a
hypersurface the field is often a Liouville field only on a neighbourhood of it; for a form $`\beta`
of any degree, $`(\varphi_t^* \beta)_x = e^t \beta_x` still holds at $`x` as soon as
$`L_Z \beta = \beta` along the trajectory from $`x` to $`\varphi_t x`
({forward}`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc`).

This integrates the infinitesimal identity along the flow
({name}`TauCeti.mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc`), and the two local
identities are its cases $`\beta = \sigma` and $`\beta = \alpha`: $`L_Z \sigma = \sigma` by
definition, and $`L_Z \alpha = \alpha` by Cartan's formula
({name}`TauCeti.mlieDerivForm_eq_self_of_interior_eq`). The identities for a complete field are the
case where the maximal flow is defined everywhere.

## Main results

* {forward}`TauCeti.IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`:
  $`\psi_t^* \sigma = e^t \sigma`.
* {forward}`TauCeti.mpullback_globalFlow_eq_exp_smul_of_interior_eq`:
  $`\psi_t^* \alpha = e^t \alpha`.
* {forward}`TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul`,
  {forward}`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_interior_eq`: the same along the maximal
  flow, wherever it is defined.
* {forward}`TauCeti.mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc`:
  $`(\varphi_t^* \beta)_x = e^t \beta_x` for a form $`\beta` with $`L_Z \beta = \beta` only along
  the trajectory from $`x` to $`\varphi_t x`.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.5 (Liouville vector fields and hypersurfaces of contact type).
* K. Cieliebak, Y. Eliashberg, _From Stein to Weinstein and Back_, AMS Colloquium Publications 59,
  2012, Section 11.1 (Liouville domains and their completions).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {Z : (x : M) → TangentSpace I x}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]

section MaximalFlow

variable (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
include hZ

/-- *A field that is Liouville along a trajectory rescales the form there.* Let the maximal flow
$`\varphi` of a $`C^1` vector field {lean}`Z` through {lean}`x` be defined at time {lean}`t`, and
let the {lean}`k`-form {lean}`β` be differentiable with $`L_Z \beta = \beta` at each point
$`\varphi_s x` for times $`s` between $`0` and {lean}`t`. Then
$`(\varphi_t^* \beta)_x = e^t \beta_x`. Away from this trajectory {lean}`Z` need not be a Liouville
field, as near a hypersurface of contact type. -/
theorem mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} {β : RoughForm I M F k} {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain Z)
    (hβ : ∀ s ∈ Set.uIcc 0 t, MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (β y)) (flowOf Z s x))
    (hZβ : ∀ s ∈ Set.uIcc 0 t, mlieDerivForm Z β (flowOf Z s x) = β (flowOf Z s x)) :
    mpullback I I (flowOf Z t) β x = Real.exp t • β x := by
  simpa using mpullback_flowOf_apply_eq_exp_integral_smul_of_forall_mem_uIcc hZ hx
    (g := fun _ ↦ 1) continuousOn_const hβ fun s hs ↦ by rw [one_smul, hZβ s hs]

/-- *The local Liouville flow rescales the two-form.* Wherever the maximal flow $`\varphi` of a
$`C^1` Liouville vector field {lean}`Z` of a differentiable two-form {lean}`σ`,
$`L_Z \sigma = \sigma`, is defined at $`(t, x)`, $`(\varphi_t^* \sigma)_x = e^t \sigma_x`. No
completeness of {lean}`Z` is needed. -/
theorem IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul {σ : RoughForm I M ℝ 2}
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (σ y)))
    (hZσ : IsLiouvilleVectorField σ Z) {t : ℝ} {x : M} (hx : (t, x) ∈ flowDomain Z) :
    mpullback I I (flowOf Z t) σ x = Real.exp t • σ x :=
  mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc hZ hx (fun _ _ ↦ hσ _)
    fun _ _ ↦ congrFun (isLiouvilleVectorField_iff.mp hZσ) _

/-- *The local Liouville flow rescales the primitive.* If {lean}`α` is a differentiable primitive of
the two-form {lean}`σ`, and the $`C^1` vector field {lean}`Z` is its Liouville field,
$`\iota_Z \sigma = \alpha`, then wherever the maximal flow $`\varphi` of {lean}`Z` is defined at
$`(t, x)`, $`(\varphi_t^* \alpha)_x = e^t \alpha_x`. No completeness of {lean}`Z` is needed. -/
theorem mpullback_flowOf_apply_eq_exp_smul_of_interior_eq {α : RoughForm I M ℝ 1}
    {σ : RoughForm I M ℝ 2}
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)))
    (hdα : mextDeriv α = σ) (hZα : σ.interior Z = α) {t : ℝ} {x : M}
    (hx : (t, x) ∈ flowDomain Z) :
    mpullback I I (flowOf Z t) α x = Real.exp t • α x :=
  mpullback_flowOf_apply_eq_exp_smul_of_forall_mem_uIcc hZ hx (fun _ _ ↦ hα _) fun _ _ ↦
    congrFun (mlieDerivForm_eq_self_of_interior_eq hα (hZ.mdifferentiable (by norm_num))
      (by rw [hdα, hZα])) _

end MaximalFlow

variable (hc : IsCompleteVectorField Z)
  (hZ : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M)))
include hc hZ

/-- *The Liouville flow rescales the two-form.* The flow $`\psi` of a complete $`C^1` Liouville
vector field {lean}`Z` of a differentiable two-form {lean}`σ`, $`L_Z \sigma = \sigma`, satisfies
$`\psi_t^* \sigma = e^t \sigma`; when {lean}`σ` is symplectic, the flow is conformally symplectic.
-/
theorem IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul {σ : RoughForm I M ℝ 2}
    (hσ : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (σ y)))
    (hZσ : IsLiouvilleVectorField σ Z) (t : ℝ) :
    mpullback I I (globalFlow Z hZ hc t) σ = Real.exp t • σ := by
  rw [← flowOf_eq_globalFlow]
  exact funext fun x ↦ IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul hZ hσ hZσ
    (hc.mem_flowDomain t x)

/-- *The Liouville flow rescales the primitive.* If {lean}`α` is a differentiable primitive of the
two-form {lean}`σ`, and the complete $`C^1` vector field {lean}`Z` is its Liouville field,
$`\iota_Z \sigma = \alpha`, then the flow $`\psi` of {lean}`Z` satisfies
$`\psi_t^* \alpha = e^t \alpha`; when {lean}`σ` is symplectic, the flow is exact conformally
symplectic. -/
theorem mpullback_globalFlow_eq_exp_smul_of_interior_eq {α : RoughForm I M ℝ 1}
    {σ : RoughForm I M ℝ 2}
    (hα : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)))
    (hdα : mextDeriv α = σ) (hZα : σ.interior Z = α) (t : ℝ) :
    mpullback I I (globalFlow Z hZ hc t) α = Real.exp t • α := by
  rw [← flowOf_eq_globalFlow]
  exact funext fun x ↦ mpullback_flowOf_apply_eq_exp_smul_of_interior_eq hZ hα hdα hZα
    (hc.mem_flowDomain t x)

end TauCeti
