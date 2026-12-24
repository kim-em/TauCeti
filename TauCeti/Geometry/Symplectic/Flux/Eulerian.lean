/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Stabilizer
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Flow
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Symplectic.Flux.Trans
import scripts.DocRoles

set_option doc.verso true

/-!
# The flux as the integral of the velocity contractions

Let $`\sigma` be a two-form on a manifold $`M` and let $`\varphi_t`, $`t \in [0, 1]`, be a smooth
diffeotopy of $`M` with velocity field $`X_t = (\partial_t \varphi_t) \circ \varphi_t^{-1}`
({name}`TauCeti.Diffeotopy.velocity`). The *Eulerian flux form* is the time integral of the
contractions $`\alpha_t = \iota_{X_t} \sigma`,

$`x \mapsto \int_0^1 \sigma_x(X_t x, \cdot)\, dt`

({forward}`TauCeti.Diffeotopy.eulerianFluxForm`). The flux form of
{name}`TauCeti.Diffeotopy.fluxForm` is instead the integral $`\int_0^1 \varphi_t^* \alpha_t\, dt` of
the pulled back contractions. For a closed two-form $`\sigma` and a symplectic isotopy, one whose
every time slice $`\varphi_t` preserves $`\sigma`, the two integrals have the same de Rham class:
both represent the flux ({forward}`TauCeti.Diffeotopy.flux_eq_mk_eulerianFluxForm`).

The comparison is through the inverse diffeotopy $`\varphi_t^{-1}`. The time derivative of
$`\varphi_t^{-1} x` is $`-(d\varphi_t)^{-1} (X_t x)`
({name}`TauCeti.Diffeotopy.mfderiv_timeSlice_mfderiv_cylinderMap_symm`), and the spatial derivative
of $`\varphi_t^{-1}` at $`x` is $`(d\varphi_t)^{-1}`. Since $`\varphi_t` preserves $`\sigma`, the
integrand $`\sigma(\partial_t (\varphi_t^{-1} x), d(\varphi_t^{-1}) v)` of the flux form of
$`\varphi_t^{-1}` at time $`t` is therefore $`-\sigma_x(X_t x, v)`
({forward}`TauCeti.Diffeotopy.apply_vecCons_mfderiv_cylinderMap_symm`, which holds for forms of
every degree). So the Eulerian flux form of $`\varphi` is minus the flux form of $`\varphi^{-1}`
({forward}`TauCeti.Diffeotopy.eulerianFluxForm_eq_neg_fluxForm_symm`). In particular it is a smooth
form, closed when $`\sigma` is closed, and since reversing a diffeotopy negates its flux
({name}`TauCeti.Diffeotopy.flux_symm`) its class is the flux of $`\varphi`.

## Main definitions

* {forward}`TauCeti.Diffeotopy.eulerianFluxForm`: the one-form $`\int_0^1 \iota_{X_t} \sigma\, dt`.

## Main results

* {forward}`TauCeti.Diffeotopy.eulerianFluxForm_eq_neg_fluxForm_symm`: for a symplectic isotopy, the
  Eulerian flux form is minus the flux form of the inverse diffeotopy.
* {forward}`TauCeti.Diffeotopy.isSmoothForm_eulerianFluxForm`,
  {forward}`TauCeti.Diffeotopy.mextDeriv_eulerianFluxForm_eq_zero`: it is smooth, and closed for
  closed $`\sigma`.
* {forward}`TauCeti.Diffeotopy.flux_eq_mk_eulerianFluxForm`: the flux of a symplectic isotopy is the
  de Rham class of its Eulerian flux form.
* {forward}`TauCeti.Diffeotopy.eulerianFluxForm_globalFlowDiffeotopy`: running a complete vector
  field $`v` for duration $`a` has Eulerian flux form $`a \iota_v \sigma`.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University
  Press, 2017, Section 10.2 (the flux homomorphism, defined by $`\int_0^1 \iota_{X_t} \omega\, dt`).
* Augustin Banyaga, _The Structure of Classical Diffeomorphism Groups_, Kluwer, 1997,
  Chapter 3.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] (Φ : Diffeotopy J ∞ M)

/-- The *Eulerian flux form* $`x \mapsto \int_0^1 \sigma_x(X_t x, \cdot)\, dt` of a diffeotopy with
respect to a two-form {lean}`σ`: the time integral of the contractions $`\iota_{X_t} \sigma` of
{lean}`σ` with the velocity field $`X_t = (\partial_t \varphi_t) \circ \varphi_t^{-1}`. For an
isotopy whose time slices preserve {lean}`σ` it is smooth; when {lean}`σ` is moreover closed it is
closed and represents the flux ({forward}`TauCeti.Diffeotopy.flux_eq_mk_eulerianFluxForm`). -/
def eulerianFluxForm (σ : SmoothForm J M ℝ 2) : RoughForm J M ℝ 1 :=
  fun x ↦ intervalIntegral (E := E [⋀^Fin 1]→L[ℝ] ℝ)
    (fun t ↦ RoughForm.interior (Φ.velocity (projIcc 0 1 zero_le_one t)) σ.val x)
    0 1 MeasureTheory.volume

/-- The Eulerian flux form at {lean}`x` is the time integral of the contractions
$`\iota_{X_t} \sigma` at {lean}`x`. -/
theorem eulerianFluxForm_apply (σ : SmoothForm J M ℝ 2) (x : M) :
    Φ.eulerianFluxForm σ x = intervalIntegral (E := E [⋀^Fin 1]→L[ℝ] ℝ)
      (fun t ↦ RoughForm.interior (Φ.velocity (projIcc 0 1 zero_le_one t)) σ.val x)
      0 1 MeasureTheory.volume :=
  (rfl)

/-- The constant diffeotopy has zero Eulerian flux form: its velocity field vanishes. -/
@[simp]
theorem eulerianFluxForm_refl (σ : SmoothForm J M ℝ 2) :
    (refl J ∞ M).eulerianFluxForm σ = 0 := by
  funext x
  rw [eulerianFluxForm_apply, Pi.zero_apply]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : E [⋀^Fin 1]→L[ℝ] ℝ))
    fun t _ ↦ ?_).trans intervalIntegral.integral_zero
  rw [velocity_refl, RoughForm.interior_zero_field, Pi.zero_apply]
  -- The two zeros differ only in reading the form's values over `TangentSpace J x` or over `E`.
  rfl

/-- *The homotopy-operator integrand of the inverse diffeotopy.* If every time slice $`\varphi_t`
preserves a form {lean}`σ`, then {lean}`σ` at $`\varphi_t^{-1} x`, evaluated on the time derivative
$`\partial_t (\varphi_t^{-1} x)` followed by the spatial derivatives $`d(\varphi_t^{-1}) v`, is
$`-\sigma_x(X_t x, v)`. For a two-form this is the integrand of the flux form of $`\varphi_t^{-1}`
at $`(x, t)`. -/
theorem apply_vecCons_mfderiv_cylinderMap_symm {k : ℕ} {σ : SmoothForm J M ℝ (k + 1)}
    (hΦ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) (p : M × unitInterval)
    (v : Fin k → E) :
    σ.val (Φ.symm.cylinderMap p) (Matrix.vecCons
        (mfderiv (J.prod (𝓡∂ 1)) J Φ.symm.cylinderMap p
          ((0 : E), (1 : TangentSpace (𝓡∂ 1) p.2)))
        fun i ↦ mfderiv (J.prod (𝓡∂ 1)) J Φ.symm.cylinderMap p
          ((v i : E), (0 : EuclideanSpace ℝ (Fin 1)))) =
      -σ.val p.1 (Matrix.vecCons (Φ.velocity p.2 p.1) v) := by
  obtain ⟨x, t⟩ := p
  set h := Φ.timeSlice t
  have hhy : h (Φ.symm.cylinderMap (x, t)) = x := by
    rw [cylinderMap_apply, timeSlice_apply]
    exact Φ.apply_mk_symm_apply t x
  -- The value of `σ` at a point only depends on the point, read in the model space.
  have hpt : ∀ {z z' : M}, z = z' → ∀ w : Fin (k + 1) → E, σ.val z w = σ.val z' w := by
    rintro z _ rfl w
    rfl
  -- The time derivative of `φ_t⁻¹ x` is carried by `dφ_t` to `-X_t x`.
  have htime := Φ.mfderiv_timeSlice_mfderiv_cylinderMap_symm (by simp) t x
  rw [← Φ.symm.cylinderMap_apply (x, t)] at htime
  -- The spatial derivative of `φ_t⁻¹` at `x` is undone by `dφ_t`.
  have hspace := Φ.mfderiv_timeSlice_mfderiv_cylinderMap_symm_inl (by simp) t x
  rw [← Φ.symm.cylinderMap_apply (x, t)] at hspace
  -- Since `φ_t` preserves `σ`, evaluate `σ` after pushing every vector forward by `dφ_t`.
  have hpres := (SmoothForm.mem_diffeomorphStabilizer_iff_forall.1 (hΦ t))
    (Φ.symm.cylinderMap (x, t))
  rw [← hpres, mpullback_apply]
  refine Eq.trans ?_ (((σ.val x).vecCons_smul v (-1) (Φ.velocity t x)).trans (neg_one_smul ℝ _))
  refine (congrArg (σ.val (h (Φ.symm.cylinderMap (x, t)))) (funext fun i ↦ ?_)).trans
    (hpt hhy _)
  cases i using Fin.cases with
  | zero => exact htime.trans (neg_one_smul ℝ (Φ.velocity t x : E)).symm
  | succ i => exact hspace (v i)

/-- *The Eulerian flux form is minus the flux form of the inverse.* If every time slice $`\varphi_t`
of a diffeotopy preserves {lean}`σ`, then $`\int_0^1 \iota_{X_t} \sigma\, dt` is minus the flux form
$`\int_0^1 \psi_t^* (\iota_{Y_t} \sigma)\, dt` of the inverse diffeotopy $`\psi_t = \varphi_t^{-1}`,
with velocity field $`Y_t`. -/
theorem eulerianFluxForm_eq_neg_fluxForm_symm {σ : SmoothForm J M ℝ 2}
    (hΦ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) :
    Φ.eulerianFluxForm σ = -(Φ.symm.fluxForm σ).val := by
  funext x
  rw [Pi.neg_apply, fluxForm_apply, eulerianFluxForm_apply]
  refine (intervalIntegral.integral_congr fun t _ ↦ ContinuousAlternatingMap.ext fun v ↦ ?_).trans
    intervalIntegral.integral_neg
  rw [_root_.neg_apply, curryLeft_mfderiv_cylinderMap_apply,
    Φ.apply_vecCons_mfderiv_cylinderMap_symm hΦ, neg_neg]
  exact RoughForm.interior_apply _ _ x v

/-- For a symplectic isotopy the Eulerian flux form is smooth. -/
theorem isSmoothForm_eulerianFluxForm {σ : SmoothForm J M ℝ 2}
    (hΦ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) :
    IsSmoothForm J ∞ (Φ.eulerianFluxForm σ) := by
  rw [Φ.eulerianFluxForm_eq_neg_fluxForm_symm hΦ, ← Submodule.coe_neg]
  exact (-Φ.symm.fluxForm σ).isSmoothForm

/-- For a closed two-form {lean}`σ` and a symplectic isotopy, the Eulerian flux form is closed. -/
theorem mextDeriv_eulerianFluxForm_eq_zero {σ : SmoothForm J M ℝ 2} (hσ : σ.IsClosed)
    (hΦ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) :
    mextDeriv (Φ.eulerianFluxForm σ) = 0 := by
  have hclosed := Φ.symm.fluxForm_mem_closedForms hσ
    (SmoothForm.final_mem_diffeomorphStabilizer
      (SmoothForm.timeSlice_symm_mem_diffeomorphStabilizer hΦ))
  rw [Φ.eulerianFluxForm_eq_neg_fluxForm_symm hΦ, ← Submodule.coe_neg]
  exact (mem_closedForms J _).1 (neg_mem hclosed)

/-- *The flux is the class of the Eulerian flux form.* For a closed two-form {lean}`σ` and a
diffeotopy $`\varphi_t` every time slice of which preserves {lean}`σ`, the flux
$`[\int_0^1 \varphi_t^* (\iota_{X_t} \sigma)\, dt]` is also the de Rham class of
$`\int_0^1 \iota_{X_t} \sigma\, dt`. -/
theorem flux_eq_mk_eulerianFluxForm (σ : closedForms J M 2)
    (hΦ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ.val) :
    Φ.flux σ (SmoothForm.final_mem_diffeomorphStabilizer hΦ) =
      deRhamCohomology.mk J 1
        ⟨⟨Φ.eulerianFluxForm σ.val, (Φ.isSmoothForm_eulerianFluxForm hΦ).mem_smoothBundleForms⟩,
          (mem_closedForms J _).2 (Φ.mextDeriv_eulerianFluxForm_eq_zero
            ((SmoothForm.isClosed_def _).mpr ((mem_closedForms J σ.val).mp σ.property)) hΦ)⟩ := by
  have hsymm := SmoothForm.final_mem_diffeomorphStabilizer
    (SmoothForm.timeSlice_symm_mem_diffeomorphStabilizer hΦ)
  rw [← neg_neg (Φ.flux σ _), ← Φ.flux_symm σ _ hsymm, flux_def, ← map_neg]
  congr 1
  refine Subtype.ext (Subtype.ext ?_)
  exact (Φ.eulerianFluxForm_eq_neg_fluxForm_symm hΦ).symm

/-! ### Flows -/

section Flow

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold J M]
  {v : (x : M) → TangentSpace J x}

/-- *The Eulerian flux form of a flow.* The diffeotopy which runs a complete smooth vector field
{lean}`v` for duration {lean}`a` has Eulerian flux form $`a \iota_v \sigma`, since its velocity
field is the time-independent field {lean}`a • v`. Unlike the corresponding formula for the flux
form
({name (scope := "TauCeti.Geometry.Symplectic.Flux.Flow")}`TauCeti.Diffeotopy.fluxForm_globalFlowDiffeotopy`),
no condition on $`\iota_v \sigma` is needed.
-/
theorem eulerianFluxForm_globalFlowDiffeotopy
    (hv : CMDiff ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle J M))) (hc : IsCompleteVectorField v)
    (a : ℝ) (σ : SmoothForm J M ℝ 2) :
    (globalFlowDiffeotopy le_top hv hc a).eulerianFluxForm σ = a • RoughForm.interior v σ.val := by
  funext x
  rw [eulerianFluxForm_apply]
  -- The integrand is the constant `a ι_v σ`, read in the model space of the integral.
  refine (intervalIntegral.integral_congr
    (g := fun _ ↦ show E [⋀^Fin 1]→L[ℝ] ℝ from a • RoughForm.interior v σ.val x)
    fun t _ ↦ ContinuousAlternatingMap.ext fun w ↦ ?_).trans ?_
  · refine (RoughForm.interior_apply _ _ x w).trans ?_
    rw [velocity_globalFlowDiffeotopy]
    exact ((σ.val x).vecCons_smul w a (v x)).trans
      (congrArg (a • ·) (RoughForm.interior_apply _ _ x w).symm)
  · rw [intervalIntegral.integral_const, sub_zero, one_smul, Pi.smul_apply]

end Flow

end Diffeotopy

end TauCeti
