/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Hamiltonian
public import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearization of contact Hamiltonian vector fields at their zeros

Let $`\alpha` be a contact form on a finite-dimensional manifold $`M`, with Reeb vector field
$`R_{\alpha}` and contact distribution $`\xi = \ker \alpha`, and let $`X_f` be the contact
Hamiltonian vector field of a function $`f`, defined by $`\alpha(X_f) = f` and
$`\iota_{X_f} d\alpha = (R_{\alpha} f) \alpha - df`
({name}`TauCeti.SmoothForm.contactHamiltonianVectorField`).

The field $`X_f` vanishes at $`p` exactly when $`f` vanishes at $`p` and $`df_p` vanishes on the
contact hyperplane $`\xi_p`
({name}`TauCeti.SmoothForm.IsContactForm.contactHamiltonianVectorField_eq_zero_iff`). In particular
$`X_f` vanishes wherever $`f` vanishes to second order, that is wherever $`f` and $`df` both vanish.

At such a point $`p`, read $`X_f` in the preferred chart at $`p` and let $`L` be the derivative of
its coordinate expression at the chart image of $`p`, the linearization of $`X_f` at $`p`.
Differentiate the two defining equations at $`p` along $`w`. Every term carrying a derivative of a
test vector field is multiplied by $`X_f(p) = 0` or by $`(R_{\alpha} f)(p) = 0` and drops out.
Differentiating $`\alpha(X_f) = f` gives $`\alpha_p(L w) = df_p(w) = 0`
({forward (full := TauCeti.SmoothForm.IsContactForm.apply_fderiv_mpullbackWithin_contactHamiltonianVectorField)}`apply_fderiv_mpullbackWithin_contactHamiltonianVectorField`),
so $`L` takes values in $`\xi_p`. Differentiating
$`d\alpha(X_f, Y) = (R_{\alpha} f) \alpha(Y) - df(Y)` gives, in terms of the critical Hessian
$`\operatorname{Hess} f(p)` of $`f` at $`p` ({name}`TauCeti.criticalHessian`),

$`d\alpha_p(L w, u) = \operatorname{Hess} f(p)(w, R_{\alpha}(p))\, \alpha_p(u) - \operatorname{Hess} f(p)(w, u)`

({forward (full := TauCeti.SmoothForm.IsContactForm.mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left)}`mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left`).
On the contact hyperplane this reads $`d\alpha_p(L w, u) = -\operatorname{Hess} f(p)(w, u)` for
$`u \in \xi_p`. Since $`d\alpha_p` is nondegenerate on $`\xi_p`, these properties determine $`L`:
$`L w = k` exactly when $`k \in \xi_p` and $`d\alpha_p(k, u) = -\operatorname{Hess} f(p)(w, u)` for
every $`u \in \xi_p`
({forward (full := TauCeti.SmoothForm.IsContactForm.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff)}`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`).
So if the Hessian of $`f` at $`p` is $`-d\alpha_p(K \cdot, \cdot)` on $`T_p M \times \xi_p` for a
linear map $`K` into $`\xi_p`, then the linearization of $`X_f` at $`p` is $`K`. In particular
$`L w = 0` exactly when $`\operatorname{Hess} f(p)(w, \cdot)` vanishes on $`\xi_p`
({forward (full := TauCeti.SmoothForm.IsContactForm.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_zero_iff)}`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_zero_iff`).

This is the pointwise computation behind the correction step of the isotropic neighbourhood theorem.
There, a quadratic Hamiltonian $`H(s) = -\tfrac{1}{2} d\alpha(K s, s)` in the normal directions of
an isotropic submanifold $`N`, extended so that $`H` and $`dH` vanish on $`N`, is used to realize a
prescribed normal map: its contact Hamiltonian vector field vanishes on $`N`, and the results here
identify its linearization at the points of $`N` from the Hessian of $`H`.

The chart computation of the linearization ({name}`TauCeti.mvfderiv_apply_vectorField_of_eq_zero`)
and its convention follow the symplectic analogue
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold")}`TauCeti.SmoothTwoForm.IsNondegenerate.criticalHessian_apply_eq_eval₂_fderiv`
in {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold`, which
identifies the Hessian at a critical point through the linearization of the Hamiltonian vector
field.

## Main results

All declarations are in the namespace {name}`TauCeti.SmoothForm.IsContactForm`.

* {forward (full := TauCeti.SmoothForm.IsContactForm.apply_fderiv_mpullbackWithin_contactHamiltonianVectorField)}`apply_fderiv_mpullbackWithin_contactHamiltonianVectorField`:
  at a second-order zero of $`f`, the linearization of $`X_f` takes values in $`\xi_p`.
* {forward (full := TauCeti.SmoothForm.IsContactForm.mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left)}`mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left`:
  the formula for $`d\alpha_p(L w, u)` through the critical Hessian of $`f`.
* {forward (full := TauCeti.SmoothForm.IsContactForm.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff)}`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff`:
  the linearization is the unique map into $`\xi_p` with
  $`d\alpha_p(L w, \cdot) = -\operatorname{Hess} f(p)(w, \cdot)` on $`\xi_p`.
* {forward (full := TauCeti.SmoothForm.IsContactForm.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_zero_iff)}`fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_zero_iff`:
  the kernel of the linearization.

## References

* Hansjörg Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced
  Mathematics 109 (2008), Sections 2.3 (contact Hamiltonians) and 2.5 (isotropic submanifolds
  and their neighbourhoods).
* Andreas Kriegl and Peter W. Michor, _The Convenient Setting of Global Analysis_, Mathematical
  Surveys and Monographs 53, American Mathematical Society (1997), Section 43.
-/

public section

open Filter Function Set
open scoped Manifold Topology ContDiff

namespace TauCeti.SmoothForm.IsContactForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {α : SmoothForm I M ℝ 1} {f : M → ℝ} {p : M}

/-! ### The linearization at a second-order zero -/

variable [I.Boundaryless]

/-- *The linearization of a contact Hamiltonian vector field takes values in the contact
hyperplane.* Let {lean}`α` be a contact form on a boundaryless finite-dimensional manifold and
{lean}`f` a $`C^2` function with $`f(p) = 0` and $`df_p = 0`. Let $`L` be the derivative at the
chart image of {lean}`p` of the coordinate expression of $`X_f` in the preferred chart at {lean}`p`.
Then $`\alpha_p(L w) = 0`. -/
theorem apply_fderiv_mpullbackWithin_contactHamiltonianVectorField (hα : α.IsContactForm)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf0 : f p = 0) (hcrit : mvfderiv I f p = 0)
    (w : TangentSpace I p) :
    α.val p ![fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
      (α.contactHamiltonianVectorField f) (range I)) (extChartAt I p p) w] = 0 := by
  -- Differentiate `α(X_f) = f` at `p`, where `X_f` vanishes and `df_p = 0`.
  have h := mvfderiv_apply_vectorField_fin_one_of_eq_zero (α.mdifferentiableAt p)
    (hα.mdifferentiable_contactHamiltonianVectorField hf p)
    (hα.contactHamiltonianVectorField_eq_zero_iff.2
      ⟨hf0, fun v _ ↦ by rw [hcrit, _root_.zero_apply]⟩) w
  rw [funext (hα.apply_contactHamiltonianVectorField f), hcrit,
    _root_.zero_apply] at h
  exact h.symm

/-- *The linearization of a contact Hamiltonian vector field at a second-order zero.* Let {lean}`α`
be a contact form on a boundaryless finite-dimensional manifold and {lean}`f` a $`C^2` function with
$`f(p) = 0` and $`df_p = 0`. Let $`L` be the derivative at the chart image of {lean}`p` of the
coordinate expression of $`X_f` in the preferred chart at {lean}`p`. Then, in terms of the critical
Hessian of {lean}`f`,

$`d\alpha_p(L w, u) = \operatorname{Hess} f(p)(w, R_{\alpha}(p))\, \alpha_p(u) - \operatorname{Hess} f(p)(w, u)`.
-/
theorem mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left
    (hα : α.IsContactForm)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf0 : f p = 0) (hcrit : mvfderiv I f p = 0)
    (w u : TangentSpace I p) :
    mextDeriv α.val p ![fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (α.contactHamiltonianVectorField f) (range I)) (extChartAt I p p) w, u] =
      criticalHessian I f p w (α.reebVectorField p) * α.val p ![u] -
        criticalHessian I f p w u := by
  -- Extend `u` to a vector field `Y` and differentiate `dα(X_f, Y)` at `p`, where `X_f` vanishes.
  let Y : (y : M) → TangentSpace I y := FiberBundle.extend E u
  have hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) p :=
    FiberBundle.mdifferentiableAt_extend I E u
  rw [← show Y p = u from FiberBundle.extend_apply_self E u]
  have h := mvfderiv_apply_vectorField_fin_two_of_eq_zero ((mextDerivₗ I 1 α).mdifferentiableAt p)
    (hα.mdifferentiable_contactHamiltonianVectorField hf p) hY
    (hα.contactHamiltonianVectorField_eq_zero_iff.2
      ⟨hf0, fun v _ ↦ by rw [hcrit, _root_.zero_apply]⟩) w
  rw [mextDerivₗ_apply] at h
  refine h.symm.trans ?_
  -- By the contraction equation, `dα(X_f, Y) = (R_α f) α(Y) - df(Y)`.
  have hfun : (fun y ↦ mextDeriv α.val y ![α.contactHamiltonianVectorField f y, Y y]) =
      fun y ↦ mvfderiv I f y (α.reebVectorField y) * α.val y ![Y y] - mvfderiv I f y (Y y) :=
    funext fun y ↦ hα.mextDeriv_contactHamiltonianVectorField_left f y (Y y)
  -- Differentiate the right side at `p`, where `R_α f` vanishes.
  have hR : MDifferentiableAt I I.tangent
      (fun y ↦ (α.reebVectorField y : TangentBundle I M)) p :=
    (hα.contMDiff_reebVectorField p).mdifferentiableAt (by simp)
  have hRf := hα.mdifferentiable_mvfderiv_reebVectorField hf p
  have hαY : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ α.val y ![Y y]) p :=
    α.mdifferentiableAt_apply_vectorField (V := fun i y ↦ ![Y y] i) fun i ↦ by
      fin_cases i
      exact hY
  have hRfαY : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ mvfderiv I f y (α.reebVectorField y) * α.val y ![Y y]) p := hRf.mul hαY
  have hdfY := mdifferentiableAt_mvfderiv_apply (hf p) le_rfl hY
  rw [hfun, mvfderiv_fun_sub hRfαY hdfY, mvfderiv_fun_mul hRf hαY,
    criticalHessian_apply_eq_mvfderiv (hf p) hcrit hR w,
    criticalHessian_apply_eq_mvfderiv (hf p) hcrit hY w, hcrit, _root_.zero_apply,
    zero_smul, zero_add]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- *The linearization of a contact Hamiltonian vector field on the contact hyperplane.* At a point
{lean}`p` where the $`C^2` function {lean}`f` and its differential vanish, the linearization $`L` of
$`X_f` at {lean}`p` satisfies $`d\alpha_p(L w, u) = -\operatorname{Hess} f(p)(w, u)` for every
$`u \in \xi_p`. -/
theorem mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left_of_mem
    (hα : α.IsContactForm)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf0 : f p = 0) (hcrit : mvfderiv I f p = 0)
    (w : TangentSpace I p) {u : TangentSpace I p} (hu : u ∈ α.kerDistribution p) :
    mextDeriv α.val p ![fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (α.contactHamiltonianVectorField f) (range I)) (extChartAt I p p) w, u] =
      -criticalHessian I f p w u := by
  rw [hα.mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left hf hf0 hcrit,
    mem_kerDistribution.1 hu, mul_zero, zero_sub]

/-- *Characterization of the linearization of a contact Hamiltonian vector field.* At a point
{lean}`p` where the $`C^2` function {lean}`f` and its differential vanish, the linearization $`L` of
$`X_f` at {lean}`p` sends {lean}`w` to {lean}`k` exactly when {lean}`k` lies in the contact
hyperplane $`\xi_p` and $`d\alpha_p(k, u) = -\operatorname{Hess} f(p)(w, u)` for every
$`u \in \xi_p`. The two conditions determine {lean}`k`, since $`d\alpha_p` is nondegenerate on
$`\xi_p`. -/
theorem fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff (hα : α.IsContactForm)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf0 : f p = 0) (hcrit : mvfderiv I f p = 0)
    (w k : TangentSpace I p) :
    fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (α.contactHamiltonianVectorField f) (range I)) (extChartAt I p p) w = k ↔
      k ∈ α.kerDistribution p ∧
        ∀ u ∈ α.kerDistribution p, mextDeriv α.val p ![k, u] = -criticalHessian I f p w u := by
  have hL := hα.apply_fderiv_mpullbackWithin_contactHamiltonianVectorField hf hf0 hcrit w
  have hLu := fun u (hu : u ∈ α.kerDistribution p) ↦
    hα.mextDeriv_fderiv_mpullbackWithin_contactHamiltonianVectorField_left_of_mem hf hf0 hcrit w hu
  refine ⟨?_, fun ⟨hk, hku⟩ ↦
    hα.eq_of_mem_kerDistribution_of_forall_mextDeriv_eq hL (mem_kerDistribution.1 hk)
      fun u hu ↦ (hLu u hu).trans (hku u hu).symm⟩
  rintro rfl
  exact ⟨mem_kerDistribution.2 hL, hLu⟩

/-- *The kernel of the linearization of a contact Hamiltonian vector field.* At a point {lean}`p`
where the $`C^2` function {lean}`f` and its differential vanish, the linearization $`L` of $`X_f` at
{lean}`p` kills {lean}`w` exactly when $`\operatorname{Hess} f(p)(w, \cdot)` vanishes on the contact
hyperplane $`\xi_p`. -/
theorem fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_zero_iff
    (hα : α.IsContactForm)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hf0 : f p = 0) (hcrit : mvfderiv I f p = 0)
    (w : TangentSpace I p) :
    fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
        (α.contactHamiltonianVectorField f) (range I)) (extChartAt I p p) w = 0 ↔
      ∀ u ∈ α.kerDistribution p, criticalHessian I f p w u = 0 := by
  refine (hα.fderiv_mpullbackWithin_contactHamiltonianVectorField_apply_eq_iff hf hf0 hcrit w
    0).trans ?_
  refine ⟨fun ⟨_, h⟩ u hu ↦ ?_, fun h ↦ ⟨zero_mem _, fun u hu ↦ ?_⟩⟩
  · have := h u hu
    rwa [(mextDeriv α.val p).map_coord_zero (m := ![0, u]) 0 rfl, zero_eq_neg] at this
  · rw [(mextDeriv α.val p).map_coord_zero (m := ![0, u]) 0 rfl, h u hu, neg_zero]

end TauCeti.SmoothForm.IsContactForm
