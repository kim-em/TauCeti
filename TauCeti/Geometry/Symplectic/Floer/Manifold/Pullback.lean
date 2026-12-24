/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back Hamiltonian perturbation data for manifold targets

A punctured domain carries no global coordinate, so the perturbed derivative, energy density,
symplectic area density, and Hamiltonian curvature of a map
$`u : \mathbb{R} \times \mathbb{R} \to M` into a manifold must be compared across changes of domain
coordinates $`\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}`.

For the pulled-back datum $`\varphi^*K` ({name}`TauCeti.Floer.perturbationPullback`) and the
reparametrized map $`u \circ \varphi`:

* the perturbed derivative is $`(du - X_K) \circ d\varphi`
  ({forward (full := TauCeti.SmoothTwoForm.perturbedMFDeriv_perturbationPullback)}`SmoothTwoForm.perturbedMFDeriv_perturbationPullback`);
* holomorphic changes of coordinates preserve the Floer equation
  ({forward (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback)}`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback`);
* the energy density, the symplectic area density, and the Hamiltonian curvature are each multiplied
  by the Jacobian determinant $`\det d\varphi`
  ({forward (full := TauCeti.SmoothTwoForm.floerEnergyDensity_perturbationPullback)}`SmoothTwoForm.floerEnergyDensity_perturbationPullback`,
  {forward (full := TauCeti.SmoothTwoForm.eval₂_mfderiv_comp_stdComplexLine)}`SmoothTwoForm.eval₂_mfderiv_comp_stdComplexLine`,
  {forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_perturbationPullback)}`SmoothTwoForm.hamiltonianCurvature_perturbationPullback`).

By the change of variables formula, the energy, the symplectic area, the integrated curvature, and
the curvature allowance over a region may therefore be computed in any orientation-preserving
(or, for the curvature allowance, arbitrary injective) chart. These are the manifold-target
versions of the identities in {module}`TauCeti.Geometry.Symplectic.Floer.Pullback`.

## Main results

* {forward}`TauCeti.Floer.differentiableAt_domain_of_contMDiffAt`,
  {forward}`TauCeti.Floer.mdifferentiableAt_target_of_contMDiffAt`: a datum on $`\mathbb{C}` with
  manifold target that is $`C^n`, $`n \ne 0`, jointly in the domain and target points is
  differentiable in each of them.
* {forward (full := TauCeti.SmoothTwoForm.mdifferentiableAt_hamiltonianVectorField_perturbationPullback)}`SmoothTwoForm.mdifferentiableAt_hamiltonianVectorField_perturbationPullback`:
  the Hamiltonian vector fields of the components of $`\varphi^*K` are differentiable sections where
  those of $`K` are.
* {forward (full := TauCeti.SmoothTwoForm.perturbedMFDeriv_perturbationPullback)}`SmoothTwoForm.perturbedMFDeriv_perturbationPullback`,
  {forward (full := TauCeti.SmoothTwoForm.floerEnergyDensity_perturbationPullback)}`SmoothTwoForm.floerEnergyDensity_perturbationPullback`,
  {forward (full := TauCeti.SmoothTwoForm.eval₂_mfderiv_comp_stdComplexLine)}`SmoothTwoForm.eval₂_mfderiv_comp_stdComplexLine`,
  {forward (full := TauCeti.SmoothTwoForm.hamiltonianCurvature_perturbationPullback)}`SmoothTwoForm.hamiltonianCurvature_perturbationPullback`:
  naturality of the perturbed derivative, and the energy density, the area density and the curvature
  as two-forms on the domain. Consequently holomorphic changes of coordinates preserve the Floer
  equation
  ({forward (full := TauCeti.SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback)}`SmoothTwoForm.isComplexLinearMap_perturbedMFDeriv_perturbationPullback`);
  for the exchange $`w \mapsto 1 - w`, see
  {module -checked}`TauCeti.Geometry.Symplectic.Floer.Manifold.Exchange`.
* {forward (full := TauCeti.SmoothTwoForm.integral_floerEnergyDensity_image)}`SmoothTwoForm.integral_floerEnergyDensity_image`,
  {forward (full := TauCeti.SmoothTwoForm.integral_eval₂_mfderiv_stdComplexLine_image)}`SmoothTwoForm.integral_eval₂_mfderiv_stdComplexLine_image`,
  {forward (full := TauCeti.SmoothTwoForm.integral_hamiltonianCurvature_image)}`SmoothTwoForm.integral_hamiltonianCurvature_image`,
  {forward (full := TauCeti.SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_image)}`SmoothTwoForm.lintegral_enorm_hamiltonianCurvature_image`:
  invariance of the energy, the symplectic area, the integrated curvature and the curvature
  allowance under changes of domain coordinates.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, Section 8.1,
  on Hamiltonian perturbations, curvature, and the energy identity.
* P. Seidel, _Fukaya categories and Picard–Lefschetz theory_, Section 8.
-/

public noncomputable section

open Filter Function
open scoped Manifold Topology

namespace TauCeti.Floer

section Differentiable

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {K : ℂ → M → ℂ →L[ℝ] ℝ} {w : ℝ × ℝ} {x : M} {n : WithTop ℕ∞}

/-- If a datum {lean}`K` on $`\mathbb{C}` with manifold target is $`C^n`, $`n \ne 0`, jointly in the
domain and target points, then, in the real coordinates, its value on a fixed tangent vector is
differentiable in the domain point. This is the manifold-target version of
{name}`TauCeti.Floer.differentiableAt_domain_of_differentiableAt`. -/
theorem differentiableAt_domain_of_contMDiffAt
    (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n (fun p : ℂ × M ↦ K p.1 p.2)
      (Complex.equivRealProdCLM.symm w, x)) (hn : n ≠ 0) (v : ℂ) :
    DifferentiableAt ℝ (fun z ↦ K (Complex.equivRealProdCLM.symm z) x v) w := by
  have hK' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n (fun z ↦ K z x)
      (Complex.equivRealProdCLM.symm w) :=
    hK.comp (f := fun z : ℂ ↦ (z, x)) _ (contMDiffAt_id.prodMk contMDiffAt_const)
  exact ((hK'.contDiffAt.differentiableAt hn).comp w
    Complex.equivRealProdCLM.symm.differentiableAt).clm_apply (differentiableAt_const v)

/-- If a datum {lean}`K` on $`\mathbb{C}` with manifold target is $`C^n`, $`n \ne 0`, jointly in the
domain and target points, then its value on a fixed tangent vector is differentiable in the target
point. This is the manifold-target version of
{name}`TauCeti.Floer.differentiableAt_target_of_differentiableAt`. -/
theorem mdifferentiableAt_target_of_contMDiffAt
    (hK : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ →L[ℝ] ℝ) n (fun p : ℂ × M ↦ K p.1 p.2)
      (Complex.equivRealProdCLM.symm w, x)) (hn : n ≠ 0) (v : ℂ) :
    MDifferentiableAt I 𝓘(ℝ) (fun y ↦ K (Complex.equivRealProdCLM.symm w) y v) x :=
  ((hK.comp (f := fun y : M ↦ (Complex.equivRealProdCLM.symm w, y)) x
    (contMDiffAt_const.prodMk contMDiffAt_id)).clm_apply contMDiffAt_const).mdifferentiableAt hn

end Differentiable

end TauCeti.Floer

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {Ks Kt : ℝ × ℝ → M → ℝ} {u : ℝ × ℝ → M}

section Pullback

open Floer

variable {φ : ℝ × ℝ → ℝ × ℝ} {w : ℝ × ℝ} {x : M}

/-- The Hamiltonian vector field of a component of the pullback $`\varphi^*K` is the corresponding
combination of the Hamiltonian vector fields of $`K_s` and $`K_t` at {lean}`φ w`. -/
theorem hamiltonianVectorField_perturbationPullback (ω : SmoothTwoForm I M)
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) x) (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) x)
    (v : ℝ × ℝ) : ω.hamiltonianVectorField (perturbationPullback φ Ks Kt v w) x =
      (fderiv ℝ φ w v).1 • ω.hamiltonianVectorField (Ks (φ w)) x +
        (fderiv ℝ φ w v).2 • ω.hamiltonianVectorField (Kt (φ w)) x := by
  have h : perturbationPullback φ Ks Kt v w =
      (fderiv ℝ φ w v).1 • Ks (φ w) + (fderiv ℝ φ w v).2 • Kt (φ w) := by
    funext y
    simp [perturbationPullback_apply]
  rw [h, hamiltonianVectorField_add (hKs.const_smul _) (hKt.const_smul _),
    hamiltonianVectorField_const_smul, hamiltonianVectorField_const_smul]

/-- *The Hamiltonian vector fields of a pulled-back datum are differentiable sections.* If the
Hamiltonians $`K_s` and $`K_t` at {lean}`φ w` are differentiable near {lean}`x` and their
Hamiltonian vector fields are differentiable sections at {lean}`x`, then so is the Hamiltonian
vector field of the component of $`\varphi^*K` on any tangent vector {lean}`v` at {lean}`w`, which
is $`(d\varphi_w v)_1 X_{K_s} + (d\varphi_w v)_2 X_{K_t}` near {lean}`x`. -/
theorem mdifferentiableAt_hamiltonianVectorField_perturbationPullback (ω : SmoothTwoForm I M)
    (hKs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) y)
    (hKt : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) y)
    (hXs : MDiffAt (T% (ω.hamiltonianVectorField (Ks (φ w)))) x)
    (hXt : MDiffAt (T% (ω.hamiltonianVectorField (Kt (φ w)))) x) (v : ℝ × ℝ) :
    MDiffAt (T% (ω.hamiltonianVectorField (perturbationPullback φ Ks Kt v w))) x := by
  refine (mdifferentiableAt_add_section (hXs.const_smul_section (fderiv ℝ φ w v).1)
    (hXt.const_smul_section (fderiv ℝ φ w v).2)).congr_of_eventuallyEq ?_
  filter_upwards [hKs, hKt] with y hys hyt
  rw [ω.hamiltonianVectorField_perturbationPullback hys hyt v]
  simp only [Pi.add_apply, Pi.smul_apply]

/-- *Naturality of the perturbed derivative.* The perturbed derivative of the reparametrized map
$`u \circ \varphi` for the pulled-back datum $`\varphi^*K` is $`(du - X_K) \circ d\varphi`, in the
tangent space $`T_{u(\varphi(w))} M`. -/
theorem perturbedMFDeriv_perturbationPullback (ω : SmoothTwoForm I M)
    (hφ : DifferentiableAt ℝ φ w) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ω.perturbedMFDeriv (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (ω.perturbedMFDeriv Ks Kt u (φ w)).comp (fderiv ℝ φ w) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv := (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).apply_stdComplexLine v
  simp only [ContinuousLinearMap.coe_coe] at hv
  -- The chain rule, with the derivative of `φ` read as an `fderiv`.
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ w) (fderiv ℝ φ w v) := by
    rw [mfderiv_comp w hu hφ.mdifferentiableAt, mfderiv_eq_fderiv]
    exact ContinuousLinearMap.comp_apply _ _ _
  -- Unfold both perturbed derivatives and expand `X_{φ^*K}`.
  simp only [ContinuousLinearMap.comp_apply, perturbedMFDeriv_apply, hd, comp_apply,
    ω.hamiltonianVectorField_perturbationPullback hKs hKt]
  -- Expand `dφ_w v` in the coordinate directions and normalize.
  simp only [hv,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, add_smul, smul_add,
    mul_smul]
  abel

/-- *Holomorphic changes of coordinates preserve the Floer equation.* If $`d\varphi` is complex
linear at {lean}`w` and {lean}`u` solves $`(du - X_K)^{0,1} = 0` at {lean}`φ w` for an almost
complex structure {lean}`J` on $`T_{u(\varphi(w))} M`, then $`u \circ \varphi` solves the Floer
equation for the pulled-back datum $`\varphi^*K` at {lean}`w`. -/
theorem isComplexLinearMap_perturbedMFDeriv_perturbationPullback (ω : SmoothTwoForm I M)
    {J : AlmostComplexStructure (TangentSpace I (u (φ w)))} (hφ : DifferentiableAt ℝ φ w)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w)))
    (hφJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv Ks Kt u (φ w)).toLinearMap) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J
      (ω.perturbedMFDeriv (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w).toLinearMap := by
  rw [ω.perturbedMFDeriv_perturbationPullback hφ hu hKs hKt, ContinuousLinearMap.toLinearMap_comp]
  exact h.comp hφJ

/-- *The energy density is a two-form.* The Floer energy density of $`u \circ \varphi` for the
pulled-back datum $`\varphi^*K` is the Jacobian determinant of {lean}`φ` times the energy density of
{lean}`u` for $`K` at {lean}`φ w`. No nondegeneracy of the two-form is needed. -/
theorem floerEnergyDensity_perturbationPullback (ω : SmoothTwoForm I M)
    (hφ : DifferentiableAt ℝ φ w) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ω.floerEnergyDensity (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w =
      (fderiv ℝ φ w).det * ω.floerEnergyDensity Ks Kt u (φ w) := by
  -- Expand the perturbed derivative of `u` on the columns of `dφ_w`.
  have hP (e : ℝ × ℝ) : ω.perturbedMFDeriv Ks Kt u (φ w) (fderiv ℝ φ w e) =
      (fderiv ℝ φ w e).1 • ω.perturbedMFDeriv Ks Kt u (φ w) stdComplexLineReal +
        (fderiv ℝ φ w e).2 • ω.perturbedMFDeriv Ks Kt u (φ w) stdComplexLineImag := by
    simpa using (ω.perturbedMFDeriv Ks Kt u (φ w) :
      ℝ × ℝ →ₗ[ℝ] TangentSpace I (u (φ w))).apply_stdComplexLine (fderiv ℝ φ w e)
  rw [floerEnergyDensity_def, floerEnergyDensity_def,
    ω.perturbedMFDeriv_perturbationPullback hφ hu hKs hKt]
  simp only [ContinuousLinearMap.comp_apply, hP, stdComplexLineReal_eq, stdComplexLineImag_eq]
  exact ω.eval₂_smul_add_smul_det _ (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) _ _

/-- *The area density is a two-form.* The symplectic area density
$`\omega(\partial_s (u \circ \varphi), \partial_t (u \circ \varphi))` at {lean}`w` is the Jacobian
determinant of {lean}`φ` times the area density $`\omega(\partial_s u, \partial_t u)` at
{lean}`φ w`. -/
theorem eval₂_mfderiv_comp_stdComplexLine (ω : SmoothTwoForm I M)
    (hφ : DifferentiableAt ℝ φ w) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w)) :
    SmoothBundleForm.eval₂ ω ((u ∘ φ) w) (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineImag) =
      (fderiv ℝ φ w).det * SmoothBundleForm.eval₂ ω (u (φ w))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ w) stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u (φ w) stdComplexLineImag) := by
  -- The area density is the energy density of the zero perturbation.
  simpa only [perturbationPullback_zero, floerEnergyDensity_zero] using
    ω.floerEnergyDensity_perturbationPullback (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) hφ hu
      mdifferentiableAt_const mdifferentiableAt_const

/-- *The curvature is a two-form.* For a $`C^2` change of coordinates {lean}`φ`, the curvature of
the pulled-back datum $`\varphi^*K` is the Jacobian determinant of {lean}`φ` times the curvature of
$`K` at {lean}`φ w`. -/
theorem hamiltonianCurvature_perturbationPullback (ω : SmoothTwoForm I M)
    (hφ : ContDiffAt ℝ 2 φ w) (hKs : DifferentiableAt ℝ (fun z ↦ Ks z x) (φ w))
    (hKt : DifferentiableAt ℝ (fun z ↦ Kt z x) (φ w))
    (hKs' : MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) x)
    (hKt' : MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) x) :
    ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w x =
      (fderiv ℝ φ w).det * ω.hamiltonianCurvature Ks Kt (φ w) x := by
  have hbracket : ω.poissonBracket (perturbationPullback φ Ks Kt stdComplexLineReal w)
      (perturbationPullback φ Ks Kt stdComplexLineImag w) x =
        (fderiv ℝ φ w).det * ω.poissonBracket (Ks (φ w)) (Kt (φ w)) x := by
    simp only [poissonBracket_def, ω.hamiltonianVectorField_perturbationPullback hKs' hKt',
      stdComplexLineReal_eq, stdComplexLineImag_eq]
    exact ω.eval₂_smul_add_smul_det _ (fderiv ℝ φ w : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) _ _
  rw [hamiltonianCurvature_def, hamiltonianCurvature_def]
  linear_combination fderiv_perturbationPullback_sub_fderiv_perturbationPullback hφ hKs hKt -
    hbracket

end Pullback

section Integral

open Floer MeasureTheory Set

variable {φ : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)}

/-- *Invariance of the energy under changes of coordinates.* For a change of coordinates {lean}`φ`
that is injective and orientation preserving on a measurable set {lean}`s`, the energy of {lean}`u`
for $`K` over $`\varphi '' s` is the energy of $`u \circ \varphi` for $`\varphi^*K` over {lean}`s`.
-/
theorem integral_floerEnergyDensity_image (ω : SmoothTwoForm I M) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det)
    (hu : ∀ w ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w))
    (hKs : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ∫ z in φ '' s, ω.floerEnergyDensity Ks Kt u z =
      ∫ w in s, ω.floerEnergyDensity (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) (u ∘ φ) w :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj hφ fun w hw ↦ by
    rw [abs_of_nonneg (hdet w hw), smul_eq_mul,
      ω.floerEnergyDensity_perturbationPullback (hφ w hw) (hu w hw) (hKs w hw) (hKt w hw)]

/-- *Invariance of the symplectic area under changes of coordinates.* For a change of coordinates
{lean}`φ` that is injective and orientation preserving on a measurable set {lean}`s`, the symplectic
area $`\int \omega(\partial_s u, \partial_t u)` of {lean}`u` over $`\varphi '' s` is the symplectic
area of $`u \circ \varphi` over {lean}`s`. -/
theorem integral_eval₂_mfderiv_stdComplexLine_image (ω : SmoothTwoForm I M)
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, DifferentiableAt ℝ φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det)
    (hu : ∀ w ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (φ w)) :
    ∫ z in φ '' s, SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) =
      ∫ w in s, SmoothBundleForm.eval₂ ω ((u ∘ φ) w)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ φ) w stdComplexLineImag) :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj hφ fun w hw ↦ by
    rw [abs_of_nonneg (hdet w hw), smul_eq_mul,
      ω.eval₂_mfderiv_comp_stdComplexLine (hφ w hw) (hu w hw)]

/-- *Invariance of the integrated curvature under changes of coordinates.* For a $`C^2` change of
coordinates {lean}`φ` that is injective and orientation preserving on a measurable set {lean}`s`,
the integral of the curvature $`R_K(u)` over $`\varphi '' s` is the integral of
$`R_{\varphi^*K}(u \circ \varphi)` over {lean}`s`. -/
theorem integral_hamiltonianCurvature_image (ω : SmoothTwoForm I M) (hs : MeasurableSet s)
    (hinj : InjOn φ s) (hφ : ∀ w ∈ s, ContDiffAt ℝ 2 φ w)
    (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ φ w).det)
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Ks z (u (φ w))) (φ w))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Kt z (u (φ w))) (φ w))
    (hKs' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ∫ z in φ '' s, ω.hamiltonianCurvature Ks Kt z (u z) =
      ∫ w in s, ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w (u (φ w)) :=
  integral_image_eq_integral_of_eq_abs_det_smul hs hinj
    (fun w hw ↦ (hφ w hw).differentiableAt (by norm_num)) fun w hw ↦ by
      rw [abs_of_nonneg (hdet w hw), smul_eq_mul, ω.hamiltonianCurvature_perturbationPullback
        (hφ w hw) (hKs w hw) (hKt w hw) (hKs' w hw) (hKt' w hw)]

/-- *Invariance of the curvature allowance under changes of coordinates.* For a $`C^2` change of
coordinates {lean}`φ` that is injective on a measurable set {lean}`s`, the lower Lebesgue integral
of $`|R_K(u)|` over $`\varphi '' s` is that of $`|R_{\varphi^*K}(u \circ \varphi)|` over {lean}`s`.
No orientation, integrability or measurability hypothesis is needed, so curvature allowances along
arbitrary maps {lean}`u` may be computed in any chart. -/
theorem lintegral_enorm_hamiltonianCurvature_image (ω : SmoothTwoForm I M)
    (hs : MeasurableSet s) (hinj : InjOn φ s) (hφ : ∀ w ∈ s, ContDiffAt ℝ 2 φ w)
    (hKs : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Ks z (u (φ w))) (φ w))
    (hKt : ∀ w ∈ s, DifferentiableAt ℝ (fun z ↦ Kt z (u (φ w))) (φ w))
    (hKs' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Ks (φ w)) (u (φ w)))
    (hKt' : ∀ w ∈ s, MDifferentiableAt I 𝓘(ℝ) (Kt (φ w)) (u (φ w))) :
    ∫⁻ z in φ '' s, ‖ω.hamiltonianCurvature Ks Kt z (u z)‖ₑ =
      ∫⁻ w in s, ‖ω.hamiltonianCurvature (perturbationPullback φ Ks Kt stdComplexLineReal)
        (perturbationPullback φ Ks Kt stdComplexLineImag) w (u (φ w))‖ₑ :=
  lintegral_enorm_image_eq_lintegral_enorm_of_eq_det_smul hs hinj
    (fun w hw ↦ (hφ w hw).differentiableAt (by norm_num)) fun w hw ↦
      ω.hamiltonianCurvature_perturbationPullback (hφ w hw) (hKs w hw) (hKt w hw) (hKs' w hw)
        (hKt' w hw)

end Integral

end TauCeti.SmoothTwoForm
