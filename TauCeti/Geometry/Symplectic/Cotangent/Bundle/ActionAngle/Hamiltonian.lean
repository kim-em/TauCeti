/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.Homotopy.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian vector fields in action–angle coordinates

Let $`p > 0` and let $`T^n = \iota \to \operatorname{AddCircle}(p)`. A covector $`\xi` of the torus
over $`[\theta]` has *actions* $`I_j = \xi(e_j)` ({name}`TauCeti.CotangentBundle.torusActions`), and
in the action–angle coordinates $`\kappa(\theta, I) = \sum_j I_j \, d\theta_j`
({name}`TauCeti.CotangentBundle.actionAngleCover`) the canonical symplectic form of $`T\cdot T^n` is
$`\omega = \sum_j d\theta_j \wedge dI_j`. The action map is smooth, since its composite with the
surjective local diffeomorphism $`\kappa` is the projection $`(\theta, I) \mapsto I`.

A Hamiltonian that depends on the actions alone, $`H = h(I)`, therefore has the Hamiltonian vector
field (for the convention $`\iota_{X_H} \omega = dH`)

$`X_H = \sum_j \frac{\partial h}{\partial I_j} \, \partial_{\theta_j}`

({forward}`TauCeti.CotangentBundle.hamiltonianVectorField_comp_torusActions_actionAngleCover`): it
moves the angles with the constant frequencies $`\partial h / \partial I_j` and fixes the actions.
Its integral curves are the linear motions $`t \mapsto \kappa(\theta + t \nabla h(I), I)` on the
invariant tori of constant action
({forward}`TauCeti.CotangentBundle.isMIntegralCurve_actionAngleCover_add_smul`); in particular the
flow of $`X_H` is complete. Only differentiability of $`h` at the actions in question is needed. For
$`h` of class $`C^2` these are all the integral curves, by uniqueness of integral curves of the
$`C^1` field $`X_H`
({forward}`TauCeti.CotangentBundle.eq_actionAngleCover_add_smul_of_isMIntegralCurve`,
{forward}`TauCeti.CotangentBundle.exists_eq_actionAngleCover_add_smul_of_isMIntegralCurve`). A
linear motion with frequencies $`a` has period $`T` exactly when $`T a \in p \mathbb{Z}^{\iota}`
({name}`TauCeti.CotangentBundle.periodic_actionAngleCover_add_smul_iff`, in
{module}`TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Basic`). Over a period $`T` of
such a motion each angle $`\theta_j` turns $`T \partial h/\partial I_j / p` times around its circle,
so for $`h` of class $`C^2` a periodic orbit that is contractible in $`T\cdot T^n` has zero
frequencies and is constant
({forward}`TauCeti.CotangentBundle.eq_of_isMIntegralCurve_hamiltonianVectorField_comp_torusActions`).

The same formula holds in every action–angle chart. If a map $`\Phi` from a manifold with a
nondegenerate two-form $`\sigma` to $`T\cdot T^n` is a local diffeomorphism at $`y`, preserves the
symplectic forms there, and a function $`f` agrees near $`y` with $`h \circ`
{name}`TauCeti.CotangentBundle.torusActions` $`\circ \Phi`, then the differential of $`\Phi` carries
the Hamiltonian vector field of $`f` at $`y` to
$`\sum_j \frac{\partial h}{\partial I_j} \, \partial_{\theta_j}`
({forward}`TauCeti.CotangentBundle.mfderiv_hamiltonianVectorField_eq_mfderiv_actionAngleCover`).
This is the form in which the Liouville–Arnold theorem describes the motion of an integrable system
near a compact regular level.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 49–50 (the equations of motion in action–angle
  variables).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 18.4.
-/

public section

noncomputable section

open Bundle Function Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

namespace CotangentBundle

variable (p : ℝ) [Fact (0 < p)] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Hamiltonian vector fields of functions of the actions -/

/-- The value of $`d(h \circ I)` on the image of a tangent vector {lean}`u` under the differential
of the action–angle covering map: the derivative of {lean}`h` in the action component of {lean}`u`.
-/
private theorem mvfderiv_comp_torusActions_mfderiv_actionAngleCover {h : (ι → ℝ) → ℝ}
    {x : (ι → ℝ) × (ι → ℝ)} (hh : DifferentiableAt ℝ h x.2)
    (u : TangentSpace 𝓘(ℝ, (ι → ℝ) × (ι → ℝ)) x) :
    mvfderiv ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
        (h ∘ torusActions p) (actionAngleCover p x)
        (mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
          ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
          (actionAngleCover p) x u) =
      fderiv ℝ h x.2 u.2 := by
  have hκ := (contMDiff_actionAngleCover (ι := ι) p x).mdifferentiableAt (by simp)
  have hH := mdifferentiableAt_comp_torusActions p (z := actionAngleCover p x)
    ((torusActions_actionAngleCover p x).symm ▸ hh)
  rw [← mvfderiv_comp_apply x hH hκ u, comp_assoc, torusActions_comp_actionAngleCover,
    mvfderiv_eq_fderiv_apply, (hh.hasFDerivAt.comp x hasFDerivAt_snd).fderiv]
  -- The tangent space of the model `ℝ^ι × ℝ^ι` is that space itself, so `u` is its own pair of
  -- coordinates and `(dh ∘ snd) u` is `dh (u.2)`; the generic rewrites cannot see through it.
  exact ContinuousLinearMap.comp_apply _ _ _

/-- *Hamilton's equations in action–angle coordinates.* For a Hamiltonian $`H = h(I)` that depends
on the actions alone, the Hamiltonian vector field at $`\kappa(\theta, I)` is
$`\sum_j \frac{\partial h}{\partial I_j} \, \partial_{\theta_j}`: it moves the angles with the
frequencies $`\partial h / \partial I_j` and fixes the actions. -/
theorem hamiltonianVectorField_comp_torusActions_actionAngleCover {h : (ι → ℝ) → ℝ}
    {x : (ι → ℝ) × (ι → ℝ)} (hh : DifferentiableAt ℝ h x.2) :
    (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)).hamiltonianVectorField
        (h ∘ torusActions p) (actionAngleCover p x) =
      mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
        (actionAngleCover p) x (fun j ↦ fderiv ℝ h x.2 (Pi.single j 1), 0) := by
  have hω := (isSymplectic_symplecticForm (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    (M := ι → AddCircle p)).isNondegenerate
  have hsurj := ((isLocalDiffeomorph_actionAngleCover (ι := ι) p x).isInvertible_mfderiv
    (by simp)).surjective
  -- Both vectors have the same contraction with `ω`, which is nondegenerate.
  refine (hω.isInvertible_flat _).injective (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨u, rfl⟩ := hsurj w
  rw [hω.flat_hamiltonianVectorField, SmoothTwoForm.flat_apply]
  refine (mvfderiv_comp_torusActions_mfderiv_actionAngleCover p hh u).trans
    (Eq.trans ?_ (eval₂_symplecticForm_mfderiv_actionAngleCover p x _ u).symm)
  -- `dh(u₂) = ∑ j, (∂h / ∂I_j) u₂ⱼ`, by expanding `u₂` in the standard basis.
  refine (LinearMap.pi_apply_eq_sum_univ (fderiv ℝ h x.2 : (ι → ℝ) →ₗ[ℝ] ℝ) _).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj : (fun k ↦ if j = k then (1 : ℝ) else 0) = Pi.single j 1 :=
    funext fun k ↦ by simp [Pi.single_apply, eq_comm]
  simp [hj, mul_comm]

/-- *The motions of a Hamiltonian of the actions are linear on the invariant tori.* For $`H = h(I)`,
the curve $`t \mapsto \kappa(\theta + t \nabla h(I), I)`, which keeps the actions {lean}`I` and
turns the angles with the constant frequencies $`\partial h / \partial I_j`, is an integral curve of
the Hamiltonian vector field of $`H`. -/
theorem isMIntegralCurve_actionAngleCover_add_smul {h : (ι → ℝ) → ℝ} (θ I : ι → ℝ)
    (hh : DifferentiableAt ℝ h I) :
    IsMIntegralCurve
      (fun t ↦ actionAngleCover p (θ + t • fun j ↦ fderiv ℝ h I (Pi.single j 1), I))
      ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p)) := by
  rw [Manifold.isMIntegralCurve_iff_curveVelocity_eq]
  intro t
  set a : ι → ℝ := fun j ↦ fderiv ℝ h I (Pi.single j 1)
  have hline : HasDerivAt (fun t : ℝ ↦ (θ + t • a, I)) (a, 0) t := by
    simpa using HasDerivAt.prodMk (((hasDerivAt_id t).smul_const a).const_add θ)
      (hasDerivAt_const t I)
  have hκ := (contMDiff_actionAngleCover (ι := ι) p (θ + t • a, I)).mdifferentiableAt (by simp)
  refine ⟨hκ.comp t hline.differentiableAt.mdifferentiableAt, ?_⟩
  -- The velocity of `κ` along the line is `dκ (∇h(I), 0)`, which is `X_H` there.
  exact (hκ.curveVelocity_comp_mfderiv hline).trans
    (hamiltonianVectorField_comp_torusActions_actionAngleCover (x := (θ + t • a, I)) p hh).symm

/-- *The Hamiltonian vector field of a function of the actions is complete.* Through a covector
{lean}`z` of the torus, at whose actions {lean}`h` is differentiable, passes an integral curve
defined for all times. -/
theorem exists_isMIntegralCurve_hamiltonianVectorField_comp_torusActions {h : (ι → ℝ) → ℝ}
    {z : CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (hh : DifferentiableAt ℝ h (torusActions p z)) :
    ∃ γ : ℝ → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p),
      γ 0 = z ∧ IsMIntegralCurve γ
        ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
          (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p)) := by
  obtain ⟨⟨θ, I⟩, rfl⟩ := surjective_actionAngleCover (ι := ι) p z
  rw [torusActions_actionAngleCover] at hh
  exact ⟨_, by simp, isMIntegralCurve_actionAngleCover_add_smul p θ I hh⟩

/-- *The orbits of a function of the actions are linear motions.* For $`H = h(I)` with {lean}`h` of
class $`C^2`, an integral curve of $`X_H` starting at $`\kappa(\theta, I)` is the linear motion
$`t \mapsto \kappa(\theta + t \nabla h(I), I)`. -/
theorem eq_actionAngleCover_add_smul_of_isMIntegralCurve {h : (ι → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h)
    {γ : ℝ → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (hγ : IsMIntegralCurve γ ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p)))
    {θ I : ι → ℝ} (h0 : γ 0 = actionAngleCover p (θ, I)) :
    γ = fun t ↦ actionAngleCover p (θ + t • fun j ↦ fderiv ℝ h I (Pi.single j 1), I) := by
  have hω := (isSymplectic_symplecticForm (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    (M := ι → AddCircle p)).isNondegenerate
  have hF : ContMDiff ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) 𝓘(ℝ)
      (1 + 1) (h ∘ torusActions p) :=
    hh.contMDiff.comp ((contMDiff_torusActions p).of_le (by simp))
  -- Both curves are integral curves of the `C¹` field `X_H` through the same point.
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    (hω.contMDiff_hamiltonianVectorField (n := 1) (by norm_num) hF) hγ
    (isMIntegralCurve_actionAngleCover_add_smul p θ I ((hh.differentiable (by norm_num)) I))
    (by simpa using h0)

/-- *The orbits of a function of the actions are linear motions*, in terms of the curve alone. For
$`H = h(I)` with {lean}`h` of class $`C^2`, an integral curve {lean}`γ` of $`X_H` is the linear
motion $`t \mapsto \kappa(\theta + t \nabla h(I), I)` for some angles $`\theta`, where $`I` are the
actions of {lean}`γ 0`. -/
theorem exists_eq_actionAngleCover_add_smul_of_isMIntegralCurve {h : (ι → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h)
    {γ : ℝ → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (hγ : IsMIntegralCurve γ ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p))) :
    ∃ θ : ι → ℝ, γ = fun t ↦ actionAngleCover p
      (θ + t • fun j ↦ fderiv ℝ h (torusActions p (γ 0)) (Pi.single j 1),
        torusActions p (γ 0)) := by
  obtain ⟨⟨θ, I⟩, hz⟩ := surjective_actionAngleCover (ι := ι) p (γ 0)
  refine ⟨θ, ?_⟩
  rw [← hz, torusActions_actionAngleCover]
  exact eq_actionAngleCover_add_smul_of_isMIntegralCurve p hh hγ hz.symm

/-- *Contractible periodic orbits of a function of the actions are constant.* For $`H = h(I)` with
{lean}`h` of class $`C^2`, a {lean}`T`-periodic orbit of the Hamiltonian vector field, $`T > 0`,
whose loop $`\mathbb{R} / T\mathbb{Z} \to T^*T^n` is null-homotopic is constant. Indeed the orbit
through $`\kappa(\theta, I)` is the linear motion $`t \mapsto \kappa(\theta + t \nabla h(I), I)`,
and over one period each angle $`\theta_j` turns $`T \partial h/\partial I_j / p` times around its
circle, which is the winding number of a loop on that circle and so vanishes for a null-homotopic
loop. -/
theorem eq_of_isMIntegralCurve_hamiltonianVectorField_comp_torusActions {h : (ι → ℝ) → ℝ}
    (hh : ContDiff ℝ 2 h)
    {γ : ℝ → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)}
    (hγ : IsMIntegralCurve γ ((symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (ι → AddCircle p)).hamiltonianVectorField (h ∘ torusActions p)))
    {T : ℝ} (hT : 0 < T) (hper : Periodic γ T)
    (hnull : ∃ g : C(AddCircle T,
        CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)),
      g.Nullhomotopic ∧ ∀ t : ℝ, g t = γ t) (t : ℝ) :
    γ t = γ 0 := by
  -- The orbit turns the angles with the frequencies `a = ∇h(I)` at its actions `I`.
  obtain ⟨θ, hγc⟩ := exists_eq_actionAngleCover_add_smul_of_isMIntegralCurve p hh hγ
  generalize torusActions p (γ 0) = I at hγc
  generalize (fun j ↦ fderiv ℝ h I (Pi.single j 1)) = a at hγc
  -- Over one period the angles advance by `T a ∈ p ℤ^ι`.
  obtain ⟨m, hTa⟩ := (periodic_actionAngleCover_add_smul_iff p θ I a T).1 (hγc ▸ hper)
  -- The `j`-th angle of `γ` is a loop of winding number `m j` in `AddCircle p`, which is
  -- null-homotopic, so `m j = 0`.
  obtain ⟨g, hg, hgγ⟩ := hnull
  have : Fact (0 < T) := ⟨hT⟩
  have hm0 (j : ι) : m j = 0 := by
    let gj : C(AddCircle T, AddCircle p) :=
      (⟨fun z ↦ z.proj j, (continuous_apply j).comp (FiberBundle.continuous_proj _ _)⟩ :
        C(CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p),
          AddCircle p)).comp g
    have hloop := (gj.nullhomotopic_iff_homotopic_refl (AddCircle.zsmulLoop p (θ j) (m j))
      fun t ↦ ?_).1 (hg.comp_right _)
    · exact (AddCircle.zsmulLoop_homotopic_refl_iff (θ j) (m j)).1 hloop
    · simp only [gj, ContinuousMap.comp_apply, ContinuousMap.coe_mk, AddCircle.ofUnitInterval_apply,
        hgγ, hγc, proj_actionAngleCover, AddCircle.zsmulLoop_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add]
      congr 1
      rw [zsmul_eq_mul, mul_assoc (t : ℝ) T, hTa]
      ring
  have ha0 : a = 0 := funext fun j ↦ by
    simpa [hm0 j, hT.ne'] using hTa j
  simp [hγc, ha0]

/-! ### Action–angle charts -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M}

/-- *Hamilton's equations in an action–angle chart.* Let {lean}`Φ` map a manifold with a
nondegenerate two-form {lean}`σ` into the cotangent bundle of the torus, be a local diffeomorphism
at {lean}`y` and carry {lean}`σ` at {lean}`y` to the canonical form $`\omega`. If {lean}`f` agrees
near {lean}`y` with a function {lean}`h` of the actions of {lean}`Φ`, then the differential of
{lean}`Φ` carries the Hamiltonian vector field of {lean}`f` at {lean}`y` to
$`\sum_j \frac{\partial h}{\partial I_j} \, \partial_{\theta_j}` at $`\Phi y = \kappa(\theta, I)`.
-/
theorem mfderiv_hamiltonianVectorField_eq_mfderiv_actionAngleCover (hσ : σ.IsNondegenerate)
    {Φ : M → CotangentBundle (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)} {y : M}
    (hΦ : IsLocalDiffeomorphAt I
      ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) ∞ Φ y)
    (hΦσ : ∀ v w : TangentSpace I y,
      SmoothBundleForm.eval₂
          (symplecticForm (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (ι → AddCircle p)) (Φ y)
          (mfderiv I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
            Φ y v)
          (mfderiv I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
            Φ y w) =
        SmoothBundleForm.eval₂ σ y v w)
    {f : M → ℝ} {h : (ι → ℝ) → ℝ} (hf : f =ᶠ[𝓝 y] h ∘ torusActions p ∘ Φ)
    {x : (ι → ℝ) × (ι → ℝ)} (hx : actionAngleCover p x = Φ y) (hh : DifferentiableAt ℝ h x.2) :
    mfderiv I ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ)) Φ y
        (σ.hamiltonianVectorField f y) =
      mfderiv 𝓘(ℝ, (ι → ℝ) × (ι → ℝ))
        ((ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] ℝ))
        (actionAngleCover p) x (fun j ↦ fderiv ℝ h x.2 (Pi.single j 1), 0) := by
  have hω := (isSymplectic_symplecticForm (I := ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
    (M := ι → AddCircle p)).isNondegenerate
  have hH := mdifferentiableAt_comp_torusActions p (z := Φ y)
    (by rwa [← hx, torusActions_actionAngleCover])
  rw [← hamiltonianVectorField_comp_torusActions_actionAngleCover p hh, hx]
  -- `dΦ_y` is a linear symplectic isomorphism carrying `df_y` to `d(h ∘ I)` at `Φ y`.
  refine hσ.map_hamiltonianVectorField_of_eval₂ hω
    ((hΦ.isInvertible_mfderiv (by simp)).surjective _) hΦσ fun u ↦ ?_
  rw [hf.mvfderiv_eq, ← comp_assoc, mvfderiv_comp_apply y hH (hΦ.mdifferentiableAt (by simp))]

end CotangentBundle

end TauCeti
