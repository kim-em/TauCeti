/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.Stokes.LocalIdentities
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The stress divergence of Stokes flow in Laplacian form

For a velocity $`u : (\iota \to \mathbb{R}) \to \iota \to \mathbb{R}`, a pressure
$`p : (\iota \to \mathbb{R}) \to \mathbb{R}` and a constant real viscosity $`\mu`, the row
divergence of the Newtonian stress $`\sigma(u,p) = -p I + \mu (Du + Du^T)` is

$`\operatorname{Div} \sigma(u,p) = -\operatorname{grad} p + \mu \Delta u + \mu \operatorname{grad}(\operatorname{div} u)`

(Kim–Karrila, _Microhydrodynamics_, §1.2). This file proves this identity with Mathlib's
{name}`gradient` and vector-valued Laplacian $`\Delta` on {forward_lean}`EuclideanSpace ℝ ι`. The
coordinate fields of {name}`TauCeti.Stokes.stress` live on the sup-normed space
$`\iota \to \mathbb{R}`, which carries no inner product, so they are read on Euclidean space through
{name}`WithLp.ofLp` and {name}`WithLp.toLp`: the Euclidean velocity is
$`y \mapsto \operatorname{toLp}(2, u(\operatorname{ofLp}(y)))`, the Euclidean pressure is
$`y \mapsto p(\operatorname{ofLp}(y))`, and the divergence is the trace of the velocity gradient.
The agreement of {name}`gradient` and {name (full := Laplacian.laplacian)}`laplacian` with the
coordinate formulas $`\partial_i f` and $`\sum_i \partial_i \partial_i f` is
{name}`TauCeti.gradient_comp_ofLp_apply` and {name}`TauCeti.laplacian_comp_ofLp_apply`.

The identity splits along $`\sigma(u,p) = \mu Du + \mu Du^T - p I`:

* {forward}`TauCeti.Stokes.toLp_stressDivergence_velocityGradient`:
  $`\operatorname{Div}(Du) = \Delta u`;
* {forward}`TauCeti.Stokes.toLp_stressDivergence_transpose_velocityGradient`:
  $`\operatorname{Div}(Du^T) = \operatorname{grad}(\operatorname{div} u)`, which interchanges the
  second derivatives $`\partial_j \partial_i u_j = \partial_i \partial_j u_j` and so uses the
  symmetry of $`D^2u x`;
* {forward}`TauCeti.Stokes.toLp_stressDivergence_smul_one`:
  $`\operatorname{Div}(p(I)) = \operatorname{grad}(p)`.

They combine to {forward}`TauCeti.Stokes.toLp_stressDivergence_stress`. The hypotheses are
pointwise: $`u` is twice differentiable at $`x` with symmetric second derivative there (as for a
velocity $`C^2` near $`x`, by {name}`ContDiffAt.isSymmSndFDerivAt`), and $`p` is differentiable at
$`x`. No sign or nonzero assumption on $`\mu` is needed.

When the divergence vanishes on a neighbourhood of $`x`, its gradient vanishes at $`x`, and the
momentum equation $`\operatorname{Div} \sigma(u,p) + f = 0` is equivalent to the Laplacian form
$`-\operatorname{grad} p + \mu \Delta u + f = 0`
({forward}`TauCeti.Stokes.stressDivergence_stress_add_eq_zero_iff`).
{forward}`TauCeti.Stokes.forall_stressDivergence_stress_add_eq_zero_iff_of_isOpen` states this
equivalence on an open set where $`u` is $`C^2`, $`p` is differentiable and
$`\operatorname{div}(u) = 0`. Vanishing of the divergence at the single point $`x` would not
suffice.

## References

* Sangtae Kim and Seppo J. Karrila, _Microhydrodynamics: Principles and Selected Applications_,
  Butterworth–Heinemann, 1991, §1.2.
-/

public section

open Matrix InnerProductSpace Laplacian Filter
open scoped Topology Gradient

namespace TauCeti.Stokes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row divergence of the isotropic field $`p I` is the gradient of {lean}`p`, read on Euclidean
space. No differentiability is needed. -/
theorem toLp_stressDivergence_smul_one (p : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    WithLp.toLp 2 (stressDivergence (fun y => p y • (1 : Matrix ι ι ℝ)) x) =
      ∇ (fun y : EuclideanSpace ℝ ι => p y.ofLp) (WithLp.toLp 2 x) := by
  ext i
  rw [gradient_comp_ofLp_apply p, WithLp.ofLp_toLp, stressDivergence_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · simp
  · have h : (fun y => (p y • (1 : Matrix ι ι ℝ)) i j) = fun _ => 0 :=
      funext fun y => by simp [Ne.symm hj]
    rw [h, fderiv_const_apply, _root_.zero_apply]

/-- The row divergence of the velocity gradient is the vector Laplacian,
$`\operatorname{Div}(Du) = \Delta u`, read on Euclidean space, for a velocity twice differentiable
at {lean}`x`. -/
theorem toLp_stressDivergence_velocityGradient {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    WithLp.toLp 2 (stressDivergence (velocityGradient u) x) =
      Δ (fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 (u y.ofLp)) (WithLp.toLp 2 x) := by
  have h := laplacian_CLE_comp_left (f := fun y : EuclideanSpace ℝ ι => u y.ofLp)
    (l := (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ).symm)
  rw [PiLp.coe_symm_continuousLinearEquiv, Function.comp_def, Function.comp_def] at h
  rw [h]
  beta_reduce
  rw [laplacian_comp_ofLp_apply u, WithLp.ofLp_toLp]
  ext i
  simp only [stressDivergence_apply, fderiv_velocityGradient_apply hu, Finset.sum_apply]

/-- *Interchange of second derivatives.* The row divergence of the transposed velocity gradient is
the gradient of the divergence,
$`\operatorname{Div}(Du^T) = \operatorname{grad}(\operatorname{div} u)`, read on Euclidean space,
for a velocity twice differentiable at {lean}`x` with symmetric second derivative there. -/
theorem toLp_stressDivergence_transpose_velocityGradient {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hsymm : IsSymmSndFDerivAt ℝ u x) :
    WithLp.toLp 2 (stressDivergence (fun y => (velocityGradient u y)ᵀ) x) =
      ∇ (fun y : EuclideanSpace ℝ ι => (velocityGradient u y.ofLp).trace) (WithLp.toLp 2 x) := by
  ext i
  rw [gradient_comp_ofLp_apply (fun z => (velocityGradient u z).trace), WithLp.ofLp_toLp,
    stressDivergence_apply]
  have htr : (fun y => (velocityGradient u y).trace) =
      fun y => ∑ j, velocityGradient u y j j :=
    funext fun y => by simp only [Matrix.trace, Matrix.diag_apply]
  rw [htr, fderiv_fun_sum fun j _ => differentiableAt_velocityGradient_apply hu j j]
  simp only [transpose_apply, _root_.sum_apply, fderiv_velocityGradient_apply hu,
    hsymm.eq]

/-- *The Laplacian form of the stress divergence.* For a constant viscosity {lean}`μ`, a velocity
{lean}`u` twice differentiable at {lean}`x` with symmetric second derivative there, and a pressure
{lean}`p` differentiable at {lean}`x`,
$`\operatorname{Div} \sigma(u,p) = -\operatorname{grad} p + \mu \Delta u + \mu \operatorname{grad}(\operatorname{div} u)`
at {lean}`x`, with Mathlib's gradient and Laplacian of the fields read on Euclidean space. -/
theorem toLp_stressDivergence_stress (μ : ℝ) {u : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (hsymm : IsSymmSndFDerivAt ℝ u x)
    (hp : DifferentiableAt ℝ p x) :
    WithLp.toLp 2 (stressDivergence (stress μ u p) x) =
      -∇ (fun y : EuclideanSpace ℝ ι => p y.ofLp) (WithLp.toLp 2 x) +
        μ • Δ (fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 (u y.ofLp)) (WithLp.toLp 2 x) +
        μ • ∇ (fun y : EuclideanSpace ℝ ι => (velocityGradient u y.ofLp).trace)
          (WithLp.toLp 2 x) := by
  have hA := differentiableAt_velocityGradient_apply hu
  have hAt : ∀ i j, DifferentiableAt ℝ (fun y => (velocityGradient u y)ᵀ i j) x :=
    fun i j => hA j i
  have hP : ∀ i j, DifferentiableAt ℝ (fun y => (p y • (1 : Matrix ι ι ℝ)) i j) x := fun i j => by
    simpa [Matrix.one_apply] using hp.mul_const ((1 : Matrix ι ι ℝ) i j)
  have hS : stress μ u p =
      μ • (velocityGradient u + fun y => (velocityGradient u y)ᵀ) -
        fun y => p y • (1 : Matrix ι ι ℝ) :=
    funext fun y => by
      simp only [stress_def, newtonianStress_def, Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
  have hV : ∀ i j, DifferentiableAt ℝ
      (fun y => (μ • (velocityGradient u + fun y => (velocityGradient u y)ᵀ)) y i j) x :=
    fun i j => by simpa using ((hA i j).add (hAt i j)).const_mul μ
  rw [hS, stressDivergence_sub hV hP,
    stressDivergence_const_smul, stressDivergence_add hA hAt, WithLp.toLp_sub, WithLp.toLp_smul,
    WithLp.toLp_add, toLp_stressDivergence_velocityGradient hu,
    toLp_stressDivergence_transpose_velocityGradient hu hsymm, toLp_stressDivergence_smul_one]
  module

/-- When the divergence of {lean}`u` vanishes near {lean}`x`, the stress divergence is
$`\operatorname{Div} \sigma(u,p) = -\operatorname{grad} p + \mu \Delta u` at {lean}`x`. -/
theorem toLp_stressDivergence_stress_of_eventuallyEq (μ : ℝ) {u : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hsymm : IsSymmSndFDerivAt ℝ u x) (hp : DifferentiableAt ℝ p x)
    (hdiv : (fun y => (velocityGradient u y).trace) =ᶠ[𝓝 x] 0) :
    WithLp.toLp 2 (stressDivergence (stress μ u p) x) =
      -∇ (fun y : EuclideanSpace ℝ ι => p y.ofLp) (WithLp.toLp 2 x) +
        μ • Δ (fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 (u y.ofLp)) (WithLp.toLp 2 x) := by
  have hgrad : ∇ (fun y : EuclideanSpace ℝ ι => (velocityGradient u y.ofLp).trace)
      (WithLp.toLp 2 x) = 0 := by
    ext i
    rw [gradient_comp_ofLp_apply (fun z => (velocityGradient u z).trace), WithLp.ofLp_toLp,
      hdiv.fderiv_eq]
    simp
  rw [toLp_stressDivergence_stress μ hu hsymm hp, hgrad, smul_zero, add_zero]

/-- *The momentum equation in Laplacian form.* When the divergence of {lean}`u` vanishes near
{lean}`x`, the momentum equation $`\operatorname{Div} \sigma(u,p) + f = 0` at {lean}`x` is
equivalent to $`-\operatorname{grad} p + \mu \Delta u + f = 0` at {lean}`x`, with Mathlib's gradient
and Laplacian of the fields read on Euclidean space. -/
theorem stressDivergence_stress_add_eq_zero_iff (μ : ℝ) {u f : (ι → ℝ) → ι → ℝ}
    {p : (ι → ℝ) → ℝ} {x : ι → ℝ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (hsymm : IsSymmSndFDerivAt ℝ u x) (hp : DifferentiableAt ℝ p x)
    (hdiv : (fun y => (velocityGradient u y).trace) =ᶠ[𝓝 x] 0) :
    stressDivergence (stress μ u p) x + f x = 0 ↔
      -∇ (fun y : EuclideanSpace ℝ ι => p y.ofLp) (WithLp.toLp 2 x) +
        μ • Δ (fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 (u y.ofLp)) (WithLp.toLp 2 x) +
        WithLp.toLp 2 (f x) = 0 := by
  rw [← toLp_stressDivergence_stress_of_eventuallyEq μ hu hsymm hp hdiv, ← WithLp.toLp_add,
    ← WithLp.toLp_zero 2, (WithLp.toLp_injective 2).eq_iff]

/-- *The momentum equation in Laplacian form on an open set.* On an open set {lean}`s` where the
velocity {lean}`u` is $`C^2`, the pressure {lean}`p` is differentiable and
$`\operatorname{div}(u) = 0`, the momentum equation $`\operatorname{Div} \sigma(u,p) + f = 0` holds
on {lean}`s` if and only if $`-\operatorname{grad} p + \mu \Delta u + f = 0` does. -/
theorem forall_stressDivergence_stress_add_eq_zero_iff_of_isOpen (μ : ℝ)
    {u f : (ι → ℝ) → ι → ℝ} {p : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hp : DifferentiableOn ℝ p s)
    (hdiv : ∀ y ∈ s, (velocityGradient u y).trace = 0) :
    (∀ x ∈ s, stressDivergence (stress μ u p) x + f x = 0) ↔
      ∀ x ∈ s, -∇ (fun y : EuclideanSpace ℝ ι => p y.ofLp) (WithLp.toLp 2 x) +
        μ • Δ (fun y : EuclideanSpace ℝ ι => WithLp.toLp 2 (u y.ofLp)) (WithLp.toLp 2 x) +
        WithLp.toLp 2 (f x) = 0 := by
  refine forall₂_congr fun x hx => ?_
  have hux : ContDiffAt ℝ 2 u x := hu.contDiffAt (hs.mem_nhds hx)
  exact stressDivergence_stress_add_eq_zero_iff μ
    ((hux.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (hux.isSymmSndFDerivAt (by simp)) (hp.differentiableAt (hs.mem_nhds hx))
    (eventually_of_mem (hs.mem_nhds hx) hdiv)

end TauCeti.Stokes
