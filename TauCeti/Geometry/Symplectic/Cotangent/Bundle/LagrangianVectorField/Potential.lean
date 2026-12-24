/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.LagrangianVectorField
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Legendre.Velocity
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lagrangian vector field of a Lagrangian with a potential

Let $`L : TM \to \mathbb{R}` be a smooth Lagrangian on a manifold $`M`, with fibre Hessian
$`\operatorname{Hess}_v` at $`v` ({name}`TauCeti.fiberHessian`), and let $`V : M \to \mathbb{R}` be
a potential. Subtracting the potential, $`L_V(v) = L(v) - V(x)` for $`v \in T_x M`, changes neither
the Legendre map nor the Cartan two-form $`\omega_L` ({name}`TauCeti.cartanTwoForm_sub_comp_proj`),
and it adds the potential to the energy, $`E_{L_V} = E_L + V \circ \pi`
({name}`TauCeti.lagrangianEnergy_sub_comp_proj`). So the Lagrangian vector field of $`L_V` is that
of $`L` plus the Hamiltonian vector field of $`V \circ \pi` for $`\omega_L`, the *force* of the
potential. For a regular Lagrangian this file identifies the force as the vertical vector

$`F(v) = (0, -\operatorname{Hess}_v^{-1} dV_x)` at $`v \in T_x M`

({forward}`TauCeti.potentialForce`,
{forward}`TauCeti.IsRegularLagrangian.isHamiltonianVectorField_cartanTwoForm_potentialForce`).
Indeed $`\omega_L` pairs a tangent vector $`\xi` of $`TM` with the vertical vector $`u^v` by
$`\operatorname{Hess}_v(u, d\pi(\xi))` ({name}`TauCeti.eval₂_cartanTwoForm_vertical`), so
$`\omega_L(F(v), \xi) = dV_x(d\pi(\xi)) = d(V \circ \pi)_v(\xi)`. Hence
({forward}`TauCeti.IsRegularLagrangian.hamiltonianVectorField_lagrangianEnergy_sub_comp_proj`)

$`X_{E_{L_V}}(v) = X_{E_L}(v) + (0, -\operatorname{Hess}_v^{-1} dV_x)`.

The Lagrangian vector field of $`L_V` is second order like that of $`L`
({name}`TauCeti.IsRegularLagrangian.mfderiv_proj_hamiltonianVectorField_lagrangianEnergy`), and the
force changes only its vertical component: the acceleration of a motion is that of the motion of
$`L` with the same velocity, minus $`\operatorname{Hess}_v^{-1} dV_x`. For the mechanical Lagrangian
$`\frac{1}{2} g(v, v) - V(x)` of a metric $`g` the fibre Hessian is $`g_x`
({name}`TauCeti.fiberHessian_mechanicalLagrangian`), so the force is $`-g_x^{-1} dV_x`, minus the
gradient of $`V`.

On a normed space $`E`, with tangent vectors written as pairs $`(q, v)` of a position and a
velocity, a Lagrangian $`f(v)` depending only on the velocity has the uniform motion
$`(q, v) \mapsto (v, 0)` as a Lagrangian vector field
({name}`TauCeti.isHamiltonianVectorField_lagrangianEnergy_comp_snd`). With a potential $`V(q)` and
an invertible second derivative of $`f`, the Lagrangian vector field of $`f(v) - V(q)` is therefore

$`(q, v) \mapsto (v, -D^2 f(v)^{-1} DV(q))`

({forward}`TauCeti.hamiltonianVectorField_lagrangianEnergy_comp_snd_sub`), Newton's equation
$`D^2 f(v) q'' = -DV(q)` written as a first-order system.

## Main results

* {forward}`TauCeti.potentialForce`: the force $`(0, -\operatorname{Hess}_v^{-1} dV_x)` of a
  potential.
* {forward}`TauCeti.IsRegularLagrangian.isHamiltonianVectorField_cartanTwoForm_potentialForce`: the
  force is the Hamiltonian vector field of $`V \circ \pi` for the Cartan two-form.
* {forward}`TauCeti.IsRegularLagrangian.isHamiltonianVectorField_lagrangianEnergy_sub_comp_proj`:
  adding the force to a Lagrangian vector field of $`L` gives a Lagrangian vector field of
  $`L - V \circ \pi`.
* {forward}`TauCeti.IsRegularLagrangian.hamiltonianVectorField_lagrangianEnergy_sub_comp_proj`: the
  Lagrangian vector field of $`L - V \circ \pi` on a finite-dimensional boundaryless manifold.
* {forward}`TauCeti.hamiltonianVectorField_lagrangianEnergy_comp_snd_sub`: the Lagrangian vector
  field of $`f(v) - V(q)` on a finite-dimensional normed space.

## References

* R. Abraham, J. E. Marsden, _Foundations of Mechanics_, 2nd ed., Benjamin/Cummings, 1978,
  Chapter 3 (Lagrangian systems and mechanics on Riemannian manifolds).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 7.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

section Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : TangentBundle I M → ℝ} {V : M → ℝ}

/-- The *force* of a potential {lean}`V` for a Lagrangian {lean}`L`: the vertical vector
$`(0, -\operatorname{Hess}_v^{-1} dV_x)` of $`TM` at $`v \in T_x M`, where $`\operatorname{Hess}_v`
is the fibre Hessian of {lean}`L` at {lean}`v`. For a regular Lagrangian it is the Hamiltonian
vector field of $`V \circ \pi` for the Cartan two-form
({forward}`TauCeti.IsRegularLagrangian.isHamiltonianVectorField_cartanTwoForm_potentialForce`). -/
def potentialForce (L : TangentBundle I M → ℝ) (V : M → ℝ) (v : TangentBundle I M) :
    TangentSpace I.tangent v :=
  ((0 : E), -(fiberHessian L v).inverse (mvfderiv I V v.proj))

/-- The force of a potential is the vertical vector $`(0, -\operatorname{Hess}_v^{-1} dV_x)`. -/
theorem potentialForce_def (L : TangentBundle I M → ℝ) (V : M → ℝ) (v : TangentBundle I M) :
    potentialForce L V v = ((0 : E), -(fiberHessian L v).inverse (mvfderiv I V v.proj)) :=
  (rfl)

/-- The force of a potential is vertical: the projection $`\pi : TM \to M` sends it to $`0`. -/
@[simp]
theorem mfderiv_proj_potentialForce (L : TangentBundle I M → ℝ) (V : M → ℝ)
    (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I)) v (potentialForce L V v) = 0 := by
  rw [Bundle.mfderiv_proj, potentialForce_def]
  -- `mfderiv` of the projection is `ContinuousLinearMap.fst ℝ E E`, typed on the `TangentSpace`
  -- synonyms of `E × E` and `E`; `coe_fst'` does not match there as a rewrite (nor as `simp`), so
  -- apply it pointwise, which unfolds the synonyms by definition.
  exact congrFun (ContinuousLinearMap.coe_fst' (R := ℝ) (M₁ := E) (M₂ := E)) _

/-- The force of a potential, with its fibre component read in the trivialization of $`TM` at the
base point; this is the form in which {name}`TauCeti.eval₂_cartanTwoForm_vertical` sees it. -/
private theorem potentialForce_eq_continuousLinearMapAt (L : TangentBundle I M → ℝ) (V : M → ℝ)
    (v : TangentBundle I M) :
    potentialForce L V v =
      ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj
        (-(fiberHessian L v).inverse (mvfderiv I V v.proj))) := by
  rw [Manifold.continuousLinearMapAt_trivializationAt_self]
  exact potentialForce_def L V v

namespace IsRegularLagrangian

variable (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
include hreg

/-- *The force of a potential is its Hamiltonian vector field.* For a smooth regular Lagrangian
{lean}`L` and a differentiable potential {lean}`V`, the Hamiltonian vector field of $`V \circ \pi`
for the Cartan two-form $`\omega_L` is the vertical vector field
$`(0, -\operatorname{Hess}_v^{-1} dV_x)` at $`v \in T_x M`. -/
theorem isHamiltonianVectorField_cartanTwoForm_potentialForce (hV : MDifferentiable I 𝓘(ℝ) V) :
    (cartanTwoForm L hL).IsHamiltonianVectorField (fun v ↦ V v.proj) (potentialForce L V) := by
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun v ξ ↦ ?_
  -- Pair with `ξ` in the other order: `ω_L(ξ, u^v) = Hess_v(u, dπ ξ)`, and
  -- `Hess_v(-Hess_v⁻¹ dV_x) = -dV_x`.
  rw [SmoothBundleForm.eval₂_swap, potentialForce_eq_continuousLinearMapAt,
    eval₂_cartanTwoForm_vertical hL v ξ, map_neg (fiberHessian L v),
    ((isRegularLagrangian_iff.1 hreg) v).self_apply_inverse, neg_apply, neg_neg]
  -- `d(V ∘ π)_v(ξ) = dV_x(dπ ξ)`.
  exact (mvfderiv_comp_apply (g := V) (f := π E (TangentSpace I)) v (hV v.proj)
    ((contMDiff_proj (n := 1) (TangentSpace I) v).mdifferentiableAt one_ne_zero) ξ).symm

/-- *Adding a potential adds its force.* For a smooth regular Lagrangian {lean}`L` and a potential
{lean}`V` with $`L - V \circ \pi` smooth, if {lean}`X` is a Lagrangian vector field of {lean}`L`, a
Hamiltonian vector field of the energy $`E_L` for the Cartan two-form $`\omega_L`, then adding the
force $`(0, -\operatorname{Hess}_v^{-1} dV_x)` at $`v \in T_x M` gives a Lagrangian vector field of
$`L - V \circ \pi`.
-/
theorem isHamiltonianVectorField_lagrangianEnergy_sub_comp_proj
    (hLV : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (fun v ↦ L v - V v.proj))
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X) :
    (cartanTwoForm (fun v ↦ L v - V v.proj) hLV).IsHamiltonianVectorField
      (lagrangianEnergy fun v ↦ L v - V v.proj) fun v ↦ X v + potentialForce L V v := by
  -- `V` is the difference of `L` and `L - V ∘ π` along the zero section, so it is smooth.
  have hV : ContMDiff I 𝓘(ℝ) ∞ V := by
    have h := (hL.sub hLV).comp (Bundle.contMDiff_zeroSection ℝ (TangentSpace I))
    convert h using 1
    funext x
    simp
  have hF := SmoothTwoForm.isHamiltonianVectorField_iff.1
    (hreg.isHamiltonianVectorField_cartanTwoForm_potentialForce hL (hV.mdifferentiable (by simp)))
  have hE : lagrangianEnergy (fun v ↦ L v - V v.proj) =
      lagrangianEnergy L + fun v ↦ V v.proj :=
    funext (lagrangianEnergy_sub_comp_proj L V)
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun v ξ ↦ ?_
  have hEd : MDifferentiableAt I.tangent 𝓘(ℝ) (lagrangianEnergy L) v :=
    (contMDiff_lagrangianEnergy (m := 1) hL (by simp) v).mdifferentiableAt one_ne_zero
  have hVd : MDifferentiableAt I.tangent 𝓘(ℝ) (fun v : TangentBundle I M ↦ V v.proj) v :=
    (hV.comp (contMDiff_proj (TangentSpace I)) v).mdifferentiableAt (by simp)
  rw [cartanTwoForm_sub_comp_proj hL hLV, SmoothBundleForm.eval₂_add_left,
    SmoothTwoForm.isHamiltonianVectorField_iff.1 hX v ξ, hF v ξ, hE, mvfderiv_add hEd hVd,
    add_apply]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I.tangent (TangentBundle I M)]

/-- *The Lagrangian vector field of a Lagrangian with a potential.* For a smooth regular Lagrangian
{lean}`L` on a finite-dimensional boundaryless manifold and a potential {lean}`V` with
$`L - V \circ \pi` smooth, the Lagrangian vector field of $`L - V \circ \pi` is that of {lean}`L`
plus the force $`(0, -\operatorname{Hess}_v^{-1} dV_x)` at $`v \in T_x M`. -/
theorem hamiltonianVectorField_lagrangianEnergy_sub_comp_proj
    (hLV : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ (fun v ↦ L v - V v.proj)) (v : TangentBundle I M) :
    (cartanTwoForm (fun v ↦ L v - V v.proj) hLV).hamiltonianVectorField
        (lagrangianEnergy fun v ↦ L v - V v.proj) v =
      (cartanTwoForm L hL).hamiltonianVectorField (lagrangianEnergy L) v +
        potentialForce L V v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hω := (isRegularLagrangian_sub_comp_proj_iff.2 hreg).isSymplectic_cartanTwoForm hLV
  refine congrFun (hω.isNondegenerate.isHamiltonianVectorField_iff_eq.1
    (hreg.isHamiltonianVectorField_lagrangianEnergy_sub_comp_proj hL hLV ?_)).symm v
  exact (hreg.isSymplectic_cartanTwoForm hL).isNondegenerate
    |>.isHamiltonianVectorField_hamiltonianVectorField _

end IsRegularLagrangian

end Manifold

/-! ### Lagrangians on a normed space -/

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {V : E → ℝ}

/-- *Newton's equation on a normed space.* For a smooth Lagrangian $`f(v) - V(q)` on a
finite-dimensional normed space whose kinetic part {lean}`f` has invertible second derivatives, the
Lagrangian vector field is $`(q, v) \mapsto (v, -D^2 f(v)^{-1} DV(q))`, Newton's equation
$`D^2 f(v) q'' = -DV(q)` written as a first-order system. -/
theorem hamiltonianVectorField_lagrangianEnergy_comp_snd_sub
    (hLV : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞
      fun v : TangentBundle 𝓘(ℝ, E) E ↦ f v.snd - V v.proj)
    (hf : ∀ w, (fderiv ℝ (fderiv ℝ f) w).IsInvertible) (v : TangentBundle 𝓘(ℝ, E) E) :
    (cartanTwoForm _ hLV).hamiltonianVectorField
        (lagrangianEnergy fun v : TangentBundle 𝓘(ℝ, E) E ↦ f v.snd - V v.proj) v =
      ((v.snd, -(fderiv ℝ (fderiv ℝ f) v.snd).inverse (fderiv ℝ V v.proj)) :
        TangentSpace 𝓘(ℝ, E).tangent v) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- `f` is smooth: up to the constant `V 0`, it is `L` along the fibre of `TE` over `0`.
  have hf' : ContDiff ℝ ∞ f := by
    simpa using (hLV.contDiff_tangentBundle_mk_constBase 0).add (contDiff_const (c := V 0))
  have hL : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞ fun v : TangentBundle 𝓘(ℝ, E) E ↦ f v.snd :=
    hf'.contMDiff.comp (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E))
  have hreg : IsRegularLagrangian fun v : TangentBundle 𝓘(ℝ, E) E ↦ f v.snd :=
    (isRegularLagrangian_comp_snd_iff f).2 hf
  have hX := (hreg.isSymplectic_cartanTwoForm hL).isNondegenerate.isHamiltonianVectorField_iff_eq.1
    (isHamiltonianVectorField_lagrangianEnergy_comp_snd hL)
  rw [hreg.hamiltonianVectorField_lagrangianEnergy_sub_comp_proj hL hLV, ← hX,
    potentialForce_def, fiberHessian_comp_snd]
  refine Prod.ext ((Prod.fst_add _ _).trans (add_zero _))
    ((Prod.snd_add _ _).trans ((zero_add _).trans ?_))
  -- On a normed space `mvfderiv` is `fderiv`, read through the identification of `T_q E` with `E`.
  have hV : mvfderiv 𝓘(ℝ, E) V v.proj = fderiv ℝ V v.proj :=
    ContinuousLinearMap.ext (mvfderiv_eq_fderiv_apply V v.proj)
  exact congrArg (fun φ ↦ -(fderiv ℝ (fderiv ℝ f) v.snd).inverse φ) hV

end VectorSpace

end TauCeti
