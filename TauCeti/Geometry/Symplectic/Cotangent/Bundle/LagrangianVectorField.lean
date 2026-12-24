/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange.Covariance
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lagrangian vector field is second order and its motions solve the Euler–Lagrange equations

Let $`L : TM \to \mathbb{R}` be a smooth Lagrangian on a manifold $`M`, with Legendre map
$`FL : TM \to T^*M`, energy $`E_L(v) = FL(v)(v) - L(v)` and Cartan two-form $`\omega_L = FL^*\omega`
({name}`TauCeti.cartanTwoForm`), the pullback of the canonical symplectic form $`\omega = -d\lambda`
of $`T\cdot M`. The *Lagrangian vector field* is the Hamiltonian vector field $`X_E` of the energy
for $`\omega_L`, that is $`\iota_{X_E} \omega_L = dE_L`. This file proves that it is a
_second-order_ vector field: its base component at a tangent vector $`v` is $`v` itself,

$`d\pi(X_E(v)) = v`,

where $`\pi : TM \to M` is the bundle projection
({forward}`TauCeti.IsRegularLagrangian.mfderiv_proj_hamiltonianVectorField_lagrangianEnergy`). Hence
every integral curve $`\gamma` of $`X_E` is the velocity lift $`t \mapsto (c t, c' t)` of its base
curve $`c = \pi \circ \gamma`
({forward}`TauCeti.IsRegularLagrangian.eq_curveVelocityLift_of_isMIntegralCurve`, and within
parameter sets
{forward}`TauCeti.IsRegularLagrangian.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`): the
Lagrangian equations of motion are a second-order equation on $`M`.

The proof pairs $`X_E(v)` with the vertical vector $`u^v` at $`v` in a direction $`u \in T_x M`.
Along the fibre $`FL` is the fibre derivative of $`L`, so its differential sends $`u^v` to the
vertical covector $`(\operatorname{Hess}_v u)^v`, where $`\operatorname{Hess}_v` is the fibre
Hessian ({name}`TauCeti.fiberHessian`). The canonical form pairs a tangent vector $`\xi` of
$`T\cdot M` with a vertical covector $`\beta^v` by $`\omega(\xi, \beta^v) = \beta(d\pi\, \xi)`, so

$`\omega_L(X_E(v), u^v) = \operatorname{Hess}_v(u, d\pi\, X_E(v))`

({forward}`TauCeti.eval₂_cartanTwoForm_vertical`), while differentiating $`E_L` along the fibre
gives $`dE_L(u^v) = \operatorname{Hess}_v(u, v)`
({name}`TauCeti.mvfderiv_lagrangianEnergy_vertical`). For a regular Lagrangian the fibre Hessian is
a nondegenerate symmetric form ({name}`TauCeti.fiberHessian_apply_comm`), so $`d\pi\, X_E(v) = v`.
Only injectivity of the fibre Hessian at $`v` itself is used
({forward}`TauCeti.mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm`).

In every tangent-bundle chart, the integral curves of $`X_E`, including local ones, solve the
*Euler–Lagrange equations*
({forward}`TauCeti.IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt`). On a
boundaryless manifold, read the curve in the chart at any $`w_0` whose source contains $`\gamma t`,
with coordinates $`(q, v)`, and let $`\ell = L \circ (\text{chart at } w_0)^{-1}` be the local
Lagrangian. Then $`q' = v` and

$`\frac{d}{dt} \partial_v \ell(q, v) = \partial_q \ell(q, v)` at $`t`.

The hypotheses on the curve and on the regularity of $`L` are needed only at $`t`, while $`L` is
still assumed smooth on all of $`TM`: the equations hold at $`t` for any curve whose velocity $`X`
at $`t` satisfies $`\iota_X \omega_L = dE_L` at $`\gamma t`, provided the fibre Hessian at
$`\gamma t` is injective ({forward}`TauCeti.eulerLagrange_extChartAt_of_hasMFDerivAt`).

In the chart at $`\gamma t` itself this is a computation at a single point. There the Legendre map
reads as the Legendre map $`(q, u) \mapsto (q, \partial_u \ell(q, u))` of $`\mathcal{l}`
({name}`TauCeti.mfderiv_legendreMap_eq_fderiv_linearLegendreMap`), $`\omega_L` as the pullback of
the canonical form of $`E \times E'` by its derivative
({name}`TauCeti.eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap`), and $`dE_L` as the derivative of
the local energy ({name}`TauCeti.mvfderiv_lagrangianEnergy_eq_fderiv`). Pairing
$`\iota_{X_E} \omega_L = dE_L` with horizontal directions then gives the equation
({name}`TauCeti.eulerLagrange_of_hasDerivAt_of_symplecticForm`). In any other chart it follows from
the invariance of the Euler–Lagrange equations under the change of base coordinates
({name}`TauCeti.eulerLagrange_of_comp`), whose tangent map is the change of tangent-bundle charts
({name}`TauCeti.Manifold.extChartAt_tangent_eq_fderiv`): along a curve in $`TM`, the equations hold
in one tangent-bundle chart exactly when they hold in any other one around the same point
({forward}`TauCeti.eulerLagrange_extChartAt_iff`).

Conversely, solutions of the Euler–Lagrange equations follow the Lagrangian vector field. If a curve
$`\gamma` in $`TM` with velocity $`X` at $`t` solves the Euler–Lagrange equations at $`t` in some
tangent-bundle chart, then $`\iota_X \omega_L = dE_L` at $`\gamma t`
({forward}`TauCeti.eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt`);
no regularity of $`L` is needed for this. The equations transfer to the chart at $`\gamma t`, where
pairing $`X` with a tangent vector $`W` gives $`\omega_L(X, W) = dE_L(W)` by the same computation as
before, run backwards
({name}`TauCeti.symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange`). For a regular
Lagrangian $`\omega_L` is nondegenerate, so $`X` is the value of the Lagrangian vector field at
$`\gamma t` ({forward}`TauCeti.IsRegularLagrangian.hasMFDerivAt_of_eulerLagrange_extChartAt`). Hence
the integral curves of $`X_E` are exactly the differentiable curves in $`TM` solving the
Euler–Lagrange equations in every chart
({forward}`TauCeti.IsRegularLagrangian.isMIntegralCurve_iff_eulerLagrange_extChartAt`), and the
velocity lift of a $`C^2` curve $`c` in $`M` is an integral curve of $`X_E` exactly when $`c` solves
the Euler–Lagrange equations in every chart
({forward}`TauCeti.IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange`).

For a hyperregular Lagrangian the Legendre diffeomorphism conjugates $`X_E` with the Hamiltonian
vector field $`X_H` of $`H = E_L \circ FL^{-1}` on $`T\cdot M`
({name}`TauCeti.IsHyperregularLagrangian.isMIntegralCurve_legendreMap_comp_iff`). So along every
integral curve $`\delta` of $`X_H` the momentum is the Legendre transform of the velocity of the
base curve, $`\delta(t) = FL(c'(t))` for $`c = \pi \circ \delta`
({forward}`TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLift_of_isMIntegralCurve`,
and within parameter sets
{forward}`TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn`):
this is Hamilton's first equation $`dq/dt = \partial H/\partial p`, in intrinsic form. A $`C^2`
curve $`c` in $`M` solves the Euler–Lagrange equations in every chart exactly when its Legendre lift
$`t \mapsto FL(c(t), c'(t))` is an integral curve of $`X_H`
({forward (full := TauCeti.IsHyperregularLagrangian.isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange)}`isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange`,
in the namespace {name}`TauCeti.IsHyperregularLagrangian`).

## Main results

* {forward}`TauCeti.mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm`: at a tangent vector where the fibre
  Hessian is injective, every vector $`X` with $`\iota_X \omega_L = dE_L` there satisfies
  $`d\pi\, X = v`.
* {forward}`TauCeti.IsRegularLagrangian.mfderiv_proj_hamiltonianVectorField_lagrangianEnergy`: the
  Lagrangian vector field of a smooth regular Lagrangian is second order.
* {forward}`TauCeti.IsRegularLagrangian.eq_curveVelocityLift_of_isMIntegralCurve`: its integral
  curves are velocity lifts of their base curves.
* {forward}`TauCeti.IsRegularLagrangian.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn`: the same
  within parameter sets with unique derivatives.
* {forward}`TauCeti.eulerLagrange_extChartAt_iff`: along a curve in $`TM`, the Euler–Lagrange
  equations hold in one tangent-bundle chart exactly when they hold in another one around the same
  point.
* {forward}`TauCeti.eulerLagrange_extChartAt_of_hasMFDerivAt`: a curve whose velocity at $`t` solves
  $`\iota_X \omega_L = dE_L` where the fibre Hessian is injective solves the Euler–Lagrange
  equations at $`t` in every tangent-bundle chart whose source contains $`\gamma t`.
* {forward}`TauCeti.IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt`: local
  integral curves of the Lagrangian vector field solve the Euler–Lagrange equations in every
  tangent-bundle chart.
* {forward}`TauCeti.eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt`:
  the velocity $`X` at $`t` of a curve solving the Euler–Lagrange equations at $`t` in some
  tangent-bundle chart satisfies $`\iota_X \omega_L = dE_L` at $`\gamma t`.
* {forward}`TauCeti.IsRegularLagrangian.hasMFDerivAt_of_eulerLagrange_extChartAt`: for a regular
  Lagrangian, that velocity is the value of the Lagrangian vector field.
* {forward}`TauCeti.IsRegularLagrangian.isMIntegralCurve_iff_eulerLagrange_extChartAt`: the integral
  curves of the Lagrangian vector field are the differentiable curves in $`TM` solving the
  Euler–Lagrange equations in every chart.
* {forward}`TauCeti.IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange`: the
  velocity lift of a $`C^2` curve is an integral curve exactly when the curve solves the
  Euler–Lagrange equations in every chart.
* {forward}`TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLift_of_isMIntegralCurve`:
  along a Hamiltonian trajectory of a hyperregular Lagrangian, the momentum is the Legendre
  transform of the base velocity.
* {forward}`TauCeti.IsHyperregularLagrangian.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn`:
  the same within parameter sets with unique derivatives.
* {forward (full := TauCeti.IsHyperregularLagrangian.isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange)}`isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange`,
  in the namespace {name}`TauCeti.IsHyperregularLagrangian`: a $`C^2` curve solves the
  Euler–Lagrange equations in every chart exactly when its Legendre lift is an integral curve of
  $`X_H`.

## References

* R. Abraham, J. E. Marsden, _Foundations of Mechanics_, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.5 (the Lagrangian vector field of a regular Lagrangian is second order).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 7.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorem 20.10 (a curve solves the Euler–Lagrange equations exactly when its
  Legendre lift solves Hamilton's equations).
-/

public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : TangentBundle I M → ℝ}

/-- *The Cartan two-form on vertical vectors.* For a smooth Lagrangian {lean}`L`, the Cartan
two-form pairs a tangent vector {lean}`X` of $`TM` at {lean}`v` with the vertical vector $`u^v` of
direction {lean}`u` at {lean}`v` by the fibre Hessian:
$`\omega_L(X, u^v) = \operatorname{Hess}_v(u, d\pi\, X)`. -/
theorem eval₂_cartanTwoForm_vertical (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    (v : TangentBundle I M) (X : TangentSpace I.tangent v) (u : TangentSpace I v.proj) :
    SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X
        ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj u) =
      fiberHessian L v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) := by
  -- Name the vertical vector, so that the rewrites below see a tangent vector of `TM`.
  let Y : TangentSpace I.tangent v :=
    ((0 : E), (trivializationAt E (TangentSpace I) v.proj).continuousLinearMapAt ℝ v.proj u)
  -- `dFL` sends the vertical vector `Y` to the vertical covector of `Hess_v u`.
  have hY : mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) v Y =
      ((0 : E), (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) v.proj
        ).continuousLinearMapAt ℝ v.proj (fiberHessian L v u)) :=
    mfderiv_legendreMap_vertical hL (by simp) v rfl u
  -- `FL` covers the identity of `M`, so `dFL` keeps the base component of `X`.
  have hX1 : (mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L) v X).1 = X.1 :=
    DFunLike.congr_fun (fst_comp_mfderiv_legendreMap hL (by simp) v) X
  -- The canonical form pairs a tangent vector with a vertical covector by `β(dπ ξ)`.
  have hω : ∀ a b : TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (legendreMap L v),
      SmoothBundleForm.eval₂ (CotangentBundle.symplecticForm I M) (legendreMap L v) a b =
        b.2 a.1 - a.2 b.1 := fun a b ↦
    (CotangentBundle.eval₂_symplecticForm _ a b).trans
      (strongDualCotangentSymplecticForm_apply a b)
  have h : SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X Y =
      fiberHessian L v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) := by
    rw [← mpullback_legendreMap_symplecticForm hL,
      SmoothForm.eval₂_mpullback (legendreMap L) (contMDiff_legendreMap hL le_rfl), hω, hY,
      CotangentBundle.continuousLinearMapAt_trivializationAt_self, Bundle.mfderiv_proj]
    simp only [map_zero, sub_zero]
    -- `fst X` is the base component `X.1` of `X`, viewed in the model `E × E` of `TM`.
    exact congrArg (fiberHessian L v u) hX1
  exact h

/-- *The Lagrangian vector field is second order, pointwise.* At a tangent vector {lean}`v` where
the fibre Hessian of a smooth Lagrangian {lean}`L` is injective, a tangent vector {lean}`X` of $`TM`
at {lean}`v` with $`\omega_L(X, \cdot) = dE_L` satisfies $`d\pi\, X = v`: its base component is
{lean}`v` itself.
-/
theorem mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {v : TangentBundle I M} (hv : Function.Injective (fiberHessian L v))
    {X : TangentSpace I.tangent v}
    (hX : ∀ w, SmoothBundleForm.eval₂ (cartanTwoForm L hL) v X w =
      mvfderiv I.tangent (lagrangianEnergy L) v w) :
    mfderiv I.tangent I (π E (TangentSpace I)) v X = v.snd := by
  -- Pair `X` with the vertical vector of direction `u`: both sides of `ι_X ω_L = dE_L` give the
  -- fibre Hessian applied to `u`, on `dπ X` and on `v` respectively.
  have key : ∀ u : TangentSpace I v.proj,
      fiberHessian L v u (mfderiv I.tangent I (π E (TangentSpace I)) v X) =
        fiberHessian L v u v.snd := fun u ↦
    (eval₂_cartanTwoForm_vertical hL v X u).symm.trans
      ((hX _).trans (mvfderiv_lagrangianEnergy_vertical hL (by simp) v u))
  -- The fibre Hessian is symmetric, so `Hess (dπ X) = Hess v`, and it is injective.
  refine hv ?_
  ext u
  rw [fiberHessian_apply_comm hL (by simp), key, fiberHessian_apply_comm hL (by simp)]

namespace IsRegularLagrangian

variable (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
  {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
include hreg

/-- *The Lagrangian vector field is second order.* For a smooth regular Lagrangian, every
Hamiltonian vector field {lean}`X` of the energy for the Cartan two-form satisfies
$`d\pi(X(v)) = v`.
-/
theorem mfderiv_proj_eq_snd_of_isHamiltonianVectorField
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I)) v (X v) = v.snd :=
  mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm hL (isRegularLagrangian_iff.1 hreg v).injective
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 hX v)

/-- *Integral curves of the Lagrangian vector field are velocity lifts, within a parameter set.* For
a smooth regular Lagrangian, an integral curve {lean}`γ` on {lean}`s` of a Hamiltonian vector field
of the energy for the Cartan two-form is, at each $`t \in s` where {lean}`s` has unique derivatives,
the within-{lean}`s` velocity lift of its base curve $`c = \pi \circ \gamma`. -/
theorem eq_curveVelocityLiftWithin_of_isMIntegralCurveOn
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hγ : IsMIntegralCurveOn γ X s) (ht : t ∈ s) :
    γ t = Manifold.curveVelocityLiftWithin I (fun r ↦ (γ r).proj) s t :=
  Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt hs (hγ t ht)
    (hreg.mfderiv_proj_eq_snd_of_isHamiltonianVectorField hL hX (γ t))

/-- *Integral curves of the Lagrangian vector field are velocity lifts.* For a smooth regular
Lagrangian, an integral curve {lean}`γ` of a Hamiltonian vector field of the energy for the Cartan
two-form is the velocity lift $`t \mapsto (c t, c' t)` of its base curve $`c = \pi \circ \gamma`. -/
theorem eq_curveVelocityLift_of_isMIntegralCurve
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} (hγ : IsMIntegralCurve γ X) (t : ℝ) :
    γ t = Manifold.curveVelocityLift I (fun s ↦ (γ s).proj) t := by
  rw [← Manifold.curveVelocityLiftWithin_univ]
  exact hreg.eq_curveVelocityLiftWithin_of_isMIntegralCurveOn hL hX uniqueDiffWithinAt_univ
    (hγ.isMIntegralCurveOn _) (Set.mem_univ t)

variable [FiniteDimensional ℝ E]
  [BoundarylessManifold I.tangent (TangentBundle I M)]

/-- *The Lagrangian vector field is second order.* For a smooth regular Lagrangian on a
finite-dimensional boundaryless manifold, the Hamiltonian vector field $`X_E` of the energy for the
symplectic Cartan two-form satisfies $`d\pi(X_E(v)) = v`. -/
theorem mfderiv_proj_hamiltonianVectorField_lagrangianEnergy (v : TangentBundle I M) :
    mfderiv I.tangent I (π E (TangentSpace I)) v
      ((cartanTwoForm L hL).hamiltonianVectorField (lagrangianEnergy L) v) = v.snd :=
  hreg.mfderiv_proj_eq_snd_of_isHamiltonianVectorField hL
    ((hreg.isSymplectic_cartanTwoForm hL).isNondegenerate
      |>.isHamiltonianVectorField_hamiltonianVectorField _) v

end IsRegularLagrangian

namespace IsHyperregularLagrangian

variable [FiniteDimensional ℝ E]
  [BoundarylessManifold I.tangent (TangentBundle I M)]
  (h : IsHyperregularLagrangian L) (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
include hL

/-- *Hamilton's first equation for a hyperregular Lagrangian, within a parameter set.* Along an
integral curve {lean}`δ` on {lean}`s` of the Hamiltonian vector field of $`H = E_L \circ FL^{-1}` on
$`T\cdot M`, at each $`t \in s` where {lean}`s` has unique derivatives, the covector {lean}`δ t` is
the Legendre transform of the within-{lean}`s` velocity of the base curve $`c = \pi \circ \delta`.
-/
theorem eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn
    {δ : ℝ → CotangentBundle I M} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (hδ : IsMIntegralCurveOn δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian) s)
    (ht : t ∈ s) :
    δ t = legendreMap L (Manifold.curveVelocityLiftWithin I (fun r ↦ (δ r).proj) s t) := by
  -- Pull `δ` back to an integral curve `FL⁻¹ ∘ δ` of the Lagrangian vector field.
  have hγ := h.isMIntegralCurveOn_legendreDiffeomorph_symm_comp hL hδ
  have hproj : (fun r ↦ (((h.legendreDiffeomorph hL).symm ∘ δ) r).proj) = fun r ↦ (δ r).proj :=
    funext fun r ↦ h.proj_legendreDiffeomorph_symm_apply hL (δ r)
  rw [← hproj, ← Manifold.eq_curveVelocityLiftWithin_of_hasMFDerivWithinAt hs (hγ t ht)
    (h.isRegularLagrangian.mfderiv_proj_hamiltonianVectorField_lagrangianEnergy hL _)]
  exact (h.legendreMap_legendreDiffeomorph_symm_apply hL (δ t)).symm

/-- *Hamilton's first equation for a hyperregular Lagrangian.* Along an integral curve {lean}`δ` of
the Hamiltonian vector field of $`H = E_L \circ FL^{-1}` on $`T\cdot M`, the covector {lean}`δ t` is
the Legendre transform $`FL(c'(t))` of the velocity of the base curve $`c = \pi \circ \delta`. -/
theorem eq_legendreMap_curveVelocityLift_of_isMIntegralCurve {δ : ℝ → CotangentBundle I M}
    (hδ : IsMIntegralCurve δ
      ((CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian))
    (t : ℝ) :
    δ t = legendreMap L (Manifold.curveVelocityLift I (fun s ↦ (δ s).proj) t) := by
  rw [← Manifold.curveVelocityLiftWithin_univ]
  exact h.eq_legendreMap_curveVelocityLiftWithin_of_isMIntegralCurveOn hL uniqueDiffWithinAt_univ
    (hδ.isMIntegralCurveOn _) (Set.mem_univ t)

end IsHyperregularLagrangian

/-! ### The Euler–Lagrange equations in bundle charts -/

section Chart

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : TangentBundle I M → ℝ}

variable [I.Boundaryless]

/-- The Euler–Lagrange equations at {lean}`t` pass from the tangent-bundle chart at {lean}`w₀` to
the one at {lean}`w₁`, for a curve continuous at {lean}`t` whose value lies in both chart sources.
-/
private theorem eulerLagrange_extChartAt_of_eulerLagrange_extChartAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    (hγ : ContinuousAt γ t) {w₀ w₁ : TangentBundle I M}
    (h₀ : γ t ∈ (extChartAt I.tangent w₀).source) (h₁ : γ t ∈ (extChartAt I.tangent w₁).source)
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
      (extChartAt I.tangent w₀ (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
        ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
        (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₁ (γ s)).1) (extChartAt I.tangent w₁ (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₁).symm
          ((extChartAt I.tangent w₁ (γ s)).1, u))) (extChartAt I.tangent w₁ (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₁).symm
          (y, (extChartAt I.tangent w₁ (γ t)).2))) (extChartAt I.tangent w₁ (γ t)).1) t := by
  -- Near `t` the coordinates in the chart `Ψ` at `w₀` and in the chart `Φ` at `w₁` are related by
  -- the tangent map of the change of base charts, which carries the equations from `Ψ` to `Φ`.
  set Ψ := extChartAt I.tangent w₀
  set Φ := extChartAt I.tangent w₁
  -- The changes of base charts between the two tangent charts, in both directions.
  set φ := extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm
  set ψ := extChartAt I w₀.proj ∘ (extChartAt I w₁.proj).symm
  have hev : ∀ᶠ s in 𝓝 t, γ s ∈ Ψ.source ∧ γ s ∈ Φ.source :=
    hγ.eventually
      (Filter.inter_mem (extChartAt_source_mem_nhds' h₀) (extChartAt_source_mem_nhds' h₁))
  have hΦ : ∀ᶠ s in 𝓝 t, Φ (γ s) = (φ (Ψ (γ s)).1, fderiv ℝ φ (Ψ (γ s)).1 (Ψ (γ s)).2) :=
    hev.mono fun s hs ↦ Manifold.extChartAt_tangent_eq_fderiv hs.1 hs.2
  have hΨ : ∀ᶠ s in 𝓝 t, Ψ (γ s) = (ψ (Φ (γ s)).1, fderiv ℝ ψ (Φ (γ s)).1 (Φ (γ s)).2) :=
    hev.mono fun s hs ↦ Manifold.extChartAt_tangent_eq_fderiv hs.2 hs.1
  have hbase₀ : (γ t).proj ∈ (chartAt H w₀.proj).source :=
    extChartAt_source I w₀.proj ▸ ((Bundle.mem_extChartAt_source_iff w₀ (γ t)).1 h₀).2
  have hbase₁ : (γ t).proj ∈ (chartAt H w₁.proj).source :=
    extChartAt_source I w₁.proj ▸ ((Bundle.mem_extChartAt_source_iff w₁ (γ t)).1 h₁).2
  -- Both changes of base charts are smooth at the relevant points.
  have hψ : ContDiffAt ℝ ∞ ψ (Φ (γ t)).1 := contDiffAt_ext_coord_change_extChartAt hbase₀ hbase₁
  have hφ : ContDiffAt ℝ ∞ φ (Ψ (γ t)).1 := contDiffAt_ext_coord_change_extChartAt hbase₁ hbase₀
  -- The base coordinate in the chart at `w₁` has velocity the fibre coordinate there.
  have hq₁ : HasDerivAt (fun s ↦ (Φ (γ s)).1) (Φ (γ t)).2 t := by
    have h := (hφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq t hq rfl
    rw [hΦ.self_of_nhds]
    exact h.congr_of_eventuallyEq (hΦ.mono fun s hs ↦ congrArg Prod.fst hs)
  refine ⟨hq₁, ?_⟩
  -- The local Lagrangians of the two charts are related by the tangent map of `ψ`.
  refine eulerLagrange_of_comp (L := fun _ ↦ L ∘ Φ.symm) (L' := fun _ ↦ L ∘ Ψ.symm) hq₁
    (hψ.of_le (by norm_num)) ?_ ?_ ?_
  · filter_upwards [hev] with s hs
    exact (Manifold.extChartAt_tangent_symm_eventuallyEq hs.2 hs.1).fun_comp L
  · filter_upwards [hev, hΨ] with s hs hs'
    rw [← hs']
    refine (ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target (n := ∞) ?_
      (Ψ.map_source hs.1)).differentiableAt (by simp)
    rw [Ψ.left_inv hs.1]
    exact hL (γ s)
  · have hEq : (fun s ↦ fderiv ℝ (fun u ↦ (L ∘ Ψ.symm) (ψ (Φ (γ s)).1, u))
        (fderiv ℝ ψ (Φ (γ s)).1 (Φ (γ s)).2)) =ᶠ[𝓝 t]
        fun s ↦ fderiv ℝ (fun u ↦ L (Ψ.symm ((Ψ (γ s)).1, u))) (Ψ (γ s)).2 :=
      hΨ.mono fun s hs ↦ by simp only [hs, Function.comp_apply]
    have ht' := hΨ.self_of_nhds
    rw [Prod.ext_iff] at ht'
    simp only [ht'.1, ht'.2] at hEL
    exact hEL.congr_of_eventuallyEq hEq

/-- *The Euler–Lagrange equations do not depend on the tangent-bundle chart.* Let {lean}`L` be a
smooth Lagrangian on a boundaryless manifold and {lean}`γ` a curve in $`TM`, continuous at
{lean}`t`, whose value {lean}`γ t` lies in the sources of the tangent-bundle charts at {lean}`w₀`
and at {lean}`w₁`. In the coordinates $`(q(s), v(s))` of either chart, with local Lagrangian
$`\ell = L \circ (\text{chart})^{-1}`, consider the equations $`q'(t) = v(t)` and
$`\frac{d}{dt} \partial_v \ell(q, v) = \partial_q \ell(q, v)` at {lean}`t`. They hold in the chart
at {lean}`w₀` exactly when they hold in the chart at {lean}`w₁`.
-/
theorem eulerLagrange_extChartAt_iff (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : ContinuousAt γ t) {w₀ w₁ : TangentBundle I M}
    (h₀ : γ t ∈ (extChartAt I.tangent w₀).source) (h₁ : γ t ∈ (extChartAt I.tangent w₁).source) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1) (extChartAt I.tangent w₀ (γ t)).2 t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t ↔
      HasDerivAt (fun s ↦ (extChartAt I.tangent w₁ (γ s)).1) (extChartAt I.tangent w₁ (γ t)).2 t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₁).symm
            ((extChartAt I.tangent w₁ (γ s)).1, u))) (extChartAt I.tangent w₁ (γ s)).2)
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₁).symm
            (y, (extChartAt I.tangent w₁ (γ t)).2))) (extChartAt I.tangent w₁ (γ t)).1) t :=
  ⟨fun h ↦ eulerLagrange_extChartAt_of_eulerLagrange_extChartAt hL hγ h₀ h₁ h.1 h.2,
    fun h ↦ eulerLagrange_extChartAt_of_eulerLagrange_extChartAt hL hγ h₁ h₀ h.1 h.2⟩

/-- The Euler–Lagrange equations in the tangent-bundle chart at {lean}`γ t`, for a curve whose
velocity {lean}`X` at {lean}`t` solves $`\iota_X \omega_L = dE_L` at a tangent vector where the
fibre Hessian is injective. -/
private theorem eulerLagrange_extChartAt_self_of_hasMFDerivAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    (hv : Function.Injective (fiberHessian L (γ t))) {X : TangentSpace I.tangent (γ t)}
    (hX : ∀ W, SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      mvfderiv I.tangent (lagrangianEnergy L) (γ t) W)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X)) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent (γ t) (γ s)).1)
        (extChartAt I.tangent (γ t) (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent (γ t)).symm
          ((extChartAt I.tangent (γ t) (γ s)).1, u))) (extChartAt I.tangent (γ t) (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent (γ t)).symm
          (y, (extChartAt I.tangent (γ t) (γ t)).2))) (extChartAt I.tangent (γ t) (γ t)).1) t := by
  set Φ := extChartAt I.tangent (γ t)
  have hchart : HasDerivAt (fun s ↦ ((Φ (γ s)).1, (Φ (γ s)).2)) X t :=
    Manifold.hasDerivAt_extChartAt_comp_curve hγ
  -- The base component of `X` is `γ t` itself, which is its own fibre coordinate.
  have hX₁ : X.1 = (Φ (γ t)).2 := by
    have h := mfderiv_proj_eq_snd_of_eval₂_cartanTwoForm hL hv hX
    rw [Bundle.mfderiv_proj] at h
    rw [Manifold.extChartAt_tangent_self_snd, ← h]
    -- `dπ` is the first projection of `E × E`, read on the tangent space of `TM`.
    rfl
  exact eulerLagrange_of_hasDerivAt_of_symplecticForm (L := L ∘ Φ.symm)
    (((hL (γ t)).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)) hchart hX₁ fun W ↦
    (eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap hL (γ t) _ W).symm.trans
      ((hX W).trans
        (DFunLike.congr_fun (mvfderiv_lagrangianEnergy_eq_fderiv hL (by simp) (γ t)) W))

/-- *The Euler–Lagrange equations along a curve, in every tangent-bundle chart around {lean}`γ t`.*
Let {lean}`L` be a smooth Lagrangian on a boundaryless manifold, and let {lean}`γ` be a curve in
$`TM` whose velocity {lean}`X` at {lean}`t` satisfies $`\iota_X \omega_L = dE_L` at {lean}`γ t`,
where the fibre Hessian of {lean}`L` is injective. Read {lean}`γ` in the tangent-bundle chart at any
{lean}`w₀` whose source contains {lean}`γ t`, with coordinates $`(q(s), v(s))`, and let
$`\ell = L \circ (\text{chart at } w_0)^{-1}` be the local Lagrangian. Then $`q'(t) = v(t)` and
$`\frac{d}{dt} \partial_v \ell(q, v) = \partial_q \ell(q, v)` at {lean}`t`. -/
theorem eulerLagrange_extChartAt_of_hasMFDerivAt (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hv : Function.Injective (fiberHessian L (γ t)))
    {X : TangentSpace I.tangent (γ t)}
    (hX : ∀ W, SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      mvfderiv I.tangent (lagrangianEnergy L) (γ t) W)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (w₀ : TangentBundle I M) (ht : γ t ∈ (extChartAt I.tangent w₀).source) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1) (extChartAt I.tangent w₀ (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
          ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
          (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t := by
  -- The equations hold in the chart at `γ t`, hence in every chart around `γ t`.
  obtain ⟨hq, hEL⟩ := eulerLagrange_extChartAt_self_of_hasMFDerivAt hL hv hX hγ
  exact (eulerLagrange_extChartAt_iff hL hγ.continuousAt (mem_extChartAt_source _) ht).1 ⟨hq, hEL⟩

/-- *Integral curves of the Lagrangian vector field solve the Euler–Lagrange equations in every
chart.* Let {lean}`L` be a smooth regular Lagrangian on a boundaryless manifold, and let {lean}`γ`
be an integral curve, defined near {lean}`t`, of a Hamiltonian vector field {lean}`X` of the energy
for the Cartan two-form. Read {lean}`γ` in the tangent-bundle chart at any {lean}`w₀` whose source
contains {lean}`γ t`, with coordinates $`(q(s), v(s))`, and let
$`\ell = L \circ (\text{chart at } w_0)^{-1}` be the local Lagrangian. Then $`q'(t) = v(t)` and
$`\frac{d}{dt} \partial_v \ell(q, v) = \partial_q \ell(q, v)` at {lean}`t`. -/
theorem IsRegularLagrangian.eulerLagrange_extChartAt_of_isMIntegralCurveAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : IsMIntegralCurveAt γ X t) (w₀ : TangentBundle I M)
    (ht : γ t ∈ (extChartAt I.tangent w₀).source) :
    HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1) (extChartAt I.tangent w₀ (γ t)).2 t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
          ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
        (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
          (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t :=
  eulerLagrange_extChartAt_of_hasMFDerivAt hL (isRegularLagrangian_iff.1 hreg (γ t)).injective
    (SmoothTwoForm.isHamiltonianVectorField_iff.1 hX (γ t)) hγ.hasMFDerivAt w₀ ht

/-! ### Solutions of the Euler–Lagrange equations -/

/-- The Lagrangian equation $`\iota_X \omega_L = dE_L` at {lean}`γ t`, for a curve with velocity
{lean}`X` at {lean}`t` that solves the Euler–Lagrange equations in the tangent-bundle chart at
{lean}`γ t`. -/
private theorem eval₂_cartanTwoForm_eq_of_eulerLagrange_extChartAt_self
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    {X : TangentSpace I.tangent (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent (γ t) (γ s)).1)
      (extChartAt I.tangent (γ t) (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent (γ t)).symm
        ((extChartAt I.tangent (γ t) (γ s)).1, u))) (extChartAt I.tangent (γ t) (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent (γ t)).symm
        (y, (extChartAt I.tangent (γ t) (γ t)).2))) (extChartAt I.tangent (γ t) (γ t)).1) t)
    (W : TangentSpace I.tangent (γ t)) :
    SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      mvfderiv I.tangent (lagrangianEnergy L) (γ t) W := by
  set Φ := extChartAt I.tangent (γ t)
  have hchart : HasDerivAt (fun s ↦ ((Φ (γ s)).1, (Φ (γ s)).2)) X t :=
    Manifold.hasDerivAt_extChartAt_comp_curve hγ
  -- In the chart at `γ t`, `ω_L` and `dE_L` are those of the local Lagrangian `L ∘ Φ⁻¹`.
  rw [eval₂_cartanTwoForm_eq_fderiv_linearLegendreMap hL (γ t) X W,
    mvfderiv_lagrangianEnergy_eq_fderiv hL (by simp) (γ t)]
  exact (symplecticForm_fderiv_linearLegendreMap_apply_eq_of_eulerLagrange (L := L ∘ Φ.symm)
    (((hL (γ t)).contDiffAt_comp_extChartAt_symm).of_le (by norm_num)) hchart hq hEL).2 W

/-- *Solutions of the Euler–Lagrange equations solve the Lagrangian equation.* Let {lean}`L` be a
smooth Lagrangian on a boundaryless manifold, and let {lean}`γ` be a curve in $`TM` with velocity
{lean}`X` at {lean}`t`. Read {lean}`γ` in the tangent-bundle chart at any {lean}`w₀` whose source
contains {lean}`γ t`, with coordinates $`(q(s), v(s))`, and let
$`\ell = L \circ (\text{chart at } w_0)^{-1}` be the local Lagrangian. If $`q'(t) = v(t)` and
$`\frac{d}{dt} \partial_v \ell(q, v) = \partial_q \ell(q, v)` at {lean}`t`, then
$`\iota_X \omega_L = dE_L` at {lean}`γ t`. No regularity of {lean}`L` is needed. This is the
converse of {name}`TauCeti.eulerLagrange_extChartAt_of_hasMFDerivAt`. -/
theorem eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {γ : ℝ → TangentBundle I M} {t : ℝ}
    {X : TangentSpace I.tangent (γ t)}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (w₀ : TangentBundle I M) (ht : γ t ∈ (extChartAt I.tangent w₀).source)
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
      (extChartAt I.tangent w₀ (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
        ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
        (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t)
    (W : TangentSpace I.tangent (γ t)) :
    SmoothBundleForm.eval₂ (cartanTwoForm L hL) (γ t) X W =
      mvfderiv I.tangent (lagrangianEnergy L) (γ t) W := by
  -- The equations pass to the chart at `γ t`, where the Lagrangian equation is a computation at
  -- one point.
  obtain ⟨hq', hEL'⟩ :=
    (eulerLagrange_extChartAt_iff hL hγ.continuousAt ht (mem_extChartAt_source _)).1 ⟨hq, hEL⟩
  exact eval₂_cartanTwoForm_eq_of_eulerLagrange_extChartAt_self hL hγ hq' hEL' W

/-- *Solutions of the Euler–Lagrange equations follow the Lagrangian vector field.* Let {lean}`L` be
a smooth regular Lagrangian on a boundaryless manifold modelled on a Banach space, and let {lean}`X`
be a Hamiltonian vector field of the energy for the Cartan two-form. Let {lean}`γ` be a curve in
$`TM`, differentiable at {lean}`t`, which solves the Euler–Lagrange equations at {lean}`t` in the
tangent-bundle chart at some {lean}`w₀` whose source contains {lean}`γ t`: in its coordinates
$`(q(s), v(s))`, with local Lagrangian $`\ell = L \circ (\text{chart at } w_0)^{-1}`,
$`q'(t) = v(t)` and $`\frac{d}{dt} \partial_v \ell(q, v) = \partial_q \ell(q, v)` at {lean}`t`. Then
the velocity of {lean}`γ` at {lean}`t` is {lean}`X (γ t)`. -/
theorem IsRegularLagrangian.hasMFDerivAt_of_eulerLagrange_extChartAt [CompleteSpace E]
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent γ t)
    (w₀ : TangentBundle I M) (ht : γ t ∈ (extChartAt I.tangent w₀).source)
    (hq : HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
      (extChartAt I.tangent w₀ (γ t)).2 t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
        ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
      (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
        (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I.tangent γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))) := by
  have hvel := Manifold.hasMFDerivAt_curveVelocity hγ
  have hY := eval₂_cartanTwoForm_eq_mvfderiv_lagrangianEnergy_of_eulerLagrange_extChartAt hL
    hvel w₀ ht hq hEL
  -- The velocity and `X (γ t)` both solve `ι_Y ω_L = dE_L` at `γ t`, and `ω_L` is nondegenerate.
  suffices h : Manifold.curveVelocity I.tangent γ t = X (γ t) from h ▸ hvel
  refine sub_eq_zero.1 (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
    (hreg.isSymplectic_cartanTwoForm hL).isNondegenerate (γ t) _ fun W ↦ ?_)
  rw [SmoothBundleForm.eval₂_sub_left, hY, SmoothTwoForm.isHamiltonianVectorField_iff.1 hX,
    sub_self]

/-- *The Lagrangian motions are the solutions of the Euler–Lagrange equations.* For a smooth regular
Lagrangian {lean}`L` on a boundaryless manifold modelled on a Banach space, and a Hamiltonian vector
field {lean}`X` of the energy for the Cartan two-form, a curve {lean}`γ` in $`TM` is an integral
curve of {lean}`X` exactly when it is differentiable and solves the Euler–Lagrange equations in
every tangent-bundle chart: at every $`t`, in the coordinates $`(q(s), v(s))` of any chart whose
source contains $`\gamma t`, with local Lagrangian $`\mathcal{l}`, $`q'(t) = v(t)` and
$`\frac{d}{dt} \partial_v \ell(q, v) = \partial_q \ell(q, v)` at $`t`. -/
theorem IsRegularLagrangian.isMIntegralCurve_iff_eulerLagrange_extChartAt [CompleteSpace E]
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {γ : ℝ → TangentBundle I M} :
    IsMIntegralCurve γ X ↔ MDifferentiable 𝓘(ℝ, ℝ) I.tangent γ ∧
      ∀ (t : ℝ) (w₀ : TangentBundle I M), γ t ∈ (extChartAt I.tangent w₀).source →
        HasDerivAt (fun s ↦ (extChartAt I.tangent w₀ (γ s)).1)
          (extChartAt I.tangent w₀ (γ t)).2 t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            ((extChartAt I.tangent w₀ (γ s)).1, u))) (extChartAt I.tangent w₀ (γ s)).2)
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, (extChartAt I.tangent w₀ (γ t)).2))) (extChartAt I.tangent w₀ (γ t)).1) t := by
  refine ⟨fun hγ ↦ ⟨fun t ↦ (hγ t).mdifferentiableAt, fun t w₀ ht ↦
      hreg.eulerLagrange_extChartAt_of_isMIntegralCurveAt hL hX (hγ.isMIntegralCurveAt t) w₀ ht⟩,
    fun ⟨hd, hEL⟩ t ↦ ?_⟩
  obtain ⟨hq, hEL⟩ := hEL t (γ t) (mem_extChartAt_source _)
  exact hreg.hasMFDerivAt_of_eulerLagrange_extChartAt hL hX (hd t) (γ t)
    (mem_extChartAt_source _) hq hEL

/-- *The Lagrangian motions are the velocity curves of the solutions of the Euler–Lagrange
equations.* Let {lean}`L` be a smooth regular Lagrangian on a boundaryless manifold modelled on a
Banach space, {lean}`X` a Hamiltonian vector field of the energy for the Cartan two-form, and
{lean}`c` a $`C^2` curve in {lean}`M`. The velocity lift $`t \mapsto (c t, c' t)` of {lean}`c` is an
integral curve of {lean}`X` exactly when {lean}`c` solves the Euler–Lagrange equations in every
chart: for every $`t` and every $`w_0 \in TM` with $`c(t)` in the source of the chart at
$`\pi(w_0)`, the coordinate curve $`q = (\text{chart at } \pi(w_0)) \circ c` and the local
Lagrangian $`\ell = L \circ (\text{chart at } w_0)^{-1}` satisfy
$`\frac{d}{dt} \partial_v \ell(q, q') = \partial_q \ell(q, q')` at $`t`. -/
theorem IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange
    [CompleteSpace E] (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hreg : IsRegularLagrangian L)
    {X : (v : TangentBundle I M) → TangentSpace I.tangent v}
    (hX : (cartanTwoForm L hL).IsHamiltonianVectorField (lagrangianEnergy L) X)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 2 c) :
    IsMIntegralCurve (Manifold.curveVelocityLift I c) X ↔
      ∀ (t : ℝ) (w₀ : TangentBundle I M), c t ∈ (extChartAt I w₀.proj).source →
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            (extChartAt I w₀.proj (c s), u))) (deriv (extChartAt I w₀.proj ∘ c) s))
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, deriv (extChartAt I w₀.proj ∘ c) t))) (extChartAt I w₀.proj (c t))) t := by
  have hcd : MDifferentiable 𝓘(ℝ, ℝ) I c := hc.mdifferentiable (by norm_num)
  rw [hreg.isMIntegralCurve_iff_eulerLagrange_extChartAt hL hX,
    and_iff_right ((hc.contMDiff_curveVelocityLift (m := 1) (by norm_num)).mdifferentiable
      one_ne_zero)]
  refine forall₂_congr fun t w₀ ↦ ?_
  rw [extChartAt_source, TangentBundle.mem_chart_source_iff, Manifold.curveVelocityLift_proj,
    ← extChartAt_source I]
  refine imp_congr_right fun ht ↦ ?_
  set Ψ := extChartAt I.tangent w₀
  set q := extChartAt I w₀.proj ∘ c
  -- Near `t`, the velocity lift reads `(q s, q' s)` in the chart at `w₀`.
  have hev : ∀ᶠ s in 𝓝 t, Ψ (Manifold.curveVelocityLift I c s) = (q s, deriv q s) := by
    filter_upwards [hc.continuous.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds' ht)] with s hs
    exact Manifold.extChartAt_tangent_curveVelocityLift (hcd s) w₀ hs
  have hpos : (fun s ↦ (Ψ (Manifold.curveVelocityLift I c s)).1) =ᶠ[𝓝 t] q :=
    hev.mono fun s hs ↦ congrArg Prod.fst hs
  have hmom : (fun s ↦ fderiv ℝ (fun u ↦ L (Ψ.symm ((Ψ (Manifold.curveVelocityLift I c s)).1, u)))
      (Ψ (Manifold.curveVelocityLift I c s)).2) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (fun u ↦ L (Ψ.symm (q s, u))) (deriv q s) :=
    hev.mono fun s hs ↦ by simp only [hs]
  have hq : HasDerivAt q (deriv q t) t :=
    ((Manifold.hasMFDerivAt_curveVelocity (hcd t)).hasDerivAt_extChartAt_comp
      ht).differentiableAt.hasDerivAt
  rw [hev.self_of_nhds]
  exact ⟨fun h ↦ h.2.congr_of_eventuallyEq hmom.symm,
    fun h ↦ ⟨hq.congr_of_eventuallyEq hpos, h.congr_of_eventuallyEq hmom⟩⟩

namespace IsHyperregularLagrangian

/-- *A curve solves the Euler–Lagrange equations exactly when its Legendre lift solves Hamilton's
equations.* Let {lean}`L` be a smooth hyperregular Lagrangian on a finite-dimensional boundaryless
manifold, with Hamiltonian $`H = E_L \circ FL^{-1}` on $`T\cdot M`, and let {lean}`c` be a $`C^2`
curve in {lean}`M`. The Legendre lift $`t \mapsto FL(c(t), c'(t))` of {lean}`c` is an integral curve
of the Hamiltonian vector field $`X_H` of the canonical symplectic form exactly when {lean}`c`
solves the Euler–Lagrange equations in every chart, in the sense of
{name}`TauCeti.IsRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange`. -/
theorem isMIntegralCurve_legendreMap_comp_curveVelocityLift_iff_eulerLagrange
    [FiniteDimensional ℝ E] (h : IsHyperregularLagrangian L)
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I 2 c) :
    IsMIntegralCurve (legendreMap L ∘ Manifold.curveVelocityLift I c)
        ((CotangentBundle.symplecticForm I M).hamiltonianVectorField h.hamiltonian) ↔
      ∀ (t : ℝ) (w₀ : TangentBundle I M), c t ∈ (extChartAt I w₀.proj).source →
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((extChartAt I.tangent w₀).symm
            (extChartAt I w₀.proj (c s), u))) (deriv (extChartAt I w₀.proj ∘ c) s))
          (fderiv ℝ (fun y ↦ L ((extChartAt I.tangent w₀).symm
            (y, deriv (extChartAt I w₀.proj ∘ c) t))) (extChartAt I w₀.proj (c t))) t := by
  rw [h.isMIntegralCurve_legendreMap_comp_iff hL]
  exact h.isRegularLagrangian.isMIntegralCurve_curveVelocityLift_iff_eulerLagrange hL
    ((h.isRegularLagrangian.isSymplectic_cartanTwoForm hL).isNondegenerate
      |>.isHamiltonianVectorField_hamiltonianVectorField _) hc

end IsHyperregularLagrangian

end Chart

end TauCeti
