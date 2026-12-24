/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import scripts.DocRoles

set_option doc.verso true

/-!
# Circle parametrizations of periodic trajectories on manifolds

Let $`\phi` be a continuous flow by $`\mathbb{R}` on a manifold $`M`, and let $`c`, a
{name}`Flow.PeriodicTrajectory` of $`\phi`, be a periodic trajectory of period
{name}`Flow.PeriodicTrajectory.period` of $`c`. Because the quotient map
$`\mathbb{R} \to \operatorname{AddCircle}(\operatorname{period}(c))` is a surjective local
diffeomorphism ({name}`AddCircle.isLocalDiffeomorph_coe`), the circle parametrization
{name}`Flow.PeriodicTrajectory.circleMap` of $`c`, a map
$`\operatorname{AddCircle}(\operatorname{period}(c)) \to M`, has the same $`C^n` regularity as its
real lift $`s \mapsto \phi(s, \operatorname{point}(c))`, and when that lift is an integral curve of
a vector field $`v` its velocity at each
$`\theta \in \operatorname{AddCircle}(\operatorname{period}(c))` is
$`v(\operatorname{circleMap}(c, \theta))`. Specializing to the global flow of a complete vector
field yields $`C^n` regularity and velocity equal to the vector field along periodic trajectories of
{name}`TauCeti.globalFlow`.

## Main results

* {forward}`Flow.PeriodicTrajectory.contMDiff_circleMap_iff`:
  {name}`Flow.PeriodicTrajectory.circleMap` of $`c` is $`C^n`
  ($`n \in \mathbb{N} \cup \{\infty, \omega\}`) if and only if
  $`s \mapsto \phi(s, \operatorname{point}(c))` is $`C^n`.
* {forward}`Flow.PeriodicTrajectory.hasMFDerivAt_circleMap`: when
  $`s \mapsto \phi(s, \operatorname{point}(c))` is an integral curve of $`v`,
  $`\operatorname{circleMap}(c)` has manifold derivative
  $`r \mapsto r \cdot v(\operatorname{circleMap}(c, \theta))` at every $`\theta`.
* {forward}`TauCeti.contMDiff_circleMap_globalFlow`,
  {forward}`TauCeti.hasMFDerivAt_circleMap_globalFlow`: specialization to periodic trajectories of
  {name}`TauCeti.globalFlow`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2013, Chapter 9.
-/

public section

open scoped ContDiff Manifold

namespace Flow.PeriodicTrajectory

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {ϕ : Flow ℝ M}

/-- The circle parametrization {lean}`c.circleMap` of a periodic trajectory is $`C^n`
({lean}`n : ℕ∞ω`) if and only if its real lift $`s \mapsto \phi(s, \operatorname{point}(c))` is
$`C^n`. -/
theorem contMDiff_circleMap_iff (c : Flow.PeriodicTrajectory ϕ) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ) I n c.circleMap ↔ ContMDiff 𝓘(ℝ) I n (fun s ↦ ϕ s c.point) := by
  have hcomp : c.circleMap ∘ ((↑) : ℝ → AddCircle c.period) = fun s ↦ ϕ s c.point :=
    funext c.circleMap_coe
  rw [← (AddCircle.isLocalDiffeomorph_coe c.period n).contMDiff_comp_iff
    QuotientAddGroup.mk_surjective le_rfl, hcomp]

/-- If $`s \mapsto \phi(s, \operatorname{point}(c))` is an integral curve of {lean}`v`, then
{lean}`c.circleMap` is differentiable at {lean}`θ` with velocity {lean}`v (c.circleMap θ)`. -/
theorem hasMFDerivAt_circleMap (c : Flow.PeriodicTrajectory ϕ)
    {v : (x : M) → TangentSpace I x} (h : IsMIntegralCurve (fun s ↦ ϕ s c.point) v)
    (θ : AddCircle c.period) :
    HasMFDerivAt 𝓘(ℝ) I c.circleMap θ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (c.circleMap θ))) := by
  induction θ using QuotientAddGroup.induction_on with
  | H t =>
    have hcomp : c.circleMap ∘ ((↑) : ℝ → AddCircle c.period) =
        fun s ↦ ϕ s c.point := funext c.circleMap_coe
    have hlift : HasMFDerivAt 𝓘(ℝ) I (c.circleMap ∘ ((↑) : ℝ → AddCircle c.period)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (c.circleMap t))) := by
      rw [hcomp, c.circleMap_coe]
      exact h t
    have hd : MDifferentiableAt 𝓘(ℝ) I c.circleMap t :=
      ((AddCircle.isLocalDiffeomorph_coe c.period 1 t).mdifferentiableAt_comp_iff one_ne_zero).1
        hlift.mdifferentiableAt
    rw [← AddCircle.mfderiv_comp_coe.symm.trans hlift.mfderiv]
    exact hd.hasMFDerivAt

end Flow.PeriodicTrajectory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}
  (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hcomplete : IsCompleteVectorField v)

/-- For a complete $`C^n` vector field ($`1 \le n`), the circle parametrization {lean}`c.circleMap`
of any periodic trajectory of {name}`globalFlow` is $`C^n`. -/
theorem contMDiff_circleMap_globalFlow {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    (hvn : ContMDiff I I.tangent n (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (c : Flow.PeriodicTrajectory
      (globalFlow v (hvn.of_le (by exact_mod_cast hn)) hcomplete)) :
    ContMDiff 𝓘(ℝ) I n c.circleMap :=
  c.contMDiff_circleMap_iff.2 <|
    (contMDiff_globalFlow_uncurry hcomplete hn hvn).comp (contMDiff_id.prodMk contMDiff_const)

include hv hcomplete in
/-- For a complete $`C^1` vector field {lean}`v`, the circle parametrization {lean}`c.circleMap` of
any periodic trajectory of {name}`globalFlow` is differentiable at {lean}`θ` with velocity
{lean}`v (c.circleMap θ)`. -/
theorem hasMFDerivAt_circleMap_globalFlow
    (c : Flow.PeriodicTrajectory (globalFlow v hv hcomplete)) (θ : AddCircle c.period) :
    HasMFDerivAt 𝓘(ℝ) I c.circleMap θ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (c.circleMap θ))) :=
  c.hasMFDerivAt_circleMap (isMIntegralCurve_globalFlow hv hcomplete c.point) θ

end TauCeti
