/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousMap.Family
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Global
import scripts.DocRoles

set_option doc.verso true

/-!
# Moving paths by a time-dependent flow

Let $`X` be a jointly $`C^1` time-dependent vector field on a boundaryless manifold $`M` whose
suspension is complete, and $`\varphi_{r, t} = \operatorname{timeDependentFlowOf}(X, r, t)` its
flow. Moving paths $`[0, 1] \to M` by the flow from an initial time $`r`,
$`\gamma \mapsto (t \mapsto \varphi_{r, t} (\gamma t))`, is a homeomorphism of $`C(I, M)` for the
compact-open topology ({forward}`TauCeti.timeDependentFlowPathHomeomorph`), with inverse
$`\gamma \mapsto (t \mapsto \varphi_{t, r} (\gamma t))`.

The constant path at the point $`x(r)` of a contractible $`1`-periodic solution $`x` is carried to
the loop of $`x` itself ({forward}`TauCeti.timeDependentFlowPathHomeomorph_const_eq_orbitLoop`):
fixed points of the return map $`\varphi_{r, r + 1}` correspond to periodic orbits.

## Main definitions

* {forward}`TauCeti.timeDependentFlowPathHomeomorph`: moving paths by the flow, as a homeomorphism
  of $`C(I, M)`.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {X : ℝ → (x : M) → TangentSpace I x}
  (hc : IsCompleteVectorField (timeDependentSuspensionField X))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hc hX

/-- The time-dependent flow from time {lean}`r` to the times of the unit interval, jointly in the
time and the initial point. -/
private def timeDependentFlowOfFrom (r : ℝ) : C(unitInterval × M, M) :=
  ⟨fun p ↦ timeDependentFlowOf X r p.1 p.2,
    (contMDiff_timeDependentFlowOf hc le_rfl hX).continuous.comp
      (f := fun p : unitInterval × M ↦ (((r, (p.1 : ℝ)) : ℝ × ℝ), p.2))
      ((continuous_const.prodMk (continuous_subtypeVal.comp continuous_fst)).prodMk
        continuous_snd)⟩

/-- The time-dependent flow from the times of the unit interval back to time {lean}`r`, jointly in
the time and the initial point. -/
private def timeDependentFlowOfTo (r : ℝ) : C(unitInterval × M, M) :=
  ⟨fun p ↦ timeDependentFlowOf X p.1 r p.2,
    (contMDiff_timeDependentFlowOf hc le_rfl hX).continuous.comp
      (f := fun p : unitInterval × M ↦ ((((p.1 : ℝ), r) : ℝ × ℝ), p.2))
      (((continuous_subtypeVal.comp continuous_fst).prodMk continuous_const).prodMk
        continuous_snd)⟩

/-- *Moving paths by the time-dependent flow.* For a jointly $`C^1` time-dependent field {lean}`X`
with complete suspension and an initial time {lean}`r`, the map
$`\gamma \mapsto (t \mapsto \varphi_{r, t} (\gamma t))` on paths $`\gamma : [0, 1] \to M` is a
homeomorphism of $`C(I, M)` with the compact-open topology; its inverse moves paths back,
$`\gamma \mapsto (t \mapsto \varphi_{t, r} (\gamma t))`. -/
def timeDependentFlowPathHomeomorph (r : ℝ) : C(unitInterval, M) ≃ₜ C(unitInterval, M) where
  toFun γ := (timeDependentFlowOfFrom hc hX r).comp ((ContinuousMap.id _).prodMk γ)
  invFun γ := (timeDependentFlowOfTo hc hX r).comp ((ContinuousMap.id _).prodMk γ)
  left_inv γ := ContinuousMap.ext fun t ↦ timeDependentFlowOf_symm hc hX r t (γ t)
  right_inv γ := ContinuousMap.ext fun t ↦ timeDependentFlowOf_symm hc hX t r (γ t)
  continuous_toFun := ContinuousMap.continuous_comp_prodMk _
  continuous_invFun := ContinuousMap.continuous_comp_prodMk _

/-- Moving a path by the flow from time {lean}`r` moves each of its points by the flow to its time.
-/
@[simp]
theorem timeDependentFlowPathHomeomorph_apply (r : ℝ) (γ : C(unitInterval, M))
    (t : unitInterval) :
    timeDependentFlowPathHomeomorph hc hX r γ t = timeDependentFlowOf X r t (γ t) :=
  (rfl)

/-- The inverse of moving paths by the flow from time {lean}`r` moves each point back to time
{lean}`r`. -/
@[simp]
theorem timeDependentFlowPathHomeomorph_symm_apply (r : ℝ) (γ : C(unitInterval, M))
    (t : unitInterval) :
    (timeDependentFlowPathHomeomorph hc hX r).symm γ t = timeDependentFlowOf X t r (γ t) :=
  (rfl)

/-- *The constant path at a fixed point moves to the periodic orbit.* For a contractible
$`1`-periodic solution {lean}`x` of {lean}`X`, moving the constant path at $`x(r)` by the flow from
time {lean}`r` gives the loop of {lean}`x`: the point $`x(r)` flows to $`x(t)` at every time $`t`.
-/
theorem timeDependentFlowPathHomeomorph_const_eq_orbitLoop (r : ℝ)
    (x : contractiblePeriodicSolutions X 1) :
    timeDependentFlowPathHomeomorph hc hX r (ContinuousMap.const unitInterval (x.val r)) =
      (orbitLoop x).toContinuousMap :=
  ContinuousMap.ext fun t ↦ by
    rw [timeDependentFlowPathHomeomorph_apply, ContinuousMap.const_apply, Path.coe_toContinuousMap,
      orbitLoop_apply]
    exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX
      (mem_periodicSolutions.1 (contractiblePeriodicSolutions_subset x.property)).1 r t

end TauCeti
