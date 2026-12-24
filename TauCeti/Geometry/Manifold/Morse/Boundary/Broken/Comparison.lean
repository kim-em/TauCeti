/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Frame
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison maps near a broken trajectory

Let $`X` be a pseudo-gradient adapted to a Morse function $`f` on a compact manifold, linear in
Morse charts $`\varphi_p`, $`\varphi_r`, $`\varphi_q` at critical points $`p`, $`r`, $`q`. At a
point $`y` of $`W^u(p) \cap W^s(q)` the comparison map $`C_{pq}(y) : V_p \to \mathbb{R} \times V_q`,
$`v \mapsto (df_y(F_p(v)), N_q(F_p(v)))`
({name}`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`), reads the unstable frame $`F_p` of
$`W^u(p)` through the differential of $`f` and the normal coordinates $`N_q` of $`W^s(q)`. Its
kernel is the tangent space of the space of trajectories from $`p` to $`q`, which the orientations
of the integral Morse complex orient.

This file computes the limit of the comparison maps along trajectories from $`p` to $`q` converging
to a broken trajectory $`(u, v)`, with $`u` from $`p` to $`r` through $`y_0` and $`v` from $`r` to
$`q` through $`z_0`. Write $`A = C_{pr}(y_0)` and $`B = (B_1, B_2) = C_{rq}(z_0)`. Then

$`C_{pq}(y_n) \to (id \times B_2) \circ A = (df_{y_0} \circ F_p(y_0), B_2 \circ N_r(y_0) \circ F_p(y_0))`

({forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`), for points
$`y_n` of $`W^u(p) \cap W^s(q)` tending to $`y_0` whose orbits reach points $`z_n` tending to $`z_0`
at times $`T_n \to \infty`. Such orbits cross the Morse chart of $`r` along its linear flow
({name}`TauCeti.IsAdaptedPseudoGradient.eventually_forall_linearFlow_mem_target_of_broken`). This is
the convergence used in {module -checked}`TauCeti.LinearAlgebra.Orientation.Breaking`, which
computes the orientation of the kernel of $`(id \times B_2) \circ A` from those of the kernels of
$`A` and $`B`: when
$`\operatorname{ind}(p) = \operatorname{ind}(r) + 1 = \operatorname{ind}(q) + 2`, the line
$`\ker ((id \times B_2) \circ A)` is oriented by $`-\varepsilon(u) \varepsilon(v)` times the gluing
direction, where $`\varepsilon(u)` and $`\varepsilon(v)` are the signs of the two trajectories. It
is the analytic input for comparing the boundary orientation of the compactified space of index-two
trajectories at a broken end with the sign of the broken trajectory, which the integral
$`\partial \circ \partial = 0` needs.

No rescaling is needed: the second component $`N_q \circ F_p` of $`C_{pq}(y_n)` converges to
$`N_q(z_0) \circ F_r(z_0) \circ N_r(y_0) \circ F_p(y_0)` by the λ-lemma for the normal coordinates
of $`W^s(q)` ({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`), applied
to the unstable frame of $`p`, which converges along $`W^u(p)`. The first component converges to
$`df_{y_0} \circ F_p(y_0)` by continuity of the frame along $`W^u(p)`.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_trajectoryComparison_of_broken`: the comparison
  maps along trajectories converging to a broken trajectory tend to $`(id \times B_2) \circ A`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and the
  boundary of the compactified space of index-two trajectories).
* J. Palis and W. de Melo, _Geometric Theory of Dynamical Systems_, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p r q : M} {φp : MorseChart E f p}
  {φr : MorseChart E f r} {φq : MorseChart E f q}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
include hφp hφr hφq

/-- *Comparison maps near a broken trajectory.* Let {lean}`y₀` be a point of $`W^u(p) \cap W^s(r)`,
on a trajectory from {lean}`p` to {lean}`r`, with a time {lean}`a` of linear forward flow in the
Morse chart {lean}`φr` of {lean}`r`, and {lean}`z₀` a point of $`W^u(r) \cap W^s(q)`, on a
trajectory from {lean}`r` to {lean}`q`, with a time {lean}`b` of linear backward flow in {lean}`φr`.
Let $`y_n \in W^u(p) \cap W^s(q)` tend to {lean}`y₀`, and $`T_n \to \infty` with
$`\Phi_{T_n} y_n \to z_0`. Then the comparison maps $`C_{pq}(y_n)` tend to

$`(id \times B_2) \circ C_{pr}(y_0)`,

where $`B_2 = N_q(z_0) \circ F_r(z_0)` is the second component of the comparison map $`C_{rq}(z_0)`.
-/
theorem tendsto_trajectoryComparison_of_broken (hf : IsMorse 𝓘(ℝ, E) f) {y₀ z₀ : M} {a b : ℝ}
    (hy₀ : y₀ ∈ hX.flow.unstableSet p) (hy₀r : y₀ ∈ hX.flow.stableSet r)
    (ha : a ∈ hX.linearForwardTimes φr y₀) (hz₀r : z₀ ∈ hX.flow.unstableSet r)
    (hb : b ∈ hX.linearBackwardTimes φr z₀) (hz₀ : z₀ ∈ hX.flow.stableSet q)
    {ι : Type*} {l : Filter ι} {y : ι → M} {T : ι → ℝ} (hy : Tendsto y l (𝓝 y₀))
    (hyl : ∀ᶠ n in l, y n ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX.flow (T n) (y n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX.trajectoryComparison φp φq (y n)) l
      (𝓝 (((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
          (hX.trajectoryComparison φp φr y₀))) := by
  -- The first component converges by continuity of the frame along `W^u(p)`, the second by the
  -- λ-lemma for the normal coordinates of `W^s(q)`, applied to the unstable frame of `p`.
  have h₁ : Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) f (y n)).comp (hX.unstableFrame φp (y n))) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) f y₀).comp (hX.unstableFrame φp y₀))) :=
    (hX.continuousWithinAt_mvfderiv_comp_unstableFrame hφp hf
      (hf.contMDiff.contMDiffAt.of_le (by norm_cast)) hy₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hy, hyl.mono fun _ h ↦ h.1⟩)
  have h₂ := tendsto_stableNormal_comp_of_broken hφr hφq ha hb hz₀ hy (hyl.mono fun _ h ↦ h.2)
    (tendsto_mvfderiv_toChart_comp_flow_comp_unstableFrame hφp hf hy₀
      ((hX.mem_linearForwardTimes φr).1 ha).1 hy (hyl.mono fun _ h ↦ h.1)) hT
    (eventually_forall_linearFlow_mem_target_of_broken hφr hf hy₀r ha hz₀r hb hy hz) hz
  -- Both the comparison maps and the limit are pairings of two components by
  -- `ContinuousLinearMap.prodL`.
  have hlim : ((ContinuousLinearMap.id ℝ ℝ).prodMap
        ((hX.stableNormal φq z₀).comp (hX.unstableFrame φr z₀))).comp
          (hX.trajectoryComparison φp φr y₀) =
      ContinuousLinearMap.prodL ℝ ((mvfderiv 𝓘(ℝ, E) f y₀).comp (hX.unstableFrame φp y₀),
        (hX.stableNormal φq z₀).comp ((hX.unstableFrame φr z₀).comp
          ((hX.stableNormal φr y₀).comp (hX.unstableFrame φp y₀)))) := by
    ext v : 1
    simp only [ContinuousLinearMap.prodL_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, trajectoryComparison_apply, ContinuousLinearMap.coe_prodMap',
      Prod.map_apply, ContinuousLinearMap.id_apply]
  rw [trajectoryComparison_eq_prodL, hlim]
  exact (ContinuousLinearMap.prodL ℝ).continuous.continuousAt.tendsto.comp (h₁.prodMk_nhds h₂)

end IsAdaptedPseudoGradient

end TauCeti
