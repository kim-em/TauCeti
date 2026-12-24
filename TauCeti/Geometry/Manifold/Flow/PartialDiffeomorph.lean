/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Flow.Basic
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.PartialDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Flows through partial diffeomorphisms

Let $`\Phi` be a partial diffeomorphism from a manifold $`M` to a manifold $`M'`, such as a chart,
and let it carry a vector field $`X` on $`M` to a vector field $`Y` on $`M'` on its source:
$`d\Phi_x(X(x)) = Y(\Phi(x))` for $`x \in \Phi.\operatorname{source}`. Then $`\Phi^{-1}` carries
$`Y` back to $`X` on the target
({name}`PartialDiffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`), and so it carries the pieces
of trajectories of $`Y` that stay in the target to trajectories of $`X`. Hence the flows correspond
for as long as the trajectory of $`Y` stays in the target:

$`\operatorname{flowOf}(X, t, x) = \Phi^{-1}(\operatorname{flowOf}(Y, t, \Phi(x)))` if
$`\operatorname{flowOf}(Y, s, \Phi(x)) \in \Phi.\operatorname{target}` for $`s \in [0, t]`

({forward}`PartialDiffeomorph.flowOf_eq_symm_flowOf`). In contrast with a global diffeomorphism
({name (scope := "TauCeti.Geometry.Manifold.Flow.Diffeomorph")}`Diffeomorph.apply_flowOf`), the flow
of $`X` may exist longer than the trajectory of $`Y` stays in the target, so only this direction
holds in general. Since the trajectories of points near $`x` stay in the target for the same times,
the identity holds near $`x` ({forward}`PartialDiffeomorph.eventually_flowOf_eq_symm_flowOf`), and
the time-$`t` maps have corresponding derivatives
({forward}`PartialDiffeomorph.hasMFDerivAt_flowOf`).

This is how the flow of a vector field on a manifold is computed in a chart: near a point where
the field does not vanish, a straightening chart carries it to a constant field, whose flow is
translation, and a perturbation of the field supported in the chart is computed in the model
space and carried to the manifold by {name}`PartialDiffeomorph.exists_contMDiff_mfderiv_apply_eq`.

## Main results

* {forward}`PartialDiffeomorph.flowOf_eq_symm_flowOf`: the flow of $`X` is read off the flow of $`Y`
  while the trajectory of $`Y` stays in the target.
* {forward}`PartialDiffeomorph.eventually_flowOf_eq_symm_flowOf`: the same identity holds near the
  initial point.
* {forward}`PartialDiffeomorph.hasMFDerivAt_flowOf`: the derivative of the time-$`t` map of $`X` is
  that of $`Y` conjugated by the differentials of $`\Phi`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 9.13 (naturality of flows).
-/

public section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace PartialDiffeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  (Φ : PartialDiffeomorph I I' M M' n) (hn : n ≠ 0)
  {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M'] [CompleteSpace E']

include hn

/-- *The flow read through a partial diffeomorphism.* Let {lean}`Φ` carry the $`C^1` field {lean}`X`
to the $`C^1` field {lean}`Y` on its source, and let {lean}`x ∈ Φ.source`. If the trajectory of
{lean}`Y` through {lean}`Φ x` is defined up to time {lean}`t` and stays in the target of {lean}`Φ`
for the times between $`0` and {lean}`t`, then the flow of {lean}`X` is defined at $`(t, x)` and
$`\operatorname{flowOf}(X, t, x) = \Phi^{-1}(\operatorname{flowOf}(Y, t, \Phi(x)))`. -/
theorem flowOf_eq_symm_flowOf (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target) :
    (t, x) ∈ flowDomain X ∧ flowOf X t x = Φ.symm (flowOf Y t (Φ x)) := by
  -- The times at which the trajectory of `Y` is defined and in the target form an open set
  -- containing the compact interval between `0` and `t`, so they contain an open interval
  -- around it.
  set S := {s : ℝ | (s, Φ x) ∈ flowDomain Y ∧ flowOf Y s (Φ x) ∈ Φ.target}
  have hS : IsOpen S := (isOpen_setOf_mem_flowDomain_and_flowOf_mem hY Φ.open_target).preimage
    (continuous_id.prodMk continuous_const)
  have hIcc : uIcc 0 t ⊆ S := fun s hs ↦ ⟨uIcc_subset_setOf_mem_flowDomain ht hs, htarget s hs⟩
  obtain ⟨l, r, hlr, hsub⟩ := hS.exists_Ioo_subset_of_uIcc_subset hIcc
  have h0 : (0 : ℝ) ∈ Ioo l r := hlr left_mem_uIcc
  have ht' : t ∈ Ioo l r := hlr right_mem_uIcc
  -- On that interval, `Φ⁻¹` carries the trajectory of `Y` to an integral curve of `X` through `x`.
  have hγ : IsMIntegralCurveOn (Φ.symm ∘ fun s ↦ flowOf Y s (Φ x)) X (Ioo l r) :=
    ((isMIntegralCurveOn_flowOf hY (Φ x)).mono fun s hs ↦ (hsub hs).1).map_of_mfderiv_eq
      (fun s hs ↦ Φ.symm.mdifferentiableAt hn (hsub hs).2)
      (fun s hs ↦ Φ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY (hsub hs).2)
  have hγ0 : (Φ.symm ∘ fun s ↦ flowOf Y s (Φ x)) 0 = x := by
    simp only [comp_apply, flowOf_zero]
    exact Φ.left_inv hx
  refine ⟨mem_flowDomain.mpr (hγ.subset_maximalIntegralCurveInterval h0 hγ0 ht'), ?_⟩
  rw [flowOf_apply]
  exact hγ.eqOn_maximalIntegralCurve hX h0 hγ0 ht'

/-- *The flow read through a partial diffeomorphism, near the initial point.* Under the hypotheses
of {name}`PartialDiffeomorph.flowOf_eq_symm_flowOf` at {lean}`x`, the identity
$`\operatorname{flowOf}(X, t, z) = \Phi^{-1}(\operatorname{flowOf}(Y, t, \Phi(z)))` holds for every
$`z` near {lean}`x`, with the flow of {lean}`X` defined at $`(t, z)`. -/
theorem eventually_flowOf_eq_symm_flowOf
    (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target) :
    ∀ᶠ z in 𝓝 x, (t, z) ∈ flowDomain X ∧ flowOf X t z = Φ.symm (flowOf Y t (Φ z)) := by
  -- By the tube lemma, the trajectories of the points near `Φ x` stay in the target for the
  -- times between `0` and `t`.
  filter_upwards [(Φ.toOpenPartialHomeomorph.continuousAt hx).eventually
    (eventually_mem_flowDomain_and_mapsTo_flowOf hY Φ.open_target ht htarget),
    Φ.open_source.mem_nhds hx] with z hz hzs
  exact Φ.flowOf_eq_symm_flowOf hn hX hY hXY hzs hz.1 hz.2

/-- *The derivative of the flow read through a partial diffeomorphism.* Under the hypotheses of
{name}`PartialDiffeomorph.flowOf_eq_symm_flowOf` at {lean}`x`, if the time-{lean}`t` map of
{lean}`Y` has derivative {lean}`L` at {lean}`Φ x`, then the time-{lean}`t` map of {lean}`X` has
derivative $`d\Phi^{-1} \circ L \circ d\Phi_x` at {lean}`x`. -/
theorem hasMFDerivAt_flowOf (hX : CMDiff 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x ∈ Φ.source, mfderiv I I' Φ x (X x) = Y (Φ x)) {t : ℝ} {x : M}
    (hx : x ∈ Φ.source) (ht : (t, Φ x) ∈ flowDomain Y)
    (htarget : ∀ s ∈ uIcc 0 t, flowOf Y s (Φ x) ∈ Φ.target)
    {L : TangentSpace I' (Φ x) →L[ℝ] TangentSpace I' (flowOf Y t (Φ x))}
    (hL : HasMFDerivAt I' I' (flowOf Y t) (Φ x) L) :
    HasMFDerivAt I I (flowOf X t) x
      ((mfderiv I' I Φ.symm (flowOf Y t (Φ x))).comp (L.comp (mfderiv I I' Φ x))) :=
  ((Φ.symm.mdifferentiableAt hn (htarget t right_mem_uIcc)).hasMFDerivAt.comp x
    (hL.comp x (Φ.mdifferentiableAt hn hx).hasMFDerivAt)).congr_of_eventuallyEq
    ((Φ.eventually_flowOf_eq_symm_flowOf hn hX hY hXY hx ht htarget).mono fun _ hz ↦ hz.2)

end PartialDiffeomorph
