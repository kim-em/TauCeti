/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ExitTime.Level
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
import scripts.DocRoles

set_option doc.verso true

/-!
# Stopped pseudo-gradient trajectories in a band between regular levels

Let $`f` be a Morse function on a compact boundaryless manifold $`M` and $`X` a pseudo-gradient
field adapted to $`f`, and let $`a` and $`b` be regular values of $`f`. The band $`W = f^{-1}[a, b]`
is a cobordism from its lower level $`W_0 = f^{-1}(a)` to its upper level $`W_1 = f^{-1}(b)`, and
the flow of $`X`, along which $`f` decreases, enters $`W` through $`W_1` and leaves it through
$`W_0`. It does not preserve $`W`, so the relative Morse theory of $`(W, W_0)` uses the trajectories
of $`X` _stopped_ at their first exit through $`W_0`: the flow {name}`Flow.stopAtExit` stopped at
the exit time {name}`Flow.exitTime` from $`W`. This file specializes the exit times from a band of a
function decreasing along a flow ({module}`TauCeti.Dynamics.Flow.ExitTime.Level`) to the flow of
$`X`.

* Along the orbit of a regular point, $`f` strictly decreases, so the orbits through a regular level
  strictly decrease below it
  ({name}`TauCeti.IsAdaptedPseudoGradient.apply_flow_lt_of_isRegularValue`). These are the
  hypotheses of the band results for the flow of $`X`.
* *Exits are through $`W_0`.* A point of $`W` leaves it at once exactly when it lies on $`W_0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_zero_iff`). The exit time is
  the time at which the orbit reaches $`W_0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_ofReal_iff`), so at a finite
  exit time the orbit of a point of $`W` is on $`W_0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.apply_flow_exitTime_preimage_Icc`).
* *The orbits that never exit.* A point of $`W` never leaves it exactly when it lies on the stable
  manifold of a critical point $`p` of $`f` with $`a < f(p)`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_top_iff`); then $`f p \le b`
  as well, so $`p` is a critical point inside $`W`.
* *The stopped flow.* The exit time is continuous on $`W`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.continuousOn_exitTime_preimage_Icc`), so the stopped
  flow is a continuous self-map of $`W`, homotopic to the identity relative to $`W_0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.homotopicRel_stopAtExitMap_preimage_Icc`), which
  carries every point leaving $`W` by time $`t` to $`W_0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.mapsTo_stopAtExit_preimage_Icc`).

Here the band lies in a compact boundaryless manifold, on which the flow of $`X` is defined for all
times. The results of {module}`TauCeti.Dynamics.Flow.ExitTime.Level` apply to any flow along which a
continuous function is antitone and strictly decreases through the lower level of the band; the
continuity of the exit time and the homotopy also need strict decrease through the upper level.

## Main results

* {forward}`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_zero_iff`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_ofReal_iff`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.apply_flow_exitTime_preimage_Icc`: exits are through the
  lower level, at the time of arrival there.
* {forward}`TauCeti.IsAdaptedPseudoGradient.exitTime_preimage_Icc_eq_top_iff`: the points never
  leaving the band are those on the stable manifolds of the critical points in the band.
* {forward}`TauCeti.IsAdaptedPseudoGradient.continuousOn_exitTime_preimage_Icc`: the exit time is
  continuous on the band.
* {forward}`TauCeti.IsAdaptedPseudoGradient.homotopicRel_stopAtExitMap_preimage_Icc`,
  {forward}`TauCeti.IsAdaptedPseudoGradient.mapsTo_stopAtExit_preimage_Icc`: the stopped flow is
  homotopic to the identity of the band relative to the lower level, and ends on it.

## References

* J. Milnor, _Lectures on the h-cobordism theorem_, Princeton University Press, 1965, §3
  (gradient-like vector fields on a cobordism).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Section 2.1 (the flow of an adapted pseudo-gradient).
-/

public section

open Filter Set
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {a b : ℝ} {x : M}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)
include hX

/-- *Exits are through the lower level.* If {lean}`a` is a regular value of {lean}`f`, a point of
the band $`f^{-1}[a, b]` leaves the band at once under the flow of {lean}`X` exactly when it lies on
the lower level $`f^{-1}(a)`. -/
theorem exitTime_preimage_Icc_eq_zero_iff (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) : hX.flow.exitTime (f ⁻¹' Icc a b) x = 0 ↔ f x = a :=
  Flow.exitTime_preimage_Icc_eq_zero_iff hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) hx

/-- *The exit time is the time of arrival at the lower level.* If {lean}`a` is a regular value of
{lean}`f`, the exit time of a point of the band $`f^{-1}[a, b]` from the band under the flow of
{lean}`X` is $`t \ge 0` exactly when its orbit is on the lower level $`f^{-1}(a)` at time {lean}`t`.
-/
theorem exitTime_preimage_Icc_eq_ofReal_iff (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    hX.flow.exitTime (f ⁻¹' Icc a b) x = ENNReal.ofReal t ↔ f (hX.flow t x) = a :=
  Flow.exitTime_preimage_Icc_eq_ofReal_iff hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) hx ht

/-- *The exit is on the lower level.* If {lean}`a` is a regular value of {lean}`f`, a point of the
band $`f^{-1}[a, b]` leaving the band under the flow of {lean}`X` does so on the lower level
$`f^{-1}(a)`. -/
theorem apply_flow_exitTime_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) (h : hX.flow.exitTime (f ⁻¹' Icc a b) x ≠ ⊤) :
    f (hX.flow (hX.flow.exitTime (f ⁻¹' Icc a b) x).toReal x) = a :=
  Flow.apply_exitTime_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) hx h

/-- *The orbits that never leave the band.* If {lean}`a` is a regular value of {lean}`f`, a point of
the band $`f^{-1}[a, b]` never leaves the band under the flow of {lean}`X` exactly when it lies on
the stable manifold of a critical point $`p` of {lean}`f` above the lower level, $`a < f(p)`. -/
theorem exitTime_preimage_Icc_eq_top_iff (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hx : x ∈ f ⁻¹' Icc a b) :
    hX.flow.exitTime (f ⁻¹' Icc a b) x = ⊤ ↔
      ∃ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 ∧ a < f p ∧ x ∈ hX.flow.stableSet p := by
  have hf := hX.mdifferentiable.continuous
  rw [Flow.exitTime_preimage_Icc_eq_top_iff (hX.antitone_flow x) hx]
  refine ⟨fun h ↦ ?_, fun ⟨p, _, hp, hxp⟩ t _ ↦
    hp.le.trans <| (hX.antitone_flow x).le_of_tendsto
      ((hf.tendsto p).comp (Flow.mem_stableSet.1 hxp)) t⟩
  -- the orbit converges to a critical point, at which `f` is at least `a`, hence above `a`
  obtain ⟨p, hp, hlim⟩ := hX.exists_tendsto_atTop x
  have hle : a ≤ f p :=
    ge_of_tendsto ((hf.tendsto p).comp hlim) ((eventually_ge_atTop 0).mono h)
  -- a critical point does not lie on the regular level `f⁻¹(a)`
  exact ⟨p, hp, lt_of_le_of_ne hle fun hpa ↦ ha.mfderiv_ne_zero hpa.symm hp,
    Flow.mem_stableSet.2 hlim⟩

/-- *Continuity of the exit time.* If {lean}`a` and {lean}`b` are regular values of {lean}`f`, the
exit time from the band $`f^{-1}[a, b]` under the flow of {lean}`X` is continuous on the band as a
map to $`[0, \infty]`. -/
theorem continuousOn_exitTime_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) :
    ContinuousOn (hX.flow.exitTime (f ⁻¹' Icc a b)) (f ⁻¹' Icc a b) :=
  Flow.continuousOn_exitTime_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha)
    (hX.apply_flow_lt_of_isRegularValue hb)

/-- *The stopped flow is a deformation of the band relative to its lower level.* If {lean}`a` and
{lean}`b` are regular values of {lean}`f`, the flow of {lean}`X` stopped at the exit from the band
$`f^{-1}[a, b]` is homotopic to the identity of the band relative to the lower level $`f^{-1}(a)`.
-/
theorem homotopicRel_stopAtExitMap_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) (t : ℝ≥0) :
    (ContinuousMap.id (f ⁻¹' Icc a b)).HomotopicRel
      (hX.flow.stopAtExitMap (isClosed_Icc.preimage hX.mdifferentiable.continuous)
        (hX.continuousOn_exitTime_preimage_Icc ha hb) t)
      {x | f x = a} :=
  Flow.homotopicRel_stopAtExitMap_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha)
    (hX.apply_flow_lt_of_isRegularValue hb) t

/-- *The stopped flow ends on the lower level.* If {lean}`a` is a regular value of {lean}`f`, at
time {lean}`t` the flow of {lean}`X` stopped at the exit from the band $`f^{-1}[a, b]` sends the
points of the band leaving it by time {lean}`t` to the lower level $`f^{-1}(a)`. -/
theorem mapsTo_stopAtExit_preimage_Icc (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (t : ℝ≥0) :
    MapsTo (hX.flow.stopAtExit (f ⁻¹' Icc a b) t)
      {x ∈ f ⁻¹' Icc a b | hX.flow.exitTime (f ⁻¹' Icc a b) x ≤ t} (f ⁻¹' {a}) :=
  Flow.mapsTo_stopAtExit_preimage_Icc hX.mdifferentiable.continuous hX.antitone_flow
    (hX.apply_flow_lt_of_isRegularValue ha) t

end IsAdaptedPseudoGradient

end TauCeti
