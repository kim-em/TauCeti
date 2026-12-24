/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.IntegralCurve.Energy
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy identity for an adapted pseudo-gradient

Let $`X` be a pseudo-gradient field adapted to a function $`f` on a compact boundaryless manifold,
and let $`\gamma t = \varphi_t p` be an orbit of its flow converging to $`x` as $`t \to -\infty` and
to $`y` as $`t \to +\infty`. The *energy* of the orbit, the integral over the whole line of the rate
$`-df(X)(\gamma t) \ge 0` at which $`f` decreases, is finite and equals the drop $`f(x) - f(y)`.

For a gradient flow the energy is $`\int \|\nabla f(\gamma t)\|^2`. For a pseudo-gradient it is
$`\int -df(X)(\gamma t)`, which is the quantity that the flow actually controls.

## Main declarations

* {forward (full := TauCeti.IsAdaptedPseudoGradient.integrable_mvfderiv_apply_flow_of_mem_unstableSet_inter_stableSet)}`IsAdaptedPseudoGradient.integrable_mvfderiv_apply_flow_of_mem_unstableSet_inter_stableSet`
  and
  {forward (full := TauCeti.IsAdaptedPseudoGradient.integral_neg_mvfderiv_apply_flow_eq_sub_of_mem_unstableSet_inter_stableSet)}`integral_neg_mvfderiv_apply_flow_eq_sub_of_mem_unstableSet_inter_stableSet`
  (in the same namespace): along an orbit of the flow connecting $`x` to $`y`, the rate of decrease
  of $`f` is integrable and the energy is $`f(x) - f(y)`. They specialize the energy identity for
  integral curves, {name}`TauCeti.IsMIntegralCurve.integral_neg_mvfderiv_apply_eq_sub_of_tendsto`,
  to the flow.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Section 2.1.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable [CompactSpace M] [T2Space M] (hX : IsAdaptedPseudoGradient f X) {x y p : M}

/-- *The rate of decrease of {lean}`f` along a connecting orbit is integrable.* If the orbit of
{lean}`p` converges to {lean}`x` as $`t \to -\infty` and to {lean}`y` as $`t \to +\infty`, then
$`t \mapsto df(X)(\varphi_t p)` is integrable on the real line. -/
theorem integrable_mvfderiv_apply_flow_of_mem_unstableSet_inter_stableSet
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet y) :
    Integrable fun t ↦ mvfderiv 𝓘(ℝ, E) f (hX.flow t p) (X (hX.flow t p)) :=
  IsMIntegralCurve.integrable_mvfderiv_apply_of_tendsto (hX.isMIntegralCurve_flow p)
    (fun _ ↦ hX.mdifferentiable _) (fun _ ↦ hX.mvfderiv_apply_nonpos _)
    (hX.mdifferentiable.continuous.continuousAt.tendsto.comp (Flow.mem_unstableSet.1 hp.1))
    (hX.mdifferentiable.continuous.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hp.2))

/-- *The energy identity for a connecting orbit.* If the orbit of {lean}`p` converges to {lean}`x`
as $`t \to -\infty` and to {lean}`y` as $`t \to +\infty`, its energy
$`\int -df(X)(\varphi_t p) \, dt` is the drop {lean}`f x - f y`. -/
theorem integral_neg_mvfderiv_apply_flow_eq_sub_of_mem_unstableSet_inter_stableSet
    (hp : p ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet y) :
    ∫ t, -mvfderiv 𝓘(ℝ, E) f (hX.flow t p) (X (hX.flow t p)) = f x - f y :=
  IsMIntegralCurve.integral_neg_mvfderiv_apply_eq_sub_of_tendsto (hX.isMIntegralCurve_flow p)
    (fun _ ↦ hX.mdifferentiable _) (fun _ ↦ hX.mvfderiv_apply_nonpos _)
    (hX.mdifferentiable.continuous.continuousAt.tendsto.comp (Flow.mem_unstableSet.1 hp.1))
    (hX.mdifferentiable.continuous.continuousAt.tendsto.comp (Flow.mem_stableSet.1 hp.2))

end IsAdaptedPseudoGradient

end TauCeti
