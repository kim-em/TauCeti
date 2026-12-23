/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.LogDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetries of logarithmic derivatives under affine reflection and conjugation

This file records the elementary behavior of
$`\operatorname{logDeriv}(f) = \operatorname{deriv}(f) / f` under reflection $`w \mapsto a - w`
({forward}`TauCeti.logDeriv_comp_const_sub`), conjugation
$`\operatorname{conj} \circ f \circ \operatorname{conj}` ({forward}`TauCeti.logDeriv_conj_conj`),
and the combined affine-conjugation reflection
$`f(a - \operatorname{conj}(w)) = u \cdot \operatorname{conj}(f(w))`
({forward}`TauCeti.logDeriv_sub_conj_nhds_of_ne_zero`, {forward}`TauCeti.logDeriv_sub_conj_nhds`,
{forward}`TauCeti.logDeriv_sub_conj`). None of these identities require differentiability of $`f`
(where $`f` is not differentiable, both {name}`deriv` and {name}`logDeriv` vanish under Lean's
totalized convention).

## Main results

* {forward}`TauCeti.logDeriv_comp_const_sub`:
  $`\operatorname{logDeriv}(w \mapsto f(a - w), x) = -\operatorname{logDeriv}(f, a - x)`.
* {forward}`TauCeti.logDeriv_conj_conj`:
  $`\operatorname{logDeriv}(\operatorname{conj} \circ f \circ \operatorname{conj}, z) = \operatorname{conj}(\operatorname{logDeriv}(f, \operatorname{conj}(z)))`.
* {forward}`TauCeti.logDeriv_sub_conj_nhds_of_ne_zero`, {forward}`TauCeti.logDeriv_sub_conj_nhds`,
  {forward}`TauCeti.logDeriv_sub_conj`: local germ and whole-space reflection identities
  $`\operatorname{logDeriv}(f, a - \operatorname{conj}(z)) = -\operatorname{conj}(\operatorname{logDeriv}(f, z))`.
-/

public section

open ComplexConjugate Filter Topology

namespace TauCeti

/-- Reflection $`w \mapsto a - w` negates the logarithmic derivative, with no differentiability
assumption on {lean}`f`. -/
@[simp]
theorem logDeriv_comp_const_sub {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] (f : 𝕜 → 𝕜') (a x : 𝕜) :
    logDeriv (fun w ↦ f (a - w)) x = -logDeriv f (a - x) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_sub, neg_div]

/-- The logarithmic derivative of {lean}`conj ∘ f ∘ conj` at {lean}`z` is
{lean}`conj (logDeriv f (conj z))` (matching Mathlib's {name}`deriv_conj_conj`), with no
differentiability assumption on {lean}`f`. -/
@[simp]
theorem logDeriv_conj_conj {𝕜 : Type*} [NontriviallyNormedField 𝕜] [StarRing 𝕜]
    [NormedStarGroup 𝕜] (f : 𝕜 → 𝕜) (z : 𝕜) :
    logDeriv (conj ∘ f ∘ conj) z = conj (logDeriv f (conj z)) := by
  rw [logDeriv_apply, logDeriv_apply, deriv_conj_conj]
  simp

/-- *Local logarithmic-derivative symmetry under {lean}`fun w ↦ a - conj w`, for a nonzero
multiplier.* If {lean}`(fun w ↦ f (a - conj w)) =ᶠ[𝓝 z] fun w ↦ u * conj (f w)` and $`u \ne 0`, then
{lean}`logDeriv f (a - conj z) = -conj (logDeriv f z)`, with no differentiability assumption on
{lean}`f`. -/
theorem logDeriv_sub_conj_nhds_of_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [StarRing 𝕜] [NormedStarGroup 𝕜] {f : 𝕜 → 𝕜} {a u z : 𝕜}
    (hfe : (fun w : 𝕜 ↦ f (a - conj w)) =ᶠ[𝓝 z] fun w : 𝕜 ↦ u * conj (f w)) (hu : u ≠ 0) :
    logDeriv f (a - conj z) = -conj (logDeriv f z) := by
  have hconj : Tendsto (fun w : 𝕜 ↦ conj w) (𝓝 (conj z)) (𝓝 z) := by
    simpa [starRingEnd_apply] using (continuous_star (R := 𝕜)).tendsto (conj z)
  have hEq : (fun w : 𝕜 ↦ f (a - w)) =ᶠ[𝓝 (conj z)] fun w : 𝕜 ↦ u * (conj ∘ f ∘ conj) w := by
    filter_upwards [hconj.eventually hfe] with w hw
    simpa [Function.comp_def] using hw
  have hcongr : logDeriv (fun w : 𝕜 ↦ f (a - w)) (conj z) =
      logDeriv (fun w : 𝕜 ↦ u * (conj ∘ f ∘ conj) w) (conj z) := by
    rw [logDeriv_apply, logDeriv_apply, hEq.deriv_eq, hEq.eq_of_nhds]
  rw [logDeriv_comp_const_sub, logDeriv_const_mul _ _ hu, logDeriv_conj_conj,
    starRingEnd_self_apply] at hcongr
  exact neg_eq_iff_eq_neg.mp hcongr

/-- *Local logarithmic-derivative symmetry under {lean}`fun w ↦ a - conj w`.* If
{lean}`(fun w ↦ f (a - conj w)) =ᶠ[𝓝 z] fun w ↦ u * conj (f w)` and the same germ identity holds at
{lean}`conj (a - z)`, then {lean}`logDeriv f (a - conj z) = -conj (logDeriv f z)` (including the
degenerate case $`u = 0`). -/
theorem logDeriv_sub_conj_nhds {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [StarRing 𝕜] [NormedStarGroup 𝕜] {f : 𝕜 → 𝕜} {a u z : 𝕜}
    (hfe : (fun w : 𝕜 ↦ f (a - conj w)) =ᶠ[𝓝 z] fun w : 𝕜 ↦ u * conj (f w))
    (hfe' : (fun w : 𝕜 ↦ f (a - conj w)) =ᶠ[𝓝 (conj (a - z))] fun w : 𝕜 ↦ u * conj (f w)) :
    logDeriv f (a - conj z) = -conj (logDeriv f z) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h1 : f (a - conj z) = 0 := by simpa using hfe.eq_of_nhds
    have h2 : f z = 0 := by simpa [sub_sub_cancel] using hfe'.eq_of_nhds
    simp [logDeriv_apply, h1, h2]
  · exact logDeriv_sub_conj_nhds_of_ne_zero hfe hu

/-- Under a global functional-conjugation symmetry {lean}`f (a - z) = u * conj (f (conj z))`, the
logarithmic derivative satisfies {lean}`logDeriv f (a - conj z) = -conj (logDeriv f z)`. -/
theorem logDeriv_sub_conj {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [StarRing 𝕜] [NormedStarGroup 𝕜] {f : 𝕜 → 𝕜} {a u : 𝕜}
    (hfe : ∀ z : 𝕜, f (a - z) = u * conj (f (conj z))) (z : 𝕜) :
    logDeriv f (a - conj z) = -conj (logDeriv f z) :=
  logDeriv_sub_conj_nhds
    (Eventually.of_forall fun w ↦ by simpa using hfe (conj w))
    (Eventually.of_forall fun w ↦ by simpa using hfe (conj w))

end TauCeti
