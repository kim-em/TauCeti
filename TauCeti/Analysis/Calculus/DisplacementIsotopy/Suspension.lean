/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import TauCeti.Analysis.Calculus.DisplacementIsotopy
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import scripts.DocRoles

set_option doc.verso true

/-!
# Steering a flow across a slab by a displacement isotopy

Let $`h : E \to E` be a map of a real Banach space whose displacement $`h - \operatorname{id}` is
$`c`-Lipschitz with $`c < 1`, and $`\rho` a function of a real parameter with $`|\rho| \le 1`. The
displacement isotopy $`h_{\tau} z = z + \rho(\tau) \cdot (h z - z)` is the flow of its generator
$`Z_{\tau} = \rho'(\tau) \cdot (h - id) \circ h_{\tau}^{-1}`
({name}`TauCeti.displacementIsotopyGenerator`). Adding the time as a coordinate turns this
time-dependent field into the autonomous field

$`Y' (\tau, y) = (1, Z_{\tau} y)` ({name}`TauCeti.timeDependentSuspension`)

on $`\mathbb{R} \times E`. In a flow box $`\mathbb{R} \times E` of a field $`Y` whose first
coordinate $`\tau` is a time function, $`d\tau(Y) = 1`, the straightened field is the constant field
$`(1, 0)`, whose integral curves cross a slab $`\tau_0 \le \tau \le \tau_1` without moving in $`E`.
The steered field $`Y'` keeps $`d\tau(Y') = 1`, but its integral curves cross the slab along the
tracks of the isotopy: they are the curves $`t \mapsto (t, h_t w)`
({forward}`TauCeti.isIntegralCurve_timeDependentSuspension_displacementIsotopyGenerator`), and there
are no others ({forward}`IsIntegralCurveOn.eqOn_displacementIsotopy`). For a cutoff $`\rho` with
$`\rho \tau_0 = 0` and $`\rho \tau_1 = 1`, the integral curve entering the slab at $`(\tau_0, y)`
therefore leaves it at $`(\tau_1, h y)`
({forward}`IsIntegralCurveOn.apply_add_sub_eq_of_displacementIsotopyGenerator`): the transit map of
$`Y'` across the slab is $`h`.

This is how a prescribed endpoint map close to the identity, such as a small ambient diffeomorphism
moving the trace of an unstable manifold on a level into a transverse position, is realized by
modifying a vector field inside a slab of regular levels while keeping it normalized against the
level function. The modification is as small and as regular as the generator: $`Y'` is $`(1, 0)`
outside the open slab when $`\rho` is constant outside it
({name}`TauCeti.displacementIsotopyGenerator_of_notMem_Ioo`), it is $`(1, 0)` at the points fixed by
$`h` ({name}`TauCeti.displacementIsotopyGenerator_apply_of_apply_eq`), and the size, Lipschitz and
$`C^n` bounds of the generator apply to it.

## Main results

* {forward}`TauCeti.isIntegralCurve_timeDependentSuspension_displacementIsotopyGenerator`: the
  tracks $`t \mapsto (t, h_t w)` of the isotopy are integral curves of the steered field.
* {forward}`IsIntegralCurveOn.eqOn_displacementIsotopy`: every integral curve of the steered field
  is such a track.
* {forward}`IsIntegralCurveOn.apply_add_sub_eq_of_displacementIsotopyGenerator`: the transit map of
  the steered field across the slab is $`h`.
-/

public section

open Set Function TauCeti
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {h : E → E} {ρ : ℝ → ℝ} {c : ℝ≥0}

/-- *The tracks of the displacement isotopy are integral curves of the steered field*: the curve
$`t \mapsto (t, h_t w)` has velocity $`(1, Z_t(h_t w))`. -/
theorem TauCeti.isIntegralCurve_timeDependentSuspension_displacementIsotopyGenerator
    (hu : LipschitzWith c fun z ↦ h z - z) (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1)
    (hρd : Differentiable ℝ ρ) (w : E) :
    IsIntegralCurve (fun t ↦ (t, displacementIsotopy h ρ t w))
      (fun _ ↦ timeDependentSuspension (displacementIsotopyGenerator hu hc hρ)) := fun t ↦ by
  simpa using
    (hasDerivAt_id' t).prodMk (hasDerivAt_displacementIsotopy_generator hu hc hρ (hρd t) w)

namespace IsIntegralCurveOn

variable {hu : LipschitzWith c fun z ↦ h z - z} {hc : c < 1} {hρ : ∀ τ, |ρ τ| ≤ 1}

/-- *Every integral curve of the steered field is a track of the displacement isotopy*: for a $`C^1`
function {lean}`ρ`, an integral curve {lean}`γ` on $`[a, b]` of $`(\tau, y) \mapsto (1, Z_{\tau} y)`
that starts at $`\gamma a = (\tau, h_{\tau} w)` is
$`\gamma t = (\tau + (t - a), h_{\tau + (t - a)} w)`. -/
theorem eqOn_displacementIsotopy (hρc : ContDiff ℝ 1 ρ) {γ : ℝ → ℝ × E} {a b τ : ℝ} {w : E}
    (hγ : IsIntegralCurveOn γ
      (fun _ ↦ timeDependentSuspension (displacementIsotopyGenerator hu hc hρ)) (Icc a b))
    (ha : γ a = (τ, displacementIsotopy h ρ τ w)) :
    EqOn γ (fun t ↦ (τ + (t - a), displacementIsotopy h ρ (τ + (t - a)) w)) (Icc a b) := by
  have hγ' : ∀ t ∈ Ico a b, HasDerivWithinAt γ
      (1, displacementIsotopyGenerator hu hc hρ (γ t).1 (γ t).2) (Ici t) t := fun t ht ↦ by
    rw [← timeDependentSuspension_apply]
    exact (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  -- The time coordinate of `γ` has velocity `1`, so it is `τ + (t - a)`.
  have hfst : EqOn (fun t ↦ (γ t).1) (fun t ↦ τ + (t - a)) (Icc a b) := by
    refine fun t ht ↦ eq_of_has_deriv_right_eq (f := fun t ↦ (γ t).1)
      (g := fun t ↦ τ + (t - a)) (f' := fun _ ↦ (1 : ℝ)) (fun s hs ↦ ?_) (fun s _ ↦ ?_)
      hγ.continuousOn.fst (by fun_prop) (by simp [ha]) t ht
    · simpa [Function.comp_def] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := γ s)).comp_hasDerivWithinAt s (hγ' s hs)
    · simpa using ((hasDerivAt_id' s).sub_const a).const_add τ |>.hasDerivWithinAt
  -- The space coordinate then solves `z' = Z_{τ + (t - a)} z`, whose solutions are unique since
  -- the generators are uniformly Lipschitz over the compact time interval.
  have hρd : Differentiable ℝ ρ := hρc.differentiable one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := τ) (b := τ + (b - a))).exists_bound_of_continuousOn
    (hρc.continuous_deriv le_rfl).continuousOn
  set v : ℝ → E → E := fun t ↦ displacementIsotopyGenerator hu hc hρ (τ + (t - a))
  have hv : ∀ t ∈ Ico a b, LipschitzOnWith (M.toNNReal * c * (1 - c)⁻¹) (v t) univ := by
    intro t ht
    refine ((lipschitzWith_displacementIsotopyGenerator hu hc hρ _).weaken ?_).lipschitzOnWith
    gcongr
    have := Real.toNNReal_le_toNNReal (hM (τ + (t - a)) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rwa [← coe_nnNorm, Real.toNNReal_coe] at this
  have hg : ∀ t, HasDerivAt (fun t ↦ displacementIsotopy h ρ (τ + (t - a)) w)
      (v t (displacementIsotopy h ρ (τ + (t - a)) w)) t := fun t ↦ by
    simpa [v, Function.comp_def] using
      (hasDerivAt_displacementIsotopy_generator hu hc hρ (hρd _) w).scomp t
        (((hasDerivAt_id' t).sub_const a).const_add τ)
  have hsnd : EqOn (fun t ↦ (γ t).2) (fun t ↦ displacementIsotopy h ρ (τ + (t - a)) w)
      (Icc a b) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ ↦ univ) hv
      hγ.continuousOn.snd (fun t ht ↦ ?_) (fun _ _ ↦ mem_univ _) ?_
      (fun t _ ↦ ?_) (fun _ _ ↦ mem_univ _) (by simp [ha])
    · have := (hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t (hγ' t ht)
      simpa [v, Function.comp_def, ← hfst (Ico_subset_Icc_self ht)] using this
    · exact fun t _ ↦ (hg t).continuousAt.continuousWithinAt
    · exact (hg t).hasDerivWithinAt
  exact fun t ht ↦ Prod.ext (hfst ht) (hsnd ht)

/-- *The transit map of the steered field across the slab is {lean}`h`*: for a $`C^1` cutoff
{lean}`ρ` with {lean}`ρ τ₀ = 0` and {lean}`ρ τ₁ = 1`, $`\tau_0 \le \tau_1`, an integral curve of
$`(\tau, y) \mapsto (1, Z_{\tau} y)` that is at $`(\tau_0, y)` at time {lean}`a` is at
{lean}`(τ₁, h y)` at time $`a + (\tau_1 - \tau_0)`. -/
theorem apply_add_sub_eq_of_displacementIsotopyGenerator (hρc : ContDiff ℝ 1 ρ) {τ₀ τ₁ : ℝ}
    (hρ₀ : ρ τ₀ = 0) (hρ₁ : ρ τ₁ = 1) (hτ : τ₀ ≤ τ₁) {γ : ℝ → ℝ × E} {a : ℝ} {y : E}
    (hγ : IsIntegralCurveOn γ
      (fun _ ↦ timeDependentSuspension (displacementIsotopyGenerator hu hc hρ))
      (Icc a (a + (τ₁ - τ₀))))
    (ha : γ a = (τ₀, y)) :
    γ (a + (τ₁ - τ₀)) = (τ₁, h y) := by
  have ha' : γ a = (τ₀, displacementIsotopy h ρ τ₀ y) := by
    rw [ha, displacementIsotopy_of_eq_zero hρ₀, id]
  have hτ' : τ₀ + (a + (τ₁ - τ₀) - a) = τ₁ := by ring
  rw [hγ.eqOn_displacementIsotopy hρc ha' (right_mem_Icc.2 (by linarith))]
  simp only [hτ', displacementIsotopy_of_eq_one hρ₁]

end IsIntegralCurveOn
