/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.Deriv.Comp
import TauCeti.Analysis.Calculus.DSlope.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrating $`(z - c)^{-1} \cdot g z` through a primitive of $`\operatorname{dslope}(g, c)`

Let $`g : \mathbb{k} \to E` be continuous on a set $`U`, for $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}` and $`E` a complete normed $`\mathbb{k}`-space. Off $`c`, the integrand
$`(z - c)^{-1} \cdot g z` splits as $`\operatorname{dslope}(g, c, z) + (z - c)^{-1} \cdot g(c)`
({name}`TauCeti.sub_inv_smul_eq_dslope_add_sub_inv_smul`), where off $`c` the divided difference
$`\operatorname{dslope}(g, c, z)` is the difference quotient $`(z - c)^{-1} \cdot (g z - g c)`,
continuous on $`U \setminus \{c\}`. So along a path $`\gamma` in $`U` avoiding $`c`, a primitive
$`H` of $`\operatorname{dslope}(g, c)` on $`U` evaluates the first part as an endpoint difference,
and the integral of $`(z - c)^{-1} \cdot g z` reduces to the integral of $`dz / (z - c)` times
$`g(c)`. The path never meets $`c`, so the value
$`\operatorname{dslope}(g, c, c) = \operatorname{deriv}(g, c)` plays no role. When $`g` is
holomorphic on an open star-convex set containing $`c`, the singularity of
$`\operatorname{dslope}(g, c)` at $`c` is removable, so a primitive exists (Mathlib's
{name (scope := "Mathlib.Analysis.Complex.RemovableSingularity")}`Complex.differentiableOn_dslope`).

For $`R \ne 0`, along an arc of {forward_lean}`circleMap c R` the integral of $`dz / (z - c)` is
elementary, the integrand being constantly $`i`, so the integral of $`(z - c)^{-1} \cdot g z` over
the arc on $`[a, b]` is
$`H(\operatorname{circleMap}(c, R, b)) - H(\operatorname{circleMap}(c, R, a)) + ((b - a)(i)) \cdot g(c)`.

## Main results

* {forward}`TauCeti.Contour.integral_smul_sub_inv_smul_eq_of_hasDerivWithinAt_dslope`: along a path
  $`\gamma` in $`U` avoiding $`c`, differentiable off a countable set with integrable velocity, the
  integral of $`(z - c)^{-1} \cdot g z` is
  $`H(\gamma(b)) - H(\gamma(a)) + \left(\int dz / (z - c)\right) \cdot g(c)`.
* {forward}`TauCeti.Contour.integral_circleMap_smul_sub_inv_smul_eq_of_hasDerivWithinAt_dslope`: its
  specialization to an arc of {forward_lean}`circleMap c R` with $`R \ne 0`.
-/

public section

open Complex MeasureTheory Set
open scoped Interval

namespace TauCeti.Contour

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {a b : ℝ}

/-- *The integral of $`(z - c)^{-1} \cdot g z` through a primitive of {lean}`dslope g c`.* Let
{lean}`g` be continuous on a set {lean}`U` and {lean}`H` a primitive of {lean}`dslope g c` within
{lean}`U`. Along a path {lean}`γ` in {lean}`U` avoiding {lean}`c`, continuous on $`[a, b]`, with
derivative {lean}`γ'` off a countable set and {lean}`γ'` interval integrable, the integral of
$`(z - c)^{-1} \cdot g z` is the endpoint difference of {lean}`H` plus the integral of
$`dz / (z - c)` times {lean}`g c`. -/
theorem integral_smul_sub_inv_smul_eq_of_hasDerivWithinAt_dslope {𝕜 : Type*} [RCLike 𝕜]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] {U : Set 𝕜} {g H : 𝕜 → E} {c : 𝕜}
    {γ γ' : ℝ → 𝕜} {P : Set ℝ}
    (hP : P.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hγd : ∀ s ∈ Ioo (min a b) (max a b) \ P, HasDerivAt γ (γ' s) s)
    (hγ' : IntervalIntegrable γ' volume a b) (hg : ContinuousOn g U)
    (hH : ∀ z ∈ U, HasDerivWithinAt H (dslope g c z) U z)
    (hγU : ∀ s ∈ [[a, b]], γ s ∈ U) (hγc : ∀ s ∈ [[a, b]], γ s ≠ c) :
    ∫ s in a..b, γ' s • (γ s - c)⁻¹ • g (γ s) =
      H (γ b) - H (γ a) + (∫ s in a..b, γ' s / (γ s - c)) • g c := by
  have hinv : ContinuousOn (fun s ↦ (γ s - c)⁻¹) [[a, b]] :=
    (hγ.sub continuousOn_const).inv₀ fun s hs ↦ sub_ne_zero.2 (hγc s hs)
  -- Off `c`, `dslope g c` is continuous wherever `g` is.
  have hd : ContinuousOn (fun s ↦ dslope g c (γ s)) [[a, b]] :=
    ContinuousOn.comp (t := U \ {c})
      (fun z hz ↦ (continuousWithinAt_dslope_of_ne hz.2).2 ((hg z hz.1).mono sdiff_subset)) hγ
      fun s hs ↦ ⟨hγU s hs, hγc s hs⟩
  have hsplit : EqOn (fun s ↦ γ' s • (γ s - c)⁻¹ • g (γ s))
      (fun s ↦ γ' s • dslope g c (γ s) + (γ' s / (γ s - c)) • g c) [[a, b]] := fun s hs ↦ by
    simp only [sub_inv_smul_eq_dslope_add_sub_inv_smul g (hγc s hs), smul_add, div_eq_mul_inv,
      mul_smul]
  have hi : IntervalIntegrable (fun s ↦ γ' s • dslope g c (γ s)) volume a b :=
    hγ'.smul_continuousOn hd
  have hq : IntervalIntegrable (fun s ↦ γ' s / (γ s - c)) volume a b := by
    simpa only [div_eq_mul_inv] using hγ'.mul_continuousOn hinv
  -- The FTC for `H ∘ γ`, whose derivative off `P` is the `dslope` part of the integrand.
  have hFTC : ∫ s in a..b, γ' s • dslope g c (γ s) = H (γ b) - H (γ a) :=
    integral_eq_of_hasDerivAt_off_countable (H ∘ γ) _ hP
      (ContinuousOn.comp (fun z hz ↦ (hH z hz).continuousWithinAt) hγ hγU)
      (fun s hs ↦ ((hH _ (hγU s (Ioo_subset_Icc_self hs.1))).scomp s
        (hγd s hs).hasDerivWithinAt hγU).hasDerivAt (Icc_mem_nhds hs.1.1 hs.1.2)) hi
  rw [intervalIntegral.integral_congr hsplit,
    intervalIntegral.integral_add hi (hq.smul_continuousOn continuousOn_const),
    intervalIntegral.integral_smul_const, hFTC]

/-- *The integral of $`(z - c)^{-1} \cdot g z` over an arc of a circle about {lean}`c`.* Let
{lean}`g` be continuous on a set {lean}`U` and {lean}`H` a primitive of {lean}`dslope g c` within
{lean}`U`. If $`R \ne 0` and the arc of {lean}`circleMap c R` on $`[a, b]` lies in {lean}`U`, then
the integral of $`(z - c)^{-1} \cdot g z` over the arc, with the velocity
{forward_lean}`circleMap 0 R θ * I` of the parametrization, is
$`H(\operatorname{circleMap}(c, R, b)) - H(\operatorname{circleMap}(c, R, a)) + ((b - a)(i)) \cdot g(c)`.
-/
theorem integral_circleMap_smul_sub_inv_smul_eq_of_hasDerivWithinAt_dslope [NormedSpace ℂ E]
    {U : Set ℂ} {g H : ℂ → E} {c : ℂ} {R : ℝ} (hR : R ≠ 0) (hg : ContinuousOn g U)
    (hH : ∀ z ∈ U, HasDerivWithinAt H (dslope g c z) U z)
    (hcirc : ∀ θ ∈ [[a, b]], circleMap c R θ ∈ U) :
    ∫ θ in a..b, (circleMap 0 R θ * I) • (circleMap c R θ - c)⁻¹ • g (circleMap c R θ) =
      H (circleMap c R b) - H (circleMap c R a) + ((b - a : ℂ) * I) • g c := by
  have h : EqOn (fun θ ↦ circleMap 0 R θ * I / (circleMap c R θ - c)) (fun _ ↦ I) [[a, b]] :=
    fun θ _ ↦ by simp only [circleMap_sub_center, mul_div_cancel_left₀ _ (circleMap_ne_center hR)]
  have hv : Continuous fun θ ↦ circleMap 0 R θ * I := by fun_prop
  rw [integral_smul_sub_inv_smul_eq_of_hasDerivWithinAt_dslope countable_empty
    (continuous_circleMap c R).continuousOn (fun θ _ ↦ hasDerivAt_circleMap c R θ)
    (hv.intervalIntegrable a b) hg hH hcirc (fun θ _ ↦ circleMap_ne_center hR),
    intervalIntegral.integral_congr h, intervalIntegral.integral_const, real_smul, ofReal_sub]

end TauCeti.Contour
