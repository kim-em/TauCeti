/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The half-angle quantities $`1 - \cos \theta`, $`1 + \cos \theta` and their quotient

The quantity $`1 - \cos \theta = 2 \sin^2 (\theta/2)` is positive for $`\theta \in (0, 2\pi)`, and
$`1 + \cos \theta = 2 \cos^2 (\theta/2)` is positive for $`\theta \in (-\pi, \pi)`. Their quotient
$`(1 - \cos \theta)/(1 + \cos \theta) = \tan^2 (\theta/2)` maps $`(0, \pi)` bijectively onto
$`(0, \infty)`. This is the substitution that turns integrals over a half-line into integrals over
$`(0, \pi)`.

## Main declarations

* {forward}`TauCeti.cos_half_sq`, {forward}`TauCeti.sin_half_sq`: the half-angle identities
  $`\cos^2 (\theta/2) = (1 + \cos \theta)/2` and $`\sin^2 (\theta/2) = (1 - \cos \theta)/2`.
* {forward}`TauCeti.one_sub_cos_pos`, {forward}`TauCeti.one_add_cos_pos`: positivity of
  $`1 \mp \cos \theta`.
* {forward}`TauCeti.injOn_one_sub_cos_div_one_add_cos`:
  $`\theta \mapsto (1 - \cos \theta)/(1 + \cos \theta)` is injective on $`[0, \pi)`.
* {forward}`TauCeti.image_one_sub_cos_div_one_add_cos_Ioo`: it maps $`(0, \pi)` onto $`(0, \infty)`.
* {forward}`TauCeti.sqrt_one_sub_sin_div_sqrt_one_add_sin`: where $`\cos \theta \ge 0`,
  $`\sqrt{1 - \sin \theta} / \sqrt{1 + \sin \theta} = \cos \theta / (1 + \sin \theta)`.
-/

public section

open Real Set

namespace TauCeti

/-- The half-angle identity $`\cos^2 (\theta/2) = (1 + \cos \theta) / 2`. -/
theorem cos_half_sq (θ : ℝ) : cos (θ / 2) ^ 2 = (1 + cos θ) / 2 := by
  rw [cos_sq, show 2 * (θ / 2) = θ by ring]
  ring

/-- The half-angle identity $`\sin^2 (\theta/2) = (1 - \cos \theta) / 2`. -/
theorem sin_half_sq (θ : ℝ) : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by
  rw [sin_sq, cos_half_sq]
  ring

/-- For $`\theta \in (0, 2\pi)`, {lean}`1 - cos θ` is positive. -/
theorem one_sub_cos_pos {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 2 * π) : 0 < 1 - cos θ :=
  sub_pos.2 <| (cos_le_one θ).lt_of_ne fun h ↦
    h₀.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h₁).1 h)

/-- For $`\theta \in (-\pi, \pi)`, {lean}`1 + cos θ` is positive. -/
theorem one_add_cos_pos {θ : ℝ} (h₀ : -π < θ) (h₁ : θ < π) : 0 < 1 + cos θ := by
  simpa [cos_add_pi] using one_sub_cos_pos (θ := θ + π) (by linarith) (by linarith)

/-- The map $`\theta \mapsto (1 - \cos \theta)/(1 + \cos \theta)` is injective on $`[0, \pi)`. -/
theorem injOn_one_sub_cos_div_one_add_cos :
    InjOn (fun θ ↦ (1 - cos θ) / (1 + cos θ)) (Ico 0 π) := by
  intro s hs t ht hst
  have hs' := one_add_cos_pos (by linarith [hs.1, pi_pos]) hs.2
  have ht' := one_add_cos_pos (by linarith [ht.1, pi_pos]) ht.2
  rw [div_eq_div_iff hs'.ne' ht'.ne'] at hst
  exact injOn_cos (Ico_subset_Icc_self hs) (Ico_subset_Icc_self ht) (by linarith)

/-- The map $`\theta \mapsto (1 - \cos \theta)/(1 + \cos \theta)` sends $`(0, \pi)` onto
$`(0, \infty)`. -/
theorem image_one_sub_cos_div_one_add_cos_Ioo :
    (fun θ ↦ (1 - cos θ) / (1 + cos θ)) '' Ioo 0 π = Ioi 0 := by
  ext u
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨θ, hθ, rfl⟩
    exact div_pos (one_sub_cos_pos hθ.1 (by linarith [hθ.2, pi_pos]))
      (one_add_cos_pos (by linarith [hθ.1, pi_pos]) hθ.2)
  · -- The preimage is `θ = arccos ((1 - u)/(1 + u))`.
    have hu : 0 < u := hu
    have hy₁ : (1 - u) / (1 + u) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hy₂ : -1 < (1 - u) / (1 + u) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    refine ⟨arccos ((1 - u) / (1 + u)), ⟨arccos_pos.2 hy₁, arccos_lt_pi.2 hy₂⟩, ?_⟩
    have : 1 + u ≠ 0 := by linarith
    simp only
    rw [cos_arccos hy₂.le hy₁.le]
    field_simp
    ring

/-- Where {lean}`cos θ ≥ 0`, {lean}`√(1 - sin θ) / √(1 + sin θ) = cos θ / (1 + sin θ)`. At
{lean}`sin θ = -1` both sides are $`0`. -/
theorem sqrt_one_sub_sin_div_sqrt_one_add_sin {θ : ℝ} (hc0 : 0 ≤ cos θ) :
    √(1 - sin θ) / √(1 + sin θ) = cos θ / (1 + sin θ) := by
  rcases (neg_one_le_sin θ).eq_or_lt with hs | hs
  · rw [← hs]
    norm_num
  -- `cos θ = √(1 - sin θ) * √(1 + sin θ)`, as `(1 - sin θ) (1 + sin θ) = cos² θ`
  have hc : cos θ = √(1 - sin θ) * √(1 + sin θ) := by
    rw [← sqrt_mul (by linarith [sin_le_one θ]), show (1 - sin θ) * (1 + sin θ) = cos θ ^ 2 by
      nlinarith [sin_sq_add_cos_sq θ], sqrt_sq hc0]
  have hpos : 0 < 1 + sin θ := by linarith
  rw [hc, div_eq_div_iff (sqrt_pos.2 hpos).ne' hpos.ne', mul_assoc, mul_self_sqrt hpos.le]

end TauCeti
