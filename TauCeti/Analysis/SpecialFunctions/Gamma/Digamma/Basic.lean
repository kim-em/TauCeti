/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.Analytic.Basic
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic properties of the complex digamma function

Mathlib's complex digamma function {forward_lean}`ψ = Complex.digamma` is the logarithmic derivative
of $`\Gamma`. Away from the nonpositive integers $`\Gamma` is analytic and nonzero, so
$`\psi = \Gamma'/\Gamma` is analytic there, in particular on the right half-plane.

## Main results

* {forward}`Complex.analyticAt_digamma`: complex digamma is analytic away from the nonpositive
  integers.
* {forward}`Complex.analyticOnNhd_digamma_re_pos`: complex digamma is analytic on the right
  half-plane.
* {forward}`Complex.continuous_digamma_ofReal_add_mul_I`: continuity along vertical lines in that
  half-plane.
* {forward}`Complex.exists_norm_digamma_add_natCast_le`: away from the poles, $`\psi(a + k)` grows
  at most linearly in $`k : \mathbb{N}`, which bounds the coefficients of series such as the
  logarithmic solutions of the hypergeometric equation.
* {forward}`Complex.mul_deriv_inv_Gamma`: the derivative of reciprocal Gamma multiplied by its
  argument, expressed through digamma.
-/

public section

namespace Complex

/-- The digamma function is analytic at every {lean}`s` that is not a nonpositive integer. -/
@[fun_prop]
theorem analyticAt_digamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) : AnalyticAt ℂ digamma s := by
  simpa only [digamma_def] using (analyticAt_Gamma hs).logDeriv (Gamma_ne_zero hs)

/-- The digamma function is analytic on the right half-plane $`0 < \operatorname{Re} s`. -/
theorem analyticOnNhd_digamma_re_pos : AnalyticOnNhd ℂ digamma {s : ℂ | 0 < s.re} :=
  fun _ hs => analyticAt_digamma (ne_neg_natCast_of_re_pos hs)

/-- The digamma function is continuous along every vertical line with positive real part. -/
theorem continuous_digamma_ofReal_add_mul_I {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ digamma (σ + t * I) :=
  analyticOnNhd_digamma_re_pos.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by
    simpa using hσ

/-- Away from the poles, $`\psi(a + k)` grows at most linearly in $`k : \mathbb{N}`: by the
recurrence $`\psi(a + k) = \psi(a) + \sum_{j < k} (a + j)^{-1}`, whose terms are bounded uniformly
in $`j`. -/
theorem exists_norm_digamma_add_natCast_le {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    ∃ A B : ℝ, ∀ k : ℕ, ‖digamma (a + k)‖ ≤ A + B * k := by
  -- the inverses `(a + j)⁻¹` tend to `0`, so they are bounded
  have hnorm : Filter.Tendsto (fun j : ℕ ↦ ‖a + j‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun j ↦ ?_)
      (Filter.tendsto_atTop_add_const_left _ (-‖a‖) tendsto_natCast_atTop_atTop)
    have h := norm_sub_le (a + j) a
    rw [add_sub_cancel_left, norm_natCast] at h
    linarith
  obtain ⟨M, hM⟩ := (show Filter.Tendsto (fun j : ℕ ↦ ‖(a + j)⁻¹‖) Filter.atTop (nhds 0) by
    simpa only [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hnorm).bddAbove_range
  refine ⟨‖digamma a‖, M, fun k ↦ ?_⟩
  rw [digamma_apply_add_nat ha k]
  calc ‖digamma a + ∑ j ∈ Finset.range k, (a + j)⁻¹‖
      ≤ ‖digamma a‖ + ∑ j ∈ Finset.range k, ‖(a + j)⁻¹‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ ‖digamma a‖ + M * k := by
        gcongr
        simpa [mul_comm] using Finset.sum_le_card_nsmul (Finset.range k) _ M fun j _ ↦ hM ⟨j, rfl⟩

/-- The derivative of the reciprocal Gamma function multiplied by {lean}`z`: if {lean}`z` is not a
negative integer, then $`z (1 / \Gamma)'(z) = (1 - z \psi(1 + z)) / \Gamma(z)`. At $`z = 0` both
sides vanish.

Adapted from B. Braams, lean-DLMF, DLMF/Gamma/SeriesExpansions.lean
(the source's lemma mul\_deriv\_recipGamma). -/
theorem mul_deriv_inv_Gamma {z : ℂ} (hz : ∀ m : ℕ, z ≠ -((m : ℂ) + 1)) :
    z * deriv (fun w : ℂ => (Gamma w)⁻¹) z = (1 - z * digamma (1 + z)) * (Gamma z)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [Gamma_zero]
  have hs : ∀ m : ℕ, z ≠ -m := by
    rintro (_ | m)
    · rwa [Nat.cast_zero, neg_zero]
    · rw [Nat.cast_succ]
      exact hz m
  have hG : Gamma z ≠ 0 := Gamma_ne_zero hs
  rw [deriv_fun_inv'' (differentiableAt_Gamma z hs) hG, add_comm 1 z,
    digamma_apply_add_one z hs, digamma_def, logDeriv_apply]
  field_simp
  ring

end Complex
