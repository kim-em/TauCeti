/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential bounds from a bound on the derivative

If the right derivative of $`f` on $`[a, b)` has norm at most $`M e^{\alpha(t - a)}`, then
$`\|f(t) - f(a)\| \le \operatorname{gronwallBound}(0, \alpha, M, t - a)` on $`[a, b]`, which is
$`(M / \alpha) (e^{\alpha(t - a)} - 1)` for $`\alpha \ne 0` and $`M(t - a)` for $`\alpha = 0`; for
$`\alpha > 0` and $`M \ge 0` this gives $`\|f t\| \le (\|f a\| + M / \alpha) e^{\alpha(t - a)}`.
Iterating this, an exponential bound of positive rate on the $`n`th derivative of a $`C^n` function
on $`[a, \infty)` gives exponential bounds of the same rate on all lower derivatives. This is the
form in which a Laplace integral of an iterated derivative is shown to converge in the asymptotics
of Laplace integrals by integration by parts
({module -checked}`TauCeti.Analysis.LaplaceTransform.IntegrationByParts`).

## Main results

* {forward}`TauCeti.norm_sub_le_gronwallBound_of_norm_deriv_right_le`: the bound for the increment
  of $`f` from the bound for $`f'`.
* {forward}`TauCeti.norm_le_mul_exp_of_hasDerivWithinAt`: the resulting bound for $`f`, for
  $`\alpha > 0`.
* {forward}`ContDiffOn.exists_norm_iteratedDerivWithin_le_mul_exp`: the bound for the lower
  derivatives of a $`C^n` function.

The proofs are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`):
the source's lemma bounding a norm by an exponential from a derivative bound in
[DLMFMathlib/Analysis/Asymptotics/ExponentialGrowth.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMFMathlib/Analysis/Asymptotics/ExponentialGrowth.lean)
and the private lemma bounding the derivatives in Laplace's method by an exponential, in
[DLMF/AsymptoticApproximations/Integrals/Parts.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/AsymptoticApproximations/Integrals/Parts.lean).
Here the increment bound is derived from Mathlib's fencing theorem
{name}`image_norm_le_of_norm_deriv_right_le_deriv_boundary`.
-/

public section

open Set
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace TauCeti

/-- If {lean}`f` is continuous on $`[a, b]`, has right derivative {lean}`f' x` at every
$`x \in [a, b)`, and $`\|f' x\| \le M e^{\alpha(x - a)}` there, then
{lean}`‖f x - f a‖ ≤ gronwallBound 0 α M (x - a)` for every $`x \in [a, b]`. The bound is
$`(M / \alpha) (e^{\alpha(x - a)} - 1)` for $`\alpha \ne 0` and $`M(x - a)` for $`\alpha = 0`. -/
theorem norm_sub_le_gronwallBound_of_norm_deriv_right_le {f f' : ℝ → E} {a b α M : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hb : ∀ x ∈ Ico a b, ‖f' x‖ ≤ M * Real.exp (α * (x - a))) :
    ∀ x ∈ Icc a b, ‖f x - f a‖ ≤ gronwallBound 0 α M (x - a) := by
  -- the bound `B x = gronwallBound 0 α M (x - a)` vanishes at `a` and has derivative
  -- `α B x + M = M e^{α(x - a)}`
  have hB (x : ℝ) : HasDerivAt (fun y ↦ gronwallBound 0 α M (y - a))
      (M * Real.exp (α * (x - a))) x := by
    convert hasDerivAt_gronwallBound_shift 0 α M x a using 1
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    · rw [gronwallBound_of_K_ne_0 hα]
      field_simp
      ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (hf.sub continuousOn_const)
    (fun x hx ↦ (hf' x hx).sub_const (f a)) (by simp [gronwallBound_x0]) hB hb

/-- If {lean}`f` is continuous on $`[a, t]`, has right derivative $`f'(u)` at every $`u \in [a, t)`,
and $`\|f' u\| \le M e^{\alpha(u - a)}` there with $`\alpha > 0` and $`M \ge 0`, then
$`\|f t\| \le (\|f a\| + M / \alpha) e^{\alpha(t - a)}`. -/
theorem norm_le_mul_exp_of_hasDerivWithinAt {f f' : ℝ → E} {a α M t : ℝ} (hα : 0 < α)
    (hM : 0 ≤ M) (ht : a ≤ t) (hf : ContinuousOn f (Icc a t))
    (hf' : ∀ u ∈ Ico a t, HasDerivWithinAt f (f' u) (Ici u) u)
    (hb : ∀ u ∈ Ico a t, ‖f' u‖ ≤ M * Real.exp (α * (u - a))) :
    ‖f t‖ ≤ (‖f a‖ + M / α) * Real.exp (α * (t - a)) := by
  have h := norm_sub_le_gronwallBound_of_norm_deriv_right_le hf hf' hb t ⟨ht, le_rfl⟩
  simp only [gronwallBound_of_K_ne_0 hα.ne', zero_mul, zero_add] at h
  have he : 1 ≤ Real.exp (α * (t - a)) := Real.one_le_exp (by nlinarith)
  have hMα : 0 ≤ M / α := div_nonneg hM hα.le
  calc ‖f t‖ ≤ ‖f a‖ + ‖f t - f a‖ := norm_le_norm_add_norm_sub' (f t) (f a)
    _ ≤ (‖f a‖ + M / α) * Real.exp (α * (t - a)) := by nlinarith [norm_nonneg (f a)]

end TauCeti

/-- Let {lean}`f` be $`C^n` on $`[a, \infty)` and let its {lean}`n`th derivative within
$`[a, \infty)` have norm at most $`M e^{\alpha(t - a)}` there, with $`\alpha > 0`. Then for every
$`k \le n` the {lean}`k`th derivative has norm at most $`C e^{\alpha(t - a)}` on $`[a, \infty)` for
some constant $`C`. -/
theorem ContDiffOn.exists_norm_iteratedDerivWithin_le_mul_exp {f : ℝ → E} {a α M : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ n f (Ici a)) (hα : 0 < α)
    (hb : ∀ t ∈ Ici a, ‖iteratedDerivWithin n f (Ici a) t‖ ≤ M * Real.exp (α * (t - a)))
    {k : ℕ} (hk : k ≤ n) :
    ∃ C, ∀ t ∈ Ici a, ‖iteratedDerivWithin k f (Ici a) t‖ ≤ C * Real.exp (α * (t - a)) := by
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨M, hb⟩
  | of_succ k hk ih =>
    obtain ⟨C, hC⟩ := ih
    have hC₀ : 0 ≤ C := by
      simpa using (norm_nonneg _).trans (hC a self_mem_Ici)
    have hd := hf.differentiableOn_iteratedDerivWithin (mod_cast hk) (uniqueDiffOn_Ici a)
    refine ⟨‖iteratedDerivWithin k f (Ici a) a‖ + C / α, fun t (ht : a ≤ t) ↦
      TauCeti.norm_le_mul_exp_of_hasDerivWithinAt hα hC₀ ht
        (hd.continuousOn.mono Icc_subset_Ici_self) (fun u hu ↦ ?_) fun u hu ↦ hC u hu.1⟩
    rw [iteratedDerivWithin_succ]
    exact ((hd u hu.1).hasDerivWithinAt).mono (Ici_subset_Ici.2 hu.1)
