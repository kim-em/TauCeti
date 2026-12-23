/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Normed.Operator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inexact Newton methods

Let $`E` be a Banach space and $`F` a normed space, and let $`f : E \to F` have derivative $`f'(x)`
at every point $`x` of a ball about a zero $`x^\star`, with $`f'(x^\star)` invertible. An _inexact
Newton sequence_ with forcing terms $`\eta` solves the Newton equation only up to a relative
residual: $`\|f(x_k) + f'(x_k)(x_{k+1} - x_k)\| \le \eta_k \|f(x_k)\|`
({forward}`TauCeti.IsInexactNewtonSeq`).

Writing $`e = x - x^\star` and $`x_+ = x + s`, at a point where $`f'(x)` is invertible
$`e_+ = f'(x)^{-1} ((f x + f'(x) s) - (f x - f'(x) e))`. The first term is the residual of the step,
of norm at most $`\eta \|f x\| \le \eta L \|e\|`, and the second is the error of the linearization
at $`x`, which is $`o(e)` when $`f'` is continuous at $`x^\star` and $`O(\|e\|^2)` when $`f'` is
Lipschitz. Hence:

* with a Lipschitz derivative, $`\|x_+ - x^\star\| \le K (\|e\| + \eta) \|e\|` near $`x^\star`;
* with $`f'` continuous at $`x^\star`, forcing terms bounded by a small $`\bar{\eta}` give q-linear
  convergence, and forcing terms tending to $`0` give superlinear convergence.

The forcing terms may be negative; a step with $`\eta < 0` forces $`f(x) = 0` and $`f'(x)\, s = 0`.

## Main definitions

* {forward_lean}`TauCeti.IsInexactNewtonSeq f f' η x`: $`x` is an inexact Newton sequence
  with forcing terms $`\eta`.

## Main results

* {forward}`TauCeti.inexactNewton_step_le`: with $`f'` continuous at $`x^\star`, there is $`C` such
  that for every $`\varepsilon > 0`, near $`x^\star` every inexact Newton step with forcing term
  $`\eta` has $`\|x + s - x^\star\| \le (C \max(\eta, 0) + \varepsilon) \|x - x^\star\|`.
* {forward}`TauCeti.inexactNewton_one_step`: the one-step estimate under a Lipschitz derivative.
* {forward}`TauCeti.inexactNewton_linear`: local q-linear convergence for small forcing terms.
* {forward}`TauCeti.inexactNewton_superlinear`: local superlinear convergence for forcing terms
  tending to $`0`.

## References

* C. T. Kelley, _Iterative Methods for Linear and Nonlinear Equations_, SIAM, 1995: (6.1),
  p. 95, Theorem 6.1.1, p. 95, and Theorem 6.1.2, p. 96.
* J. Nocedal, S. J. Wright, _Numerical Optimization_, 2nd ed., Springer, 2006: (11.17) and
  Framework 11.2, p. 277, and Theorem 11.3, p. 278.

The linear-convergence statement corresponds to the source's linear-bound lemma for inexact Newton
of B. Braams, lean-NASC ({url}`https://github.com/bjbraams/lean-NASC`), file
NASC/NonlinearEquations/Newton.lean, here for maps between two spaces with a derivative given on a
ball. The neighbourhood bounds behind all four results (an invertible derivative with bounded
inverse and an $`o(x - x^\star)` linearization error) adapt the proof of
{name (scope := "TauCeti.Analysis.NonlinearEquations.Superlinear")}`TauCeti.newtonMap_sub_isLittleO`
in {module -checked}`TauCeti.Analysis.NonlinearEquations.Superlinear`.
-/

public section

open Asymptotics Filter Metric
open scoped Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An *inexact Newton sequence* with forcing terms {lean}`η` (Nocedal–Wright, (11.17); Kelley,
(6.1)): the step $`s_k = x_{k+1} - x_k` satisfies $`\|f(x_k) + f'(x_k) s_k\| \le \eta_k \|f(x_k)\|`.
-/
def IsInexactNewtonSeq (f : E → F) (f' : E → E →L[ℝ] F) (η : ℕ → ℝ) (x : ℕ → E) : Prop :=
  ∀ k, ‖f (x k) + f' (x k) (x (k + 1) - x k)‖ ≤ η k * ‖f (x k)‖

/-- Unfolding {name}`TauCeti.IsInexactNewtonSeq`. -/
theorem isInexactNewtonSeq_iff {f : E → F} {f' : E → E →L[ℝ] F} {η : ℕ → ℝ} {x : ℕ → E} :
    IsInexactNewtonSeq f f' η x ↔
      ∀ k, ‖f (x k) + f' (x k) (x (k + 1) - x k)‖ ≤ η k * ‖f (x k)‖ :=
  Iff.rfl

variable [CompleteSpace E]

/-- Near a zero $`x^\star` with $`f'(x^\star)` invertible and {lean}`f'` continuous at $`x^\star`,
the derivative is invertible with inverse bounded by $`M`, $`\|f(x)\| \le L \|x - x^\star\|`, and
the linearization error $`f(x) - f'(x)(x - x^\star)` is at most $`\varepsilon \|x - x^\star\|`, for
any $`\varepsilon > 0`. -/
private theorem eventually_inexactNewton_bounds {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E}
    {κ : ℝ} (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ M > 0, ∃ L ≥ 0, ∀ ε > 0, ∀ᶠ x in 𝓝 xStar, (f' x).IsInvertible ∧ ‖(f' x).inverse‖ ≤ M ∧
      ‖f x‖ ≤ L * ‖x - xStar‖ ∧ ‖f x - f' x (x - xStar)‖ ≤ ε * ‖x - xStar‖ := by
  have hd : HasFDerivAt f (f' xStar) xStar := hf xStar (mem_ball_self hκ)
  have hcont : ContinuousAt (fun x ↦ (f' x).inverse) xStar :=
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt.comp hf'
  refine ⟨‖(f' xStar).inverse‖ + 1, by positivity, ‖f' xStar‖ + 1, by positivity,
    fun ε hε ↦ ?_⟩
  -- the linearization error `f x - f'(x)(x - x⋆)` is `o(x - x⋆)`
  have hlin : (fun x ↦ (f' x - f' xStar) (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) := by
    refine isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.tendsto_nhds.1 hf' c hc] with x hx
    rw [dist_eq_norm] at hx
    exact ((f' x - f' xStar).le_opNorm _).trans (by gcongr)
  have hr : (fun x ↦ f x - f' x (x - xStar)) =o[𝓝 xStar] (fun x ↦ x - xStar) :=
    (hd.isLittleO.sub hlin).congr_left fun x ↦ by
      simp only [hzero, sub_apply, sub_zero]
      abel
  filter_upwards [hf'.eventually hinv.eventually_nhds,
    hcont.norm.eventually_le_const (lt_add_one _), hd.isLittleO.def one_pos, hr.def hε]
    with x hx hxM hxf hxr
  refine ⟨hx, hxM, ?_, hxr⟩
  calc ‖f x‖ = ‖(f x - f xStar - f' xStar (x - xStar)) + f' xStar (x - xStar)‖ := by
        rw [hzero, sub_zero, sub_add_cancel]
    _ ≤ 1 * ‖x - xStar‖ + ‖f' xStar‖ * ‖x - xStar‖ :=
        norm_add_le_of_le hxf ((f' xStar).le_opNorm _)
    _ = (‖f' xStar‖ + 1) * ‖x - xStar‖ := by ring

/-- *The inexact Newton step near a nondegenerate zero.* Let {lean}`f` have derivative $`f'(x)` on a
ball about $`x^\star`, with {lean}`f'` continuous at $`x^\star`, $`f(x^\star) = 0` and
$`f'(x^\star)` invertible. There is $`C \ge 0` such that for every $`\varepsilon > 0` there is
$`\delta > 0` with $`\|x + s - x^\star\| \le (C \max(\eta, 0) + \varepsilon) \|x - x^\star\|`
whenever $`x \in B(x^\star, \delta)` and $`\|f x + f'(x) s\| \le \eta \|f x\|`. -/
theorem inexactNewton_step_le {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ C ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ),
      ‖f x + f' x s‖ ≤ η * ‖f x‖ → ‖x + s - xStar‖ ≤ (C * max η 0 + ε) * ‖x - xStar‖ := by
  obtain ⟨M, hM, L, hL, hev⟩ := eventually_inexactNewton_bounds hκ hf hf' hzero hinv
  refine ⟨M * L, by positivity, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev (ε / M) (by positivity))
  refine ⟨δ, hδ, fun x hx s η hs ↦ ?_⟩
  obtain ⟨hinvx, hxM, hxf, hxr⟩ := hball x hx
  have hη := hs.trans (mul_le_mul_of_nonneg_right (le_max_left η 0) (norm_nonneg (f x)))
  calc ‖x + s - xStar‖ ≤ ‖(f' x).inverse‖ * (‖f x + f' x s‖ + ‖f x - f' x (x - xStar)‖) :=
        (hinvx.norm_le_norm_inverse_mul_norm _).trans
          (mul_le_mul_of_nonneg_left (AddMonoidHomClass.norm_apply_add_sub_le _ _ _ _ _)
            (norm_nonneg _))
    _ ≤ M * (max η 0 * (L * ‖x - xStar‖) + ε / M * ‖x - xStar‖) := by
        gcongr
        exact hη.trans (mul_le_mul_of_nonneg_left hxf (le_max_right _ _))
    _ = (M * L * max η 0 + ε) * ‖x - xStar‖ := by
        field_simp

/-- *The one-step estimate of inexact Newton* (Kelley, Theorem 6.1.1). Let {lean}`f` have derivative
$`f'(x)` on a ball about $`x^\star`, with {lean}`f'` Lipschitz there, $`f(x^\star) = 0` and
$`f'(x^\star)` invertible. There are $`\delta > 0` and $`K` with
$`\|x + s - x^\star\| \le K (\|x - x^\star\| + \eta) \|x - x^\star\|` whenever
$`x \in B(x^\star, \delta)` and $`\|f x + f'(x) s\| \le \eta \|f x\|`. -/
theorem inexactNewton_one_step {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ γ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hLip : ∀ x ∈ ball xStar κ, ∀ y ∈ ball xStar κ, ‖f' x - f' y‖ ≤ γ * ‖x - y‖)
    (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ δ > 0, ∃ K, ∀ x ∈ ball xStar δ, ∀ (s : E) (η : ℝ), ‖f x + f' x s‖ ≤ η * ‖f x‖ →
      ‖x + s - xStar‖ ≤ K * (‖x - xStar‖ + η) * ‖x - xStar‖ := by
  -- a Lipschitz derivative is continuous at `x⋆`
  have hf' : ContinuousAt f' xStar := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (by simpa using (tendsto_norm_sub_self xStar).const_mul γ))
    filter_upwards [ball_mem_nhds xStar hκ] with x hx
    exact hLip x hx xStar (mem_ball_self hκ)
  obtain ⟨M, hM, L, hL, hev⟩ := eventually_inexactNewton_bounds hκ hf hf' hzero hinv
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev 1 one_pos)
  refine ⟨min (min δ₁ κ) (1 / (M * |γ| + 1)), by positivity, M * (L + |γ|), fun x hx s η hs ↦ ?_⟩
  have hx₁ : x ∈ ball xStar δ₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
  have hxκ : x ∈ ball xStar κ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
  have hxs : ‖x - xStar‖ < 1 / (M * |γ| + 1) :=
    (mem_ball_iff_norm.1 hx).trans_le (min_le_right _ _)
  obtain ⟨hinvx, hxM, hxf, -⟩ := hball x hx₁
  -- the quadratic mean value inequality bounds the linearization error by `|γ| ‖e‖²`
  have hr : ‖f x - f' x (x - xStar)‖ ≤ |γ| * ‖x - xStar‖ ^ 2 := by
    have h := (convex_ball xStar κ).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le (z := x)
      (fun y hy ↦ (hf y hy).hasFDerivWithinAt) (fun y hy ↦ (hLip y hy x hxκ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self γ) (norm_nonneg _))) (mem_ball_self hκ) hxκ
    rw [hzero, sub_zero, sub_self, norm_zero, add_zero, norm_sub_rev xStar x] at h
    nlinarith [abs_nonneg γ, norm_nonneg (x - xStar)]
  -- `‖x₊ - x⋆‖ ≤ M (‖f x + f'(x) s‖ + |γ| ‖e‖²)`, and the same with `s = 0`
  have key (t : E) : ‖x + t - xStar‖ ≤ M * (‖f x + f' x t‖ + |γ| * ‖x - xStar‖ ^ 2) :=
    (hinvx.norm_le_norm_inverse_mul_norm _).trans
      (by gcongr; exact (AddMonoidHomClass.norm_apply_add_sub_le _ (f x) _ _ _).trans (by gcongr))
  rcases le_or_gt 0 η with hη | hη
  · calc ‖x + s - xStar‖ ≤ M * (η * (L * ‖x - xStar‖) + |γ| * ‖x - xStar‖ ^ 2) :=
          (key s).trans (by gcongr; exact hs.trans (mul_le_mul_of_nonneg_left hxf hη))
      _ ≤ M * (L + |γ|) * (‖x - xStar‖ + η) * ‖x - xStar‖ := by
          have := norm_nonneg (x - xStar)
          have := abs_nonneg γ
          nlinarith [mul_nonneg (mul_nonneg hM.le hη) this, mul_nonneg hM.le hL]
  -- a negative forcing term forces `f x = 0`, hence `x = x⋆`, and a zero step
  have hfx : f x = 0 := by
    by_contra h
    exact (norm_nonneg _).not_gt
      (hs.trans_lt (mul_neg_of_neg_of_pos hη (norm_pos_iff.2 h)))
  have he : ‖x - xStar‖ ≤ M * |γ| * ‖x - xStar‖ ^ 2 := by
    simpa [hfx, mul_assoc] using key 0
  have he0 : x - xStar = 0 := by
    by_contra h
    have hpos := norm_pos_iff.2 h
    have : M * |γ| * ‖x - xStar‖ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hxs
      nlinarith [abs_nonneg γ]
    nlinarith
  have hres : ‖f x + f' x s‖ ≤ 0 := by simpa [hfx] using hs
  have h0 := key s
  rw [he0, norm_zero] at h0 ⊢
  nlinarith [norm_nonneg (f x + f' x s)]

/-- *Local linear convergence of inexact Newton* (Nocedal–Wright, Theorem 11.3(i); Kelley, Theorem
6.1.2). Let {lean}`f` have derivative $`f'(x)` on a ball about $`x^\star`, with {lean}`f'`
continuous at $`x^\star`, $`f(x^\star) = 0` and $`f'(x^\star)` invertible. There are
$`\bar{\eta} > 0`, $`\delta > 0` and $`q < 1` such that every inexact Newton sequence with forcing
terms $`\eta_k \le \bar{\eta}` starting in $`B(x^\star, \delta)` stays there, contracts its error by
$`q` at every step, and converges to $`x^\star`. -/
theorem inexactNewton_linear {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ ηBar > 0, ∃ δ > 0, ∃ q < 1, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ ηBar) → IsInexactNewtonSeq f f' η x →
      (∀ k, x k ∈ ball xStar δ ∧ ‖x (k + 1) - xStar‖ ≤ q * ‖x k - xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨C, hC, hstep⟩ := inexactNewton_step_le hκ hf hf' hzero hinv
  obtain ⟨δ, hδ, hball⟩ := hstep 4⁻¹ (by norm_num)
  refine ⟨(4 * (C + 1))⁻¹, by positivity, δ, hδ, 2⁻¹, by norm_num, fun η x hx₀ hη hx ↦ ?_⟩
  -- from a point of the ball, a step halves the error
  have hhalf (k : ℕ) (hk : x k ∈ ball xStar δ) : ‖x (k + 1) - xStar‖ ≤ 2⁻¹ * ‖x k - xStar‖ := by
    have hηk : C * max (η k) 0 ≤ C * (4 * (C + 1))⁻¹ :=
      mul_le_mul_of_nonneg_left (max_le (hη k) (by positivity)) hC
    have hC4 : C * (4 * (C + 1))⁻¹ ≤ 4⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have h := hball (x k) hk _ (η k) (hx k)
    rw [add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hseq (k : ℕ) : x k ∈ ball xStar δ ∧ ‖x k - xStar‖ ≤ 2⁻¹ ^ k * ‖x 0 - xStar‖ := by
    induction k with
    | zero => simpa using hx₀
    | succ k ih =>
      have h := hhalf k ih.1
      refine ⟨mem_ball_iff_norm.2 (lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 ih.1)), ?_⟩
      · linarith [norm_nonneg (x k - xStar)]
      · rw [pow_succ]
        linarith [ih.2]
  refine ⟨fun k ↦ ⟨(hseq k).1, hhalf k (hseq k).1⟩, ?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ (hseq k).2) ?_)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)).mul_const ‖x 0 - xStar‖

/-- *Local superlinear convergence of inexact Newton* (Nocedal–Wright, Theorem 11.3(ii); Kelley,
Theorem 6.1.2). Under the hypotheses of {name}`TauCeti.inexactNewton_linear` there are
$`\bar{\eta} > 0` and $`\delta > 0` such that every inexact Newton sequence starting in
$`B(x^\star, \delta)` whose forcing terms are bounded by $`\bar{\eta}` and tend to $`0` converges to
$`x^\star` superlinearly: $`x_{k+1} - x^\star = o(x_k - x^\star)`. -/
theorem inexactNewton_superlinear {f : E → F} {f' : E → E →L[ℝ] F} {xStar : E} {κ : ℝ}
    (hκ : 0 < κ) (hf : ∀ x ∈ ball xStar κ, HasFDerivAt f (f' x) x)
    (hf' : ContinuousAt f' xStar) (hzero : f xStar = 0) (hinv : (f' xStar).IsInvertible) :
    ∃ ηBar > 0, ∃ δ > 0, ∀ (η : ℕ → ℝ) (x : ℕ → E), x 0 ∈ ball xStar δ →
      (∀ k, η k ≤ ηBar) → Tendsto η atTop (𝓝 0) → IsInexactNewtonSeq f f' η x →
      Tendsto x atTop (𝓝 xStar) ∧
      (fun k ↦ x (k + 1) - xStar) =o[atTop] (fun k ↦ x k - xStar) := by
  obtain ⟨ηBar, hηBar, δ, hδ, _q, -, hlin⟩ := inexactNewton_linear hκ hf hf' hzero hinv
  obtain ⟨C, -, hstep⟩ := inexactNewton_step_le hκ hf hf' hzero hinv
  refine ⟨ηBar, hηBar, δ, hδ, fun η x hx₀ hη hηt hx ↦ ?_⟩
  have htend := (hlin η x hx₀ hη hx).2
  refine ⟨htend, isLittleO_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ', hδ', hball⟩ := hstep (ε / 2) (by positivity)
  -- eventually the iterates lie in `B(x⋆, δ')` and `C max η_k 0 ≤ ε / 2`
  have hηt' : Tendsto (fun k ↦ C * max (η k) 0) atTop (𝓝 0) := by
    simpa using (hηt.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul C
  filter_upwards [htend (ball_mem_nhds xStar hδ'), hηt' (Iic_mem_nhds (half_pos hε))]
    with k hk hηk
  have h := hball (x k) hk _ (η k) (hx k)
  rw [add_sub_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Set.mem_Iic.1 hηk]) (norm_nonneg _))

end TauCeti
