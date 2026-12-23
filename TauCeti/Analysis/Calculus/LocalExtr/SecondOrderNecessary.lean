/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import scripts.DocRoles

set_option doc.verso true

/-!
# The second-order necessary condition on the tangent cone

Let $`f` be a real function on a real normed space with a local minimum at $`x` on a set $`s`, and
stationary at $`x`, $`\operatorname{fderiv}(\mathbb{R}, f, x) = 0`. Then the Hessian of $`f` at $`x`
is nonnegative on every direction of the tangent cone $`\operatorname{posTangentConeAt}(s, x)`. This
is the second-order counterpart of Mathlib's first-order condition
{name}`IsLocalMinOn.hasFDerivWithinAt_nonneg`, and the necessary counterpart of the quadratic growth
condition
{name (scope := "TauCeti.Analysis.Calculus.LocalExtr.QuadraticGrowth")}`TauCeti.exists_quadratic_growth_of_fderiv_fderiv_pos`.

For $`s` the whole space it recovers
{name (scope := "TauCeti.Analysis.Calculus.DerivativeTest")}`TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin`
at a critical point. For a nonlinear program, $`f` is the Lagrangian of a Karush–Kuhn–Tucker
multiplier and $`s` is the part of the feasible set on which the Lagrangian agrees with the
objective.

A tangent direction $`d` is a limit of $`c n \cdot v n` with $`v n \to 0` and $`x + v n \in s`. By
the second-order Taylor expansion of $`f` at $`x` with Peano remainder
({name}`TauCeti.isLittleO_sub_taylor_two_of_hasFDerivAt`), the nonnegative quantities
$`c(n)^2 \cdot (f(x + v(n)) - f(x))` tend to half the Hessian of $`f` at $`x` along $`d`.

## Main statements

* {forward}`IsLocalMinOn.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt`: at a stationary local
  minimizer on $`s`, the Hessian is nonnegative on the tangent cone of $`s`.

## References

* F. Pacaud, _Sensitivity analysis for parametric nonlinear programming: a tutorial_,
  arXiv:2504.15851, Theorem 2.4.
-/

public section

open Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {x d : E}

/-- *The second-order necessary condition on a set.* Let {lean}`f` have a local minimum at {lean}`x`
on {lean}`s`, be differentiable near {lean}`x`, and be stationary at {lean}`x`. Then the Hessian of
{lean}`f` at {lean}`x` is nonnegative on every direction of the tangent cone of {lean}`s` at
{lean}`x`. If the derivative of {lean}`f` is not differentiable at {lean}`x`, the Hessian is zero by
Mathlib's convention for {name}`fderiv`. -/
theorem IsLocalMinOn.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt (hmin : IsLocalMinOn f s x)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hfx : fderiv ℝ f x = 0)
    (hd : d ∈ posTangentConeAt s x) : 0 ≤ fderiv ℝ (fderiv ℝ f) x d d := by
  by_cases hD : DifferentiableAt ℝ (fderiv ℝ f) x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hD]
  set H := fderiv ℝ (fderiv ℝ f) x
  obtain ⟨α, l, hl, c, v, hv0, hvs, hcv⟩ := exists_fun_of_mem_tangentConeAt hd
  have hxv : Tendsto (fun n ↦ x + v n) l (𝓝 x) := by
    simpa using tendsto_const_nhds.add hv0
  -- The Taylor remainder along `x + v n`, scaled by `c n ^ 2`, tends to `0`.
  have hR : Tendsto (fun n ↦ (c n : ℝ) ^ 2 * (f (x + v n) - f x - 2⁻¹ * H (v n) (v n))) l
      (𝓝 0) := by
    have hT := (TauCeti.isLittleO_sub_taylor_two_of_hasFDerivAt (hf.mono fun y hy ↦ hy.hasFDerivAt)
      hD.hasFDerivAt).comp_tendsto hxv
    simp only [Function.comp_def, add_sub_cancel_left, hfx, zero_apply,
      sub_zero, smul_eq_mul] at hT
    have hbdd : (fun n ↦ ‖(c n : ℝ) • v n‖ ^ 2) =O[l] fun _ ↦ (1 : ℝ) :=
      ((hcv.norm.pow 2).isBigO_one ℝ)
    refine (isLittleO_one_iff ℝ).1 (((isBigO_refl (fun n ↦ (c n : ℝ) ^ 2) l).mul_isLittleO
      hT).trans_isBigO (hbdd.congr_left fun n ↦ ?_))
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- Along the tangent sequence, `c n ^ 2 * (f (x + v n) - f x)` tends to `H d d / 2`.
  have hlim : Tendsto (fun n ↦ (c n : ℝ) ^ 2 * (f (x + v n) - f x)) l (𝓝 (2⁻¹ * H d d)) := by
    have hH : Tendsto (fun n ↦ 2⁻¹ * H ((c n : ℝ) • v n) ((c n : ℝ) • v n)) l
        (𝓝 (2⁻¹ * H d d)) :=
      ((H.continuous₂.tendsto (d, d)).comp (hcv.prodMk_nhds hcv)).const_mul _
    have hsum := hR.add hH
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun n ↦ ?_)
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hle : ∀ᶠ n in l, 0 ≤ (c n : ℝ) ^ 2 * (f (x + v n) - f x) := by
    have hmem : Tendsto (fun n ↦ x + v n) l (𝓝[s] x) :=
      tendsto_nhdsWithin_iff.2 ⟨hxv, hvs⟩
    filter_upwards [hmem.eventually hmin] with n hn
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 hn)
  have := ge_of_tendsto hlim hle
  linarith
