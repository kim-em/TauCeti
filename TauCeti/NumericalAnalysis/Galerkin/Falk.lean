/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Falk's estimate for variational inequalities

Let $`A`, a continuous $`\mathbb{R}`-linear map from $`V` to its strong dual, be a bounded bilinear
form on a real seminormed space, coercive with constant $`\alpha > 0`, and let $`f` be a bounded
linear functional. If $`u` solves the variational inequality $`f (v - u) \le A u (v - u)` for all
$`v \in K` and $`u_h` solves it on a second set $`K_h` (possibly outside $`K`), then for all
$`v \in K` and $`v_h \in K_h`

  $`(\alpha / 2) \|u - u_h\|^2 \le \|A u - f\| (\|u_h - v\| + \|u - v_h\|) + (\|A\|^2 / (2 \alpha)) \|u - v_h\|^2`.

The ambient and pivot seminorms need not separate points. The sets $`K` and $`K_h` are arbitrary:
convexity is what makes the variational inequalities solvable, but the estimate does not use it.
Both estimates below are instances of {forward}`TauCeti.falk_error_le_of_abs_residual_le`, in which
the residual $`A u - f` is measured by an arbitrary function $`\rho` that bounds its absolute
values. The statements also allow $`\alpha = 0`, where $`\|A\|^2 / (2 \alpha) = 0` and they hold
trivially.

## Main results

* {forward}`TauCeti.falk_error_le_of_abs_residual_le`: Falk's estimate with the residual bounded by
  an arbitrary function $`\rho`.
* {forward}`TauCeti.falk_obstacle_error_le`: Falk's estimate, with the residual measured in the dual
  norm.
* {forward}`TauCeti.falk_obstacle_error_le_of_pivot`: if $`A u - f = \langle g, J \cdot \rangle` for
  a bounded linear map $`J : V \to H` into a real inner product space, the residual terms are
  measured in $`H`.

## References

* S. Bartels, _Numerical Approximation of Partial Differential Equations_, Springer, 2016,
  Theorem 5.7 and Remark 5.4.
* R. S. Falk, _Error estimates for the approximation of a class of variational inequalities_,
  Math. Comp. 28 (1974), 963–971.

The proof is adapted from the source's corresponding Falk estimate in
[NASC/VariationalEigenproblems/ErrorEstimates.lean](https://github.com/bjbraams/lean-NASC/blob/main/NASC/VariationalEigenproblems/ErrorEstimates.lean)
of lean-NASC (https://github.com/bjbraams/lean-NASC).
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- *Falk's estimate* with an arbitrary bound {lean}`ρ` on the residual: if
$`|(A u - f) w| \le \rho w` for all $`w`, {lean}`A` is coercive with constant $`\alpha \ge 0`,
{lean}`f (v - u) ≤ A u (v - u)` and $`f (v_h - u_h) \le A u_h (v_h - u_h)`, then
$`(\alpha / 2) \|u - u_h\|^2 \le \rho(u_h - v) + \rho(u - v_h) + (\|A\|^2 / (2 \alpha)) \|u - v_h\|^2`.
For $`\alpha = 0` the last term is $`0` (division by zero) and the estimate only says that the right
side is nonnegative.
-/
theorem falk_error_le_of_abs_residual_le (A : V →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V)
    {α : ℝ} (hα : 0 ≤ α) (hcoerce : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) {u uh v vh : V} {ρ : V → ℝ}
    (hρ : ∀ w, |(A u - f) w| ≤ ρ w) (hsol : f (v - u) ≤ A u (v - u))
    (hdisc : f (vh - uh) ≤ A uh (vh - uh)) :
    α / 2 * ‖u - uh‖ ^ 2 ≤ ρ (uh - v) + ρ (u - vh) + ‖A‖ ^ 2 / (2 * α) * ‖u - vh‖ ^ 2 := by
  rcases hα.eq_or_lt with rfl | hα
  · simp only [zero_div, zero_mul, mul_zero, div_zero, add_zero]
    linarith [(abs_nonneg _).trans (hρ (uh - v)), (abs_nonneg _).trans (hρ (u - vh))]
  set e := u - uh
  set d := u - vh
  set r := A u - f
  have hrv : 0 ≤ r (v - u) := by
    simp only [r, sub_apply, sub_nonneg]
    exact hsol
  have hre : r e ≤ ρ (uh - v) := by
    have he : e = -(uh - v) - (v - u) := by simp only [e]; abel
    rw [he, map_sub, map_neg]
    linarith [neg_le_abs (r (uh - v)), hρ (uh - v)]
  have hrd : -r d ≤ ρ d := (neg_le_abs _).trans (hρ d)
  have hAe : A e d ≤ ‖A‖ * ‖e‖ * ‖d‖ :=
    (le_abs_self _).trans (A.le_opNorm₂ e d)
  have hdis : A uh d - f d ≤ A uh e - f e := by
    have he : e = d + (vh - uh) := by simp only [e, d]; abel
    rw [he, map_add, map_add]
    linarith only [hdisc]
  have he₁ : A e e = r e - (A uh e - f e) := by
    simp only [e, r, map_sub, sub_apply]
    ring
  have he₂ : -(A uh d - f d) = A e d - r d := by
    simp only [e, r, map_sub, sub_apply]
    ring
  have hyoung : ‖A‖ * ‖e‖ * ‖d‖ ≤ α / 2 * ‖e‖ ^ 2 + ‖A‖ ^ 2 / (2 * α) * ‖d‖ ^ 2 := by
    have hc : ‖A‖ ^ 2 / (2 * α) * α = ‖A‖ ^ 2 / 2 := by field_simp
    nlinarith [sq_nonneg (α * ‖e‖ - ‖A‖ * ‖d‖)]
  linarith only [hcoerce e, hre, hrd, hAe, hdis, he₁, he₂, hyoung]

/-- *Falk's estimate*: for a coercive bounded form {lean}`A` with constant $`\alpha \ge 0`, a
solution {lean}`u` of the variational inequality on {lean}`K`, a solution $`u_h` of the variational
inequality on a second set $`K_h` (not necessarily contained in {lean}`K`), and any $`v \in K`,
$`v_h \in K_h`,
$`(\alpha / 2) \|u - u_h\|^2 \le \|A u - f\| (\|u_h - v\| + \|u - v_h\|) + (\|A\|^2 / (2 \alpha)) \|u - v_h\|^2`;
for $`\alpha = 0` the last term is $`0` and the estimate is trivial. -/
theorem falk_obstacle_error_le (A : V →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) {α : ℝ}
    (hα : 0 ≤ α) (hcoerce : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) (K Kh : Set V) {u uh : V}
    (hsol : ∀ v ∈ K, f (v - u) ≤ A u (v - u))
    (hdisc : ∀ v ∈ Kh, f (v - uh) ≤ A uh (v - uh))
    {v vh : V} (hv : v ∈ K) (hvh : vh ∈ Kh) :
    α / 2 * ‖u - uh‖ ^ 2 ≤
      ‖A u - f‖ * (‖uh - v‖ + ‖u - vh‖) + ‖A‖ ^ 2 / (2 * α) * ‖u - vh‖ ^ 2 := by
  rw [mul_add]
  exact falk_error_le_of_abs_residual_le A f hα hcoerce (ρ := fun w ↦ ‖A u - f‖ * ‖w‖)
    (fun w ↦ by simpa only [Real.norm_eq_abs] using (A u - f).le_opNorm w) (hsol v hv)
    (hdisc vh hvh)

/-- *Falk's estimate with a pivot space*: if the residual {lean}`A u - f` is represented as
{lean}`fun w ↦ ⟪g, J w⟫_ℝ` by some $`g \in H` through a bounded linear map $`J : V \to H` into a
real seminormed inner product space, the residual terms are measured in {lean}`H`:
$`(\alpha / 2) \|u - u_h\|^2 \le \|g\| (\|J(u_h - v)\| + \|J(u - v_h)\|) + (\|A\|^2 / (2 \alpha)) \|u - v_h\|^2`,
for a coercive bounded form {lean}`A` with constant $`\alpha \ge 0` (trivial for $`\alpha = 0`). -/
theorem falk_obstacle_error_le_of_pivot {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : V →L[ℝ] StrongDual ℝ V) (f : StrongDual ℝ V) {α : ℝ}
    (hα : 0 ≤ α) (hcoerce : ∀ v, α * ‖v‖ ^ 2 ≤ A v v) (J : V →L[ℝ] H) (K Kh : Set V) {u uh : V}
    {g : H} (hg : ∀ w, (A u - f) w = ⟪g, J w⟫_ℝ)
    (hsol : ∀ v ∈ K, f (v - u) ≤ A u (v - u))
    (hdisc : ∀ v ∈ Kh, f (v - uh) ≤ A uh (v - uh))
    {v vh : V} (hv : v ∈ K) (hvh : vh ∈ Kh) :
    α / 2 * ‖u - uh‖ ^ 2 ≤
      ‖g‖ * (‖J (uh - v)‖ + ‖J (u - vh)‖) + ‖A‖ ^ 2 / (2 * α) * ‖u - vh‖ ^ 2 := by
  rw [mul_add]
  exact falk_error_le_of_abs_residual_le A f hα hcoerce (ρ := fun w ↦ ‖g‖ * ‖J w‖)
    (fun w ↦ by rw [hg]; exact abs_real_inner_le_norm g (J w)) (hsol v hv) (hdisc vh hvh)

end TauCeti
