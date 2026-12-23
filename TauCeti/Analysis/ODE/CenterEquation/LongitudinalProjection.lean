/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TauCeti.Analysis.InnerProductSpace.Projection.Deriv
public import TauCeti.Analysis.ODE.CenterEquation.TailWeight
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Asymptotics.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# The longitudinal projection at a degenerate end

Let $`u` be a trajectory of a gradient-like flow on a Hilbert space $`E` of loops (such as $`L^2_t`)
converging at $`+\infty` to a degenerate critical point whose linearization has a one-dimensional
kernel and a nonzero fold coefficient. Its velocity $`v = u_s` decays only polynomially: the fold
estimates are $`\|v(s)\| \asymp s^{-2}` and $`\|v'(s)\| = O(s^{-3})`. The tangent space along the
tail splits along $`v` into the _longitudinal projection_ $`\Pi_L(s)`, the
{name}`Submodule.starProjection` onto $`\mathbb{R} \cdot v(s)`,
$`\Pi_L(s) \xi = \|v(s)\|^{-2} \langle v(s), \xi \rangle v(s)`, and the transverse projection
$`1 - \Pi_L(s)`. The weighted spaces of such an end use the weight
$`\sigma(s) = \|v(s)\|^{-1} \asymp s^2` and measure, besides $`\sigma^{1/2} \xi`, the longitudinal
derivative $`\sigma \nabla_s (\Pi_L \xi)`. By the product rule
({name}`HasDerivAt.starProjection_span_singleton_apply`) it is
$`\sigma \Pi_L' \xi + \sigma \Pi_L \nabla_s \xi`, with $`\Pi_L'` given by
{name}`TauCeti.starProjectionSpanSingletonFDeriv` applied to $`v` and $`v'`.

This file shows that, under the fold estimates, the term $`\sigma \Pi_L' \xi` costs nothing beyond
$`\sigma^{1/2} \xi`. All bounds go through the relative velocity $`\|v'\| / \|v\|`, which bounds
$`\|\Pi_L'\|` ({name}`TauCeti.norm_starProjectionSpanSingletonFDeriv_apply_le`):

* the relative velocity is $`O(s^{-1})` ({name}`TauCeti.isBigO_norm_div_norm_inv`, from
  {module}`TauCeti.Analysis.ODE.CenterEquation.TailWeight`), using only the lower bound
  $`s^{-2} = O(\|v\|)` and $`v' = O(s^{-3})`, and so the line turns at the rate
  $`\|\Pi_L'(s)\| = O(s^{-1})` ({forward}`TauCeti.isBigO_starProjectionSpanSingletonFDeriv_inv`);
* hence $`\sigma \|v'\| / \|v\| = O(s)` and $`\sigma \|\Pi_L'\| = O(s)`
  ({forward}`TauCeti.isBigO_inv_norm_mul_norm_div_norm`,
  {forward}`TauCeti.isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv`);
* with the upper bound $`\|v\| = O(s^{-2})` as well, $`s = O(\sigma^{1/2})`, so
  $`\sigma \|v'\| / \|v\| = O(\sigma^{1/2})` and $`\sigma \|\Pi_L'\| = O(\sigma^{1/2})`
  ({forward}`TauCeti.isBigO_inv_norm_mul_norm_div_norm_sqrt`,
  {forward}`TauCeti.isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt`), and eventually
  $`\sigma \|\nabla_s (\Pi_L \xi)\| \le \sigma \|\Pi_L \nabla_s \xi\| + C \sigma^{1/2} \|\xi\|`
  uniformly in $`\xi`
  ({forward}`TauCeti.exists_eventually_forall_inv_norm_mul_norm_starProjectionSpanSingletonFDeriv_add_le`).

The asymptotic statements above take $`v` and $`v'` as arbitrary functions with these growth rates;
no differentiability is needed for the bounds themselves.

Pointwise, $`\sigma \|\Pi_L'\| \le ((\|v'\| / \|v\|) \sigma^{1/2}) \sigma^{1/2}` for
$`\sigma = \|v\|^{-1}` ({forward}`TauCeti.inv_norm_mul_norm_deriv_starProjection_le`), and the lower
bound $`s^{-2} = O(\|v\|)` with $`v' = O(s^{-3})` already bounds the factor
$`(\|v'\| / \|v\|) \sigma^{1/2}` at $`+\infty`
({forward}`TauCeti.isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one`). So for the weight $`\sigma`
given by {name}`TauCeti.tailWeight` applied to $`v`, $`c` and $`a` of the whole line, constant $`c`
near $`-\infty`, the bounds $`\sigma \|v'\| / \|v\| \le K \sigma^{1/2}` and
$`\sigma \|\Pi_L'\| \le K \sigma^{1/2}` hold everywhere for a $`C^1` velocity that never vanishes,
under these two fold estimates and $`v' = O(v)` at $`-\infty`
({forward}`TauCeti.exists_forall_tailWeight_mul_norm_deriv_div_norm_le`,
{forward}`TauCeti.exists_forall_tailWeight_mul_norm_deriv_starProjection_le`).
-/

public section

noncomputable section

open Filter Asymptotics
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti

omit [InnerProductSpace ℝ E] in
/-- *The weighted relative velocity.* If $`s^{-2} = O(\|\gamma s\|)` and $`\gamma' = O(s^{-3})`,
then with the weight $`\sigma = \|\gamma\|^{-1}` the relative velocity satisfies
$`\sigma \|\gamma'\| / \|\gamma\| = O(s)`. -/
theorem isBigO_inv_norm_mul_norm_div_norm {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ s‖⁻¹ * (‖γ' s‖ / ‖γ s‖)) =O[atTop] fun s : ℝ ↦ s := by
  have hrate : (fun s : ℝ ↦ s ^ 2 * s⁻¹) =ᶠ[atTop] fun s ↦ s := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    field_simp
  exact (hγ.inv_rev_pow.mul (isBigO_norm_div_norm_inv hγ hγ')).trans_eventuallyEq hrate

omit [InnerProductSpace ℝ E] in
/-- *The weighted relative velocity is controlled by the square root of the weight.* If
$`\|\gamma s\| \asymp s^{-2}` and $`\gamma' = O(s^{-3})` as $`s \to \infty`, then with the weight
$`\sigma = \|\gamma\|^{-1}`, $`\sigma \|\gamma'\| / \|\gamma\| = O(\sigma^{1/2})`. -/
theorem isBigO_inv_norm_mul_norm_div_norm_sqrt {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ₂ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ s‖⁻¹ * (‖γ' s‖ / ‖γ s‖)) =O[atTop] fun s ↦ √‖γ s‖⁻¹ := by
  refine (isBigO_inv_norm_mul_norm_div_norm hγ hγ').trans ?_
  have hsq : (fun s : ℝ ↦ s ^ 2) =O[atTop] fun s ↦ ‖γ s‖⁻¹ := by
    simpa using hγ₂.inv_rev hγ.eq_zero_imp
  exact ((isBigO_abs_right.2 (isBigO_refl _ _)).congr_right
    fun s ↦ (Real.sqrt_sq_eq_abs s).symm).trans
      (hsq.sqrt (Eventually.of_forall fun _ ↦ inv_nonneg.2 (norm_nonneg _)))

omit [InnerProductSpace ℝ E] in
/-- *The relative velocity times $`\|\gamma\|^{-1/2}` is bounded under fold decay.* If
$`s^{-2} = O(\|\gamma s\|)` and $`\gamma' = O(s^{-3})` as $`s \to \infty`, then
$`(\|\gamma'\| / \|\gamma\|) \|\gamma\|^{-1/2}` is bounded at $`+\infty`. It bounds
$`\sigma^{1/2} \|\Pi'\|` for the weight $`\sigma = \|\gamma\|^{-1}`
({name}`TauCeti.norm_starProjectionSpanSingletonFDeriv_apply_le`). -/
theorem isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ' s‖ * ‖γ s‖⁻¹ * √‖γ s‖⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) := by
  have hsqrt : (fun s ↦ √‖γ s‖⁻¹) =O[atTop] fun s : ℝ ↦ √(s ^ 2) :=
    hγ.inv_rev_pow.sqrt (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hprod := (isBigO_norm_div_norm_inv hγ hγ').mul hsqrt
  simp only [div_eq_mul_inv] at hprod
  refine hprod.trans
    ((isBigO_const_const (1 : ℝ) one_ne_zero atTop).congr' ?_ EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Real.sqrt_sq hs.le, inv_mul_cancel₀ hs.ne']

omit [InnerProductSpace ℝ E] in
/-- *The relative velocity times $`\|\gamma\|^{-1/2}` is bounded under fold decay at $`-\infty`.* If
$`s^{-2} = O(\|\gamma s\|)` and $`\gamma' = O(|s|^{-3})` as $`s \to -\infty`, then
$`(\|\gamma'\| / \|\gamma\|) \|\gamma\|^{-1/2}` is bounded at $`-\infty`. -/
theorem isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one_atBot {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ' s‖ * ‖γ s‖⁻¹ * √‖γ s‖⁻¹) =O[atBot] fun _ ↦ (1 : ℝ) := by
  obtain ⟨h, h'⟩ := isBigO_comp_neg_of_fold_atBot hγ hγ'
  simpa only [Function.comp_def, neg_neg] using
    (isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one h h').comp_tendsto tendsto_neg_atBot_atTop

/-- The derivative of the projection onto $`\mathbb{R} \cdot \gamma s` in the direction
$`\gamma' s`, weighted by $`\sigma = \|\gamma s\|^{-1}`, is bounded by the weighted relative
velocity $`\sigma \|\gamma' s\| / \|\gamma s\|`. -/
private theorem norm_inv_norm_smul_starProjectionSpanSingletonFDeriv_le (γ γ' : E) :
    ‖‖γ‖⁻¹ • starProjectionSpanSingletonFDeriv γ γ'‖ ≤ ‖γ‖⁻¹ * (‖γ'‖ / ‖γ‖) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (norm_starProjectionSpanSingletonFDeriv_apply_le γ γ')
    (inv_nonneg.2 (norm_nonneg _))

/-- *The rate of the moving line under fold decay.* If $`s^{-2} = O(\|\gamma s\|)` and
$`\gamma' = O(s^{-3})` as $`s \to \infty`, then the derivative of the projection onto
$`\mathbb{R} \cdot \gamma s` in the direction $`\gamma' s` is $`O(s^{-1})`. -/
theorem isBigO_starProjectionSpanSingletonFDeriv_inv {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ starProjectionSpanSingletonFDeriv (γ s) (γ' s)) =O[atTop] fun s : ℝ ↦ s⁻¹ :=
  (IsBigO.of_bound 1 (Eventually.of_forall fun s ↦ by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact norm_starProjectionSpanSingletonFDeriv_apply_le (γ s) (γ' s))).trans
      (isBigO_norm_div_norm_inv hγ hγ')

/-- *The weighted rate of the moving line.* If $`s^{-2} = O(\|\gamma s\|)` and
$`\gamma' = O(s^{-3})`, then with the weight $`\sigma = \|\gamma\|^{-1}` the derivative of the
projection onto $`\mathbb{R} \cdot \gamma s` in the direction $`\gamma' s` satisfies
$`\sigma \|\Pi'\| = O(s)`. -/
theorem isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ s‖⁻¹ • starProjectionSpanSingletonFDeriv (γ s) (γ' s)) =O[atTop]
      fun s : ℝ ↦ s :=
  (IsBigO.of_norm_eventuallyLE (Eventually.of_forall fun s ↦
    norm_inv_norm_smul_starProjectionSpanSingletonFDeriv_le (γ s) (γ' s))).trans
      (isBigO_inv_norm_mul_norm_div_norm hγ hγ')

/-- *The weighted rate of the moving line is controlled by the square root of the weight.* If
$`\|\gamma s\| \asymp s^{-2}` and $`\gamma' = O(s^{-3})` as $`s \to \infty`, then with the weight
$`\sigma = \|\gamma\|^{-1}` the derivative of the projection onto $`\mathbb{R} \cdot \gamma s` in
the direction $`\gamma' s` satisfies $`\sigma \|\Pi'\| = O(\sigma^{1/2})`. For the longitudinal
projection of a trajectory at a degenerate end, with $`\gamma = u_s`, this bounds the term
$`\sigma \Pi_L' \xi` of $`\sigma \nabla_s (\Pi_L \xi)` by $`\sigma^{1/2} \xi`. -/
theorem isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ₂ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    (fun s ↦ ‖γ s‖⁻¹ • starProjectionSpanSingletonFDeriv (γ s) (γ' s)) =O[atTop]
      fun s ↦ √‖γ s‖⁻¹ :=
  (IsBigO.of_norm_eventuallyLE (Eventually.of_forall fun s ↦
    norm_inv_norm_smul_starProjectionSpanSingletonFDeriv_le (γ s) (γ' s))).trans
      (isBigO_inv_norm_mul_norm_div_norm_sqrt hγ hγ₂ hγ')

/-- *The weighted longitudinal derivative, up to $`\sigma \Pi \xi'`, is controlled by
$`\sigma^{1/2}`.* If $`\|\gamma s\| \asymp s^{-2}` and $`\gamma' = O(s^{-3})` as $`s \to \infty`,
there is a constant $`C` such that eventually, for all $`\xi` and $`\xi'`, the derivative
$`\Pi' \xi + \Pi \xi'` of the projection $`\Pi \xi` onto $`\mathbb{R} \cdot \gamma s`
({name}`HasDerivAt.starProjection_span_singleton_apply`), with weight $`\sigma = \|\gamma s\|^{-1}`,
satisfies $`\sigma \|\Pi' \xi + \Pi \xi'\| \le \sigma \|\Pi \xi'\| + C \sigma^{1/2} \|\xi\|`. -/
theorem exists_eventually_forall_inv_norm_mul_norm_starProjectionSpanSingletonFDeriv_add_le
    {γ γ' : ℝ → E}
    (hγ : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hγ₂ : (fun s ↦ ‖γ s‖) =O[atTop] fun s : ℝ ↦ (s ^ 2)⁻¹)
    (hγ' : γ' =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ C, ∀ᶠ s in atTop, ∀ ξ ξ' : E,
      ‖γ s‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (γ s) (γ' s) ξ +
          (ℝ ∙ γ s).starProjection ξ'‖ ≤
        ‖γ s‖⁻¹ * ‖(ℝ ∙ γ s).starProjection ξ'‖ + C * √‖γ s‖⁻¹ * ‖ξ‖ := by
  obtain ⟨C, hC⟩ :=
    (isBigO_inv_norm_smul_starProjectionSpanSingletonFDeriv_sqrt hγ hγ₂ hγ').bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with s hs ξ ξ'
  have hσ : 0 ≤ ‖γ s‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  simp only [norm_smul, Real.norm_of_nonneg hσ, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hs
  calc ‖γ s‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (γ s) (γ' s) ξ +
          (ℝ ∙ γ s).starProjection ξ'‖
      ≤ ‖γ s‖⁻¹ * (‖starProjectionSpanSingletonFDeriv (γ s) (γ' s)‖ * ‖ξ‖ +
          ‖(ℝ ∙ γ s).starProjection ξ'‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_left (ContinuousLinearMap.le_opNorm _ _) _)
    _ = ‖γ s‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (γ s) (γ' s)‖ * ‖ξ‖ +
          ‖γ s‖⁻¹ * ‖(ℝ ∙ γ s).starProjection ξ'‖ := by ring
    _ ≤ C * √‖γ s‖⁻¹ * ‖ξ‖ + ‖γ s‖⁻¹ * ‖(ℝ ∙ γ s).starProjection ξ'‖ := by gcongr
    _ = _ := add_comm _ _

/-- *The turning of the moving line against the weight $`\|\gamma\|^{-1}`.* Where {lean}`γ` is
differentiable and does not vanish, the derivative of the projection onto {lean}`ℝ ∙ γ s` satisfies
$`\sigma \|\Pi'\| \le ((\|\gamma'\| / \|\gamma\|) \sigma^{1/2}) \sigma^{1/2}` for
$`\sigma = \|\gamma\|^{-1}`. -/
theorem inv_norm_mul_norm_deriv_starProjection_le {γ : ℝ → E} {s : ℝ}
    (hd : DifferentiableAt ℝ γ s) (h0 : γ s ≠ 0) :
    ‖γ s‖⁻¹ * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖ ≤
      ‖deriv γ s‖ * ‖γ s‖⁻¹ * √‖γ s‖⁻¹ * √‖γ s‖⁻¹ := by
  rw [(hd.hasDerivAt.starProjection_span_singleton h0).deriv]
  calc ‖γ s‖⁻¹ * ‖starProjectionSpanSingletonFDeriv (γ s) (deriv γ s)‖
      ≤ ‖γ s‖⁻¹ * (‖deriv γ s‖ / ‖γ s‖) := by
        gcongr
        exact norm_starProjectionSpanSingletonFDeriv_apply_le _ _
    _ = ‖deriv γ s‖ * ‖γ s‖⁻¹ * (√‖γ s‖⁻¹ * √‖γ s‖⁻¹) := by
        rw [Real.mul_self_sqrt (inv_nonneg.2 (norm_nonneg _))]
        ring
    _ = _ := by ring

/-- *The relative velocity is controlled by the tail weight.* Let {lean}`γ` be $`C^1` and never
vanish, with $`s^{-2} = O(\|\gamma s\|)` and $`\gamma' = O(s^{-3})` as $`s \to \infty`, and
$`\gamma' = O(\gamma)` as $`s \to -\infty`. Then
$`\sigma \|\gamma'\| / \|\gamma\| \le K \sigma^{1/2}` on the whole line for the tail weight
$`\sigma` given by {lean}`TauCeti.tailWeight γ c a` and some constant $`K`. -/
theorem exists_forall_tailWeight_mul_norm_deriv_div_norm_le {γ : ℝ → E} {c a : ℝ}
    (hγ : ContDiff ℝ 1 γ) (hne : ∀ s, γ s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv γ =O[atBot] γ) :
    ∃ K, ∀ s, tailWeight γ c a s * (‖deriv γ s‖ / ‖γ s‖) ≤ K * √(tailWeight γ c a s) := by
  have hpos (s : ℝ) : 0 < tailWeight γ c a s := tailWeight_pos hc (fun s _ ↦ hne s) s
  -- `σ^{1/2} ‖γ'‖ / ‖γ‖` is continuous, bounded at `-∞` (`σ` constant) and at `+∞`
  have hcont : Continuous fun s ↦ √(tailWeight γ c a s) * (‖deriv γ s‖ / ‖γ s‖) :=
    (contDiff_tailWeight hγ fun s _ ↦ hne s).continuous.sqrt.mul
      ((hγ.continuous_deriv le_rfl).norm.div hγ.continuous.norm
        fun s ↦ norm_ne_zero_iff.2 (hne s))
  have hbot' : (fun s ↦ √(tailWeight γ c a s) * (‖deriv γ s‖ / ‖γ s‖)) =O[atBot]
      fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, hC⟩ := hbot.bound
    refine IsBigO.of_bound (√c * C) ?_
    filter_upwards [hC, eventually_le_atBot a] with s hs hsa
    rw [norm_one, mul_one, Real.norm_of_nonneg (by positivity), tailWeight_of_le hsa]
    gcongr
    rw [div_le_iff₀ (norm_pos_iff.2 (hne s))]
    exact hs
  have htop' : (fun s ↦ √(tailWeight γ c a s) * (‖deriv γ s‖ / ‖γ s‖)) =O[atTop]
      fun _ ↦ (1 : ℝ) := by
    refine (IsBigO.of_bound 1 ?_).trans
      (isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one hfold hfold')
    filter_upwards [eventually_ge_atTop (a + 1)] with s hsa
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      tailWeight_of_add_one_le hsa]
    exact le_of_eq (by ring)
  obtain ⟨K, hK⟩ :=
    isBounded_iff_forall_norm_le.1 (hcont.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨htop', hbot'⟩)
  refine ⟨K, fun s ↦ ?_⟩
  have h := hK _ (Set.mem_range_self s)
  rw [Real.norm_of_nonneg (by positivity)] at h
  calc tailWeight γ c a s * (‖deriv γ s‖ / ‖γ s‖)
      = √(tailWeight γ c a s) * (√(tailWeight γ c a s) * (‖deriv γ s‖ / ‖γ s‖)) := by
        rw [← mul_assoc, Real.mul_self_sqrt (hpos s).le]
    _ ≤ √(tailWeight γ c a s) * K := by gcongr
    _ = K * √(tailWeight γ c a s) := mul_comm _ _

/-- *The longitudinal projection varies slowly for the tail weight.* Let {lean}`γ` be $`C^1` and
never vanish, with $`s^{-2} = O(\|\gamma s\|)` and $`\gamma' = O(s^{-3})` as $`s \to \infty`, and
$`\gamma' = O(\gamma)` as $`s \to -\infty`. Then the projection $`\Pi(s)` onto
$`\mathbb{R} \cdot \gamma s` satisfies $`\sigma \|\Pi'\| \le K \sigma^{1/2}` on the whole line for
the tail weight $`\sigma` given by {lean}`TauCeti.tailWeight γ c a` and some constant $`K`. -/
theorem exists_forall_tailWeight_mul_norm_deriv_starProjection_le {γ : ℝ → E} {c a : ℝ}
    (hγ : ContDiff ℝ 1 γ) (hne : ∀ s, γ s ≠ 0) (hc : 0 < c)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖γ s‖)
    (hfold' : deriv γ =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹) (hbot : deriv γ =O[atBot] γ) :
    ∃ K, ∀ s, tailWeight γ c a s * ‖deriv (fun s ↦ (ℝ ∙ γ s).starProjection) s‖ ≤
      K * √(tailWeight γ c a s) := by
  obtain ⟨K, hK⟩ :=
    exists_forall_tailWeight_mul_norm_deriv_div_norm_le (a := a) hγ hne hc hfold hfold' hbot
  refine ⟨K, fun s ↦ le_trans ?_ (hK s)⟩
  rw [((hγ.differentiable one_ne_zero s).hasDerivAt.starProjection_span_singleton (hne s)).deriv]
  exact mul_le_mul_of_nonneg_left (norm_starProjectionSpanSingletonFDeriv_apply_le _ _)
    (tailWeight_pos hc (fun s _ ↦ hne s) s).le

end TauCeti
