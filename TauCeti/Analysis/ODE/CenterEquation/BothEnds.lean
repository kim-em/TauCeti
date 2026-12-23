/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.CenterEquation.WeightedSpace
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import scripts.DocRoles

set_option doc.verso true

/-!
# The weighted spaces at two degenerate ends

The spaces $`W_u` and $`L_u` of {module}`TauCeti.Analysis.ODE.CenterEquation.WeightedSpace` are the
completions of the test functions on the line in norms built from weight data
{name}`TauCeti.DegenerateEndWeight`: a weight $`\sigma` and a family of operators $`P`. The tail
weight data {name}`TauCeti.DegenerateEndWeight.ofVelocity` of a trajectory treats a degenerate end
at $`+\infty`, with a nondegenerate end at $`-\infty`. This file treats a trajectory with degenerate
ends at both $`-\infty` and $`+\infty`.

The weight data {forward}`TauCeti.DegenerateEndWeight.ofVelocityBothEnds` has the weight
$`\|v\|^{-1}` on the whole line, which is the weight of each degenerate tail, and the longitudinal
projections onto the lines $`\mathbb{R} \cdot v s`. The two tails are estimated independently:
pointwise $`|(\sigma^{1/2})'| \le (\|v'\| / \|v\|) \sigma^{1/2}`
({name}`TauCeti.abs_deriv_sqrt_inv_norm_le`) and
$`\sigma \|\Pi_L'\| \le ((\|v'\| / \|v\|) \sigma^{1/2}) \sigma^{1/2}`
({name}`TauCeti.inv_norm_mul_norm_deriv_starProjection_le`), and the fold estimates at each end
bound $`\|v'\| / \|v\|` and $`(\|v'\| / \|v\|) \sigma^{1/2}` there
({name}`TauCeti.isBigO_norm_mul_inv_norm_one`,
{name}`TauCeti.isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one`, and at $`-\infty`
{name}`TauCeti.isBigO_norm_mul_inv_norm_one_atBot`,
{name}`TauCeti.isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one_atBot`). So under the fold estimates
$`s^{-2} = O(\|v s\|)`, $`v' = O(|s|^{-3})` at both ends the derivative of test functions is bounded
from $`W_u` to $`L_u`
({forward}`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityBothEnds`).

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and _II_, arXiv:math/0505013 (degenerate ends at birth–death
  points).
-/

public section

noncomputable section

open Filter Asymptotics MeasureTheory TopologicalSpace Distributions LineDeriv
open scoped ENNReal ContDiff

namespace TauCeti

namespace DegenerateEndWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℝ → E}

/-- *The weight data of two degenerate ends.* For a trajectory whose velocity $`v = u_s` is smooth
and never vanishes, with degenerate ends at both $`-\infty` and $`+\infty`: the weight $`\|v\|^{-1}`
on the whole line, which is the weight of each degenerate tail, and the longitudinal projections
onto the lines $`\mathbb{R} \cdot v s`. -/
def ofVelocityBothEnds (v : ℝ → E) (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) :
    DegenerateEndWeight E where
  weight s := ‖v s‖⁻¹
  proj s := (ℝ ∙ v s).starProjection
  weight_pos s := inv_pos.2 (norm_pos_iff.2 (hne s))
  contDiff_sqrt_weight := ((hv.norm ℝ hne).inv fun s ↦ norm_ne_zero_iff.2 (hne s)).sqrt
    fun s ↦ (inv_pos.2 (norm_pos_iff.2 (hne s))).ne'
  contDiff_proj := hv.starProjection_span_singleton hne

/-- The weight of two degenerate ends is $`\|v\|^{-1}`. -/
@[simp]
theorem ofVelocityBothEnds_weight (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (s : ℝ) :
    (ofVelocityBothEnds v hv hne).weight s = ‖v s‖⁻¹ :=
  (rfl)

/-- The operators of two degenerate ends are the longitudinal projections. -/
@[simp]
theorem ofVelocityBothEnds_proj (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0) (s : ℝ) :
    (ofVelocityBothEnds v hv hne).proj s = (ℝ ∙ v s).starProjection :=
  (rfl)

/-- Under the fold estimates at both ends, the weight data of two degenerate ends varies slowly,
uniformly on the line. -/
theorem exists_bound_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v) (hne : ∀ s, v s ≠ 0)
    (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ K, (∀ s, |deriv (fun s ↦ √((ofVelocityBothEnds v hv hne).weight s)) s| ≤
        K * √((ofVelocityBothEnds v hv hne).weight s)) ∧
      ∀ s, (ofVelocityBothEnds v hv hne).weight s * ‖deriv (ofVelocityBothEnds v hv hne).proj s‖ ≤
        K * √((ofVelocityBothEnds v hv hne).weight s) := by
  have hd (s : ℝ) : DifferentiableAt ℝ v s := hv.differentiable (by simp) s
  -- the ratios `‖v'‖ / ‖v‖` and `(‖v'‖ / ‖v‖) ‖v‖^{-1/2}` are continuous and bounded at both ends
  have hinv : Continuous fun s ↦ ‖v s‖⁻¹ :=
    hv.continuous.norm.inv₀ fun s ↦ norm_ne_zero_iff.2 (hne s)
  have hc₁ : Continuous fun s ↦ ‖deriv v s‖ * ‖v s‖⁻¹ :=
    (hv.continuous_deriv (by simp)).norm.mul hinv
  have hc₂ : Continuous fun s ↦ ‖deriv v s‖ * ‖v s‖⁻¹ * √‖v s‖⁻¹ := hc₁.mul hinv.sqrt
  obtain ⟨K₁, hK₁⟩ := isBounded_iff_forall_norm_le.1
    (hc₁.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨isBigO_norm_mul_inv_norm_one hfold hfold',
      isBigO_norm_mul_inv_norm_one_atBot hfoldBot hfoldBot'⟩)
  obtain ⟨K₂, hK₂⟩ := isBounded_iff_forall_norm_le.1
    (hc₂.isBounded_range_iff_isBigO_atTop_atBot.2
      ⟨isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one hfold hfold',
        isBigO_norm_mul_inv_norm_mul_sqrt_inv_norm_one_atBot hfoldBot hfoldBot'⟩)
  refine ⟨max K₁ K₂, fun s ↦ ?_, fun s ↦ ?_⟩
  · have h := (Real.le_norm_self _).trans (hK₁ _ (Set.mem_range_self s))
    simp only [ofVelocityBothEnds_weight]
    exact (abs_deriv_sqrt_inv_norm_le (hd s) (hne s)).trans
      (mul_le_mul_of_nonneg_right (h.trans (le_max_left _ _)) (Real.sqrt_nonneg _))
  · have h := (Real.le_norm_self _).trans (hK₂ _ (Set.mem_range_self s))
    rw [show (ofVelocityBothEnds v hv hne).proj = fun s ↦ (ℝ ∙ v s).starProjection from
      funext (ofVelocityBothEnds_proj hv hne)]
    simp only [ofVelocityBothEnds_weight]
    exact (inv_norm_mul_norm_deriv_starProjection_le (hd s) (hne s)).trans
      (mul_le_mul_of_nonneg_right (h.trans (le_max_right _ _)) (Real.sqrt_nonneg _))

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- *The derivative is bounded from $`W_u` to $`L_u` along two degenerate ends.* Let the velocity
$`v = u_s` of a trajectory be smooth and never vanish, and satisfy the fold estimates
$`s^{-2} = O(\|v s\|)` and $`v' = O(|s|^{-3})` at both $`+\infty` and $`-\infty`; only the lower
bound on $`\|v\|` is needed. Then for the weight data
{name}`TauCeti.DegenerateEndWeight.ofVelocityBothEnds`, $`\|\xi'\|_{L_u} \le C \|\xi\|_{W_u}` for
every test function $`\xi`. -/
theorem exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityBothEnds (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) :
    ∃ C, ∀ ξ, ‖(ofVelocityBothEnds v hv hne).weightedLpEmbedding q (∂_{(1 : ℝ)} ξ)‖ ≤
      C * ‖(ofVelocityBothEnds v hv hne).weightedSobolevEmbedding q ξ‖ := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocityBothEnds hv hne hfold hfold' hfoldBot hfoldBot'
  exact ⟨1 + 2 * K, (ofVelocityBothEnds v hv hne).norm_weightedLpEmbedding_lineDerivOp_le q hρ hP⟩

/-- *The derivative $`\partial_s : W_u \to L_u` on test functions along two degenerate ends.* Under
the hypotheses of
{name}`TauCeti.DegenerateEndWeight.exists_norm_weightedLpEmbedding_lineDerivOp_le_ofVelocityBothEnds`,
the continuous extension {name}`TauCeti.DegenerateEndWeight.derivCLM` is the derivative on test
functions. -/
theorem derivCLM_toWeightedSobolev_ofVelocityBothEnds [CompleteSpace E] (hv : ContDiff ℝ ∞ v)
    (hne : ∀ s, v s ≠ 0) (hfold : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atTop] fun s ↦ ‖v s‖)
    (hfold' : deriv v =O[atTop] fun s : ℝ ↦ (s ^ 3)⁻¹)
    (hfoldBot : (fun s : ℝ ↦ (s ^ 2)⁻¹) =O[atBot] fun s ↦ ‖v s‖)
    (hfoldBot' : deriv v =O[atBot] fun s : ℝ ↦ (s ^ 3)⁻¹) (ξ : 𝓓((⊤ : Opens ℝ), E)) :
    (ofVelocityBothEnds v hv hne).derivCLM q ((ofVelocityBothEnds v hv hne).toWeightedSobolev q ξ) =
      (ofVelocityBothEnds v hv hne).toWeightedLp q (∂_{(1 : ℝ)} ξ) := by
  obtain ⟨K, hρ, hP⟩ := exists_bound_ofVelocityBothEnds hv hne hfold hfold' hfoldBot hfoldBot'
  exact (ofVelocityBothEnds v hv hne).derivCLM_toWeightedSobolev q hρ hP ξ

end DegenerateEndWeight

end TauCeti
