/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.ContDiff.Puncture
import TauCeti.Analysis.Calculus.PowerGrowth
import TauCeti.Analysis.Convex.SupportFunction
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradient Hölder bounds from tangent growth

Let $`u` be a real function on a real inner product space and $`\Omega` a set. A slope $`p` supports
$`u` at $`x` relative to $`\Omega` when $`u(x) + \langle y - x, p\rangle \le u(y)` for every
$`y \in \Omega`; a function convex on an open subset of a finite-dimensional space has such a slope
at each point
({name (scope := "TauCeti.Analysis.Convex.Subgradient.Image")}`ConvexOn.exists_forall_add_inner_le`).
A one-sided power bound of order $`1 + \alpha`, $`\alpha > 0`, above a supporting plane at $`x`
makes $`u` differentiable at $`x` with gradient the slope of that plane, and controls the distance
from that slope to the supporting slopes at nearby points. Uniform tangent growth and bounded
supporting slopes on a set give the standard {name}`HolderOnWith` bound for the gradient there. A
local comparison of the tangent errors in the two directions gives this growth by a scalar
differential inequality along rays, which only needs to hold almost everywhere.

Neither differentiability nor a global Lipschitz bound is assumed: differentiability is a
conclusion on the set where the hypotheses hold, and only the supporting slopes near that set are
assumed bounded. This is the form needed for Brenier potentials, which need not be differentiable
outside the source domain.

## Main statements

* {forward}`TauCeti.norm_sub_le_of_tangent_growth` — tangent growth at $`x` bounds the distance from
  its slope to the supporting slopes at nearby points;
* {forward}`TauCeti.hasGradientAt_of_tangent_growth` — tangent growth of order $`1 + \alpha`,
  $`\alpha > 0`, above a supporting plane makes its slope the gradient;
* {forward}`TauCeti.differentiableAt_and_exists_holderOnWith_gradient_of_tangent_growth` — uniform
  tangent growth and bounded supporting slopes give a differentiable function with Hölder gradient;
* {forward}`TauCeti.sub_sub_inner_le_two_mul_norm_of_support` — a tangent error is bounded by the
  distance times twice the common bound on the supporting slopes;
* {forward}`TauCeti.differentiableAt_and_exists_holderOnWith_gradient_of_soft_comparison` — a
  uniform comparison of tangent errors gives the same conclusion, with exponent $`\kappa^{-1}`.

## References

The soft-comparison implication follows the tangent-growth argument of Forzani and Maldonado,
Nonlinear Analysis 57 (2004), 815–829, Theorem 7. The proof is adapted from the [KLS
formalization](https://github.com/human-ai-mathematics/kls-lean/blob/65810c73f9dd7945fc646ab484cb19d673f5291d/formalization/FunctionalInequalities/Analysis/Convex/Section/Engulfing.lean).
-/

public section

open Set Metric Filter Asymptotics
open scoped Gradient NNReal RealInnerProductSpace Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangent growth of order $`1 + \alpha` above a plane of slope {lean}`p` at {lean}`x` on
{lean}`closedBall x r` bounds $`\|q - p\|` by a constant times $`\|y - x\|^{\alpha}` for each slope
{lean}`q` supporting {lean}`u` on that ball at a point $`y \ne x` with $`\|y - x\| \le r / 2`,
provided the plane at {lean}`x` lies below {lean}`u` at {lean}`y`. -/
theorem norm_sub_le_of_tangent_growth {u : E → ℝ} {x y p q : E} {C α : ℝ≥0} {r : ℝ}
    (hxy : y ≠ x) (hp : u x + ⟪y - x, p⟫ ≤ u y)
    (hq : ∀ z ∈ closedBall x r, u y + ⟪z - y, q⟫ ≤ u z)
    (hgrowth : ∀ z ∈ closedBall x r, u z ≤ u x + ⟪z - x, p⟫ + C * ‖z - x‖ ^ (1 + (α : ℝ)))
    (hy : ‖y - x‖ ≤ r / 2) :
    ‖q - p‖ ≤ 2 ^ (1 + (α : ℝ)) * C * ‖y - x‖ ^ (α : ℝ) := by
  set s : ℝ := ‖y - x‖
  have hspos : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hsupport : realSupportFunction (closedBall 0 s) (q - p) ≤ C * (2 * s) ^ (1 + (α : ℝ)) := by
    apply (realSupportFunction_le_iff (nonempty_closedBall.2 hspos.le)
      (isBounded_closedBall.image_inner (q - p)).bddAbove).2
    intro w hw
    have hw' : ‖w‖ ≤ s := by simpa only [mem_closedBall_iff_norm, sub_zero] using hw
    have hyw : ‖y + w - x‖ ≤ 2 * s := by
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    have hmem : y + w ∈ closedBall x r := mem_closedBall_iff_norm.2 (hyw.trans (by linarith))
    calc ⟪w, q - p⟫ ≤ u (y + w) - u x - ⟪y + w - x, p⟫ := by
          have h := hq (y + w) hmem
          rw [add_sub_cancel_left] at h
          rw [inner_sub_right, add_sub_right_comm y w x, inner_add_left]
          linarith only [h, hp]
      _ ≤ C * ‖y + w - x‖ ^ (1 + (α : ℝ)) := by linarith only [hgrowth (y + w) hmem]
      _ ≤ C * (2 * s) ^ (1 + (α : ℝ)) := by gcongr
  rw [realSupportFunction_closedBall _ _ hspos.le, inner_zero_left, zero_add] at hsupport
  refine le_of_mul_le_mul_left ?_ hspos
  calc s * ‖q - p‖ ≤ C * (2 * s) ^ (1 + (α : ℝ)) := hsupport
    _ = s * (2 ^ (1 + (α : ℝ)) * C * s ^ (α : ℝ)) := by
      rw [Real.mul_rpow zero_le_two hspos.le, Real.rpow_add hspos, Real.rpow_one]
      ring

/-- A slope {lean}`p` supporting {lean}`u` near {lean}`x`, above which {lean}`u` grows at most like
$`\|\cdot - x\|^{1 + \alpha}` with $`\alpha > 0`, is the gradient of {lean}`u` at {lean}`x`. -/
theorem hasGradientAt_of_tangent_growth [CompleteSpace E] {u : E → ℝ} {x p : E} {C α : ℝ≥0}
    (hα : 0 < α) {r : ℝ} (hr : 0 < r) (hp : ∀ z ∈ closedBall x r, u x + ⟪z - x, p⟫ ≤ u z)
    (hgrowth : ∀ z ∈ closedBall x r, u z ≤ u x + ⟪z - x, p⟫ + C * ‖z - x‖ ^ (1 + (α : ℝ))) :
    HasGradientAt u p x := by
  let R : E → ℝ := fun z => u z - u x - ⟪z - x, p⟫
  have hR0 : R x = 0 := by simp [R]
  have hR : R =O[𝓝[≠] x] fun z => ‖z - x‖ ^ (1 + (α : ℝ)) := by
    refine IsBigO.of_bound (C : ℝ) ?_
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds x hr)] with z hz
    have hnonneg : 0 ≤ R z := by
      dsimp [R]
      linarith only [hp z hz]
    rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    dsimp [R]
    linarith only [hgrowth z hz]
  have hzero := hasFDerivAt_zero_of_isBigO_rpow (𝕜 := ℝ) hR0 hR
    (lt_add_of_pos_right _ (NNReal.coe_pos.2 hα))
  have hsmall : R =o[𝓝 x] fun z => z - x := by
    simpa only [hR0, sub_zero, zero_apply] using hzero.isLittleO
  exact hasGradientAt_iff_isLittleO.2 (by simpa only [R, real_inner_comm p] using hsmall)

/-- *Hölder gradients from tangent growth.* Suppose $`0 < \alpha` and $`0 < r`. At each $`x \in K`,
suppose there is a slope of norm at most {lean}`L` supporting {lean}`u` on the closed {lean}`r`-ball
about $`x`, such that {lean}`u` grows above that plane by at most $`C \|\cdot - x\|^{1 + \alpha}` on
the ball. Then {lean}`u` is differentiable at every point of {lean}`K` and its gradient is
{lean}`α`-Hölder on {lean}`K`. -/
theorem differentiableAt_and_exists_holderOnWith_gradient_of_tangent_growth
    [CompleteSpace E] {u : E → ℝ} {K : Set E} {C α : ℝ≥0} (hα : 0 < α) {r L : ℝ} (hr : 0 < r)
    (hloc : ∀ x ∈ K, ∃ p, (∀ y ∈ closedBall x r, u x + ⟪y - x, p⟫ ≤ u y) ∧ ‖p‖ ≤ L ∧
      ∀ z ∈ closedBall x r, u z ≤ u x + ⟪z - x, p⟫ + C * ‖z - x‖ ^ (1 + (α : ℝ))) :
    (∀ x ∈ K, DifferentiableAt ℝ u x) ∧ ∃ C' : ℝ≥0, HolderOnWith C' α (gradient u) K := by
  choose p hp hL hgrowth using hloc
  have hgrad (x : E) (hx : x ∈ K) : HasGradientAt u (p x hx) x :=
    hasGradientAt_of_tangent_growth hα hr (hp x hx) (hgrowth x hx)
  refine ⟨fun x hx ↦ (hgrad x hx).differentiableAt, _,
    HolderOnWith.of_dist_lt_of_dist_le (K := (2 ^ (1 + (α : ℝ)) * (C : ℝ)).toNNReal)
      (D := (2 * L).toNNReal) (δ := (r / 4).toNNReal) (Real.toNNReal_pos.2 (by positivity))
      (fun x hx y hy hxy ↦ ?_) fun x hx y hy ↦ ?_⟩
  · rw [(hgrad x hx).gradient, (hgrad y hy).gradient]
    rcases eq_or_ne y x with rfl | hyx
    · simp only [dist_self]
      positivity
    have hxy' : dist x y < r / 4 := by
      simpa only [Real.coe_toNNReal _ (show 0 ≤ r / 4 by positivity)] using hxy
    have hynorm : ‖y - x‖ < r / 4 := by
      simpa only [dist_eq_norm, norm_sub_rev x y] using hxy'
    -- The smaller test ball lies inside the supporting balls at both points.
    have hxball : closedBall x (r / 2) ⊆ closedBall x r :=
      closedBall_subset_closedBall (by linarith)
    have hyball : closedBall x (r / 2) ⊆ closedBall y r := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      exact (dist_triangle z x y).trans (by linarith)
    have hC : 0 ≤ 2 ^ (1 + (α : ℝ)) * (C : ℝ) := by positivity
    simpa only [Real.coe_toNNReal _ hC, dist_eq_norm, norm_sub_rev x y,
      norm_sub_rev (p x hx) (p y hy)] using
      norm_sub_le_of_tangent_growth hyx (hp x hx y (mem_closedBall_iff_norm.2 (by linarith)))
        (fun z hz ↦ hp y hy z (hyball hz)) (fun z hz ↦ hgrowth x hx z (hxball hz)) (by linarith)
  · rw [(hgrad x hx).gradient, (hgrad y hy).gradient]
    refine (dist_le_norm_add_norm _ _).trans ((Real.le_coe_toNNReal _).trans' ?_)
    linarith [hL x hx, hL y hy]

/-- The tangent error at {lean}`x` for a slope {lean}`p` is at most $`2 L \|y - x\|` if both
{lean}`p` and {lean}`q` have norm at most {lean}`L` and the plane with slope {lean}`q` at {lean}`y`
lies below {lean}`u` at {lean}`x`. -/
theorem sub_sub_inner_le_two_mul_norm_of_support {u : E → ℝ} {x y p q : E} {L : ℝ}
    (hpL : ‖p‖ ≤ L) (hqL : ‖q‖ ≤ L) (hq : u y + ⟪x - y, q⟫ ≤ u x) :
    u y - u x - ⟪y - x, p⟫ ≤ 2 * L * ‖y - x‖ := by
  rw [← neg_sub y x, inner_neg_left] at hq
  calc u y - u x - ⟪y - x, p⟫ ≤ ‖y - x‖ * ‖q‖ + ‖y - x‖ * ‖p‖ := by
        linarith [real_inner_le_norm (y - x) q, neg_le_of_abs_le (abs_real_inner_le_norm (y - x) p)]
    _ ≤ ‖y - x‖ * L + ‖y - x‖ * L := by gcongr
    _ = _ := by ring

/-- *Tangent growth along a ray from a soft comparison.* Let {lean}`p` support {lean}`u` at
{lean}`x` relative to {lean}`Ω`, which contains the segment from {lean}`x` to $`x + w`. If each
other point of the segment has a supporting slope relative to {lean}`Ω` for which the tangent error
at {lean}`x` is at most {lean}`κ` times the reverse error, then the tangent error at {lean}`x` grows
at most like $`t^{1 + \kappa^{-1}}`. -/
private lemma sub_inner_le_rpow_mul_of_soft {u : E → ℝ} {Ω : Set E} {x p w : E} {κ : ℝ}
    (hκ : 0 < κ) (hΩ : ∀ t ∈ Icc (0 : ℝ) 1, x + t • w ∈ Ω)
    (hp : ∀ y ∈ Ω, u x + ⟪y - x, p⟫ ≤ u y)
    (hsoft : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ q,
      (∀ y ∈ Ω, u (x + s • w) + ⟪y - (x + s • w), q⟫ ≤ u y) ∧
      u (x + s • w) - u x - ⟪x + s • w - x, p⟫ ≤
        κ * (u x - u (x + s • w) - ⟪x - (x + s • w), q⟫))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    u (x + t • w) - u x - t * ⟪w, p⟫ ≤ t ^ (1 + κ⁻¹) * (u (x + w) - u x - ⟪w, p⟫) := by
  have h := le_rpow_mul_of_forall_supporting (f := fun τ ↦ u (x + τ • w) - u x - τ * ⟪w, p⟫)
    (a := 1 + κ⁻¹) (by positivity) (fun τ hτ ↦ ?_) (fun s hs ↦ ?_) ht
  · simpa only [one_smul, one_mul] using h
  · have := hp _ (hΩ τ hτ)
    rw [add_sub_cancel_left, real_inner_smul_left] at this
    linarith
  · obtain ⟨q, hq, hcmp⟩ := hsoft s hs
    refine ⟨⟪w, q⟫ - ⟪w, p⟫, fun τ hτ ↦ ?_, ?_⟩
    · have hsupport := hq _ (hΩ τ hτ)
      have hdiff : x + τ • w - (x + s • w) = (τ - s) • w := by module
      rw [hdiff, real_inner_smul_left] at hsupport
      linarith
    · have hback : x - (x + s • w) = (-s) • w := by module
      rw [add_sub_cancel_left, hback, real_inner_smul_left, real_inner_smul_left] at hcmp
      refine le_of_mul_le_mul_left ?_ hκ
      rw [← mul_assoc, mul_add, mul_one, mul_inv_cancel₀ hκ.ne']
      nlinarith

/-- *Tangent growth from a soft comparison.* Under the hypotheses of
{forward}`TauCeti.differentiableAt_and_exists_holderOnWith_gradient_of_soft_comparison` at a point
{lean}`x` with supporting slope {lean}`p`, {lean}`u` grows at most like
$`2 L r / r^{1 + \kappa^{-1}} \|\cdot - x\|^{1 + \kappa^{-1}}` above the plane of slope {lean}`p` on
the closed {lean}`r`-ball about {lean}`x`. -/
private lemma le_add_inner_add_mul_rpow_of_soft {u : E → ℝ} {x p : E} {r L κ : ℝ}
    (hr : 0 < r) (hκ : 0 < κ) (hp : ∀ y ∈ closedBall x r, u x + ⟪y - x, p⟫ ≤ u y)
    (hpL : ‖p‖ ≤ L)
    (hsoft : ∀ z ∈ closedBall x r, ∃ q, (∀ y ∈ closedBall x r, u z + ⟪y - z, q⟫ ≤ u y) ∧
      ‖q‖ ≤ L ∧ u z - u x - ⟪z - x, p⟫ ≤ κ * (u x - u z - ⟪x - z, q⟫))
    {z : E} (hz : z ∈ closedBall x r) :
    u z ≤ u x + ⟪z - x, p⟫ + 2 * L * r / r ^ (1 + κ⁻¹) * ‖z - x‖ ^ (1 + κ⁻¹) := by
  rcases eq_or_ne z x with rfl | hzx
  · simp only [sub_self, inner_zero_left, norm_zero, add_zero]
    rw [Real.zero_rpow (by positivity), mul_zero, add_zero]
  have hd : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
  -- The segment from `x` through `z` ends at `x + w`, at distance `r`.
  set w : E := (r / ‖z - x‖) • (z - x) with hw_def
  have hw : ‖w‖ = r := by
    rw [hw_def, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne']
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • w ∈ closedBall x r := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, hw, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2]
  have ht : ‖z - x‖ / r ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hr).2 (mem_closedBall_iff_norm.1 hz)⟩
  have hzw : x + (‖z - x‖ / r) • w = z := by
    have hscale : ‖z - x‖ / r * (r / ‖z - x‖) = 1 := by field_simp
    rw [hw_def, smul_smul, hscale, one_smul, add_sub_cancel]
  have hray := sub_inner_le_rpow_mul_of_soft hκ hseg hp (fun s hs ↦ by
    obtain ⟨q, hq, -, hcmp⟩ := hsoft _ (hseg s (Ioc_subset_Icc_self hs))
    exact ⟨q, hq, hcmp⟩) ht
  have hzw' : (‖z - x‖ / r) • w = z - x := eq_sub_of_add_eq' hzw
  rw [hzw, ← real_inner_smul_left, hzw'] at hray
  have hend : u (x + w) - u x - ⟪w, p⟫ ≤ 2 * L * r := by
    have hxw : x + w ∈ closedBall x r := by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨q, hq, hqL, -⟩ := hsoft _ hxw
    simpa only [add_sub_cancel_left, hw] using
      sub_sub_inner_le_two_mul_norm_of_support hpL hqL (hq x (mem_closedBall_self hr.le))
  have hpow : 0 ≤ (‖z - x‖ / r) ^ (1 + κ⁻¹) := by positivity
  calc u z ≤ u x + ⟪z - x, p⟫ + (‖z - x‖ / r) ^ (1 + κ⁻¹) * (2 * L * r) := by
        nlinarith [mul_le_mul_of_nonneg_left hend hpow]
    _ = _ := by
      rw [Real.div_rpow hd.le hr.le]
      ring

/-- *Hölder gradients from a soft comparison.* Suppose $`0 < r` and $`0 < \kappa`. At each
$`x \in K`, suppose there is a slope $`p` of norm at most {lean}`L` supporting {lean}`u` on the
closed {lean}`r`-ball about $`x`. If each $`z` in that ball has a slope $`q` of norm at most
{lean}`L` supporting {lean}`u` on the same ball and
$`u(z) - u(x) - \langle z - x, p\rangle \le \kappa (u(x) - u(z) - \langle x - z, q\rangle)`, then
{lean}`u` is differentiable at every point of {lean}`K` and its gradient is $`\kappa^{-1}`-Hölder on
{lean}`K`. -/
theorem differentiableAt_and_exists_holderOnWith_gradient_of_soft_comparison
    [CompleteSpace E] {u : E → ℝ} {K : Set E} {r L : ℝ} (hr : 0 < r) {κ : ℝ≥0} (hκ : 0 < κ)
    (hsoft : ∀ x ∈ K, ∃ p, (∀ y ∈ closedBall x r, u x + ⟪y - x, p⟫ ≤ u y) ∧ ‖p‖ ≤ L ∧
      ∀ z ∈ closedBall x r, ∃ q, (∀ y ∈ closedBall x r, u z + ⟪y - z, q⟫ ≤ u y) ∧ ‖q‖ ≤ L ∧
        u z - u x - ⟪z - x, p⟫ ≤ (κ : ℝ) * (u x - u z - ⟪x - z, q⟫)) :
    (∀ x ∈ K, DifferentiableAt ℝ u x) ∧ ∃ C : ℝ≥0, HolderOnWith C κ⁻¹ (gradient u) K := by
  set A : ℝ := 2 * L * r / r ^ (1 + (κ : ℝ)⁻¹)
  refine differentiableAt_and_exists_holderOnWith_gradient_of_tangent_growth
    (C := A.toNNReal) (inv_pos.2 hκ) (L := L) hr fun x hx ↦ ?_
  obtain ⟨p, hp, hpL, hcmp⟩ := hsoft x hx
  refine ⟨p, hp, hpL, fun z hz ↦ ?_⟩
  have h := le_add_inner_add_mul_rpow_of_soft hr (NNReal.coe_pos.2 hκ) hp hpL hcmp hz
  rw [NNReal.coe_inv]
  refine h.trans ?_
  gcongr
  exact Real.le_coe_toNNReal _

end TauCeti
