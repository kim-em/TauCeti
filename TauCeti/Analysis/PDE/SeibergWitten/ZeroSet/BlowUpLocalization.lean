/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DecayLocalization
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.ModulusLowerBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Zero localization at every threshold in a flat chart

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta u_1`, where $`u_0`
spans the canonical line, and $`Z` denotes the zero set of $`\alpha`. The length scale is
$`h = (2 r)^{-1/2}`. Taubes's zero localization says that for every threshold $`\sigma < 1` there is
a constant $`K` such that, once $`r` is large, every point with $`|\alpha|^2 \le \sigma` lies within
distance $`K h` of $`Z`, with $`K` and the threshold on $`r` depending only on the constants in the
analytic estimates, not on the solution. This file proves it in a flat chart $`V`, from two results:

* *A uniform lower bound away from the zeros.* By Taubes's blow-up argument there are $`\theta > 0`
  and $`r_1` such that, for $`r \ge r_1`, $`|\alpha(y)|^2 \ge \theta` at every point $`y` whose ball
  of radius $`\varrho h` misses $`Z`, provided the blown-up solution about $`y` satisfies uniform
  derivative bounds, decay of the forcing and of $`\beta`, and Taubes's quadratic defect bound
  ({name}`TauCeti.SeibergWitten.exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero`).
* *Decay of the vacuum defect.* On a ball missing $`Z` on which $`|\alpha|^2 \ge \theta` away from
  $`Z`, the projected Weitzenböck equation, the gradient inequality and Taubes's coarse bounds make
  $`1 - |\alpha|^2` decay exponentially at the scale $`h`, which upgrades the single threshold
  $`\theta` to every threshold $`\sigma < 1`
  ({name}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_div_sqrt_of_sq_le`).

The combination is {forward}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_mul_of_norm_sq_le`:
for every $`\sigma < 1` there are $`K > 0` and $`r_0` such that, for $`r \ge r_0`, every point $`x`
with $`|\alpha(x)|^2 \le \sigma` lies within distance $`K h` of a zero of $`\alpha`, provided the
analytic hypotheses hold on the ball of radius $`K h` about $`x`. When $`\alpha` has no zeros, this
says that no such point exists. The choice $`\sigma = 1 / 2` covers the support of the cutoff
current.

The analytic inputs, namely the derivative bounds of the blown-up fields, the decay of the blown-up
forcing and $`\beta`, the quadratic defect bound, the projected Weitzenböck equation, the gradient
inequality and the coarse bounds, are hypotheses, as in the other files on the zero set. The
functions $`\beta`, $`\operatorname{da}`, $`d\beta` and $`q` stand for $`|\beta u_1|`,
$`|\nabla_a \alpha|`, $`|\nabla\beta|` and $`|\bar\partial_a \alpha|`. The gradient inequality is
assumed for every $`t > 0`, the form in which
{name}`TauCeti.SeibergWitten.two_mul_norm_sq_mul_sub_le_norm_gradient_norm_sq` proves it.

## Main results

* {forward}`TauCeti.SeibergWitten.exists_forall_exists_dist_le_mul_of_norm_sq_le`: localization of
  $`\{|\alpha|^2 \le \sigma\}` within distance $`K h` of the zeros of $`\alpha`, for every
  $`\sigma < 1`, with $`K` and the threshold on $`r` uniform in the solution.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Propositions 4.2 and 4.4).
-/

public section

open CliffordAlgebra Filter InnerProductSpace Laplacian Metric Module MeasureTheory Set
open scoped Gradient Topology

namespace TauCeti.SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

/-- The dimension {name}`Fact` makes the oriented four-space finite-dimensional. -/
local instance instFiniteDimensionalRealBlowUpLocalization : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The dimension {name}`Fact` makes the oriented four-space nontrivial. -/
local instance instNontrivialBlowUpLocalization : Nontrivial V :=
  nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1)
  (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {w : Fin 2 → positiveHalfSpinors o ρ}
  (hw : cliffordProjection o ρ J.kahlerForm (w 0) = w 0) (hw₁ : ‖w 0‖ = 1)

include hkl he h₀ h₂₃ hQ h₂ hρ hw hw₁ in
/-- *Zero localization at every threshold.* Let {lean}`e` be a positively oriented unitary frame of
{lean}`V`, $`J e_0 = e_1` and $`J e_2 = e_3`, and let $`w 0 = u_0` be a unit spinor of the canonical
line and $`w 1 = u_1` any spinor. Fix the bounds {lean}`A`, {lean}`B`, the rate {lean}`ε` and the
defect constants {lean}`C'`, {lean}`c₀`, {lean}`σ₀`, {lean}`ϱ` of
{name}`exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero`, a coarse constant $`C \ge 1` and a
threshold $`\sigma < 1`. There are $`K > 0` and $`r_0` with the following property. Let
$`(b, \alpha 0 u_0 + \alpha 1 u_1)` be a smooth solution of the large-parameter equations with
forcing $`\eta` at a parameter $`r \ge r_0`, $`h > 0` with $`h^2 \cdot r = 1 / 2`, and $`x` a point
such that on the ball of radius $`K h` about $`x`:

* the solution blown up by $`h` about each point of the ball satisfies the hypotheses of
  {name}`exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero` (derivative bounds, decay of the
  forcing and of $`\alpha 1`, and the quadratic defect bound), apart from the absence of zeros;
* the projected Weitzenböck equation for $`|\alpha 0|^2`, the gradient inequality for every $`t > 0`
  and Taubes's coarse bounds hold, as in {name}`exists_forall_exists_dist_le_div_sqrt_of_sq_le`,
  with $`\beta`, $`\operatorname{da}`, $`d\beta`, $`q` standing for $`|\beta u_1|`,
  $`|\nabla_a \alpha|`, $`|\nabla\beta|`, $`|\bar\partial_a \alpha|`.

If $`|\alpha 0 (x)|^2 \le \sigma`, then $`x` lies within distance $`K h` of a zero of $`\alpha 0`.
-/
theorem exists_forall_exists_dist_le_mul_of_norm_sq_le [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (A B : ℕ → ℝ → ℝ) {ε : V → ℝ → ℝ}
    (hε : ∀ z, Tendsto (ε z) atTop (𝓝 0)) {C' c₀ σ₀ ϱ C σ : ℝ} (hσ₀ : 0 < σ₀) (hϱ : 0 < ϱ)
    (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ K r₀ : ℝ, 0 < K ∧ ∀ {h r : ℝ} {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : Fin 2 → V → ℂ}
      {η : V → ⋀[ℝ]^2 V} {β da dβ q : V → ℝ} {x : V}, 0 < h → h ^ 2 * r = 1 / 2 → r₀ ≤ r →
      ContDiff ℝ (⊤ : ℕ∞) b → (∀ j, ContDiff ℝ (⊤ : ℕ∞) (α j)) →
      (∀ y, ∑ i, ∑ j, covariantDeriv b (α j) y (e i) • ρ (ι Q (e i)) (w j : W) = 0) →
      (∀ y, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
        (r / 4) • J.kahlerForm - (quadraticTwoForm o ρ hkl
          (((√r : ℝ) : ℂ) • ∑ j, α j y • w j) : ⋀[ℝ]^2 V) - η y) →
      (∀ y ∈ ball x (K * h), ∀ z, ‖h ^ 2 • η (y + h • z)‖ ≤ ε z r) →
      (∀ y ∈ ball x (K * h), ∀ m R, ∀ z ∈ ball (0 : V) R,
        ‖iteratedFDeriv ℝ m (extDeriv fun z ↦ h • b (y + h • z)) z‖ ≤ A m R) →
      (∀ y ∈ ball x (K * h), ∀ m R j, ∀ z ∈ ball (0 : V) R,
        ‖iteratedCovariantDeriv (fun z ↦ h • b (y + h • z)) (fun z ↦ α j (y + h • z)) m z‖ ≤
          B m R) →
      (∀ y ∈ ball x (K * h), ∀ z, ‖α 1 (y + h • z)‖ ≤ ε z r) →
      (∀ y ∈ ball x (K * h), ∀ s, c₀ / √r ≤ s → s ≤ σ₀ →
        defectMeasure μ r (α 0) (α 1) (closedBall y s) ≤ ENNReal.ofReal (C' * s ^ 2)) →
      (∀ y ∈ ball x (K * h), -(C * ‖α 0 y‖ * (dβ y + ‖α 0 y‖ + β y)) ≤
        -Δ (fun y ↦ ‖α 0 y‖ ^ 2) y / 2 + da y ^ 2 +
          r / 4 * (‖α 0 y‖ ^ 2 + β y ^ 2 - 1) * ‖α 0 y‖ ^ 2) →
      (∀ t, 0 < t → ∀ y ∈ ball x (K * h), 2 * ‖α 0 y‖ ^ 2 * ((1 - t) * da y ^ 2 -
        (2 + 18 / t) * q y ^ 2) ≤ ‖∇ (fun y ↦ ‖α 0 y‖ ^ 2) y‖ ^ 2) →
      (∀ y ∈ ball x (K * h), β y ^ 2 ≤ C / r * max (1 - ‖α 0 y‖ ^ 2) 0 + C / r ^ 2) →
      (∀ y ∈ ball x (K * h),
        da y ^ 2 + r * dβ y ^ 2 ≤ C * r * max (1 - ‖α 0 y‖ ^ 2) 0 + C) →
      (∀ y ∈ ball x (K * h), ‖α 0 y‖ ^ 2 ≤ 1 + C / r) →
      (∀ y ∈ ball x (K * h), q y ^ 2 ≤ C) →
      ‖α 0 x‖ ^ 2 ≤ σ → ∃ z, α 0 z = 0 ∧ dist x z ≤ K * h := by
  obtain ⟨θ, hθ, r₁, hlow⟩ := exists_pos_forall_le_norm_sq_of_forall_mem_ball_ne_zero hkl he h₀
    h₂₃ hQ h₂ hρ hw hw₁ μ A B hε hσ₀ hϱ
  obtain ⟨K, r₂, hK, -, hloc⟩ := exists_forall_exists_dist_le_div_sqrt_of_sq_le (E := V) C
    (min θ 1) ϱ hC (lt_min hθ one_pos) (min_le_right _ _) hσ
  refine ⟨2 * K, max r₁ r₂, by positivity, fun {h r b α η β da dβ q x} hh hr hr₀ hb hα hD hF hη
    hFb hcov hβ' hbound hW hG hβ hgrad hup hq hσx ↦ ?_⟩
  -- The scales `h` and `1 / √r` are comparable: `(h √r) ^ 2 = 1 / 2`, so `h ≤ 1 / √r ≤ 2 h`.
  have hr0 : 0 < r := by nlinarith [sq_nonneg h]
  have hs : 0 < √r := Real.sqrt_pos.2 hr0
  have hhs : (h * √r) ^ 2 = 1 / 2 := by rw [mul_pow, Real.sq_sqrt hr0.le, hr]
  have hh₁ : h ≤ 1 / √r := by rw [le_div_iff₀ hs]; nlinarith [mul_pos hh hs]
  have hh₂ : 1 / √r ≤ 2 * h := by rw [div_le_iff₀ hs]; nlinarith [mul_pos hh hs]
  -- The ball of radius `K / √r` of the decay estimate lies in the ball of radius `2 K h`.
  have hKr : K / √r ≤ 2 * K * h := by
    have := mul_le_mul_of_nonneg_left hh₂ hK.le
    rw [div_eq_mul_one_div]
    linarith
  have hsub : ball x (K / √r) ⊆ ball x (2 * K * h) := ball_subset_ball hKr
  -- Away from the zeros at distance `ϱ / √r ≥ ϱ h`, the uniform lower bound gives `|α 0|² ≥ θ`.
  have hlow' : ∀ y ∈ ball x (K / √r), (∀ z ∈ {z | α 0 z = 0}, ϱ / √r ≤ dist y z) →
      min θ 1 ≤ ‖α 0 y‖ ^ 2 := fun y hy hfar ↦ by
    refine (min_le_left _ _).trans (hlow hh hr ((le_max_left _ _).trans hr₀) hb hα hD hF
      (hη y (hsub hy)) (hFb y (hsub hy)) (hcov y (hsub hy)) (hβ' y (hsub hy))
      (hbound y (hsub hy)) fun y' hy' h0 ↦ ?_)
    have hϱh : ϱ * h ≤ ϱ / √r := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hh₁ hϱ.le
    have := hfar y' h0
    rw [mem_ball, dist_comm] at hy'
    linarith
  obtain ⟨z, hz, hdist⟩ := hloc (a := fun y ↦ ‖α 0 y‖) (b := β) (da := da) (db := dβ) (q := q)
    ((le_max_right _ _).trans hr₀) hlow'
    (fun y _ ↦ ((hα 0).norm_sq ℝ).contDiffAt.of_le (by norm_num))
    (fun y hy ↦ hW y (hsub hy))
    (fun y hy ↦ hG _ (div_pos (lt_min hθ one_pos) (by positivity)) y (hsub hy))
    (fun y hy ↦ hβ y (hsub hy)) (fun y hy ↦ hgrad y (hsub hy)) (fun y hy ↦ hup y (hsub hy))
    (fun y hy ↦ hq y (hsub hy)) hσx
  exact ⟨z, hz, hdist.trans hKr⟩

end TauCeti.SeibergWitten
