/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient

set_option doc.verso true

/-!
# Strict ambient stability from a weighted inequality

Let
$`Q(\zeta) = \int |\nabla\zeta|^2 - \int |A|^2 \zeta^2 - \int \operatorname{Ric}(\nu, \nu) \zeta^2`
be the stability form of a hypersurface tested by compactly supported ambient functions, and
$`W(\zeta) = \int w^{-2} \zeta^2` the inverse-square weighted mass. Strict stability with weight
$`w` ({name}`CovariantDerivative.IsAmbientStrictlyStableWith`) asks for
$`Q(\zeta) \ge \kappa (\int |\nabla\zeta|^2 + W(\zeta))`. If the curvature term is controlled by the
weight, $`\int (|A|^2 + \operatorname{Ric}(\nu, \nu)) \zeta^2 \le c_0 W(\zeta)`, then the weaker
inequality $`Q(\zeta) \ge \lambda W(\zeta)`, $`\lambda > 0`, already gives strict stability, with
$`\kappa = \tfrac{1}{2} \min(\lambda, (1 + c_0/\lambda)^{-1})`: it gives
$`\int |\nabla\zeta|^2 \le Q(\zeta) + c_0 W(\zeta) \le (1 + c_0/\lambda) Q(\zeta)`, and averaging
with $`Q(\zeta) \ge \lambda W(\zeta)` bounds $`\kappa (\int |\nabla\zeta|^2 + W(\zeta))` by
$`Q(\zeta)`. Conversely strict stability gives the weaker inequality with $`\lambda = \kappa`. This
is Simon's reduction, here with the curvature bound in integrated form.

The reduction assumes the gradient term integrable for every test. For a $`C^1` map with
$`\|df\| \le 1`, continuous Riemannian metrics and finite area over compact ambient sets, this
follows from {name}`TauCeti.Manifold.integrable_norm_sq_mgradient_comp_of_hasCompactSupport`. The
converse needs no integrability. The weighted mass $`W(\zeta)` is
{name}`TauCeti.ambientTestWeightMass`.

## Main results

* {forward}`CovariantDerivative.isAmbientStrictlyStableWith_of_weighted`: the reduction.
* {forward}`CovariantDerivative.IsAmbientStrictlyStableWith.weighted`: strict stability with
  constant $`\kappa` gives the weighted inequality with $`\lambda = \kappa`.
* {forward}`CovariantDerivative.isAmbientStrictlyStable_iff_weighted`: under gradient
  integrability and the integrated curvature bound, strict stability is equivalent to the
  weighted inequality for some $`\lambda > 0`.

## References

* Leon Simon, _Stable minimal hypersurfaces in $`\mathbb{R}^{N+1+\ell}` with singular set an
  arbitrary closed $`K \subset \{0\} \times \mathbb{R}^\ell`_, Annals of Mathematics 197 (2023),
  [doi:10.4007/annals.2023.197.3.4](https://doi.org/10.4007/annals.2023.197.3.4); locators are
  to [arXiv:2101.06401v2](https://arxiv.org/abs/2101.06401v2): §1, inequality (1.2), and 4.12
  with the lines after it, pp. 21–22.
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti.Manifold
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti

/-- *The reduction, for real numbers.* Let $`D \ge 0` be a Dirichlet energy, {lean}`k` a curvature
term, {lean}`R` a Ricci term and $`W \ge 0` a weighted mass. If $`k + \lambda W + R \le D` and
$`k + R \le c_0 W` with $`\lambda > 0`, $`c_0 \ge 0`, then $`k + \kappa (D + W) + R \le D` for
$`\kappa = \tfrac{1}{2} \min(\lambda, (1 + c_0/\lambda)^{-1})`. -/
private theorem add_mul_add_le_of_weighted {D k R W c₀ l : ℝ} (hl : 0 < l) (hc₀ : 0 ≤ c₀)
    (hD : 0 ≤ D) (hW : 0 ≤ W) (h₁ : k + l * W + R ≤ D) (h₂ : k + R ≤ c₀ * W) :
    k + (min l (1 + c₀ / l)⁻¹ / 2) * (D + W) + R ≤ D := by
  set Q := D - k - R with hQ
  have hlW : l * W ≤ Q := by rw [hQ]; linarith
  have ha : 0 < 1 + c₀ / l := by positivity
  -- `D ≤ (1 + c₀/l) Q`, from `D ≤ Q + c₀ W` and `l W ≤ Q`.
  have hcW : c₀ * W ≤ c₀ / l * Q := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    nlinarith
  have hDQ : (1 + c₀ / l)⁻¹ * D ≤ Q := by
    rw [inv_mul_le_iff₀ ha]
    nlinarith
  have hm₁ : min l (1 + c₀ / l)⁻¹ ≤ l := min_le_left _ _
  have hm₂ : min l (1 + c₀ / l)⁻¹ ≤ (1 + c₀ / l)⁻¹ := min_le_right _ _
  have hD' : min l (1 + c₀ / l)⁻¹ * D ≤ Q := (mul_le_mul_of_nonneg_right hm₂ hD).trans hDQ
  have hW' : min l (1 + c₀ / l)⁻¹ * W ≤ Q := (mul_le_mul_of_nonneg_right hm₁ hW).trans hlW
  have : min l (1 + c₀ / l)⁻¹ / 2 * (D + W) ≤ Q := by nlinarith
  rw [hQ] at this
  linarith

end TauCeti

namespace CovariantDerivative

open TauCeti

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {f : M → N} {μ : Measure M}

/-- *Reduction to a weighted inequality.* Suppose the gradient term of every test is integrable and
the curvature term is controlled by the weight,
$`\int |A|^2 \zeta^2 + \int \operatorname{Ric}(\nu, \nu) \zeta^2 \le c_0 \int w^{-2} \zeta^2`. If
every test satisfies the weaker inequality
$`\int |A|^2 \zeta^2 + l \int w^{-2} \zeta^2 + \int \operatorname{Ric}(\nu, \nu) \zeta^2 \le \int |\nabla\zeta|^2`
with $`l > 0`, then the hypersurface is strictly stable with weight {lean}`w` and constant
$`\tfrac{1}{2} \min(l, (1 + c_0/l)^{-1})`. -/
theorem isAmbientStrictlyStableWith_of_weighted {w : C(N, ℝ≥0)} {c₀ l : ℝ≥0} (hl : 0 < l)
    (hG : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ)
    (hc : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        ((c₀ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal))
    (h : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
        l * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal)) :
    IsAmbientStrictlyStableWith (I := I) cov f μ w (min l (1 + c₀ / l)⁻¹ / 2) := by
  rw [isAmbientStrictlyStableWith_iff_add_ricci]
  refine ⟨by positivity, fun ζ hζ ↦ ?_⟩
  have hD : 0 ≤ ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h₁ := h ζ hζ
  have h₂ := hc ζ hζ
  rw [ambientTestWeightedEnergy_eq_ofReal_integral_add_weightMass (hG ζ hζ)]
  generalize ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ = K at h₁ h₂ ⊢
  generalize ambientTestWeightMass f μ w ζ = Wm at h₁ h₂ ⊢
  generalize ∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ = R at h₁ h₂ ⊢
  generalize ∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ = D at hD h₁ h₂ ⊢
  -- The weaker inequality forces the curvature term and the weighted mass to be finite.
  have hfin : K + l * Wm ≠ ⊤ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_coe] at h₁
    exact EReal.coe_ne_top D (top_le_iff.1 h₁)
  lift K to ℝ≥0 using fun hK ↦ hfin (by rw [hK, top_add])
  lift Wm to ℝ≥0 using fun hW ↦ hfin (by
    rw [hW, ENNReal.mul_top (by exact_mod_cast hl.ne'), add_top])
  lift D to ℝ≥0 using hD
  -- Everything is now a nonnegative real, and the reduction is the real inequality.
  simp only [ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    EReal.coe_nnreal_eq_coe_real] at h₁ h₂ ⊢
  exact_mod_cast add_mul_add_le_of_weighted (by exact_mod_cast hl) c₀.coe_nonneg D.coe_nonneg
    Wm.coe_nonneg (by exact_mod_cast h₁) (by exact_mod_cast h₂)

/-- Strict stability with constant {lean}`κ` gives the weighted inequality with $`l = \kappa`. -/
theorem IsAmbientStrictlyStableWith.weighted {w : C(N, ℝ≥0)} {κ : ℝ≥0}
    (hs : IsAmbientStrictlyStableWith (I := I) cov f μ w κ)
    (ζ : C^∞⟮J, N; ℝ⟯) (hζ : HasCompactSupport ζ) :
    ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
      κ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
      (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
      (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal) := by
  refine le_trans ?_ ((isAmbientStrictlyStableWith_iff_add_ricci cov).1 hs |>.2 ζ hζ)
  refine add_le_add_left (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_) _
  gcongr
  exact ambientTestWeightMass_le_ambientTestWeightedEnergy

/-- *Simon's reduction.* If the gradient term of every test is integrable and the curvature term is
controlled by the weight,
$`\int |A|^2 \zeta^2 + \int \operatorname{Ric}(\nu, \nu) \zeta^2 \le c_0 \int w^{-2} \zeta^2`, then
the hypersurface is strictly stable with weight {lean}`w` exactly when for some $`l > 0` every test
satisfies
$`\int |A|^2 \zeta^2 + l \int w^{-2} \zeta^2 + \int \operatorname{Ric}(\nu, \nu) \zeta^2 \le \int |\nabla\zeta|^2`.
-/
theorem isAmbientStrictlyStable_iff_weighted {w : C(N, ℝ≥0)} {c₀ : ℝ≥0}
    (hG : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      Integrable (fun x ↦ ‖mgradient I (ζ ∘ f) x‖ ^ 2) μ)
    (hc : ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
      (ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ : EReal) +
        (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
        ((c₀ * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal)) :
    IsAmbientStrictlyStable (I := I) cov f μ w ↔
      ∃ l : ℝ≥0, 0 < l ∧ ∀ ζ : C^∞⟮J, N; ℝ⟯, HasCompactSupport ζ →
        ((ambientTestSecondFundamentalEnergy (I := I) cov f μ ζ +
          l * ambientTestWeightMass f μ w ζ : ℝ≥0∞) : EReal) +
          (↑(∫ x, cov.normalRicciTrace (I := I) f x * ζ (f x) ^ 2 ∂μ) : EReal) ≤
          (↑(∫ x, ‖mgradient I (ζ ∘ f) x‖ ^ 2 ∂μ) : EReal) := by
  rw [isAmbientStrictlyStable_def]
  constructor
  · rintro ⟨κ, hκ⟩
    exact ⟨κ, ((isAmbientStrictlyStableWith_def cov f μ w κ).1 hκ).1, hκ.weighted cov⟩
  · rintro ⟨l, hl, h⟩
    exact ⟨_, isAmbientStrictlyStableWith_of_weighted cov hl hG hc h⟩

end CovariantDerivative
