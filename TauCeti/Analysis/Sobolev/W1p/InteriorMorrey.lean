/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.DirichletGrowth
public import TauCeti.Analysis.Sobolev.W1p.Morrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Morrey's embedding for $`W^{1,p}(\Omega)` in the interior of a domain

Let $`\Omega` be an open subset of a finite-dimensional real inner product space of dimension $`n`,
with an additive Haar measure $`\mu`, and let $`n < p \le \infty`. This file proves that every
$`u \in W^{1,p}(\Omega)` is locally Hölder continuous in $`\Omega` with exponent
$`\alpha = 1 - n / p`, in the form of the local Morrey inequality

$`|u^*(x) - u^*(y)| \le C \|\nabla u\|_{L^p(B(x, 2|x - y|))} |x - y|^\alpha` whenever
$`\operatorname{closedBall}(x, 2|x - y|) \subseteq \Omega`,

where $`u^*` is the precise representative of $`u` (the limit of its averages over shrinking balls,
which agrees with $`u` almost everywhere on $`\Omega` by
{name}`TauCeti.W1p.ae_eq_preciseRepresentative`) and $`C` depends only on $`n`, $`p` and $`\mu`. No
regularity of $`\partial\Omega` is needed, and the endpoint $`p = \infty` is included: there
$`\alpha = 1`, so a function of $`W^{1,\infty}(\Omega)` is locally Lipschitz in $`\Omega`.

Morrey's embedding on the whole space, {name}`TauCeti.W1p.exists_holderWith_ae_eq_value`, is proved
by approximation with test functions, which are dense in $`W^{1,p}(\mathbb{R}^n)` but not in
$`W^{1,p}(\Omega)`. Here the estimate is instead a consequence of Morrey's Dirichlet growth theorem
({name}`TauCeti.W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le`): by Hölder's
inequality on a ball $`B(z, r)`,

$`\int_{B(z, r)} \|\nabla u\| \le \mu(B(z, r))^{1 - 1/p} \|\nabla u\|_{L^p(B(z, r))} = \omega^{1 - 1/p} r^{n - 1 + \alpha} \|\nabla u\|_{L^p}`,

with $`\omega = \mu(B(0, 1))`, which is exactly the growth condition of that theorem.

## Main declarations

* {forward}`TauCeti.W1p.setIntegral_ball_norm_gradient_le`: Hölder's inequality on a ball, which
  gives the growth condition.
* {forward}`TauCeti.W1p.exists_dist_preciseRepresentative_le`: the local Morrey inequality.
* {forward}`TauCeti.W1p.exists_holderOnWith_preciseRepresentative`: the precise representative is
  $`\alpha`-Hölder continuous, with constant $`C \|\nabla u\|_{L^p(\Omega)}`, on every set of
  diameter at most $`R` whose closed $`2R`-thickening lies in $`\Omega`.
* {forward}`TauCeti.W1p.continuousOn_preciseRepresentative`: the precise representative is
  continuous on $`\Omega`.
* {forward}`TauCeti.W1p.exists_norm_preciseRepresentative_le`: the local sup bound, obtained by
  averaging the local Morrey inequality over a ball.
* {forward}`TauCeti.W1p.exists_forall_norm_preciseRepresentative_le_of_isCompact` and
  {forward}`TauCeti.W1p.exists_forall_holderOnWith_preciseRepresentative_of_isCompact`: on a compact
  subset $`K` of $`\Omega` the precise representative is bounded by $`C \|u\|_{W^{1,p}(\Omega)}` and
  $`\alpha`-Hölder with constant $`C \|u\|_{W^{1,p}(\Omega)}`, for a constant $`C` depending on $`K`
  but not on $`u`.
* {forward}`TauCeti.W1p.exists_holderOnWith_preciseRepresentative_of_isCompact`: it is
  $`\alpha`-Hölder continuous on every compact subset of $`\Omega`.
* {forward}`TauCeti.W1p.exists_lipschitzOnWith_preciseRepresentative_of_isCompact`: a function of
  $`W^{1,\infty}(\Omega)` is Lipschitz on every compact subset of $`\Omega`.
* {forward}`TauCeti.W1p.preciseRepresentative_eq_morreyRepresentative`: on the whole space, for
  finite $`p > n`, the precise representative is the canonical representative
  {name}`TauCeti.W1p.morreyRepresentative` of the whole-space embedding.

## References

* C. B. Morrey, _Multiple Integrals in the Calculus of Variations_, Theorem 3.5.2.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorems 7.17 and 7.19.
* L. C. Evans, _Partial Differential Equations_, §5.6.2, Theorem 4, and §5.8.2, Theorem 4.
-/

public section

noncomputable section

open Metric Set MeasureTheory Module TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The gradient of a $`W^{1,p}` function grows like a power of the radius.* If
$`B(z, r) \subseteq \Omega`, then by Hölder's inequality

$`\int_{B(z, r)} \|\nabla u\| \le \omega^{1 - 1/p} r^{n (1 - 1/p)} \|\nabla u\|_{L^p(B(z, r))}`,

where $`n` is the dimension and $`\omega` is the measure of the unit ball. For $`p > n` the exponent
$`n(1 - 1/p)` is $`n - 1 + \alpha` with $`\alpha = 1 - n / p`, which is the growth condition of
Morrey's Dirichlet growth theorem. -/
theorem W1p.setIntegral_ball_norm_gradient_le {Omega : Opens E} (u : W1p mu Omega p) {z : E}
    {r : ℝ} (hball : ball z r ⊆ (Omega : Set E)) :
    ∫ w in ball z r, ‖W1p.gradient u w‖ ∂mu ≤
      mu.real (ball (0 : E) 1) ^ (1 - 1 / p.toReal) *
        r ^ ((finrank ℝ E : ℝ) * (1 - 1 / p.toReal)) *
          (eLpNorm (W1p.gradient u) p (mu.restrict (ball z r))).toReal := by
  rcases le_or_gt r 0 with hr | hr
  · -- The ball is empty, so both sides vanish.
    rw [ball_eq_empty.2 hr]
    simp
  set q : ℝ := 1 - 1 / p.toReal
  have hq : 0 ≤ q := ENNReal.one_sub_one_div_toReal_nonneg Fact.out
  have hf : AEStronglyMeasurable (W1p.gradient u) (mu.restrict (ball z r)) :=
    (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hball le_rfl)
  have hfin : eLpNorm (W1p.gradient u) p (mu.restrict (ball z r)) ≠ ∞ :=
    ((eLpNorm_mono_measure _ (Measure.restrict_mono hball le_rfl)).trans_lt
      (Lp.eLpNorm_lt_top _)).ne
  -- Hölder's inequality: `‖f‖_{L¹(B(z, r))} ≤ ‖f‖_{Lᵖ(B(z, r))} μ(B(z, r))^(1 - 1/p)`.
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : (1 : ℝ≥0∞) ≤ p) hf
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at hholder
  calc ∫ w in ball z r, ‖W1p.gradient u w‖ ∂mu
      = (eLpNorm (W1p.gradient u) 1 (mu.restrict (ball z r))).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hf, eLpNorm_one_eq_lintegral_eNorm hf]
    _ ≤ (eLpNorm (W1p.gradient u) p (mu.restrict (ball z r)) * mu (ball z r) ^ q).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hfin
          (ENNReal.rpow_ne_top_of_nonneg hq measure_ball_lt_top.ne)) hholder
    _ = (eLpNorm (W1p.gradient u) p (mu.restrict (ball z r))).toReal *
          (r ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ q := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def,
          mu.addHaar_real_ball_of_pos z hr]
    _ = _ := by
        rw [Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast,
          ← Real.rpow_mul hr.le]
        ring

/-- *The local Morrey inequality.* Let $`n < p \le \infty`, where $`n` is the dimension, and let
$`\alpha = 1 - n / p`. There is a constant $`C > 0`, depending only on $`n`, {lean}`p` and the Haar
measure $`\mu`, such that the following holds. Let $`u \in W^{1,p}(\Omega)` and let $`x, y` be
points with $`\operatorname{closedBall}(x, 2 |x - y|) \subseteq \Omega`. Then the precise
representative $`u^*` of $`u` satisfies

$`|u^*(x) - u^*(y)| \le C \|\nabla u\|_{L^p(B(x, 2 |x - y|))} |x - y|^\alpha`. -/
theorem W1p.exists_dist_preciseRepresentative_le (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens E} (u : W1p mu Omega p) {x y : E},
      closedBall x (2 * dist x y) ⊆ (Omega : Set E) →
        dist (preciseRepresentative mu (W1p.value u) x)
            (preciseRepresentative mu (W1p.value u) y) ≤
          C * (eLpNorm (W1p.gradient u) p (mu.restrict (ball x (2 * dist x y)))).toReal *
            dist x y ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ) := by
  set n := finrank ℝ E
  set α : ℝ≥0 := ((1 : ℝ≥0∞) - n / p).toNNReal
  set q : ℝ := 1 - 1 / p.toReal
  set ω := mu.real (ball (0 : E) 1)
  have hα : 0 < α := ENNReal.toNNReal_one_sub_div_pos hp
  have hexp : (n : ℝ) * q = n - 1 + α := by
    rw [ENNReal.coe_toNNReal_one_sub_div hp.le, ENNReal.toReal_natCast]
    ring
  have hω : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  set K₀ : ℝ := 2 * 2 ^ (α : ℝ) * (2 ^ n / (1 - 2 ^ (-(α : ℝ))))
  have hK₀ : 0 < K₀ := by
    have : (2 : ℝ) ^ (-(α : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (NNReal.coe_pos.2 hα))
    have : 0 < 1 - (2 : ℝ) ^ (-(α : ℝ)) := by linarith
    positivity
  refine ⟨K₀ * (2 ^ (n + 1) / ω * ω ^ q), by positivity, ?_⟩
  intro Omega u x y hxy
  set B := ball x (2 * dist x y)
  set N := (eLpNorm (W1p.gradient u) p (mu.restrict B)).toReal
  -- On every ball inside `B` the gradient satisfies the growth condition of Morrey's Dirichlet
  -- growth theorem, with `M = ω^(1 - 1/p) N`.
  have hgrowth : ∀ z r, 0 < r → ball z r ⊆ B →
      ∫ w in ball z r, ‖W1p.gradient u w‖ ∂mu ≤ ω ^ q * N * r ^ ((n : ℝ) - 1 + α) := by
    intro z r hr hzr
    have hBΩ : B ⊆ (Omega : Set E) := ball_subset_closedBall.trans hxy
    refine (W1p.setIntegral_ball_norm_gradient_le u (hzr.trans hBΩ)).trans ?_
    rw [hexp, mul_right_comm]
    gcongr
    exact Lp.toReal_eLpNorm_restrict_mono (W1p.gradient u) hzr hBΩ
  have hx : ∀ r, 0 < r → r ≤ 2 * dist x y →
      ∫ w in ball x r, ‖W1p.gradient u w‖ ∂mu ≤ ω ^ q * N * r ^ ((n : ℝ) - 1 + α) :=
    fun r hr hr' => hgrowth x r hr (ball_subset_ball hr')
  have hy : ∀ r, 0 < r → r ≤ dist x y →
      ∫ w in ball y r, ‖W1p.gradient u w‖ ∂mu ≤ ω ^ q * N * r ^ ((n : ℝ) - 1 + α) := by
    intro r hr hr'
    refine hgrowth y r hr fun w hw => ?_
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w y x, dist_comm x y]
  refine (W1p.dist_preciseRepresentative_le_of_setIntegral_norm_gradient_le
    (NNReal.coe_pos.2 hα) u hxy hx hy).trans_eq ?_
  ring

/-- *Morrey's embedding in the interior of a domain.* Let $`n < p \le \infty`, where $`n` is the
dimension, and let $`\alpha = 1 - n / p`. There is a constant $`C > 0`, depending only on $`n`,
{lean}`p` and the Haar measure $`\mu`, such that the following holds. Let $`u \in W^{1,p}(\Omega)`,
and let $`K` be a set of diameter at most $`R` whose closed $`2R`-thickening lies in $`\Omega`. Then
the precise representative of $`u` is $`\alpha`-Hölder continuous on $`K` with constant
$`C \|\nabla u\|_{L^p(\Omega)}`. -/
theorem W1p.exists_holderOnWith_preciseRepresentative (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens E} (u : W1p mu Omega p) {K : Set E} {R : ℝ},
      (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R) → cthickening (2 * R) K ⊆ (Omega : Set E) →
        HolderOnWith (C * ‖W1p.gradient u‖).toNNReal ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨C, hC, hdist⟩ := W1p.exists_dist_preciseRepresentative_le (mu := mu) hp
  refine ⟨C, hC, fun {Omega} u K R hKR hK => HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  have hxy : closedBall x (2 * dist x y) ⊆ (Omega : Set E) :=
    ((closedBall_subset_closedBall (by linarith [hKR x hx y hy])).trans
      (closedBall_subset_cthickening hx _)).trans hK
  refine (hdist u hxy).trans ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  gcongr
  exact W1p.toReal_eLpNorm_gradient_le_norm u (ball_subset_closedBall.trans hxy)

/-- *Continuity of $`W^{1,p}` functions for {lean}`p` above the dimension.* If $`n < p \le \infty`,
where $`n` is the dimension, the precise representative of any $`u \in W^{1,p}(\Omega)`, which
agrees with {lean}`u` almost everywhere on $`\Omega`, is continuous on $`\Omega`. -/
theorem W1p.continuousOn_preciseRepresentative (hp : (finrank ℝ E : ℝ≥0∞) < p)
    {Omega : Opens E} (u : W1p mu Omega p) :
    ContinuousOn (preciseRepresentative mu (W1p.value u)) Omega := by
  obtain ⟨C, -, hhol⟩ := W1p.exists_holderOnWith_preciseRepresentative (mu := mu) hp
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hx)
  have hε5 : 0 < ε / 5 := by positivity
  -- On `closedBall x (ε / 5)`, of diameter at most `2ε / 5`, whose closed `4ε / 5`-thickening
  -- is `closedBall x ε ⊆ Ω`, the precise representative is Hölder continuous.
  have hK := hhol u (K := closedBall x (ε / 5)) (R := 2 * (ε / 5))
    (fun a ha b hb => by
      rw [mem_closedBall] at ha hb
      linarith [dist_triangle a x b, dist_comm b x])
    (by
      rw [cthickening_closedBall (by positivity) hε5.le]
      exact (closedBall_subset_closedBall (by linarith)).trans hsub)
  exact ((hK.continuousOn (ENNReal.toNNReal_one_sub_div_pos hp)).continuousAt
    (closedBall_mem_nhds x hε5)).continuousWithinAt

/-- The continuous precise representative of a $`W^{1,\infty}(\Omega)` function is bounded
pointwise on $`\Omega` by the essential supremum of its value. -/
theorem W1p.norm_preciseRepresentative_le {Omega : Opens E} (u : W1p mu Omega ∞)
    {x : E} (hx : x ∈ Omega) :
    ‖preciseRepresentative mu (W1p.value u) x‖ ≤ ‖W1p.value u‖ := by
  let ν := mu.comap (Subtype.val : Omega → E)
  let : ν.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap mu Omega.isOpen.isOpenEmbedding_subtypeVal
  have hc :=
    (W1p.continuousOn_preciseRepresentative (ENNReal.natCast_lt_top _) u).domRestrict
  have hae : ∀ᵐ y ∂mu.restrict Omega,
      ‖preciseRepresentative mu (W1p.value u) y‖ ≤ ‖W1p.value u‖ := by
    filter_upwards [W1p.ae_eq_preciseRepresentative u,
      Lp.ae_norm_le_norm_top (W1p.value u)] with y hy hb
    rwa [hy] at hb
  exact ((Continuous.ae_le_iff_le ν hc.norm continuous_const).1
    ((ae_restrict_iff_subtype Omega.isOpen.measurableSet).1 hae)) ⟨x, hx⟩

/-- *The endpoint local Morrey estimate.* A $`W^{1,\infty}(\Omega)` precise representative satisfies
an interior Lipschitz estimate with constant $`C \|\nabla u\|`, where $`C > 0` depends only on the
space and Haar measure. The estimate applies whenever the closed ball of radius twice the
distance of the two points lies in $`\Omega`. -/
theorem W1p.exists_dist_preciseRepresentative_le_top :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens E} (u : W1p mu Omega ∞) {x y : E},
      closedBall x (2 * dist x y) ⊆ (Omega : Set E) →
        dist (preciseRepresentative mu (W1p.value u) x)
            (preciseRepresentative mu (W1p.value u) y) ≤
          C * ‖W1p.gradient u‖ * dist x y := by
  obtain ⟨C, hC, hdist⟩ := W1p.exists_dist_preciseRepresentative_le
    (mu := mu) (ENNReal.natCast_lt_top (finrank ℝ E))
  refine ⟨C, hC, fun {Omega} u x y hxy => ?_⟩
  have h := hdist u hxy
  simp only [ENNReal.div_top, tsub_zero, ENNReal.toNNReal_one, NNReal.coe_one,
    Real.rpow_one] at h
  refine h.trans ?_
  gcongr
  exact W1p.toReal_eLpNorm_gradient_le_norm u (ball_subset_closedBall.trans hxy)

/-- *The local Morrey sup bound.* Let $`n < p \le \infty`, where $`n` is the dimension, and let
$`\alpha = 1 - n / p`. There is a constant $`C > 0`, depending only on $`n`, {lean}`p` and the Haar
measure $`\mu`, such that the following holds. Let $`u \in W^{1,p}(\Omega)`, let $`r > 0` and let
$`x` be a point with $`\operatorname{closedBall}(x, 2 r) \subseteq \Omega`. Then the precise
representative $`u^*` of $`u` satisfies

$`|u^*(x)| \le \|u\|_{L^p(B(x, r))} / \mu(B(x, r))^{1/p} + C \|\nabla u\|_{L^p(B(x, 2r))} r^\alpha`.
-/
theorem W1p.exists_norm_preciseRepresentative_le (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Omega : Opens E} (u : W1p mu Omega p) {x : E} {r : ℝ}, 0 < r →
      closedBall x (2 * r) ⊆ (Omega : Set E) →
        ‖preciseRepresentative mu (W1p.value u) x‖ ≤
          (eLpNorm (W1p.value u) p (mu.restrict (ball x r))).toReal /
              mu.real (ball x r) ^ (1 / p.toReal) +
            C * (eLpNorm (W1p.gradient u) p (mu.restrict (ball x (2 * r)))).toReal *
              r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ) := by
  obtain ⟨C, hC, hdist⟩ := W1p.exists_dist_preciseRepresentative_le (mu := mu) hp
  refine ⟨C, hC, fun {Omega} u x r hr hxr => ?_⟩
  set α : ℝ := (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)
  set f := preciseRepresentative mu (W1p.value u)
  set B := ball x r
  set G := (eLpNorm (W1p.gradient u) p (mu.restrict (ball x (2 * r)))).toReal
  have hBΩ : B ⊆ (Omega : Set E) :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hxr)
  -- Almost everywhere on `B`: `dist (u*(x)) (u(y)) ≤ C ‖∇u‖_{Lᵖ(B(x, 2r))} r^α`.
  have hosc : ∀ᵐ y ∂mu.restrict B, dist (f x) (W1p.value u y) ≤ C * G * r ^ α := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBΩ (W1p.ae_eq_preciseRepresentative u),
      ae_restrict_mem measurableSet_ball] with y hy hyB
    rw [hy]
    have hxy : dist x y ≤ r := (dist_comm x y ▸ mem_ball.1 hyB).le
    have hsub : closedBall x (2 * dist x y) ⊆ (Omega : Set E) :=
      (closedBall_subset_closedBall (by linarith)).trans hxr
    have hN : (eLpNorm (W1p.gradient u) p (mu.restrict (ball x (2 * dist x y)))).toReal ≤ G :=
      Lp.toReal_eLpNorm_restrict_mono (W1p.gradient u) (ball_subset_ball (by linarith))
        (ball_subset_closedBall.trans hxr)
    exact (hdist u hsub).trans (mul_le_mul (mul_le_mul_of_nonneg_left hN hC.le)
      (Real.rpow_le_rpow dist_nonneg hxy (NNReal.coe_nonneg _)) (by positivity)
      (by positivity))
  -- Average the oscillation bound over `B`.
  have havg := norm_le_add_toReal_eLpNorm_div_of_ae_dist_le
    (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    (Measure.restrict_eq_zero.not.2 (measure_ball_pos mu x hr).ne')
    (Lp.eLpNorm_restrict_ne_top (W1p.value u) hBΩ) hosc
  rw [Measure.restrict_apply_univ, ← measureReal_def] at havg
  linarith

/-- *Morrey's sup bound on compact subsets.* If $`n < p \le \infty`, where $`n` is the dimension,
there is a constant $`C`, depending on the compact set $`K \subseteq \Omega` but not on $`u`, such
that the precise representative of every $`u \in W^{1,p}(\Omega)` is bounded by
$`C \|u\|_{W^{1,p}(\Omega)}` on {lean}`K`. -/
theorem W1p.exists_forall_norm_preciseRepresentative_le_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {Omega : Opens E} {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ (Omega : Set E)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : W1p mu Omega p), ∀ x ∈ K,
      ‖preciseRepresentative mu (W1p.value u) x‖ ≤ C * ‖u‖ := by
  set α : ℝ := (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)
  obtain ⟨C, hC, hsup⟩ := W1p.exists_norm_preciseRepresentative_le (mu := mu) hp
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Omega.isOpen hKΩ
  have hr : 0 < R / 2 := half_pos hR
  set m := mu.real (ball (0 : E) (R / 2)) ^ (1 / p.toReal)
  have hm : 0 < m := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (measure_ball_pos mu 0 hr).ne' measure_ball_lt_top.ne) _
  refine ⟨m⁻¹ + C * (R / 2) ^ α, by positivity, fun u x hx => ?_⟩
  have hxr : closedBall x (2 * (R / 2)) ⊆ (Omega : Set E) := by
    rw [mul_div_cancel₀ R two_ne_zero]
    exact (closedBall_subset_cthickening hx R).trans hRK
  have hval : (eLpNorm (W1p.value u) p (mu.restrict (ball x (R / 2)))).toReal ≤ ‖u‖ :=
    (W1p.toReal_eLpNorm_value_le_norm u (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith)).trans hxr))).trans (W1p.norm_value_le u)
  refine (hsup u hr hxr).trans ?_
  rw [mu.addHaar_real_ball_center]
  calc (eLpNorm (W1p.value u) p (mu.restrict (ball x (R / 2)))).toReal / m +
        C * (eLpNorm (W1p.gradient u) p (mu.restrict (ball x (2 * (R / 2))))).toReal *
          (R / 2) ^ α
      ≤ ‖u‖ / m + C * ‖u‖ * (R / 2) ^ α := by
        gcongr
        exact (W1p.toReal_eLpNorm_gradient_le_norm u (ball_subset_closedBall.trans hxr)).trans
          (W1p.norm_gradient_le u)
    _ = (m⁻¹ + C * (R / 2) ^ α) * ‖u‖ := by
        field_simp

/-- *Morrey's embedding on compact subsets, with a uniform constant.* If $`n < p \le \infty`, where
$`n` is the dimension, there is a constant $`C`, depending on the compact set $`K \subseteq \Omega`
but not on $`u`, such that the precise representative of every $`u \in W^{1,p}(\Omega)` is Hölder
continuous on {lean}`K` with exponent $`1 - n / p` and constant $`C \|u\|_{W^{1,p}(\Omega)}`. -/
theorem W1p.exists_forall_holderOnWith_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {Omega : Opens E} {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ (Omega : Set E)) :
    ∃ C : ℝ≥0, ∀ u : W1p mu Omega p, HolderOnWith (C * ‖u‖₊)
      ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal (preciseRepresentative mu (W1p.value u)) K := by
  set α := ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
  obtain ⟨C, hC, hdist⟩ := W1p.exists_dist_preciseRepresentative_le (mu := mu) hp
  obtain ⟨R, hR, hRK⟩ := hK.exists_cthickening_subset_open Omega.isOpen hKΩ
  obtain ⟨M, hM, hsup⟩ :=
    W1p.exists_forall_norm_preciseRepresentative_le_of_isCompact (mu := mu) hp hK hKΩ
  set L := max C (2 * M * (2 / R) ^ (α : ℝ))
  have hL : 0 ≤ L := hC.le.trans (le_max_left _ _)
  refine ⟨L.toNNReal, fun u => HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  set f := preciseRepresentative mu (W1p.value u)
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hL, coe_nnNorm]
  rcases le_or_gt (dist x y) (R / 2) with hd | hd
  · -- Nearby points: the local Morrey inequality on `closedBall x (2 |x - y|) ⊆ Ω`.
    have hxy : closedBall x (2 * dist x y) ⊆ (Omega : Set E) :=
      ((closedBall_subset_cthickening hx _).trans (cthickening_mono (by linarith) K)).trans hRK
    have hN : (eLpNorm (W1p.gradient u) p (mu.restrict (ball x (2 * dist x y)))).toReal ≤ ‖u‖ :=
      (W1p.toReal_eLpNorm_gradient_le_norm u (ball_subset_closedBall.trans hxy)).trans
        (W1p.norm_gradient_le u)
    refine (hdist u hxy).trans ?_
    gcongr
    exact le_max_left _ _
  · -- Distant points: `|f x - f y| ≤ 2 M ‖u‖ ≤ 2 M ‖u‖ (2 |x - y| / R)^α`.
    have hone : 1 ≤ (2 / R * dist x y) ^ (α : ℝ) :=
      Real.one_le_rpow (by rw [div_mul_eq_mul_div, le_div_iff₀ hR]; linarith) α.coe_nonneg
    calc dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * M * ‖u‖ * 1 := by linarith [hsup u x hx, hsup u y hy]
      _ ≤ 2 * M * ‖u‖ * (2 / R * dist x y) ^ (α : ℝ) := by gcongr
      _ = 2 * M * (2 / R) ^ (α : ℝ) * ‖u‖ * dist x y ^ (α : ℝ) := by
          rw [Real.mul_rpow (by positivity) dist_nonneg]
          ring
      _ ≤ L * ‖u‖ * dist x y ^ (α : ℝ) := by gcongr; exact le_max_right _ _

/-- *Morrey's embedding on compact subsets.* If $`n < p \le \infty`, where $`n` is the dimension,
the precise representative of any $`u \in W^{1,p}(\Omega)` is Hölder continuous with exponent
$`1 - n / p` on every compact subset of $`\Omega`. -/
theorem W1p.exists_holderOnWith_preciseRepresentative_of_isCompact
    (hp : (finrank ℝ E : ℝ≥0∞) < p) {Omega : Opens E} (u : W1p mu Omega p) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set E)) :
    ∃ C : ℝ≥0, HolderOnWith C ((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal
      (preciseRepresentative mu (W1p.value u)) K :=
  let ⟨C, hC⟩ := W1p.exists_forall_holderOnWith_preciseRepresentative_of_isCompact
    (mu := mu) hp hK hKΩ
  ⟨C * ‖u‖₊, hC u⟩

/-- *$`W^{1,\infty}` functions are locally Lipschitz.* The precise representative of any
$`u \in W^{1,\infty}(\Omega)` is Lipschitz on every compact subset of $`\Omega`. -/
theorem W1p.exists_lipschitzOnWith_preciseRepresentative_of_isCompact {Omega : Opens E}
    (u : W1p mu Omega ∞) {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set E)) :
    ∃ C : ℝ≥0, LipschitzOnWith C (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨C, hC⟩ := W1p.exists_holderOnWith_preciseRepresentative_of_isCompact
    (ENNReal.natCast_lt_top _) u hK hKΩ
  simp only [ENNReal.div_top, tsub_zero, ENNReal.toNNReal_one] at hC
  exact ⟨C, holderOnWith_one.1 hC⟩

/-- On the whole space, for finite {lean}`p` above the dimension, the precise representative of
$`u \in W^{1,p}(\mathbb{R}^n)` is the canonical Morrey representative
{name}`TauCeti.W1p.morreyRepresentative`: both are continuous and agree with {lean}`u` almost
everywhere. -/
theorem W1p.preciseRepresentative_eq_morreyRepresentative {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (u : W1p mu ⊤ (p : ℝ≥0∞)) (hp : (finrank ℝ E : ℝ≥0) < p) :
    preciseRepresentative mu (W1p.value u) = W1p.morreyRepresentative u hp := by
  have hcont : Continuous (preciseRepresentative mu (W1p.value u)) := by
    rw [← continuousOn_univ]
    simpa using W1p.continuousOn_preciseRepresentative (by exact_mod_cast hp) u
  refine (hcont.ae_eq_iff_eq mu (W1p.continuous_morreyRepresentative u hp)).1 ?_
  have hae : W1p.value u =ᵐ[mu.restrict univ] preciseRepresentative mu (W1p.value u) :=
    W1p.ae_eq_preciseRepresentative u
  rw [Measure.restrict_univ] at hae
  exact hae.symm.trans (W1p.value_ae_eq_morreyRepresentative u hp)

end TauCeti
