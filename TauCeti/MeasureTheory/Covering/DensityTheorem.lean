/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
-- Proof-only: averages over a ball and over a larger set are compared by the ratio of measures.
import TauCeti.MeasureTheory.Integral.Average.Comparison
-- Proof-only: the averages over the closed balls of smaller radius tend to the average over an
-- open ball.
import TauCeti.MeasureTheory.Measure.InterBall

set_option doc.verso true

/-!
# Lebesgue points along concentric balls

Mathlib's {name}`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` states the Lebesgue
differentiation theorem for a uniformly locally doubling measure along arbitrary families of closed
balls shrinking to a point. This file records its most common special case: almost every point $`x`
is a Lebesgue point of a locally integrable function $`f` in the sense that the mean oscillation
$`\frac{1}{\mu(\operatorname{closedBall}(x, r))} \int_{\operatorname{closedBall}(x, r)} \|f - f(x)\|`
tends to zero as $`r \to 0^+` (also in $`\mathbb{R}\ge0\infty` form, and over open balls), and the
analogous statement for the averages of an $`\mathbb{R}\ge0\infty`-valued function whose integral is
finite near every point, over closed balls and over open balls.

The open-ball mean oscillation is reduced to the closed-ball one by doubling: for small $`r`,
$`\mu(\operatorname{closedBall}(x, r)) \le C(\mu, \operatorname{closedBall}(x, r / 2)) \le C(\mu, \operatorname{ball}(x, r))`,
so the mean oscillation over $`\operatorname{ball}(x, r)` is at most $`C` times that over
$`\operatorname{closedBall}(x, r)`. The open-ball statement for averages is reduced to the
closed-ball one by exhaustion: the averages over the closed balls $`\operatorname{closedBall}(x, s)`
tend to the average over the open ball $`\operatorname{ball}(x, r)` as $`s \to r^-`
({name}`MeasureTheory.tendsto_setLAverage_closedBall_nhdsLT` in
{module}`TauCeti.MeasureTheory.Measure.InterBall`).
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace IsUnifLocDoublingMeasure

variable {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] (μ : Measure α)
  [IsUnifLocDoublingMeasure μ] [SecondCountableTopology α] [BorelSpace α]
  [IsLocallyFiniteMeasure μ] [NormedAddCommGroup E]

/-- For $`0 \le K`, the closed balls $`\operatorname{closedBall}(x, r)` centred at {lean}`x` tend to
{lean}`x` along the Vitali family {lean}`vitaliFamily μ K` as $`r \to 0^+`. -/
theorem tendsto_closedBall_self_filterAt {K : ℝ} (hK : 0 ≤ K) (x : α) :
    Tendsto (closedBall x) (𝓝[>] 0) ((vitaliFamily μ K).filterAt x) :=
  tendsto_closedBall_filterAt μ (fun _ => x) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun _ hr => mem_closedBall_self (mul_nonneg hK (le_of_lt hr)))


/-- *Lebesgue differentiation theorem along concentric closed balls.* For a uniformly locally
doubling measure, almost every point $`x` is a Lebesgue point of a locally integrable function
{lean}`f`: the mean oscillation
$`\frac{1}{\mu(\operatorname{closedBall}(x, r))} \int_{\operatorname{closedBall}(x, r)} \|f - f(x)\|`
tends to zero as $`r \to 0^+`. -/
theorem ae_tendsto_average_closedBall_norm_sub {f : α → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(vitaliFamily μ 1).ae_tendsto_average_norm_sub hf] with x hx
  exact hx.comp (tendsto_closedBall_self_filterAt μ zero_le_one x)

/-- *Lebesgue differentiation theorem along concentric open balls.* For a uniformly locally doubling
measure, almost every point $`x` is a Lebesgue point of a locally integrable function {lean}`f` for
open balls: the mean oscillation
$`\frac{1}{\mu(\operatorname{ball}(x, r))} \int_{\operatorname{ball}(x, r)} \|f - f(x)\|` tends to
zero as $`r \to 0^+`. -/
theorem ae_tendsto_average_ball_norm_sub {f : α → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_average_closedBall_norm_sub μ hf] with x hx
  set C : ℝ≥0 := doublingConstant μ
  -- For small `r`, the closed ball `closedBall x r` has finite measure and `f` is integrable on it.
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) < ∞ ∧ IntegrableOn f (closedBall x r) μ :=
    nhdsWithin_le_nhds ((tendsto_closedBall_smallSets x).eventually
      ((μ.finiteAt_nhds x).eventually.and (hf x).eventually))
  -- Doubling at radius `2⁻¹ * r` gives `μ (closedBall x r) ≤ C * μ (ball x r)`.
  have hdouble : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) ≤ C * μ (ball x r) := by
    filter_upwards [eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 2⁻¹)
      (eventually_measure_le_doublingConstant_mul μ), self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    calc μ (closedBall x r) = μ (closedBall x (2 * (2⁻¹ * r))) := by
          rw [mul_inv_cancel_left₀ two_ne_zero]
      _ ≤ C * μ (closedBall x (2⁻¹ * r)) := hr x
      _ ≤ C * μ (ball x r) := by grw [closedBall_subset_ball (by linarith : 2⁻¹ * r < r)]
  have hx' := hx.const_mul (C : ℝ)
  rw [mul_zero] at hx'
  refine squeeze_zero' (Eventually.of_forall fun r => average_nonneg fun _ => norm_nonneg _) ?_ hx'
  filter_upwards [hsmall, hdouble] with r ⟨hfin, hint⟩ hr
  have hint' : IntegrableOn (fun y => ‖f y - f x‖) (closedBall x r) μ :=
    (hint.sub (integrableOn_const hfin.ne)).norm
  -- The ratio of the measures of `closedBall x r` and `ball x r` is at most `C`.
  have hratio : μ.real (closedBall x r) / μ.real (ball x r) ≤ C := by
    refine div_le_of_le_mul₀ measureReal_nonneg C.coe_nonneg ?_
    have hball : μ (ball x r) ≠ ∞ :=
      ne_top_of_le_ne_top hfin.ne (measure_mono ball_subset_closedBall)
    simpa [measureReal_def, ENNReal.toReal_mul] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hball) hr
  calc ⨍ y in ball x r, ‖f y - f x‖ ∂μ
      ≤ μ.real (closedBall x r) / μ.real (ball x r) * ⨍ y in closedBall x r, ‖f y - f x‖ ∂μ :=
        TauCeti.setAverage_le_div_mul_setAverage_of_subset ball_subset_closedBall hfin.ne hint'
          (Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ C * ⨍ y in closedBall x r, ‖f y - f x‖ ∂μ :=
        mul_le_mul_of_nonneg_right hratio (average_nonneg fun _ => norm_nonneg _)

/-- *Lebesgue differentiation theorem along concentric closed balls, for
$`\mathbb{R}\ge0\infty`-valued functions.* For a uniformly locally doubling measure and an a.e.
measurable {lean}`f` whose integral is finite near every point (that is, {lean}`μ.withDensity f` is
locally finite), the averages
$`\frac{1}{\mu(\operatorname{closedBall}(x, r))} \int_{\operatorname{closedBall}(x, r)} f` tend to
$`f(x)` as $`r \to 0^+` for almost every $`x`. -/
theorem ae_tendsto_setLAverage_closedBall {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    [IsLocallyFiniteMeasure (μ.withDensity f)] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍⁻ y in closedBall x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [(vitaliFamily μ 1).ae_tendsto_rnDeriv (μ.withDensity f),
    Measure.rnDeriv_withDensity₀ μ hf] with x hx h'x
  rw [← h'x]
  refine (hx.comp (tendsto_closedBall_self_filterAt μ zero_le_one x)).congr fun r => ?_
  rw [Function.comp_apply, setLAverage_eq, withDensity_apply _ measurableSet_closedBall]

/-- *Lebesgue differentiation theorem along concentric closed balls, in $`\mathbb{R}\ge0\infty`
form.* For a uniformly locally doubling measure and a locally integrable {lean}`f`, for almost every
$`x` the ratio
$`\left(\int_{\operatorname{closedBall}(x, r)} \|f - f(x)\|\right) / \mu(\operatorname{closedBall}(x, r))`
tends to zero as $`r \to 0^+`.
-/
theorem ae_tendsto_lintegral_closedBall_eNorm_sub_div {f : α → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => (∫⁻ y in closedBall x r, ‖f y - f x‖ₑ ∂μ) / μ (closedBall x r))
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [(vitaliFamily μ 1).ae_tendsto_lintegral_eNorm_sub_div hf] with x hx
  exact hx.comp (tendsto_closedBall_self_filterAt μ zero_le_one x)

/-- *Lebesgue differentiation theorem along concentric open balls, for
$`\mathbb{R}\ge0\infty`-valued functions.* For a uniformly locally doubling measure and an a.e.
measurable {lean}`f` whose integral is finite near every point (that is, {lean}`μ.withDensity f` is
locally finite), the averages
$`\frac{1}{\mu(\operatorname{ball}(x, r))} \int_{\operatorname{ball}(x, r)} f` tend to $`f(x)` as
$`r \to 0^+` for almost every $`x`.
-/
theorem ae_tendsto_setLAverage_ball {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    [IsLocallyFiniteMeasure (μ.withDensity f)] :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍⁻ y in ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_setLAverage_closedBall μ hf] with x hx
  -- The integral of `f` is finite on some ball `ball x ε`.
  obtain ⟨ε, hε, hεfin⟩ : ∃ ε > 0, ∫⁻ y in ball x ε, f y ∂μ ≠ ∞ := by
    obtain ⟨s, hs, hsfin⟩ := (μ.withDensity f).finiteAt_nhds x
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨ε, hε, ?_⟩
    rw [← withDensity_apply f measurableSet_ball]
    exact ((measure_mono hεs).trans_lt hsfin).ne
  -- For small `r` the average over `ball x r` is a limit of averages over closed balls of smaller
  -- radius, so it suffices that the averages over `ball x r` eventually lie in each closed
  -- neighbourhood `V` of `f x`. Those over `closedBall x s` lie in `V` for all `s ∈ (0, δ)`, and
  -- for `r < δ` they tend to the average over `ball x r` as `s → r⁻`.
  rw [(closed_nhds_basis (f x)).tendsto_right_iff]
  rintro V ⟨hV, hVc⟩
  obtain ⟨δ, hδ, hδV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx hV)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with r hr
  refine hVc.mem_of_tendsto (tendsto_setLAverage_closedBall_nhdsLT (.inr (ne_top_of_le_ne_top
    hεfin (lintegral_mono_set (ball_subset_ball (hr.2.le.trans (min_le_right _ _))))))) ?_
  filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
  exact hδV ⟨hs.1, hs.2.trans (hr.2.trans_le (min_le_left _ _))⟩

end IsUnifLocDoublingMeasure
