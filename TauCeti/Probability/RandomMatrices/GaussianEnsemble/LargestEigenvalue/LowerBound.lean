/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.Principle
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Rate
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.Probability.Distributions.BetaGas.Normalizability
import TauCeti.Probability.Distributions.BetaGas.OneParticle
import TauCeti.Probability.Distributions.BetaGas.Semicircle
import TauCeti.Probability.Distributions.Semicircle.LogPotential
import scripts.DocRoles

set_option doc.verso true

/-!
# The lower bound for one particle above the bulk of the Gaussian beta gas

For the Gaussian beta gas of $`N` particles, with weight
$`\exp\left(-\frac{\beta N}{4} \sum_i x_i^2\right) \prod_{i<j} |x_i - x_j|^{\beta}`, the largest
particle satisfies a large deviation principle at speed $`N` with rate
$`J_{\beta}(x) = \frac{\beta}{2} \int_2^x \sqrt{t^2 - 4}\, dt` for $`x \ge 2` and $`+\infty` below
$`2` (Anderson–Guionnet–Zeitouni, Theorem 2.6.6). This file proves the estimate behind the lower
bound of that principle: for $`2 \le M < x` and $`\varepsilon > 0`, one of the $`N = n + 1`
particles lies in $`(x, x + \delta)` while the others lie below $`M` with probability at least
$`(Z'_n / Z_N)\, \delta \exp(-(\beta N / 4)(x + \delta)^2) \exp(\beta (n (\int \log|x - u| \, d\sigma(u) - \varepsilon) - 1/2)) / 2`
for large $`n`, where $`Z_N` is the partition function of the $`N`-particle Gaussian gas, $`Z'_n`
that of the $`n`-particle gas with potential $`((n + 1) / n) s^2 / 2`, and $`\sigma` the standard
semicircle law.

The proof is that of Anderson, Guionnet and Zeitouni. Split one particle $`t` off the gas of
$`N = n + 1` particles
({name}`TauCeti.Probability.betaGasMeasure_sq_div_two_setOf_zero_mem_tail_mem`). This writes the
probability as an integral over $`t` and over a configuration $`y` of the $`n`-particle Gaussian
gas, the other $`n` particles being the dilated $`\sqrt{n / (n + 1)}\, y_j`. Let $`t` lie in
$`(x, x + \delta)` while the undilated particles satisfy $`y_j \le M`, for some $`M` with
$`2 \le M < x`; then the dilated particles also lie below $`M`, so $`t` is the largest particle. As
$`x - y_j > 0`, the interaction $`\prod_j |t - \sqrt{n/(n+1)}\, y_j|^{\beta}` is at least
$`\exp(\beta \sum_j \log(x - y_j) - \beta / 2)`. Under the $`n`-particle gas the empirical measure
of the $`y_j` concentrates on the semicircle law $`\sigma`, so $`\sum_j \log(x - y_j)` is at least
$`n (\int \log|x - u| \, d\sigma(u) - \varepsilon)` with probability tending to $`1`
({name}`TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_sum_le`). The semicircle
logarithmic potential off the support
({name}`TauCeti.Probability.integral_log_abs_sub_semicircleReal_zero_one_of_two_le_abs`) turns
$`\beta/2 - (\beta/4) x^2 + \beta \int \log|x-u| \, d\sigma(u)` into $`-J_{\beta}(x)`.

The estimate takes one input as a hypothesis: some particle of the $`n`-particle gas exceeds $`M`
with probability tending to $`0`. For every $`M > 2` this is the convergence in probability of the
largest particle to the edge $`2`; at $`\beta = 1` and $`\beta = 2` it is
{name (scope := "TauCeti.Probability.RandomMatrices.GaussianEnsemble.EdgeLimit")}`TauCeti.Probability.tendsto_betaGasMeasure_sq_div_two_setOf_exists_lt`,
as the largest particle of the gas then has the law of the largest eigenvalue of the Gaussian
orthogonal or unitary ensemble.

Since the probability in the estimate is at most $`1`, the same bound, with $`x \downarrow 2`, shows
that $`N^{-1} \log (Z'_n / Z_N) \le \beta / 2 + o(1)` under the edge input alone
({forward}`TauCeti.Probability.eventually_log_betaGasPartitionFunction_sq_div_two_div_le`). This is
the upper half of the limit of $`N^{-1} \log (Z'_n / Z_N)` (their Lemma 2.6.7). The bound for one
particle near the bulk completes it, for every $`\beta > 0`, in
{name (scope := "TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.UpperBound")}`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`.
Given that limit, the estimate becomes the asymptotic lower bound
$`\exp(N(\beta/2 - (\beta/4)(x+\delta)^2 + \beta(\int \log|x-u|\, d\sigma(u) - \varepsilon)) + o(N))`
({forward}`TauCeti.Probability.le_liminf_log_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo`). The
local lower bound of the principle uses the limit, so it is proved after it, in
{name (scope := "TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Principle")}`TauCeti.Probability.le_liminf_log_map_iSup_betaGasMeasure_sq_div_two_of_mem_nhds`.

## Main results

* {forward}`TauCeti.Probability.ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo`: the
  finite-$`N` lower bound for the probability that the first particle lies in $`(x, x + \delta)` and
  the others lie below $`M`.
* {forward}`TauCeti.Probability.eventually_ofReal_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo`:
  the same lower bound for large $`n`, through the semicircle logarithmic potential, if some
  particle exceeds $`M` with probability tending to $`0`.
* {forward}`TauCeti.Probability.le_liminf_log_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo`: the
  asymptotic lower bound at speed $`N`, given the limit of $`N^{-1} \log (Z'_n / Z_N)`.
* {forward}`TauCeti.Probability.eventually_log_betaGasPartitionFunction_sq_div_two_div_le`: the
  upper half of the limit of $`N^{-1} \log (Z'_n / Z_N)`.
* {forward}`TauCeti.Probability.toReal_gaussianLargestEigenvalueRate_eq_integral_log`: the rate
  through the semicircle logarithmic potential: for $`\beta \ge 0` and $`x \ge 2`, the real value
  ({name}`ENNReal.toReal`) of $`J_{\beta}(x)` is
  $`(\beta/4) x^2 - \beta/2 - \beta \int \log|x-u|\, d\sigma(u)`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press (2010), §2.6.2, Theorem 2.6.6 and Lemma 2.6.7.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {β : ℝ}

/-! ### The finite-$`N` lower bound -/

/-- The interaction of a particle $`t > x` with {lean}`n` particles below {lean}`M`, for
$`0 \le M < x`, after the dilation by {forward_lean}`c = √(n / (n + 1))`:
$`\prod_j |t - c y_j|^{\beta} \ge \exp(\beta(\sum_j \log(x - y_j) - 1/2))`. The dilation costs at
most {lean}`exp (-β / 2)`, as $`n \log c \ge -1 / 2`. -/
private theorem exp_mul_sum_log_sub_le_prod_abs_sub_rpow (hβ : 0 < β) {n : ℕ} {x M t : ℝ}
    (hM : 0 ≤ M) (hMx : M < x) (ht : x < t) {y : Fin n → ℝ} (hy : ∀ j, y j ≤ M) :
    exp (β * (∑ j, log (x - y j) - 1 / 2)) ≤ ∏ j, |t - √(n / (n + 1) : ℝ) * y j| ^ β := by
  set c := √(n / (n + 1) : ℝ)
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc1 : c ≤ 1 := sqrt_le_one.2 (div_le_one_of_le₀ (by linarith) (by positivity))
  have hx : 0 < x := hM.trans_lt hMx
  -- `n log c ≥ -1 / 2`, as `log (n + 1) - 1 / n ≤ log n`.
  have hlogc : -(1 / 2 : ℝ) ≤ n * log c := by
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    have h := log_sub_one_div_le_log (a := n + 1) (by positivity) (Nat.cast_nonneg n) le_rfl
    have h1 : (n : ℝ) * (1 / n) = 1 := by field_simp
    rw [log_sqrt (by positivity), log_div (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
  have hfac (j : Fin n) : exp (β * (log c + log (x - y j))) ≤ |t - c * y j| ^ β := by
    have hn : (0 : ℝ) < n := by have := j.pos; positivity
    have hcpos : 0 < c := sqrt_pos.2 (by positivity)
    have hxy : 0 < x - y j := by linarith [hy j]
    rw [← log_mul hcpos.ne' hxy.ne', mul_comm β, ← rpow_def_of_pos (by positivity)]
    refine rpow_le_rpow (by positivity) ?_ hβ.le
    rw [abs_of_pos (by nlinarith [hy j, ht, hx, hc0, hc1])]
    nlinarith [ht, hx, hc1]
  calc exp (β * (∑ j, log (x - y j) - 1 / 2)) ≤ exp (β * (n * log c + ∑ j, log (x - y j))) := by
        gcongr
        linarith [hlogc]
    _ = ∏ j, exp (β * (log c + log (x - y j))) := by
        rw [← exp_sum, Finset.sum_congr rfl fun j _ ↦ mul_add β _ _, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          mul_add, mul_left_comm]
    _ ≤ ∏ j, |t - c * y j| ^ β :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) fun j _ ↦ hfac j

/-- *The finite-$`N` lower bound for the right tail* (Anderson, Guionnet and Zeitouni, proof of
Theorem 2.6.6). Let $`\beta > 0` and $`0 \le M < x`, and let {lean}`E` be a measurable set of
configurations of {lean}`n` particles that all lie below {lean}`M` and satisfy
$`a \le \sum_j \log(x - y_j)`. Then the first particle of the $`(n + 1)`-particle Gaussian beta gas
lies in $`(x, x + \delta)` while the others lie below {lean}`M` with probability at least
$`(Z' / Z) \delta \exp (-(\beta (n + 1) / 4) (x + \delta)^2) \exp (\beta (a - 1 / 2)) P(E)`, where
$`Z` is the partition function of the $`(n + 1)`-particle gas, $`Z'` that of the {lean}`n`-particle
gas with potential $`((n + 1) / n) s^2 / 2`, and $`P` the {lean}`n`-particle Gaussian gas. -/
theorem ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo (hβ : 0 < β) {n : ℕ}
    {x M δ a : ℝ} (hM : 0 ≤ M) (hMx : M < x) {E : Set (Fin n → ℝ)}
    (hE : MeasurableSet E) (hEM : ∀ y ∈ E, ∀ j, y j ≤ M)
    (ha : ∀ y ∈ E, a ≤ ∑ j, log (x - y j)) :
    ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) * δ *
          exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (a - 1 / 2))) *
        betaGasMeasure n β (fun s ↦ s ^ 2 / 2) E ≤
      betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
        {z | z 0 ∈ Ioo x (x + δ) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, y j ≤ M}} := by
  have hB : MeasurableSet {y : Fin n → ℝ | ∀ j, y j ≤ M} := measurableSet_Iic
  set c := √(n / (n + 1) : ℝ)
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 ≤ q := div_nonneg (betaGasPartitionFunction_nonneg _ _ _)
    (betaGasPartitionFunction_nonneg _ _ _)
  -- For `δ ≤ 0` the left side is `0`.
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hq hδ) (exp_pos _).le) (exp_pos _).le), zero_mul]
    exact bot_le
  have hc0 : 0 ≤ c := sqrt_nonneg _
  have hc1 : c ≤ 1 := sqrt_le_one.2 (div_le_one_of_le₀ (by linarith) (by positivity))
  have hx : 0 < x := hM.trans_lt hMx
  -- The interaction of a particle in `(x, x + δ)` with a configuration of `E`.
  have hkey (y : Fin n → ℝ) (hy : y ∈ E) (t : ℝ) (ht : t ∈ Ioo x (x + δ)) :
      exp (β * (a - 1 / 2)) ≤ ∏ j, |t - c * y j| ^ β :=
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ha y hy]) hβ.le)).trans
      (exp_mul_sum_log_sub_le_prod_abs_sub_rpow hβ hM hMx ht.1 (hEM y hy))
  -- `c yⱼ ≤ M` is a convex combination of `yⱼ ≤ M` and `0 ≤ M`.
  have hsub : E ⊆ (c • ·) ⁻¹' {y : Fin n → ℝ | ∀ j, y j ≤ M} := fun y hy j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg hc0 (sub_nonneg.2 (hEM y hy j)), mul_nonneg (sub_nonneg.2 hc1) hM]
  rw [betaGasMeasure_sq_div_two_setOf_zero_mem_tail_mem hβ measurableSet_Ioo hB]
  calc ENNReal.ofReal (q * δ * exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (a - 1 / 2))) *
        betaGasMeasure n β (fun s ↦ s ^ 2 / 2) E
      = ∫⁻ _ in Ioo x (x + δ), ENNReal.ofReal (q * exp (-(β * (n + 1) / 4) * (x + δ) ^ 2)) *
          ∫⁻ _ in E, ENNReal.ofReal (exp (β * (a - 1 / 2)))
            ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) := by
        rw [setLIntegral_const, setLIntegral_const, volume_Ioo, add_sub_cancel_left,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hq]
        ring
    _ ≤ _ := by
        refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ mul_le_mul' ?_ ?_
        · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hq)
          refine exp_le_exp.2 ?_
          have : t ^ 2 ≤ (x + δ) ^ 2 := pow_le_pow_left₀ (by linarith [ht.1, hx]) ht.2.le 2
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ β * (n + 1))]
        · refine (setLIntegral_mono' hE fun y hy ↦ ENNReal.ofReal_le_ofReal (hkey y hy t ht)).trans
            (lintegral_mono_set hsub)

/-! ### The lower bound for large $`n` -/

/-- For $`2 \le M < x`, the truncation {forward_lean}`min (log (x + 2)) (log (max (x - u) (x - M)))`
is a bounded continuous minorant of $`\log (x - u)` on $`(-\infty, M]`. It agrees with
$`\log |x - u|` on the support $`[-2, 2]` of the semicircle law, so it has the same semicircle
integral. -/
private theorem exists_continuous_le_log_sub_integral_semicircleReal_eq {x M : ℝ} (h2M : 2 ≤ M)
    (hMx : M < x) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∃ C, ∀ u, ‖φ u‖ ≤ C) ∧ (∀ u ≤ M, φ u ≤ log (x - u)) ∧
      ∫ u, φ u ∂semicircleReal 0 1 = ∫ u, log |x - u| ∂semicircleReal 0 1 := by
  have hxM : 0 < x - M := by linarith
  refine ⟨fun u ↦ min (log (x + 2)) (log (max (x - u) (x - M))),
    continuous_const.min ((continuous_const.sub continuous_id).max continuous_const |>.log
      fun u ↦ (hxM.trans_le (le_max_right _ _)).ne'),
    ⟨|log (x + 2)| + |log (x - M)|, fun u ↦ ?_⟩, fun u hu ↦ ?_, ?_⟩
  · have h1 : min (log (x + 2)) (log (max (x - u) (x - M))) ≤ log (x + 2) := min_le_left _ _
    have h2 : min (log (x + 2)) (log (x - M)) ≤ min (log (x + 2)) (log (max (x - u) (x - M))) :=
      min_le_min le_rfl (log_le_log hxM (le_max_right _ _))
    have h3 : -(|log (x + 2)| + |log (x - M)|) ≤ min (log (x + 2)) (log (x - M)) :=
      le_min (by linarith [neg_abs_le (log (x + 2)), abs_nonneg (log (x - M))])
        (by linarith [neg_abs_le (log (x - M)), abs_nonneg (log (x + 2))])
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h3.trans h2, by linarith [le_abs_self (log (x + 2)), abs_nonneg (log (x - M))]⟩
  · refine (min_le_right _ _).trans_eq ?_
    rw [max_eq_left (by linarith)]
  · refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with u hu
    simp only [NNReal.coe_one, sqrt_one, mul_one, zero_sub, zero_add, mem_Icc] at hu
    have hxu : 0 < x - u := by linarith
    rw [max_eq_left (by linarith), min_eq_right (log_le_log hxu (by linarith)), abs_of_pos hxu]

/-- The good event of the bound for one particle above the bulk. If some particle of the Gaussian
gas exceeds {lean}`M` with probability tending to $`0`, then for a bounded continuous {lean}`φ` with
$`a < \int \varphi \, d\sigma`, the $`n` particles all lie below {lean}`M` and satisfy
$`n a < \sum_j \varphi(y_j)` with probability at least $`1 / 2` for large $`n`: some particle
exceeds {lean}`M`, or the linear statistic of {lean}`φ` is at most $`n a`, with probability tending
to $`0`. -/
private theorem eventually_one_half_le_betaGasMeasure_sq_div_two_setOf_forall_le (hβ : 0 < β)
    {M : ℝ} (hM : Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0)) {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ u, ‖φ u‖ ≤ C)
    {a : ℝ} (ha : a < ∫ u, φ u ∂semicircleReal 0 1) :
    ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤
      betaGasMeasure n β (fun s ↦ s ^ 2 / 2) {y | (∀ j, y j ≤ M) ∧ n * a < ∑ j, φ (y j)} := by
  have (n : ℕ) : IsProbabilityMeasure (betaGasMeasure n β fun s ↦ s ^ 2 / 2) :=
    isProbabilityMeasure_betaGasMeasure n β _ (integrable_betaGasWeight_quadratic n hβ)
  set A : ∀ n : ℕ, Set (Fin n → ℝ) := fun n ↦ {y | ∃ j, M < y j} ∪ {y | ∑ j, φ (y j) ≤ n * a}
  have hA : Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2) (A n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using
        hM.add (tendsto_betaGasMeasure_sq_div_two_setOf_sum_le hβ hφ hC ha))
      (fun _ ↦ bot_le) fun _ ↦ measure_union_le _ _
  filter_upwards [(tendsto_order.1 hA).2 (1 / 2) (by norm_num)] with n hn
  have hcompl : (A n)ᶜ = {y : Fin n → ℝ | (∀ j, y j ≤ M) ∧ n * a < ∑ j, φ (y j)} := by
    ext y
    simp [A, not_exists, not_lt]
  have hAm : MeasurableSet (A n) :=
    (by measurability : MeasurableSet {y : Fin n → ℝ | ∃ j, M < y j}).union
      (measurableSet_le (by fun_prop) measurable_const)
  rw [← hcompl, prob_compl_eq_one_sub hAm]
  calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
    _ ≤ 1 - betaGasMeasure n β (fun s ↦ s ^ 2 / 2) (A n) := tsub_le_tsub_left hn.le 1

/-- *The lower bound for one particle above the bulk, eventually.* Let $`\beta > 0` and
$`2 \le M < x`, and assume that some particle of the $`n`-particle Gaussian beta gas exceeds
{lean}`M` with probability tending to $`0`. For $`\varepsilon > 0`, eventually in $`n` the first of
$`n + 1` particles lies in $`(x, x + \delta)` while the others lie below {lean}`M` with probability
at least
$`(Z' / Z)\, \delta \exp(-(\beta (n + 1) / 4)(x + \delta)^2) \exp(\beta (n (\int \log|x - u| \, d\sigma(u) - \varepsilon) - 1/2)) / 2`,
where $`Z` is the partition function of the $`(n + 1)`-particle Gaussian gas, $`Z'` that of the
$`n`-particle gas with potential $`((n + 1) / n) s^2 / 2`, and $`\sigma` the standard semicircle
law: the finite-$`N` lower bound applies on the good event, which has probability at least $`1 / 2`.
-/
theorem eventually_ofReal_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo (hβ : 0 < β)
    {x M δ ε : ℝ} (h2M : 2 ≤ M) (hMx : M < x)
    (hM : Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) * δ *
            exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) *
              exp (β * (n * ((∫ u, log |x - u| ∂semicircleReal 0 1) - ε) - 1 / 2)) * (1 / 2)) ≤
        betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Ioo x (x + δ) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, y j ≤ M}} := by
  obtain ⟨φ, hφc, ⟨C, hφb⟩, hφle, hφσ⟩ :=
    exists_continuous_le_log_sub_integral_semicircleReal_eq h2M hMx
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  have hgood := eventually_one_half_le_betaGasMeasure_sq_div_two_setOf_forall_le hβ hM hφc
    hφb (a := I - ε) (by rw [hφσ]; linarith)
  filter_upwards [hgood] with n hn
  have hmain := ofReal_mul_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ (δ := δ)
    (a := n * (I - ε)) (E := {y : Fin n → ℝ | (∀ j, y j ≤ M) ∧ n * (I - ε) < ∑ j, φ (y j)})
    (by linarith) hMx (by measurability) (fun y hy ↦ hy.1)
    fun y hy ↦ hy.2.le.trans (Finset.sum_le_sum fun j _ ↦ hφle _ (hy.1 j))
  rw [ENNReal.ofReal_mul' (by norm_num), ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]
  exact (mul_le_mul_of_nonneg_left hn bot_le).trans hmain

/-- The exponent of the finite-$`N` lower bound, normalized by $`N = n + 1`: for
$`r = N^{-1} \log q + N^{-1} (\log \delta - \beta / 2 + \log (1 / 2)) + \beta a n / N - (\beta / 4) (x + \delta)^2`,
$`\exp (N r) = q \delta \exp (-(\beta N / 4) (x + \delta)^2) \exp (\beta (n a - 1 / 2)) / 2`. -/
private theorem exp_div_inv_natCast_add_one_eq {n : ℕ} {q δ a x : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    exp ((log q / (n + 1) + (log δ - β / 2 + log (1 / 2)) / (n + 1) + β * a * (n / (n + 1)) -
        β / 4 * (x + δ) ^ 2) / (((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) =
      q * δ * exp (-(β * (n + 1) / 4) * (x + δ) ^ 2) * exp (β * (n * a - 1 / 2)) * (1 / 2) := by
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hlin : (log q / (n + 1) + (log δ - β / 2 + log (1 / 2)) / (n + 1) +
      β * a * (n / (n + 1)) - β / 4 * (x + δ) ^ 2) * (n + 1) = log q + log δ + log (1 / 2) +
        (-(β * (n + 1) / 4) * (x + δ) ^ 2) + β * (n * a - 1 / 2) := by
    field_simp
    ring
  push_cast
  rw [div_inv_eq_mul, hlin]
  simp only [exp_add, exp_log hq, exp_log hδ, exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- *The asymptotic lower bound for one particle above the bulk.* Let $`\beta > 0` and
$`2 \le M < x`, and assume that the normalized ratio $`N^{-1} \log (Z'_n / Z_N)` of partition
functions tends to $`\beta / 2` and that some particle of the $`n`-particle Gaussian beta gas
exceeds {lean}`M` with probability tending to $`0`. Here $`Z_N` is the partition function of the
$`N = n + 1`-particle Gaussian gas and $`Z'_n` that of the $`n`-particle gas with potential
$`((n + 1) / n) s^2 / 2`; the limit holds under the edge limit, by
{name (scope := "TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.UpperBound")}`TauCeti.Probability.tendsto_log_betaGasPartitionFunction_sq_div_two_div`.
Then for $`\delta > 0` and $`\varepsilon > 0`, the first of the $`N` particles lies in
$`(x, x + \delta)` while the others lie below {lean}`M` with probability at least
$`\exp(N(\beta/2 - (\beta/4)(x+\delta)^2 + \beta(\int \log|x-u|\, d\sigma(u) - \varepsilon)) + o(N))`,
where $`\sigma` is the standard semicircle law. -/
theorem le_liminf_log_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo (hβ : 0 < β)
    (hZ : Tendsto (fun n : ℕ ↦
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1)) atTop (𝓝 (β / 2)))
    {x M δ ε : ℝ} (h2M : 2 ≤ M) (hMx : M < x)
    (hM : Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0)) (hδ : 0 < δ) (hε : 0 < ε) :
    ((β / 2 - β / 4 * (x + δ) ^ 2 +
        β * ((∫ u, log |x - u| ∂semicircleReal 0 1) - ε) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2)
          {z | z 0 ∈ Ioo x (x + δ) ∧ Fin.tail z ∈ {y : Fin n → ℝ | ∀ j, y j ≤ M}})) atTop := by
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  -- The normalized logarithm of the eventual lower bound is `r n`.
  set r : ℕ → ℝ := fun n ↦
    log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1) +
      (log δ - β / 2 + log (1 / 2)) / (n + 1) + β * (I - ε) * (n / (n + 1)) -
        β / 4 * (x + δ) ^ 2 with hr_def
  have hr : Tendsto r atTop (𝓝 (β / 2 - β / 4 * (x + δ) ^ 2 + β * (I - ε))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (log δ - β / 2 + log (1 / 2)) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (β * (I - ε))
    convert ((hZ.add h1).add h2).sub_const (β / 4 * (x + δ) ^ 2) using 2
    ring
  refine TauCeti.ENNReal.le_liminf_coe_mul_log_of_ofReal_exp_div_le
    (.of_forall fun n ↦ by positivity)
    ((eventually_ofReal_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ h2M hMx hM hε
      (δ := δ)).mono fun n hn ↦ le_of_eq_of_le ?_ hn) hr
  simp only [hr_def]
  rw [exp_div_inv_natCast_add_one_eq (betaGasPartitionFunction_sq_div_two_div_pos n hβ) hδ]

/-! ### The upper half of the limit of the ratio of partition functions -/

/-- The exponent per particle
$`(\beta/4)(x+\delta)^2 - \beta(\int \log|x-u|\, d\sigma(u) - \varepsilon)` of the bound on
$`N^{-1} \log (Z'_n / Z_N)`, at $`\delta = \varepsilon = x - 2`, tends to $`\beta / 2` as
$`x \downarrow 2`: the semicircle logarithmic potential is continuous at the edge $`2`, where it
equals $`1 / 2`. -/
private theorem tendsto_sq_sub_integral_log_abs_sub :
    Tendsto (fun x : ℝ ↦ β / 4 * (x + (x - 2)) ^ 2 -
      β * ((∫ u, log |x - u| ∂semicircleReal 0 1) - (x - 2))) (𝓝[>] 2) (𝓝 (β / 2)) := by
  set F : ℝ → ℝ := fun x ↦ x ^ 2 / 4 - 1 / 2 - |x| * √(x ^ 2 - 4) / 4 +
    log ((|x| + √(x ^ 2 - 4)) / 2) with hF_def
  have hF : ContinuousAt F 2 :=
    (by fun_prop : ContinuousAt (fun x : ℝ ↦ x ^ 2 / 4 - 1 / 2 - |x| * √(x ^ 2 - 4) / 4) 2).add
      (ContinuousAt.log (by fun_prop) (by norm_num))
  have hF2 : F 2 = 1 / 2 := by
    simp only [hF_def]
    norm_num
  have hI : Tendsto (fun x : ℝ ↦ ∫ u, log |x - u| ∂semicircleReal 0 1) (𝓝[>] 2) (𝓝 (1 / 2)) := by
    refine (hF2 ▸ hF.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 2 < x)
    rw [integral_log_abs_sub_semicircleReal_zero_one_of_two_le_abs
      (by rw [abs_of_pos (by linarith)]; linarith)]
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 2) (𝓝 2) := tendsto_id.mono_left nhdsWithin_le_nhds
  convert (((hid.add (hid.sub_const 2)).pow 2).const_mul (β / 4)).sub
    ((hI.sub (hid.sub_const 2)).const_mul β) using 2
  ring

/-- *The normalized logarithm of the ratio of partition functions is at most $`\beta / 2 + o(1)`*
(Anderson, Guionnet and Zeitouni, Lemma 2.6.7, upper half). Let $`\beta > 0`, and assume that the
largest particle of the $`n`-particle Gaussian beta gas exceeds any $`M > 2` with probability
tending to $`0`. Then for every $`\eta > 0`, eventually
$`N^{-1} \log (Z'_n / Z_N) \le \beta / 2 + \eta`, where $`Z_N` is the partition function of the
$`N = n + 1`-particle Gaussian gas and $`Z'_n` that of the $`n`-particle gas with potential
$`((n + 1) / n) s^2 / 2`. The probability in the eventual lower bound for one particle in
$`(x, x + \delta)` is at most $`1`, which bounds $`N^{-1} \log (Z'_n / Z_N)` above by the exponent
per particle $`(\beta/4)(x+\delta)^2 - \beta(\int \log|x-u|\, d\sigma(u) - \varepsilon)` plus
$`O(1 / N)`; that exponent tends to $`\beta / 2` as $`x \downarrow 2` and
$`\delta, \varepsilon \downarrow 0`. -/
theorem eventually_log_betaGasPartitionFunction_sq_div_two_div_le (hβ : 0 < β)
    (hedge : ∀ M > 2, Tendsto (fun n ↦ betaGasMeasure n β (fun s ↦ s ^ 2 / 2)
      {y | ∃ j, M < y j}) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      log (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
        betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)) / (n + 1) ≤ β / 2 + η := by
  -- Choose `x > 2` with `(β / 4) (x + δ)² - β (I(x) - ε) < β / 2 + η` for `δ = ε = x - 2`.
  obtain ⟨x, hgx, hx⟩ := ((tendsto_order.1 (tendsto_sq_sub_integral_log_abs_sub (β := β))).2
    (β / 2 + η) (by linarith)).and self_mem_nhdsWithin |>.exists
  set I := ∫ u, log |x - u| ∂semicircleReal 0 1
  set δ := x - 2
  have hδ : 0 < δ := sub_pos.2 hx
  set s : ℕ → ℝ := fun n ↦ (log 2 - log δ + β / 2) / (n + 1) + β / 4 * (x + δ) ^ 2 -
    β * (I - δ) * (n / (n + 1)) with hs_def
  have hs : Tendsto s atTop (𝓝 (β / 4 * (x + δ) ^ 2 - β * (I - δ))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (log 2 - log δ + β / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (β * (I - δ))
    convert (h1.add_const (β / 4 * (x + δ) ^ 2)).sub h2 using 2
    simp
  filter_upwards [eventually_ofReal_le_betaGasMeasure_sq_div_two_setOf_zero_mem_Ioo hβ
    (x := x) (M := (2 + x) / 2) (δ := δ) (by linarith) (by linarith) (hedge _ (by linarith)) hδ,
    (tendsto_order.1 hs).2 _ hgx] with n hn hsn
  have : IsProbabilityMeasure (betaGasMeasure (n + 1) β fun s ↦ s ^ 2 / 2) :=
    isProbabilityMeasure_betaGasMeasure (n + 1) β _ (integrable_betaGasWeight_quadratic (n + 1) hβ)
  set q := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
    betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2)
  have hq : 0 < q := betaGasPartitionFunction_sq_div_two_div_pos n hβ
  -- The probability in the lower bound is at most `1`, so its normalized exponent is at most `0`.
  have hle := ENNReal.ofReal_le_one.1 (hn.trans prob_le_one)
  rw [← exp_div_inv_natCast_add_one_eq (a := I - δ) hq hδ, exp_le_one_iff,
    div_le_iff₀ (by positivity), zero_mul] at hle
  have h2 : (log δ - β / 2 + log (1 / 2)) / (n + 1) = -((log 2 - log δ + β / 2) / (n + 1)) := by
    rw [one_div, log_inv]
    ring
  simp only [hs_def] at hsn
  linarith

/-! ### The rate through the semicircle logarithmic potential -/

/-- *The rate through the semicircle logarithmic potential.* For $`\beta \ge 0` and $`x \ge 2`,
$`J_{\beta}(x) = (\beta/4) x^2 - \beta/2 - \beta \int \log|x-u|\, d\sigma(u)`, where $`\sigma` is
the standard semicircle law: $`J_{\beta}(x)` is the excess of the effective potential
$`(\beta/2)(x^2/2 - 2 \int \log|x-u|\, d\sigma(u))` over its value $`\beta / 2` on the support of
$`\sigma`.
-/
theorem toReal_gaussianLargestEigenvalueRate_eq_integral_log (hβ : 0 ≤ β) {x : ℝ} (hx : 2 ≤ x) :
    (gaussianLargestEigenvalueRate β x).toReal =
      β / 4 * x ^ 2 - β / 2 - β * ∫ u, log |x - u| ∂semicircleReal 0 1 := by
  have hI := integral_log_abs_sub_semicircleReal_zero_one_of_two_le_abs (hx.trans (le_abs_self x))
  rw [abs_of_nonneg (by linarith)] at hI
  have hsq : √((x / 2) ^ 2 - 1) = √(x ^ 2 - 4) / 2 := by
    have : (x / 2) ^ 2 - 1 = (x ^ 2 - 4) / 2 ^ 2 := by ring
    rw [this, sqrt_div' _ (by positivity), sqrt_sq (by norm_num)]
  have harc : arcosh (x / 2) = log ((x + √(x ^ 2 - 4)) / 2) := by
    rw [arcosh, hsq, add_div]
  -- `-J_β(x) = β / 2 - (β / 4) x² + β ∫ log |x - u| dσ(u)` before truncation at `0`.
  have h : -(β / 4 * (x * √(x ^ 2 - 4) - 4 * arcosh (x / 2))) =
      β / 2 - β / 4 * x ^ 2 + β * ∫ u, log |x - u| ∂semicircleReal 0 1 := by
    rw [hI, harc]
    ring
  have hle := mul_le_mul_of_nonneg_left (integral_log_abs_sub_semicircleReal_zero_one_le x) hβ
  rw [gaussianLargestEigenvalueRate_eq_arcosh hx, ENNReal.toReal_ofReal (by linarith)]
  linarith

end TauCeti.Probability
