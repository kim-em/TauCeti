/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Complex.Log.NearZero
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.SpecialValues
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero-balanced logarithmic hypergeometric series

For the zero-balanced parameters $`(a, a; 2a)`, where $`c - a - b = 0`, the Gauss function
$`{}_2F_1(a, a; 2a; z)` has a logarithmic singularity at $`z = 1`. Writing $`z = 1 - x`, its
analytic continuation near $`x = 0` is (DLMF 15.8.10 at $`m = 0`, $`b = a`)

$`{}_2F_1(a, a; 2a; 1 - x) = \Gamma(2a) / \Gamma(a)^2 \sum_k (a)_k^2 / (k!)^2 x^k (-\log x + 2 (\psi(k + 1) - \psi(k + a)))`,

with $`\psi` the digamma function, whenever $`2a` is not a nonpositive integer. This file defines
the right-hand side with the principal logarithm, as {forward_lean}`TauCeti.zeroBalancedSeries a x`,
with $`k`-th term {forward_lean}`TauCeti.zeroBalancedTerm a x k`, and develops its analytic
properties for every complex $`a`. Outside the unit disc the sum is a junk value. The identity with
the native Gauss series itself is not proved in this file.

Inside the unit disc the series converges, and it splits as
$`\Gamma(2a) / \Gamma(a)^2 (-\log x \cdot {}_2F_1(a, a; 1; x) + \sum_k (a)_k^2 / (k!)^2 \cdot 2 (\psi(k + 1) - \psi(k + a)) x^k)`.
The second series has radius of convergence at least $`1`, because $`\psi(k + 1) - \psi(k + a)`
grows at most linearly in $`k`. Hence the zero-balanced series is analytic on the unit disc slit
along the closed negative real axis, where the principal logarithm is analytic. Its $`k = 0` term is
$`-\log x - 2\gamma - 2\psi(a)`, by $`\psi(1) = -\gamma`, and after removing the logarithmic
singularity $`-\Gamma(2a) / \Gamma(a)^2 \cdot \log x`, the series tends to
$`\Gamma(2a) / \Gamma(a)^2 (-2\gamma - 2\psi(a))` at $`x = 0`. These are the analytic facts against
which the native series $`{}_2F_1(a, a; 2a; 1 - x)` is matched near $`x = 0`, and from which the
cusp asymptotics of ratios of zero-balanced series are read off.

For those asymptotics the terms of index $`k \ge 1` are bounded uniformly in a real parameter
$`a \in [0, 1]`. There $`|(a)_k / k!| \le 1` and $`0 \le \psi(k + 1) - \psi(k + a) \le 1`, so their
sum is at most $`\|x\| / (1 - \|x\|) \cdot (\|\log x\| + 2)`. Both factors are also Lipschitz in
$`a`, the Pochhammer quotient with constant $`k` and digamma with constant $`\psi'(1) = \pi^2 / 6`,
so the sums at two parameters $`a` and $`b` differ by at most
$`2 (\|\log x\| + 4) |a - b| \|x\| / (1 - \|x\|)^2`. For $`\|x\|` bounded away from $`1` both bounds
are $`O(\|x\| (1 + \|\log x\|))`, the second with the extra factor $`|a - b|`; this is what
separates two zero-balanced series whose parameters are close.

## Main definitions

* {forward_lean}`TauCeti.zeroBalancedTerm a x k`: the term
  $`(a)_k^2 / (k!)^2 x^k (-\log x + 2 (\psi(k + 1) - \psi(k + a)))`.
* {forward_lean}`TauCeti.zeroBalancedSeries a x`: $`\Gamma(2a) / \Gamma(a)^2` times the sum of these
  terms.

## Main results

* {forward}`TauCeti.summable_zeroBalancedTerm`: the terms are summable for $`\|x\| < 1`.
* {forward}`TauCeti.zeroBalancedSeries_eq_neg_log_mul_add_tsum`: the splitting into the logarithmic
  part $`-\log x \cdot {}_2F_1(a, a; 1; x)` and a power series.
* {forward}`TauCeti.zeroBalancedTerm_zero`, {forward}`TauCeti.zeroBalancedSeries_eq_add_tsum`: the
  constant term $`-\log x - 2\gamma - 2\psi(a)`, and the series as that term plus the sum over
  $`k \ge 1`.
* {forward}`TauCeti.analyticOnNhd_zeroBalancedSeries`: analyticity on
  {lean}`Complex.slitPlane ∩ Metric.ball (0 : ℂ) 1`.
* {forward}`TauCeti.tendsto_zeroBalancedSeries_add_log`: the limit at $`x = 0` after removing the
  logarithmic singularity.
* {forward}`TauCeti.norm_tsum_zeroBalancedTerm_succ_le`: for $`a \in [0, 1]`, the sum over
  $`k \ge 1` is at most $`\|x\| / (1 - \|x\|) \cdot (\|\log x\| + 2)`.
* {forward}`TauCeti.norm_tsum_zeroBalancedTerm_succ_sub_le`: for $`a, b \in [0, 1]`, the sums over
  $`k \ge 1` differ by at most $`2 (\|\log x\| + 4) |a - b| \|x\| / (1 - \|x\|)^2`.

## References

* [NIST DLMF, equation 15.8.10](https://dlmf.nist.gov/15.8.E10), with the normalization of
  [15.2.2](https://dlmf.nist.gov/15.2.E2).
* F. Calegari, V. Dimitrov, Y. Tang, _The unbounded denominators conjecture_, J. Amer. Math. Soc.,
  Lemma 5.1.20, and Lemma 5.2.9 for the uniform bounds on the terms of index $`k \ge 1`.
-/

public section

open Complex Filter Metric Set Topology
open scoped Nat

namespace TauCeti

/-- The {lean}`k`-th term $`(a)_k^2 / (k!)^2 x^k (-\log x + 2 (\psi(k + 1) - \psi(k + a)))` of the
zero-balanced logarithmic series, with the principal logarithm and the native digamma function. -/
noncomputable def zeroBalancedTerm (a x : ℂ) (k : ℕ) : ℂ :=
  (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) * x ^ k *
    (-Complex.log x + 2 * (digamma (k + 1) - digamma (k + a)))

/-- The defining formula of {name}`TauCeti.zeroBalancedTerm`. -/
theorem zeroBalancedTerm_def (a x : ℂ) (k : ℕ) :
    zeroBalancedTerm a x k =
      (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) * x ^ k *
        (-Complex.log x + 2 * (digamma (k + 1) - digamma (k + a))) := (rfl)

/-- The zero-balanced logarithmic series
$`\Gamma(2a) / \Gamma(a)^2 \sum_k (a)_k^2 / (k!)^2 x^k (-\log x + 2 (\psi(k + 1) - \psi(k + a)))`.
By DLMF 15.8.10 it is the continuation of $`{}_2F_1(a, a; 2a; 1 - x)` near $`x = 0` when $`2a` is
not a nonpositive integer. It uses the principal logarithm, so on the negative real axis it takes
the limit from the upper half-plane. Outside the unit disc the sum is a junk value. -/
noncomputable def zeroBalancedSeries (a x : ℂ) : ℂ :=
  Gamma (2 * a) / Gamma a ^ 2 * ∑' k : ℕ, zeroBalancedTerm a x k

/-- The defining formula of {name}`TauCeti.zeroBalancedSeries`. -/
theorem zeroBalancedSeries_def (a x : ℂ) :
    zeroBalancedSeries a x = Gamma (2 * a) / Gamma a ^ 2 * ∑' k : ℕ, zeroBalancedTerm a x k :=
  (rfl)

/-- The term $`k = 0` of the zero-balanced series is $`-\log x - 2\gamma - 2\psi(a)`, since
$`\psi(1) = -\gamma`. -/
@[simp]
theorem zeroBalancedTerm_zero (a x : ℂ) :
    zeroBalancedTerm a x 0 =
      -Complex.log x - 2 * Real.eulerMascheroniConstant - 2 * digamma a := by
  simp only [zeroBalancedTerm_def, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.cast_one, one_pow, div_one, pow_zero, one_mul, Nat.cast_zero, zero_add, digamma_one]
  ring

/-! ### The power-series part -/

/-- The squared Pochhammer coefficient $`(a)_k^2 / (k!)^2` is the Gauss coefficient of
$`{}_2F_1(a, a; 1; \cdot)`. -/
private theorem eval_ascPochhammer_sq_div_eq (a : ℂ) (k : ℕ) :
    (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) =
      ordinaryHypergeometricCoefficient a a 1 k := by
  rw [ordinaryHypergeometricCoefficient_eq_div, ascPochhammer_eval_one]
  ring

/-- The coefficients $`(a)_k^2 / (k!)^2 \cdot 2 (\psi(k + 1) - \psi(k + a))` of the power-series
part. -/
private noncomputable def digammaCoeff (a : ℂ) (k : ℕ) : ℂ :=
  ordinaryHypergeometricCoefficient a a 1 k * (2 * (digamma (k + 1) - digamma (k + a)))

/-- Each term splits into the logarithmic part and the power-series part. -/
private theorem zeroBalancedTerm_eq (a x : ℂ) (k : ℕ) :
    zeroBalancedTerm a x k =
      -Complex.log x * (ordinaryHypergeometricCoefficient a a 1 k * x ^ k) +
        digammaCoeff a k * x ^ k := by
  rw [zeroBalancedTerm_def, eval_ascPochhammer_sq_div_eq, digammaCoeff]
  ring

/-- The digamma factor $`2 (\psi(k + 1) - \psi(k + a))` grows at most linearly in $`k`. -/
private theorem norm_two_mul_digamma_sub_le (a : ℂ) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ‖2 * (digamma (k + 1) - digamma (k + a))‖ ≤ 4 * k + C := by
  -- Far to the right, `ψ(k + b)` is at most logarithmic in `‖k + b‖`, hence linear in `k`.
  -- Only the existence of the additive constant `c` in that logarithmic bound matters.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ s : ℂ, 0 ≤ s.re → 1 ≤ ‖s‖ → ‖digamma s‖ ≤ Real.log ‖s‖ + c :=
    ⟨_, fun _ hs hn ↦ norm_digamma_le_log_norm_add_const hs hn⟩
  have hlin (b : ℂ) : ∀ᶠ k : ℕ in atTop, ‖digamma (k + b)‖ ≤ k + ‖b‖ + c := by
    filter_upwards [eventually_ge_atTop ⌈‖b‖ + 1⌉₊] with k hk
    have hk' : ‖b‖ + 1 ≤ k := Nat.ceil_le.mp hk
    have hre : 1 ≤ ((k : ℂ) + b).re := by
      rw [add_re, natCast_re]
      linarith [neg_abs_le b.re, abs_re_le_norm b]
    have hlog : Real.log ‖(k : ℂ) + b‖ ≤ k + ‖b‖ :=
      (Real.log_le_self (norm_nonneg _)).trans ((norm_add_le _ _).trans (by simp))
    linarith [hc _ (zero_le_one.trans hre) (hre.trans (re_le_norm _))]
  refine ⟨2 * (1 + ‖a‖ + 2 * c), ?_⟩
  filter_upwards [hlin 1, hlin a] with k h1 ha
  rw [norm_mul, Complex.norm_two]
  have := norm_sub_le (digamma (k + 1)) (digamma (k + a))
  rw [norm_one] at h1
  linarith

/-- The power-series part has radius of convergence at least $`1`. -/
private theorem one_le_radius_digammaCoeff (a : ℂ) :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  -- Compare with the Gauss series at an intermediate radius `r < s < 1`.
  obtain ⟨s, hrs, hs1⟩ := exists_between hr1
  have hs0 : 0 < s := r.coe_nonneg.trans_lt hrs
  have hgauss : Tendsto (fun k ↦ ‖ordinaryHypergeometricCoefficient a a 1 k‖ * s ^ k) atTop
      (𝓝 0) := by
    have h := (summable_norm_ordinaryHypergeometricCoefficient_smul_pow (𝔸 := ℂ) a a 1
      (x := (s : ℂ)) (by rw [norm_real, Real.norm_of_nonneg hs0.le]; exact hs1)).tendsto_atTop_zero
    simpa only [smul_eq_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs0.le] using h
  set q : ℝ := r / s
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hs0).mpr hrs
  obtain ⟨C, hC⟩ := norm_two_mul_digamma_sub_le a
  have hdig : Tendsto (fun k : ℕ ↦ ‖2 * (digamma (k + 1) - digamma (k + a))‖ * q ^ k) atTop
      (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ (4 * k + C) * q ^ k) atTop (𝓝 0) := by
      have h := ((tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul 4).add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul C)
      simpa only [mul_zero, add_zero, add_mul, mul_assoc] using h
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) ?_ hlin
    filter_upwards [hC] with k hk
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  have hprod := hgauss.mul hdig
  rw [mul_zero] at hprod
  refine FormalMultilinearSeries.le_radius_of_tendsto _ (hprod.congr fun k ↦ ?_)
  rw [FormalMultilinearSeries.ofScalars_norm, digammaCoeff,
    norm_mul (ordinaryHypergeometricCoefficient a a 1 k), div_pow]
  field_simp

/-- The open unit disc lies in the ball of convergence of the power-series part. -/
private theorem mem_eball_digammaCoeff (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    x ∈ eball (0 : ℂ) (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).radius :=
  eball_subset_eball (one_le_radius_digammaCoeff a) (by
    simpa only [mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] using hx)

/-- Inside the unit disc the power-series part converges to its sum. -/
private theorem hasSum_digammaCoeff (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k ↦ digammaCoeff a k * x ^ k)
      ((FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum x) := by
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).hasSum (mem_eball_digammaCoeff a hx)

/-- The power-series part is analytic on the unit disc. -/
private theorem analyticOnNhd_digammaCoeff (a : ℂ) :
    AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum (ball 0 1) :=
  fun _ (hx : _ ∈ ball (0 : ℂ) 1) ↦
    ((FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le (one_le_radius_digammaCoeff a))).analyticAt_of_mem
        (mem_eball_digammaCoeff a (mem_ball_zero_iff.mp hx))

/-- Inside the unit disc, the terms sum to $`-\log x \cdot {}_2F_1(a, a; 1; x)` plus the
power-series part. -/
private theorem hasSum_zeroBalancedTerm (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (zeroBalancedTerm a x)
      (-Complex.log x * ordinaryHypergeometric a a 1 x +
        (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum x) := by
  have hF := hasSum_ordinaryHypergeometric (𝔸 := ℂ) a a 1 hx
  simp only [smul_eq_mul] at hF
  simpa only [← zeroBalancedTerm_eq] using (hF.mul_left (-Complex.log x)).add
    (hasSum_digammaCoeff a hx)

/-! ### Convergence and analyticity -/

/-- Inside the unit disc the terms of the zero-balanced series are summable. -/
theorem summable_zeroBalancedTerm (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (zeroBalancedTerm a x) :=
  (hasSum_zeroBalancedTerm a hx).summable

/-- Inside the unit disc the zero-balanced series splits into the logarithmic part
$`-\log x \cdot {}_2F_1(a, a; 1; x)` and the power series
$`\sum_k (a)_k^2 / (k!)^2 \cdot 2 (\psi(k + 1) - \psi(k + a)) x^k`, both multiplied by
$`\Gamma(2a) / \Gamma(a)^2`. -/
theorem zeroBalancedSeries_eq_neg_log_mul_add_tsum (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedSeries a x = Gamma (2 * a) / Gamma a ^ 2 *
      (-Complex.log x * ordinaryHypergeometric a a 1 x +
        ∑' k : ℕ, (Polynomial.eval a (ascPochhammer ℂ k)) ^ 2 / ((k ! : ℂ) ^ 2) *
          (2 * (digamma (k + 1) - digamma (k + a))) * x ^ k) := by
  rw [zeroBalancedSeries_def, (hasSum_zeroBalancedTerm a hx).tsum_eq,
    (hasSum_digammaCoeff a hx).tsum_eq.symm]
  simp only [digammaCoeff, eval_ascPochhammer_sq_div_eq]

/-- Inside the unit disc the zero-balanced series is its constant term
$`-\log x - 2\gamma - 2\psi(a)` plus the sum of its terms of index $`k \ge 1`, all multiplied by
$`\Gamma(2a) / \Gamma(a)^2`. -/
theorem zeroBalancedSeries_eq_add_tsum (a : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    zeroBalancedSeries a x =
      Gamma (2 * a) / Gamma a ^ 2 *
          (-Complex.log x - 2 * Real.eulerMascheroniConstant - 2 * digamma a) +
        Gamma (2 * a) / Gamma a ^ 2 * ∑' k : ℕ, zeroBalancedTerm a x (k + 1) := by
  rw [zeroBalancedSeries_def, (summable_zeroBalancedTerm a hx).tsum_eq_zero_add,
    zeroBalancedTerm_zero, mul_add]

/-- Inside the unit disc, {lean}`zeroBalancedSeries a` is $`\Gamma(2a) / \Gamma(a)^2` times
$`-\log x \cdot {}_2F_1(a, a; 1; x)` plus an analytic function. -/
private theorem eqOn_zeroBalancedSeries (a : ℂ) :
    EqOn (zeroBalancedSeries a)
      (fun x ↦ Gamma (2 * a) / Gamma a ^ 2 * (-Complex.log x * ordinaryHypergeometric a a 1 x +
        (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum x)) (ball 0 1) :=
  fun x hx ↦ by
    rw [zeroBalancedSeries_def, (hasSum_zeroBalancedTerm a (mem_ball_zero_iff.mp hx)).tsum_eq]

/-- The zero-balanced series is analytic on the unit disc slit along the closed negative real
axis, for every complex {lean}`a`. -/
theorem analyticOnNhd_zeroBalancedSeries (a : ℂ) :
    AnalyticOnNhd ℂ (zeroBalancedSeries a) (slitPlane ∩ ball 0 1) := by
  intro x ⟨hxs, hxb⟩
  refine AnalyticAt.congr ?_ (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hxb)
    (eqOn_zeroBalancedSeries a)).symm
  exact analyticAt_const.mul (((analyticAt_clog hxs).neg.mul
    (analyticOnNhd_ordinaryHypergeometric ℂ a a 1 x hxb)).add (analyticOnNhd_digammaCoeff a x hxb))

/-- After the logarithmic singularity $`-\Gamma(2a) / \Gamma(a)^2 \cdot \log x` is removed, the
zero-balanced series tends to $`\Gamma(2a) / \Gamma(a)^2 (-2\gamma - 2\psi(a))`, the constant part
of its term $`k = 0`, as $`x \to 0` from any direction. -/
theorem tendsto_zeroBalancedSeries_add_log (a : ℂ) :
    Tendsto (fun x ↦ zeroBalancedSeries a x + Gamma (2 * a) / Gamma a ^ 2 * Complex.log x)
      (𝓝 0)
      (𝓝 (Gamma (2 * a) / Gamma a ^ 2 *
        (-2 * Real.eulerMascheroniConstant - 2 * digamma a))) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set B : ℂ → ℂ := (FormalMultilinearSeries.ofScalars ℂ (digammaCoeff a)).sum with hBdef
  -- `log x · (₂F₁(a, a; 1; x) - 1) = (x log x) · dslope ₂F₁(a, a; 1; ·) 0 x`, and the
  -- power-series part is continuous at `0` with value `2 (ψ(1) - ψ(a))`.
  have hF : Tendsto (fun x ↦ x * Complex.log x * dslope (ordinaryHypergeometric a a 1) 0 x)
      (𝓝 0) (𝓝 (0 * dslope (ordinaryHypergeometric a a 1) 0 0)) :=
    tendsto_mul_log_nhds_zero.mul (continuousAt_dslope_same.mpr
      ((analyticOnNhd_ordinaryHypergeometric ℂ a a 1 0 h0).differentiableAt))
  have hB : Tendsto B (𝓝 0) (𝓝 (B 0)) := (analyticOnNhd_digammaCoeff a 0 h0).continuousAt
  have hB0 : B 0 = 2 * (digamma 1 - digamma a) := by
    have h := hasSum_single (f := fun k ↦ digammaCoeff a k * (0 : ℂ) ^ k) 0 fun k hk ↦ by
      simp [zero_pow hk]
    rw [hBdef, (hasSum_digammaCoeff a (x := 0) (by simp)).unique h]
    simp [digammaCoeff, ordinaryHypergeometricCoefficient]
  have hlim := (hF.neg.add hB).const_mul (Gamma (2 * a) / Gamma a ^ 2)
  rw [zero_mul, neg_zero, zero_add, hB0, digamma_one] at hlim
  refine (tendsto_congr' ?_).mpr (by convert hlim using 2; ring)
  filter_upwards [isOpen_ball.mem_nhds h0] with x hx
  have hFx := sub_smul_dslope (ordinaryHypergeometric a a 1 : ℂ → ℂ) 0 x
  rw [sub_zero, smul_eq_mul, ordinaryHypergeometric_zero] at hFx
  rw [eqOn_zeroBalancedSeries a hx]
  linear_combination (Gamma (2 * a) / Gamma a ^ 2 * Complex.log x) * hFx

/-! ### Uniform bounds on the terms of index $`k \ge 1` -/

/-- For real {lean}`a`, the digamma factor $`\psi(n + 1) - \psi(n + a)` of
{name}`TauCeti.zeroBalancedTerm` is the coercion of its real counterpart. -/
private theorem digamma_natCast_add_one_sub_digamma_add (a : ℝ) (n : ℕ) :
    digamma ((n : ℂ) + 1) - digamma ((n : ℂ) + a) =
      ((Real.digamma (n + 1) - Real.digamma (n + a) : ℝ) : ℂ) := by
  rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
    show (n : ℂ) + a = ((n + a : ℝ) : ℂ) by push_cast; ring, digamma_ofReal, digamma_ofReal,
    ofReal_sub]

/-- A real $`a \in [0, 1]` has complex norm at most $`1`. -/
private theorem norm_ofReal_le_one {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) : ‖(a : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_of_nonneg ha₀]
  exact ha₁

/-- For real $`a \in [0, 1]`, the normalized Pochhammer coefficient satisfies
$`\|(a)_n / n!\| \le 1`. -/
private theorem norm_eval_ascPochhammer_ofReal_div_factorial_le_one {a : ℝ} (ha₀ : 0 ≤ a)
    (ha₁ : a ≤ 1) (n : ℕ) : ‖(ascPochhammer ℂ n).eval (a : ℂ) / (n ! : ℂ)‖ ≤ 1 :=
  (norm_eval_ascPochhammer_div_factorial_le (norm_ofReal_le_one ha₀ ha₁) n).trans_eq
    (Ring.multichoose_one _)

/-- For real $`a \in [0, 1]`, the logarithmic-digamma factor of the term of index $`k + 1` of the
zero-balanced series satisfies
$`\|-\log x + 2 (\psi(k + 2) - \psi(k + 1 + a))\| \le \|\log x\| + 2`. -/
private theorem norm_neg_log_add_two_mul_digamma_sub_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (x : ℂ) (k : ℕ) :
    ‖-Complex.log x + 2 * ((Real.digamma ((k + 1 : ℕ) + 1) -
      Real.digamma ((k + 1 : ℕ) + a) : ℝ) : ℂ)‖ ≤ ‖Complex.log x‖ + 2 := by
  have hD := Real.abs_digamma_add_one_sub_digamma_add_le ha₀ ha₁
    (by exact_mod_cast Nat.le_add_left 1 k : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_two]
  linarith

/-- For real {lean}`a`, the term of index {lean}`n` of the zero-balanced series is
$`((a)_n / n!)^2 x^n (-\log x + 2 (\psi(n + 1) - \psi(n + a)))` with a real digamma factor. -/
private theorem zeroBalancedTerm_ofReal (a : ℝ) (x : ℂ) (n : ℕ) :
    zeroBalancedTerm a x n =
      ((ascPochhammer ℂ n).eval (a : ℂ) / (n ! : ℂ)) ^ 2 * x ^ n *
        (-Complex.log x + 2 * ((Real.digamma (n + 1) - Real.digamma (n + a) : ℝ) : ℂ)) := by
  rw [zeroBalancedTerm_def, div_pow, digamma_natCast_add_one_sub_digamma_add]

/-- For $`0 \le a \le 1`, the term of index $`k + 1` of the zero-balanced series is bounded by
$`\|x\|^{k+1} (\|\log x\| + 2)`. -/
private theorem norm_zeroBalancedTerm_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (x : ℂ)
    (k : ℕ) :
    ‖zeroBalancedTerm a x (k + 1)‖ ≤ ‖x‖ ^ (k + 1) * (‖Complex.log x‖ + 2) := by
  have hP := norm_eval_ascPochhammer_ofReal_div_factorial_le_one ha₀ ha₁ (k + 1)
  have hL := norm_neg_log_add_two_mul_digamma_sub_le ha₀ ha₁ x k
  rw [zeroBalancedTerm_ofReal, norm_mul, norm_mul, norm_pow, norm_pow]
  calc _ ≤ 1 ^ 2 * ‖x‖ ^ (k + 1) * (‖Complex.log x‖ + 2) := by gcongr
    _ = _ := by ring

/-- For $`a, b \in [0, 1]`, the terms of index $`k + 1` of the zero-balanced series at {lean}`a` and
{lean}`b` differ by at most $`2 (\|\log x\| + 4) |a - b| (k + 1) \|x\|^{k+1}`. -/
private theorem norm_zeroBalancedTerm_succ_sub_le {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (x : ℂ) (k : ℕ) :
    ‖zeroBalancedTerm a x (k + 1) - zeroBalancedTerm b x (k + 1)‖ ≤
      2 * (‖Complex.log x‖ + 4) * |a - b| * ((k + 1) * ‖x‖ ^ (k + 1)) := by
  have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 k
  set P : ℂ → ℂ := fun c ↦ (ascPochhammer ℂ (k + 1)).eval c / ((k + 1) ! : ℂ)
  set D : ℝ → ℝ := fun c ↦ Real.digamma ((k + 1 : ℕ) + 1) - Real.digamma ((k + 1 : ℕ) + c)
    with hDdef
  set L := Complex.log x
  have hPa : ‖P a‖ ≤ 1 := norm_eval_ascPochhammer_ofReal_div_factorial_le_one ha₀ ha₁ (k + 1)
  have hPb : ‖P b‖ ≤ 1 := norm_eval_ascPochhammer_ofReal_div_factorial_le_one hb₀ hb₁ (k + 1)
  have hPab : ‖P a - P b‖ ≤ (k + 1) * |a - b| := by
    have h := norm_eval_ascPochhammer_div_factorial_sub_le (norm_ofReal_le_one ha₀ ha₁)
      (norm_ofReal_le_one hb₀ hb₁) k
    rwa [one_add_one_eq_two, Ring.multichoose_two, ← ofReal_sub, norm_real,
      Real.norm_eq_abs] at h
  have hDa : ‖-L + 2 * (D a : ℂ)‖ ≤ ‖L‖ + 2 := norm_neg_log_add_two_mul_digamma_sub_le ha₀ ha₁ x k
  have hDab : ‖2 * ((D a : ℂ) - D b)‖ ≤ 4 * |a - b| := by
    have h := Real.abs_digamma_add_sub_digamma_add_le hb₀ ha₀ hk
    rw [abs_sub_comm b a] at h
    rw [← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_two]
    simp only [hDdef, sub_sub_sub_cancel_left]
    linarith
  have hX : ‖x ^ (k + 1)‖ = ‖x‖ ^ (k + 1) := norm_pow x (k + 1)
  have hsum : ‖P a + P b‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have e : zeroBalancedTerm a x (k + 1) - zeroBalancedTerm b x (k + 1) =
      (P a - P b) * (P a + P b) * x ^ (k + 1) * (-L + 2 * (D a : ℂ)) +
        P b ^ 2 * x ^ (k + 1) * (2 * ((D a : ℂ) - D b)) := by
    rw [zeroBalancedTerm_ofReal, zeroBalancedTerm_ofReal]
    ring
  have h1 : ‖(P a - P b) * (P a + P b) * x ^ (k + 1) * (-L + 2 * (D a : ℂ))‖ ≤
      (k + 1) * |a - b| * 2 * ‖x‖ ^ (k + 1) * (‖L‖ + 2) := by
    rw [norm_mul, norm_mul, norm_mul, hX]
    gcongr
  have h2 : ‖P b ^ 2 * x ^ (k + 1) * (2 * ((D a : ℂ) - D b))‖ ≤
      ‖x‖ ^ (k + 1) * (4 * |a - b|) := by
    rw [norm_mul, norm_mul, norm_pow, hX]
    calc _ ≤ 1 ^ 2 * ‖x‖ ^ (k + 1) * (4 * |a - b|) := by gcongr
      _ = _ := by ring
  have hk0 : 0 ≤ (k : ℝ) * (|a - b| * ‖x‖ ^ (k + 1)) := by positivity
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- *Uniform bound on the terms of index $`k \ge 1`.* For real $`a \in [0, 1]` and $`\|x\| < 1`, the
sum $`\sum_{k \ge 1} (a)_k^2 / (k!)^2 x^k (-\log x + 2 (\psi(k + 1) - \psi(k + a)))` of the terms of
the zero-balanced series after its constant term has norm at most
$`\|x\| / (1 - \|x\|) \cdot (\|\log x\| + 2)`, uniformly in {lean}`a`. For $`\|x\|` bounded away
from $`1` it is $`O(\|x\| (1 + \|\log x\|))`. -/
theorem norm_tsum_zeroBalancedTerm_succ_le {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) {x : ℂ}
    (hx : ‖x‖ < 1) :
    ‖∑' k : ℕ, zeroBalancedTerm a x (k + 1)‖ ≤ ‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2) := by
  have hs : Summable fun k : ℕ ↦ zeroBalancedTerm a x (k + 1) :=
    (summable_nat_add_iff (f := zeroBalancedTerm a x) 1).mpr (summable_zeroBalancedTerm a hx)
  have hg : HasSum (fun k : ℕ ↦ ‖x‖ ^ (k + 1) * (‖Complex.log x‖ + 2))
      (‖x‖ / (1 - ‖x‖) * (‖Complex.log x‖ + 2)) := by
    have h := ((hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_left ‖x‖).mul_right
      (‖Complex.log x‖ + 2)
    simpa only [← pow_succ', div_eq_mul_inv] using h
  exact hs.hasSum.norm_le_of_bounded hg fun k ↦ norm_zeroBalancedTerm_succ_le ha₀ ha₁ x k

/-- *Uniform Lipschitz bound in the parameter.* For real $`a, b \in [0, 1]` and $`\|x\| < 1`, the
sums $`\sum_{k \ge 1}` of the terms of the zero-balanced series at {lean}`a` and at {lean}`b` differ
by at most $`2 (\|\log x\| + 4) |a - b| \|x\| / (1 - \|x\|)^2`. This controls the variation of the
sum in {lean}`a` uniformly, with the same size $`O(\|x\| (1 + \|\log x\|))` as the sum itself when
$`\|x\|` is bounded away from $`1`; it is the form in which a bound on the {lean}`a`-derivative is
applied, comparing two parameters at distance $`|a - b|`. -/
theorem norm_tsum_zeroBalancedTerm_succ_sub_le {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    ‖∑' k : ℕ, zeroBalancedTerm a x (k + 1) - ∑' k : ℕ, zeroBalancedTerm b x (k + 1)‖ ≤
      2 * (‖Complex.log x‖ + 4) * |a - b| * (‖x‖ / (1 - ‖x‖) ^ 2) := by
  have hs (c : ℂ) : Summable fun k : ℕ ↦ zeroBalancedTerm c x (k + 1) :=
    (summable_nat_add_iff (f := zeroBalancedTerm c x) 1).mpr (summable_zeroBalancedTerm c hx)
  have hx' : ‖‖x‖‖ < 1 := by rwa [norm_norm]
  have hg : HasSum (fun k : ℕ ↦ 2 * (‖Complex.log x‖ + 4) * |a - b| * ((k + 1) * ‖x‖ ^ (k + 1)))
      (2 * (‖Complex.log x‖ + 4) * |a - b| * (‖x‖ / (1 - ‖x‖) ^ 2)) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * ‖x‖ ^ n) 1).mpr
      (hasSum_coe_mul_geometric_of_norm_lt_one hx')
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero,
      Nat.cast_add, Nat.cast_one] at h
    exact h.mul_left _
  exact ((hs a).hasSum.sub (hs b).hasSum).norm_le_of_bounded hg fun k ↦
    norm_zeroBalancedTerm_succ_sub_le ha₀ ha₁ hb₀ hb₁ x k

end TauCeti
