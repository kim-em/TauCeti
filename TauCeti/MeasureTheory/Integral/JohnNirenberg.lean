/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import scripts.DocRoles

set_option doc.verso true

/-!
# The John–Nirenberg inequality

Let $`Q_0` be a dyadic cube in $`\mathbb{R}^n = \iota \to \mathbb{R}` for a finite type $`\iota`,
and let $`f : \mathbb{R}^n \to E` be integrable on $`Q_0` for an additive Haar measure $`\mu`, with
*dyadic mean oscillation* at most $`M` on $`Q_0`: for every dyadic cube $`Q \subseteq Q_0`,

$`\frac{1}{|Q|} \int_Q \|f - f_Q\| \le M`, where $`f_Q = \frac{1}{|Q|} \int_Q f`.

The *John–Nirenberg inequality* says that $`f` then deviates from its average exponentially
rarely:

$`|\{x \in Q_0 : \|f(x) - f_{Q_0}\| > s\}| \le 2 \exp(-(\log 2) s / (2^{n+1} M)) |Q_0|`

for every $`s` ({forward}`TauCeti.measure_lt_norm_sub_setAverage_le`). Consequently
$`\exp (\sigma \|f - f_{Q_0}\|)` is integrable on $`Q_0`, with average bounded in terms of
$`\sigma M` and $`n` alone, whenever $`\exp(2^{n+1} \sigma M) < 2`
({forward}`TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_le`). So a function of bounded mean
oscillation is exponentially integrable, far beyond the $`L^1` control its definition provides. This
is what lets Moser's proof of the Harnack inequality cross from bounds on negative powers of a
positive supersolution to bounds on positive powers: the logarithm of such a supersolution has
bounded mean oscillation.

Both statements hold on every cube, not only on dyadic ones. In the sup norm of
$`\iota \to \mathbb{R}`, for $`r \ge 0` the cube $`\prod_i [c_i - r, c_i + r]` is the closed ball
$`\operatorname{closedBall}(c, r)`. If $`f` has mean oscillation at most $`M` on every closed ball
inside it, then the same two bounds hold for any additive Haar measure on
$`\operatorname{closedBall}(c, r)` ({forward}`TauCeti.measure_lt_norm_sub_setAverage_closedBall_le`,
{forward}`TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_closedBall_le`). For $`0 < r` this
follows from the dyadic case by the affine change of variables carrying the unit dyadic cube onto
$`\operatorname{closedBall}(c, r)`, which rescales Lebesgue measure by a constant and so preserves
averages. In positive dimension, $`r \le 0` makes the closed ball null. In dimension zero every
function is constant, so the inequalities also hold, including on the singleton closed ball of
radius zero.

In $`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`, with any additive Haar measure, the
inequality holds on Euclidean balls up to a loss in the radius: if $`f` has mean oscillation at most
$`M` on every Euclidean ball inside $`B(x_0, R)`, then
$`\int_{B'} \exp (\sigma \|f - f_{B'}\|) \le C |B'|` on $`B' = B(x_0, R / (2\sqrt{n}))` whenever
$`\sigma M \le A`, for constants $`A > 0` and $`C` depending only on $`n`
({forward}`TauCeti.exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le`). This follows from the
cube case, since a cube of half-side $`\rho` and the Euclidean ball of radius $`2\sqrt{n} \rho`
about its centre have comparable measures. For real $`f` it gives Moser's crossover estimate
$`\left(\int_{B'} \exp(\sigma f)\right) \left(\int_{B'} \exp(-\sigma f)\right) \le C |B'|^2`
({forward}`TauCeti.exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le`). By Markov's
inequality it also gives the distribution form on Euclidean balls: for constants $`C_1` and
$`C_2 > 0` depending only on $`n`,
$`|\{x \in B' : \|f(x) - f_{B'}\| > t\}| \le C_1 \exp(-C_2 t / M) |B'|`
({forward}`TauCeti.exists_measure_lt_norm_sub_setAverage_ball_le`). In particular, for a locally
integrable $`f` and every ball $`B`,
$`|\{x \in B : \|f(x) - f_B\| > t\}| \le C_1 \exp(-C_2 t / \|f\|_{\mathrm{BMO}}) |B|`
({forward}`TauCeti.exists_measure_lt_norm_sub_setAverage_ball_le_exp_bmoSeminorm`).

Exponential integrability controls every power: for each $`0 < p` there is $`C`, depending only on
$`n` and $`p`, with $`\frac{1}{|B|} \int_B \|f - f_B\|^p \le C \|f\|_{\mathrm{BMO}}^p` on every ball
$`B` ({forward}`TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow`). This
$`L^p` form of the John–Nirenberg inequality is how a function of bounded mean oscillation enters
Hölder's inequality, as in the commutator estimates for singular integrals; in particular such a
function lies in $`L^p` of every ball for every finite $`p`
({forward}`TauCeti.MemBMO.memLp_restrict_ball`).

The proof iterates the Calderón–Zygmund decomposition. At height $`2M`, the Calderón–Zygmund cubes
of $`\|f - f_{Q_0}\|` restricted to $`Q_0` lie inside $`Q_0`, cover at most half of it, and carry
averages within $`2^{n+1} M` of $`f_{Q_0}`, while $`\|f - f_{Q_0}\| \le 2M` almost everywhere off
them. Each step of size $`2^{n+1} M` in the level therefore halves the measure of the superlevel set
({forward}`TauCeti.measure_lt_enorm_sub_setAverage_le_inv_two_pow`). The decomposition argument is
proved for Lebesgue measure and transferred to any additive Haar normalization using invariance of
averages under positive finite scaling.

## Main declarations

* {forward}`TauCeti.measure_lt_enorm_sub_setAverage_le_inv_two_pow`: the set where
  $`\|f - f_{Q_0}\|` exceeds $`2^{n+1} N M` has measure at most $`2^{-N} |Q_0|`.
* {forward}`TauCeti.measure_lt_norm_sub_setAverage_le`: the *John–Nirenberg inequality*, exponential
  decay of the distribution function of $`\|f - f_{Q_0}\|`.
* {forward}`TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_le`: exponential integrability.
* {forward}`TauCeti.measure_lt_norm_sub_setAverage_closedBall_le`,
  {forward}`TauCeti.setLIntegral_exp_mul_norm_sub_setAverage_closedBall_le`: the same two statements
  on an arbitrary cube $`\operatorname{closedBall}(c, r)`.
* {forward}`TauCeti.exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le`: exponential
  integrability on Euclidean balls.
* {forward}`TauCeti.exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_bmoSeminorm_le`: the
  same on every ball for a locally integrable function with bounded BMO seminorm.
* {forward}`TauCeti.exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le`: Moser's
  crossover estimate for real functions of bounded mean oscillation on Euclidean balls.
* {forward}`TauCeti.exists_measure_lt_norm_sub_setAverage_ball_le`: the John–Nirenberg inequality in
  distribution form on Euclidean balls.
* {forward}`TauCeti.exists_measure_lt_norm_sub_setAverage_ball_le_exp_bmoSeminorm`: the same on
  every ball, $`|\{x \in B : \|f(x) - f_B\| > t\}| \le C_1 \exp(-C_2 t / \|f\|_{\mathrm{BMO}}) |B|`.
* {forward}`TauCeti.exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow`: the
  $`L^p` form of the John–Nirenberg inequality,
  $`\frac{1}{|B|} \int_B \|f - f_B\|^p \le C \|f\|_{\mathrm{BMO}}^p`.
* {forward}`TauCeti.MemBMO.memLp_restrict_ball`: functions of bounded mean oscillation are locally
  in every $`L^p`, $`p < \infty`.

## References

* F. John and L. Nirenberg, _On functions of bounded mean oscillation_, Comm. Pure Appl. Math.
  *14* (1961), 415–426.
* L. Grafakos, _Modern Fourier Analysis_, Theorem 3.1.6 and the corollary following it (the $`L^p`
  form).
* E. Stein, _Harmonic Analysis_, Chapter IV, §1.3.
* J. Moser, _On Harnack's theorem for elliptic differential equations_, Comm. Pure Appl. Math.
  *14* (1961), 577–591.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 8.6 (the crossover estimate in the proof of the weak Harnack inequality).
-/

public section

namespace TauCeti

open MeasureTheory Set
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : (ι → ℝ) → E} {q₀ : ℤ × (ι → ℤ)} {M : ℝ≥0}

/-- *One Calderón–Zygmund step.* Let {lean}`f` be integrable on the dyadic cube $`Q_0`, with
$`\frac{1}{|Q_0|} \int_{Q_0} \|f - f_{Q_0}\| \le M` for some $`M \ne 0`. Then there are dyadic cubes
$`Q \subseteq Q_0` of total measure at most $`|Q_0| / 2` such that the measure of the set where
$`\|f - f_{Q_0}\| > 2^{n+1} (N + 1) M` is at most the sum over these cubes $`Q` of the measures of
the sets where $`\|f - f_Q\| > 2^{n+1} N M` on $`Q`. The cubes are the Calderón–Zygmund cubes of
$`\|f - f_{Q_0}\|` on $`Q_0` at height $`2M`. -/
private theorem exists_volume_lt_enorm_sub_setAverage_le_tsum [Nonempty ι] [CompleteSpace E]
    (hM0 : M ≠ 0) (hf : IntegrableOn f (dyadicCube q₀.1 q₀.2))
    (hMQ : ⨍⁻ x in dyadicCube q₀.1 q₀.2, ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂volume‖ₑ
      ∂volume ≤ M) (N : ℕ) :
    ∃ C : Set (ℤ × (ι → ℤ)), (∀ q ∈ C, dyadicCube q.1 q.2 ⊆ dyadicCube q₀.1 q₀.2) ∧
      ∑' q : C, volume (dyadicCube q.val.1 q.val.2) ≤ 2⁻¹ * volume (dyadicCube q₀.1 q₀.2) ∧
      volume {x ∈ dyadicCube q₀.1 q₀.2 | 2 ^ (Fintype.card ι + 1) * ↑(N + 1) * (M : ℝ≥0∞) <
          ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂volume‖ₑ} ≤
        ∑' q : C, volume {x ∈ dyadicCube q.val.1 q.val.2 |
          2 ^ (Fintype.card ι + 1) * N * (M : ℝ≥0∞) <
            ‖f x - ⨍ y in dyadicCube q.val.1 q.val.2, f y ∂volume‖ₑ} := by
  set Q := dyadicCube q₀.1 q₀.2
  set c := ⨍ y in Q, f y ∂volume
  set n := Fintype.card ι
  have hQ : MeasurableSet Q := measurableSet_dyadicCube q₀.1 q₀.2
  -- The Calderón–Zygmund cubes of `g = 1_Q ‖f - c‖` at height `t = 2M`.
  set g : (ι → ℝ) → ℝ≥0∞ := Q.indicator fun x => ‖f x - c‖ₑ
  set t : ℝ≥0∞ := 2 * M
  set C := calderonZygmundCubes g t
  have ht0 : t ≠ 0 := mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.2 hM0)
  have hgm : AEMeasurable g :=
    (aemeasurable_indicator_iff hQ).2 (hf.1.sub aestronglyMeasurable_const).eNorm
  have hg : ∫⁻ x, g x ≤ M * volume Q := by
    rw [lintegral_indicator hQ, ← measure_mul_setLAverage _ (volume_dyadicCube_ne_top _ _),
      mul_comm]
    gcongr
  have hg' : ∫⁻ x, g x ≠ ∞ :=
    (hg.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (volume_dyadicCube_ne_top _ _).lt_top)).ne
  -- The cubes lie in `Q`.
  have hsub : ∀ q ∈ C, dyadicCube q.1 q.2 ⊆ Q := fun q hq =>
    dyadicCube_subset_of_mem_calderonZygmundCubes_indicator
      (hMQ.trans (le_mul_of_one_le_left' one_le_two)) hq
  -- They cover at most half of `Q`.
  have hvol : volume (⋃ q ∈ C, dyadicCube q.1 q.2) ≤ 2⁻¹ * volume Q := by
    set V := volume (⋃ q ∈ C, dyadicCube q.1 q.2)
    have h := (mul_volume_biUnion_calderonZygmundCubes_le (g := g) (t := t)).trans
      ((setLIntegral_le_lintegral _ _).trans hg)
    rw [show t * V = M * (2 * V) by ring] at h
    have h2 := (ENNReal.mul_le_mul_iff_right (ENNReal.coe_ne_zero.2 hM0) ENNReal.coe_ne_top).1 h
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl two_ne_zero)
      (.inl ENNReal.ofNat_ne_top), mul_comm]
    exact h2
  -- On each cube, the average of `f` is within `2ⁿ⁺¹ M` of `c`.
  have havg : ∀ q ∈ C, ‖⨍ y in dyadicCube q.1 q.2, f y ∂volume - c‖ₑ ≤ 2 ^ (n + 1) * M := by
    intro q hq
    have hfq : IntegrableOn f (dyadicCube q.1 q.2) := hf.mono_set (hsub q hq)
    rw [← setAverage_const (volume_dyadicCube_pos q.1 q.2).ne' (volume_dyadicCube_ne_top _ _) c,
      ← setAverage_sub hfq (integrableOn_const (volume_dyadicCube_ne_top _ _))]
    refine (enorm_setAverage_le_setLAverage _ _ _).trans ?_
    refine le_of_eq_of_le (setLAverage_congr_fun (measurableSet_dyadicCube _ _) ?_)
      ((setLAverage_le_of_mem_calderonZygmundCubes hq).trans_eq ?_)
    · exact fun x hx => by simp only [g, indicator_of_mem (hsub q hq hx), Pi.sub_apply]
    · rw [pow_succ, mul_assoc]
  -- Off the cubes, `‖f - c‖ ≤ 2M` almost everywhere.
  have hae := ae_le_of_forall_notMem_calderonZygmundCubes hgm le_rfl
    (by simpa only [ENNReal.rpow_one] using hg') ht0
  -- Hence, up to a null set, the superlevel set at `2ⁿ⁺¹ (N + 1) M` lies in the union over the
  -- cubes `Q'` of the superlevel sets at `2ⁿ⁺¹ N M` of `‖f - f_{Q'}‖` on `Q'`.
  refine ⟨C, hsub, ?_, ?_⟩
  · rw [← measure_biUnion C.to_countable pairwiseDisjoint_calderonZygmundCubes
      fun q _ => measurableSet_dyadicCube _ _]
    exact hvol
  calc volume {x ∈ Q | 2 ^ (n + 1) * ↑(N + 1) * (M : ℝ≥0∞) < ‖f x - c‖ₑ}
      ≤ volume (⋃ q ∈ C, {x ∈ dyadicCube q.1 q.2 | 2 ^ (n + 1) * N * (M : ℝ≥0∞) <
          ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂volume‖ₑ}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with x hx hxS
        simp only [mem_iUnion, mem_ofPred_eq]
        by_cases hmem : ∃ q ∈ C, x ∈ dyadicCube q.1 q.2
        · obtain ⟨q, hq, hxq⟩ := hmem
          refine ⟨q, hq, hxq, lt_of_not_ge fun hle => hxS.2.not_ge ?_⟩
          calc ‖f x - c‖ₑ
              ≤ ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂volume‖ₑ +
                  ‖⨍ y in dyadicCube q.1 q.2, f y ∂volume - c‖ₑ :=
                eNorm_sub_le_eNorm_sub_add_eNorm_sub _ _ _
            _ ≤ 2 ^ (n + 1) * N * M + 2 ^ (n + 1) * M := add_le_add hle (havg q hq)
            _ = 2 ^ (n + 1) * ↑(N + 1) * M := by push_cast; ring
        · push Not at hmem
          have hle := hx hmem
          rw [show g x = ‖f x - c‖ₑ from indicator_of_mem hxS.1 _] at hle
          refine absurd hxS.2 (not_lt.2 (hle.trans ?_))
          calc t = 2 ^ 1 * 1 * M := by ring
            _ ≤ 2 ^ (n + 1) * ↑(N + 1) * M := by
              gcongr
              · exact one_le_two
              · omega
              · exact_mod_cast Nat.succ_pos N
    _ ≤ ∑' q : C, volume {x ∈ dyadicCube q.val.1 q.val.2 | 2 ^ (n + 1) * N * (M : ℝ≥0∞) <
          ‖f x - ⨍ y in dyadicCube q.val.1 q.val.2, f y ∂volume‖ₑ} :=
        measure_biUnion_le _ C.to_countable _

/-- *The John–Nirenberg inequality, dyadic form.* Let {lean}`f` be integrable on the dyadic cube
$`Q_0 \subseteq \mathbb{R}^n`, with mean oscillation $`\frac{1}{|Q|} \int_Q \|f - f_Q\| \le M` on
every dyadic cube $`Q \subseteq Q_0`. Then the set of points of $`Q_0` where $`\|f - f_{Q_0}\|`
exceeds $`2^{n+1} N M` has measure at most $`2^{-N} |Q_0|`. -/
private theorem volume_lt_enorm_sub_setAverage_le_inv_two_pow [CompleteSpace E]
    (hf : IntegrableOn f (dyadicCube q₀.1 q₀.2))
    (hM : ∀ q : ℤ × (ι → ℤ), dyadicCube q.1 q.2 ⊆ dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in dyadicCube q.1 q.2, ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂volume‖ₑ ∂volume ≤ M)
    (N : ℕ) :
    volume {x ∈ dyadicCube q₀.1 q₀.2 |
        2 ^ (Fintype.card ι + 1) * N * (M : ℝ≥0∞) <
          ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂volume‖ₑ} ≤
      2⁻¹ ^ N * volume (dyadicCube q₀.1 q₀.2) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension zero every function is constant, so its mean oscillation vanishes.
    have hfconst : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
    rw [hfconst]
    simp only [setAverage_const (volume_dyadicCube_pos _ _).ne'
      (volume_dyadicCube_ne_top _ _), sub_self, eNorm_zero, not_lt_zero, and_false,
      ofPred_false, measure_empty, zero_le]
  rcases eq_or_ne M 0 with rfl | hM0
  · -- For `M = 0`, `f` equals its average almost everywhere on `Q₀`.
    have hm : AEMeasurable (fun x => ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂volume‖ₑ)
        (volume.restrict (dyadicCube q₀.1 q₀.2)) :=
      (hf.1.sub aestronglyMeasurable_const).eNorm
    have h := hM q₀ le_rfl
    rw [ENNReal.coe_zero, nonpos_iff_eq_zero, setLAverage_eq, ENNReal.div_eq_zero_iff,
      or_iff_left (volume_dyadicCube_ne_top _ _), lintegral_eq_zero_iff' hm, Filter.EventuallyEq,
      ae_restrict_iff' (measurableSet_dyadicCube q₀.1 q₀.2)] at h
    refine le_trans (le_of_eq (measure_eq_zero_iff_ae_notMem.2 ?_)) zero_le
    exact h.mono fun x hx hxS => hxS.2.ne' (by simpa using hx hxS.1)
  induction N generalizing q₀ with
  | zero =>
    rw [pow_zero, one_mul]
    exact measure_mono (sep_subset _ _)
  | succ N ih =>
    -- One Calderón–Zygmund step, then the induction hypothesis on each of its cubes.
    obtain ⟨C, hsub, hC, hcover⟩ :=
      exists_volume_lt_enorm_sub_setAverage_le_tsum hM0 hf (hM q₀ le_rfl) N
    calc _ ≤ _ := hcover
      _ ≤ ∑' q : C, 2⁻¹ ^ N * volume (dyadicCube q.val.1 q.val.2) :=
        _root_.tsum_le_tsum fun q =>
          ih (hf.mono_set (hsub q q.property)) fun q' hq' => hM q' (hq'.trans (hsub q q.property))
      _ = 2⁻¹ ^ N * ∑' q : C, volume (dyadicCube q.val.1 q.val.2) := ENNReal.tsum_mul_left
      _ ≤ 2⁻¹ ^ N * (2⁻¹ * volume (dyadicCube q₀.1 q₀.2)) := by gcongr
      _ = 2⁻¹ ^ (N + 1) * volume (dyadicCube q₀.1 q₀.2) := by rw [pow_succ, mul_assoc]

/-- The cast of the level $`N 2^{n+1} M` of
{forward}`TauCeti.measure_lt_enorm_sub_setAverage_le_inv_two_pow` from $`\mathbb{R}\ge0\infty` to
$`\mathbb{R}`. -/
private theorem two_pow_mul_natCast_mul_coe_eq_ofReal (n N : ℕ) (M : ℝ≥0) :
    2 ^ n * (N : ℝ≥0∞) * M = ENNReal.ofReal (N * (2 ^ n * M)) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_coe_nnreal]
  ring

/-- *The John–Nirenberg inequality.* Let {lean}`f` be integrable on the dyadic cube
$`Q_0 \subseteq \mathbb{R}^n`, with mean oscillation $`\frac{1}{|Q|} \int_Q \|f - f_Q\| \le M` on
every dyadic cube $`Q \subseteq Q_0`. Then for every {lean}`s`,

$`|\{x \in Q_0 : \|f(x) - f_{Q_0}\| > s\}| \le 2 \exp(-(\log 2) s / (2^{n+1} M)) |Q_0|`.

For $`M = 0` the right-hand side is $`2 |Q_0|`, by the convention $`s / 0 = 0`, and the bound is
trivial. -/
private theorem volume_lt_norm_sub_setAverage_le [CompleteSpace E]
    (hf : IntegrableOn f (dyadicCube q₀.1 q₀.2))
    (hM : ∀ q : ℤ × (ι → ℤ), dyadicCube q.1 q.2 ⊆ dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in dyadicCube q.1 q.2, ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂volume‖ₑ ∂volume ≤ M)
    (s : ℝ) :
    volume {x ∈ dyadicCube q₀.1 q₀.2 | s < ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂volume‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 ^ (Fintype.card ι + 1) * M)))) *
        volume (dyadicCube q₀.1 q₀.2) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp only [NNReal.coe_zero, mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one,
      ENNReal.ofReal_ofNat]
    exact (measure_mono (sep_subset _ _)).trans (le_mul_of_one_le_left' one_le_two)
  set a : ℝ := 2 ^ (Fintype.card ι + 1) * M
  have ha : 0 < a := mul_pos (by positivity) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hM0))
  set N := ⌊s / a⌋₊
  -- The set lies in the superlevel set at `N 2ⁿ⁺¹ M ≤ s`, of measure at most `2⁻ᴺ |Q₀|`.
  have hN : volume {x ∈ dyadicCube q₀.1 q₀.2 |
      s < ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂volume‖} ≤
        2⁻¹ ^ N * volume (dyadicCube q₀.1 q₀.2) := by
    rcases lt_or_ge s 0 with hs | hs
    · have hN0 : N = 0 := Nat.floor_eq_zero.2 ((div_neg_of_neg_of_pos hs ha).trans one_pos)
      rw [hN0, pow_zero, one_mul]
      exact measure_mono (sep_subset _ _)
    refine le_trans (measure_mono ?_) (volume_lt_enorm_sub_setAverage_le_inv_two_pow hf hM N)
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hNa : N * a ≤ s := (le_div_iff₀ ha).1 (Nat.floor_le (div_nonneg hs ha.le))
    rw [two_pow_mul_natCast_mul_coe_eq_ofReal, ← ofReal_norm,
      ENNReal.ofReal_lt_ofReal_iff ((hNa.trans_lt hx.2).trans_le' (by positivity))]
    exact hNa.trans_lt hx.2
  refine hN.trans (mul_le_mul_left ?_ _)
  -- Since `s / a < N + 1`, `2⁻ᴺ ≤ 2 exp (-(log 2) s / a)`.
  have hlt : s / a < N + 1 := Nat.lt_floor_add_one _
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (2 : ℝ)⁻¹ ^ N = Real.exp (-(N * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, inv_pow]
    _ ≤ Real.exp (Real.log 2 + -(Real.log 2 * s / a)) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_lt_mul_of_pos_left hlt hlog
        rw [mul_div_assoc]
        nlinarith
    _ = 2 * Real.exp (-(Real.log 2 * s / a)) := by rw [Real.exp_add, Real.exp_log two_pos]

omit [NormedSpace ℝ E] in
/-- Pointwise, $`\exp (\sigma \|v\|) \le 1 + \sum_N \rho^{N + 1}`, the sum running over the $`N`
with $`N 2^n M < \|v\|`, where $`\rho = \exp(2^n \sigma M)`. -/
private theorem ofReal_exp_mul_norm_le_one_add_tsum (σ : ℝ) (n : ℕ) (M : ℝ≥0) (v : E) :
    ENNReal.ofReal (Real.exp (σ * ‖v‖)) ≤ 1 + ∑' N : ℕ,
      if 2 ^ n * (N : ℝ≥0∞) * M < ‖v‖ₑ then ENNReal.ofReal (Real.exp (σ * (2 ^ n * M))) ^ (N + 1)
      else 0 := by
  rcases le_or_gt (σ * ‖v‖) 0 with hσy | hσy
  · rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 hσy)).trans le_self_add
  obtain ⟨hσ, hy⟩ := (pos_and_pos_or_neg_and_neg_of_mul_pos hσy).resolve_right
    fun h => (norm_nonneg _).not_gt h.2
  rcases eq_or_ne M 0 with rfl | hM0
  · -- For `M = 0`, every term of the sum is `1`.
    have hv : 0 < ‖v‖ₑ := eNorm_pos.2 (norm_pos_iff.1 hy)
    simp only [ENNReal.coe_zero, mul_zero, hv, ↓reduceIte, NNReal.coe_zero, Real.exp_zero,
      ENNReal.ofReal_one, one_pow, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, add_top]
    exact le_top
  set a : ℝ := 2 ^ n * M
  have ha : 0 < a := mul_pos (by positivity) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hM0))
  -- The level `N = ⌈‖v‖ / a⌉ - 1` has `N a < ‖v‖ ≤ (N + 1) a`.
  set N := ⌈‖v‖ / a⌉₊ - 1
  have hN1 : ((N + 1 : ℕ) : ℝ) = ⌈‖v‖ / a⌉₊ := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos hy ha)).ne')]
  have hN : 2 ^ n * (N : ℝ≥0∞) * M < ‖v‖ₑ := by
    rw [two_pow_mul_natCast_mul_coe_eq_ofReal, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hy]
    have := Nat.ceil_lt_add_one (div_pos hy ha).le
    rw [← hN1, Nat.cast_add_one] at this
    have h' : (N : ℝ) < ‖v‖ / a := by linarith
    exact (lt_div_iff₀ ha).1 h'
  refine le_add_left (le_trans ?_ (_root_.le_tsum _ N))
  simp only [hN, ↓reduceIte]
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [← mul_assoc, mul_comm _ σ, mul_assoc, hN1]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).1 (Nat.le_ceil _)) hσ.le |>.trans_eq
    (by ring)

/-- *Exponential integrability of functions of bounded mean oscillation.* Let {lean}`f` be
integrable on the dyadic cube $`Q_0 \subseteq \mathbb{R}^n`, with mean oscillation
$`\frac{1}{|Q|} \int_Q \|f - f_Q\| \le M` on every dyadic cube $`Q \subseteq Q_0`. If
$`\rho = \exp(2^{n+1} \sigma M) < 2`, then

$`\int_{Q_0} \exp (\sigma \|f - f_{Q_0}\|) \le (1 + 2\rho / (2 - \rho)) |Q_0|`. -/
private theorem setLIntegral_exp_mul_norm_sub_setAverage_volume_le [CompleteSpace E]
    (hf : IntegrableOn f (dyadicCube q₀.1 q₀.2))
    (hM : ∀ q : ℤ × (ι → ℤ), dyadicCube q.1 q.2 ⊆ dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in dyadicCube q.1 q.2, ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂volume‖ₑ ∂volume ≤ M)
    {σ : ℝ} (hρ : Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) < 2) :
    ∫⁻ x in dyadicCube q₀.1 q₀.2,
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂volume‖)) ≤
      ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) /
        (2 - Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)))) * volume (dyadicCube q₀.1 q₀.2) := by
  set Q := dyadicCube q₀.1 q₀.2
  set c := ⨍ y in Q, f y ∂volume
  set n := Fintype.card ι
  set a : ℝ := 2 ^ (n + 1) * M
  set ρ := Real.exp (σ * a)
  set r := ENNReal.ofReal ρ
  have hQ : MeasurableSet Q := measurableSet_dyadicCube q₀.1 q₀.2
  -- The superlevel sets of `‖f - c‖` at the levels `N 2ⁿ⁺¹ M`.
  set T : ℕ → Set (ι → ℝ) := fun N => {x | 2 ^ (n + 1) * (N : ℝ≥0∞) * M < ‖f x - c‖ₑ}
  have hT (N : ℕ) : NullMeasurableSet (T N) (volume.restrict Q) :=
    nullMeasurableSet_lt aemeasurable_const (hf.1.sub aestronglyMeasurable_const).eNorm
  -- Pointwise, `exp (σ ‖f - c‖) ≤ 1 + ∑_N 1_{T N} ρ^(N + 1)`.
  have hpt (x : ι → ℝ) : ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ≤
      1 + ∑' N : ℕ, (T N).indicator (fun _ => r ^ (N + 1)) x := by
    simp only [indicator_apply, T, mem_ofPred_eq]
    exact ofReal_exp_mul_norm_le_one_add_tsum σ (n + 1) M (f x - c)
  -- Integrate, bounding the measure of each `T N ∩ Q` by the dyadic John–Nirenberg inequality.
  have hvT (N : ℕ) : volume.restrict Q (T N) ≤ 2⁻¹ ^ N * volume Q := by
    rw [Measure.restrict_apply' hQ]
    refine le_trans (measure_mono ?_) (volume_lt_enorm_sub_setAverage_le_inv_two_pow hf hM N)
    exact fun x hx => ⟨hx.2, hx.1⟩
  have hconst : 1 + r * (1 - r * 2⁻¹)⁻¹ = ENNReal.ofReal (1 + 2 * ρ / (2 - ρ)) := by
    have hρ0 : 0 < ρ := Real.exp_pos _
    have h2 : 0 < 1 - ρ / 2 := by linarith
    rw [show 2 * ρ / (2 - ρ) = ρ * (1 - ρ / 2)⁻¹ by field_simp,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul hρ0.le, ENNReal.ofReal_inv_of_pos h2,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul, mul_comm (2⁻¹ : ℝ≥0∞)]
  calc ∫⁻ x in Q, ENNReal.ofReal (Real.exp (σ * ‖f x - c‖))
      ≤ ∫⁻ x in Q, (1 + ∑' N : ℕ, (T N).indicator (fun _ => r ^ (N + 1)) x) := lintegral_mono hpt
    _ = volume Q + ∑' N : ℕ, r ^ (N + 1) * volume.restrict Q (T N) := by
        rw [lintegral_add_left measurable_const,
          lintegral_tsum fun N => aemeasurable_const.indicator₀ (hT N), setLIntegral_one]
        congr 1
        exact tsum_congr fun N => lintegral_indicator_const₀ (hT N) _
    _ ≤ volume Q + ∑' N : ℕ, r ^ (N + 1) * (2⁻¹ ^ N * volume Q) := by
        gcongr with N
        exact hvT N
    _ = (1 + r * (1 - r * 2⁻¹)⁻¹) * volume Q := by
        simp_rw [← mul_assoc, ENNReal.tsum_mul_right, pow_succ', mul_assoc, ← mul_pow,
          ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        ring
    _ = _ := by rw [hconst]

/-- Transfer integrability and mean-oscillation bounds on a set and its chosen family of
subsets from an additive Haar measure to Lebesgue measure. -/
private theorem exists_eq_smul_volume_and_setLAverage_le
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure] {S : Set (ι → ℝ)}
    {α : Type*} (Q : α → Set (ι → ℝ)) (hf : IntegrableOn f S μ)
    (hM : ∀ q, Q q ⊆ S → ⨍⁻ x in Q q, ‖f x - ⨍ z in Q q, f z ∂μ‖ₑ ∂μ ≤ M) :
    ∃ a : ℝ≥0∞, μ = a • volume ∧
      (⨍ y in S, f y ∂μ) = ⨍ y in S, f y ∂volume ∧ IntegrableOn f S ∧
      ∀ q, Q q ⊆ S → ⨍⁻ x in Q q, ‖f x - ⨍ z in Q q, f z ∂volume‖ₑ ∂volume ≤ M := by
  let a : ℝ≥0∞ := Measure.addHaarScalarFactor μ volume
  have ha : a ≠ 0 := ENNReal.coe_ne_zero.2
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  have hμ : μ = a • volume := by
    simpa only [a, Measure.coe_nnreal_smul] using Measure.isAddLeftInvariant_eq_smul μ volume
  refine ⟨a, hμ, ?_, ?_, ?_⟩
  · rw [hμ, setAverage_smul_measure ha ENNReal.coe_ne_top]
  · rwa [hμ, IntegrableOn, Measure.restrict_smul,
      integrable_smul_measure ha ENNReal.coe_ne_top] at hf
  · simpa only [hμ, setAverage_smul_measure ha ENNReal.coe_ne_top,
      setLAverage_smul_measure ha ENNReal.coe_ne_top] using hM

/-- *The dyadic John–Nirenberg inequality* for any additive Haar measure: the superlevel
set at $`2^{n+1} N M` has measure at most $`2^{-N}` times the cube measure. -/
theorem measure_lt_enorm_sub_setAverage_le_inv_two_pow [CompleteSpace E]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure]
    (hf : IntegrableOn f (dyadicCube q₀.1 q₀.2) μ)
    (hM : ∀ q : ℤ × (ι → ℤ), dyadicCube q.1 q.2 ⊆ dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in dyadicCube q.1 q.2, ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂μ‖ₑ ∂μ ≤ M)
    (N : ℕ) :
    μ {x ∈ dyadicCube q₀.1 q₀.2 |
        2 ^ (Fintype.card ι + 1) * N * (M : ℝ≥0∞) <
          ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂μ‖ₑ} ≤
      2⁻¹ ^ N * μ (dyadicCube q₀.1 q₀.2) := by
  obtain ⟨a, hμ, havg, hfv, hMv⟩ := exists_eq_smul_volume_and_setLAverage_le
    (fun q : ℤ × (ι → ℤ) => dyadicCube q.1 q.2) hf hM
  rw [havg, hμ, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]
  exact mul_le_mul_right (volume_lt_enorm_sub_setAverage_le_inv_two_pow hfv hMv N) a

/-- *The John–Nirenberg inequality* on a dyadic cube, for any additive Haar measure. If the
mean oscillation on each dyadic subcube is at most {lean}`M`, then its superlevel sets have the
exponential measure bound $`2 \exp (-(\log 2) s / (2^{n+1} M)) \mu Q_0`. -/
theorem measure_lt_norm_sub_setAverage_le [CompleteSpace E]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure]
    (hf : IntegrableOn f (dyadicCube q₀.1 q₀.2) μ)
    (hM : ∀ q : ℤ × (ι → ℤ), dyadicCube q.1 q.2 ⊆ dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in dyadicCube q.1 q.2, ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂μ‖ₑ ∂μ ≤ M)
    (s : ℝ) :
    μ {x ∈ dyadicCube q₀.1 q₀.2 | s < ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 ^ (Fintype.card ι + 1) * M)))) *
        μ (dyadicCube q₀.1 q₀.2) := by
  obtain ⟨a, hμ, havg, hfv, hMv⟩ := exists_eq_smul_volume_and_setLAverage_le
    (fun q : ℤ × (ι → ℤ) => dyadicCube q.1 q.2) hf hM
  rw [havg, hμ, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]
  exact mul_le_mul_right (volume_lt_norm_sub_setAverage_le hfv hMv s) a

/-- *Exponential integrability* on a dyadic cube, for any additive Haar measure. If the mean
oscillation on each dyadic subcube is at most {lean}`M` and $`\rho = \exp(2^{n+1} \sigma M) < 2`,
the exponential integral is at most $`(1 + 2\rho / (2 - \rho)) \mu Q_0`. -/
theorem setLIntegral_exp_mul_norm_sub_setAverage_le [CompleteSpace E]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure]
    (hf : IntegrableOn f (dyadicCube q₀.1 q₀.2) μ)
    (hM : ∀ q : ℤ × (ι → ℤ), dyadicCube q.1 q.2 ⊆ dyadicCube q₀.1 q₀.2 →
      ⨍⁻ x in dyadicCube q.1 q.2, ‖f x - ⨍ y in dyadicCube q.1 q.2, f y ∂μ‖ₑ ∂μ ≤ M)
    {σ : ℝ} (hρ : Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) < 2) :
    ∫⁻ x in dyadicCube q₀.1 q₀.2,
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in dyadicCube q₀.1 q₀.2, f y ∂μ‖)) ∂μ ≤
      ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) /
        (2 - Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)))) * μ (dyadicCube q₀.1 q₀.2) := by
  obtain ⟨a, hμ, havg, hfv, hMv⟩ := exists_eq_smul_volume_and_setLAverage_le
    (fun q : ℤ × (ι → ℤ) => dyadicCube q.1 q.2) hf hM
  rw [havg, hμ, Measure.restrict_smul, lintegral_smul_measure, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_right (setLIntegral_exp_mul_norm_sub_setAverage_volume_le hfv hMv hρ) a

section ClosedBall

/-! ### Arbitrary cubes

For $`r \ge 0`, in the sup norm of $`\iota \to \mathbb{R}` the closed ball
$`\operatorname{closedBall}(c, r)` is the closed cube $`\prod_i [c_i - r, c_i + r]`. For $`0 < r`,
the affine bijection $`y \mapsto 2r y + (c - r)` carries the unit dyadic cube $`[0, 1)^n` onto this
cube up to a null set and its dyadic subcubes onto closed balls inside
$`\operatorname{closedBall}(c, r)` up to null sets, and it rescales Lebesgue measure by the constant
$`(2r)^n`. Averages are invariant under it, so the dyadic John–Nirenberg inequality for $`f`
composed with this map gives the inequality on every cube of positive radius. In positive dimension
the closed ball is null for $`r \le 0`, so both bounds hold trivially; in dimension zero every
nonempty closed ball is the singleton space and agrees with every dyadic cube. -/

open Metric

variable {c : ι → ℝ} {r : ℝ}

/-- The affine bijection $`y \mapsto 2r y + (c - r)` of $`\iota \to \mathbb{R}`. -/
private noncomputable def cubeEquiv (c : ι → ℝ) (hr : 0 < r) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  ((Homeomorph.smulOfNeZero (2 * r) (by positivity)).trans
    (Homeomorph.addRight (c - fun _ => r))).toMeasurableEquiv

private theorem cubeEquiv_apply (hr : 0 < r) (y : ι → ℝ) :
    cubeEquiv c hr y = (2 * r) • y + (c - fun _ => r) :=
  rfl

/-- The affine bijection rescales Lebesgue measure by $`(2r)^{-n}`. -/
private theorem map_cubeEquiv (hr : 0 < r) :
    (volume : Measure (ι → ℝ)).map (cubeEquiv c hr) =
      ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ • volume := by
  have h : ⇑(cubeEquiv c hr) = (· + (c - fun _ => r)) ∘ ((2 * r) • ·) :=
    funext (cubeEquiv_apply hr)
  rw [h, ← Measure.map_map (measurable_add_const _) (measurable_const_smul _),
    Measure.map_addHaar_smul _ (by positivity), Measure.map_smul, map_add_right_eq_self,
    Module.finrank_fintype_fun_eq_card, abs_of_pos (by positivity)]
  exact (measurable_add_const _).aemeasurable

/-- The affine bijection multiplies sup distances by $`2r`. -/
private theorem preimage_cubeEquiv_closedBall (hr : 0 < r) (z : ι → ℝ) (ρ : ℝ) :
    cubeEquiv c hr ⁻¹' closedBall (cubeEquiv c hr z) (2 * r * ρ) = closedBall z ρ := by
  ext y
  simp only [mem_preimage, mem_closedBall, dist_eq_norm, cubeEquiv_apply, add_sub_add_right_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r)]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- The affine bijection carries the closure of the unit dyadic cube onto {lean}`closedBall c r`. -/
private theorem preimage_cubeEquiv_closedBall_self (hr : 0 < r) :
    cubeEquiv c hr ⁻¹' closedBall c r = closure (dyadicCube 0 (0 : ι → ℤ)) := by
  have hz : cubeEquiv c hr (fun i => (((0 : ι → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) = c := by
    ext i
    simp only [cubeEquiv_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      Int.cast_zero, zero_add, _root_.zpow_zero, mul_one, smul_eq_mul]
    ring
  have hρ : 2 * r * ((2 : ℝ) ^ (0 : ℤ) / 2) = r := by
    rw [_root_.zpow_zero]
    ring
  have h := preimage_cubeEquiv_closedBall (c := c) hr
    (fun i => (((0 : ι → ℤ) i : ℝ) + 2⁻¹) * 2 ^ (0 : ℤ)) (2 ^ (0 : ℤ) / 2)
  rw [hz, hρ] at h
  rw [h, closure_dyadicCube]

private theorem ofReal_inv_two_mul_pow_ne_zero (hr : 0 < r) :
    ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ ≠ 0 :=
  (ENNReal.ofReal_pos.2 (by positivity)).ne'

omit [NormedSpace ℝ E] in
/-- An integrable function on {lean}`closedBall c r` pulls back to an integrable function on the
unit dyadic cube. -/
private theorem integrableOn_comp_cubeEquiv (hr : 0 < r) (hf : IntegrableOn f (closedBall c r)) :
    IntegrableOn (f ∘ cubeEquiv c hr) (dyadicCube 0 0) := by
  have h : IntegrableOn f (closedBall c r) ((volume : Measure (ι → ℝ)).map (cubeEquiv c hr)) := by
    rw [map_cubeEquiv hr, IntegrableOn, Measure.restrict_smul]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  rw [integrableOn_map_equiv, preimage_cubeEquiv_closedBall_self hr] at h
  exact h.mono_set subset_closure

/-- Mean oscillation at most {lean}`M` on the closed balls inside {lean}`closedBall c r` pulls back
to dyadic mean oscillation at most {lean}`M` on the unit dyadic cube. -/
private theorem setLAverage_comp_cubeEquiv_le (hr : 0 < r)
    (hM : ∀ y ρ, closedBall y ρ ⊆ closedBall c r →
      ⨍⁻ x in closedBall y ρ, ‖f x - ⨍ z in closedBall y ρ, f z ∂volume‖ₑ ∂volume ≤ M)
    (q : ℤ × (ι → ℤ)) (hq : dyadicCube q.1 q.2 ⊆ dyadicCube 0 0) :
    ⨍⁻ x in dyadicCube q.1 q.2, ‖(f ∘ cubeEquiv c hr) x -
      ⨍ y in dyadicCube q.1 q.2, (f ∘ cubeEquiv c hr) y ∂volume‖ₑ ∂volume ≤ M := by
  set e := cubeEquiv c hr
  set z : ι → ℝ := fun i => ((q.2 i : ℝ) + 2⁻¹) * 2 ^ q.1
  set B := closedBall (e z) (2 * r * (2 ^ q.1 / 2))
  have hmap := map_cubeEquiv (c := c) hr
  have ha := ofReal_inv_two_mul_pow_ne_zero (ι := ι) hr
  have hpre : e ⁻¹' B = closure (dyadicCube q.1 q.2) := by
    rw [preimage_cubeEquiv_closedBall, closure_dyadicCube]
  have hae : dyadicCube q.1 q.2 =ᵐ[volume] e ⁻¹' B := by
    rw [hpre, closure_dyadicCube]
    exact dyadicCube_ae_eq_closedBall q.1 q.2
  simp only [Function.comp_apply]
  rw [setAverage_congr hae, setLAverage_congr hae,
    setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul hmap ha ENNReal.ofReal_ne_top f B]
  refine hM _ _ ?_
  rw [← e.surjective.preimage_subset_preimage_iff, hpre, preimage_cubeEquiv_closedBall_self hr]
  exact closure_mono hq

/-- *The John–Nirenberg inequality* on a cube. Let {lean}`f` be integrable on the closed sup-norm
ball $`\operatorname{closedBall}(c, r) \subseteq \mathbb{R}^n` (the cube
$`\prod_i [c_i - r, c_i + r]` when $`r \ge 0`), with mean oscillation
$`\frac{1}{|B|} \int_B \|f - f_B\| \le M` on every closed ball
$`B \subseteq \operatorname{closedBall}(c, r)`. Then for every {lean}`s`,

$`|\{x \in \operatorname{closedBall}(c, r) : \|f(x) - f_{\operatorname{closedBall}(c, r)}\| > s\}| \le 2 \exp(-(\log 2) s / (2^{n+1} M)) |\operatorname{closedBall}(c, r)|`.
-/
private theorem volume_lt_norm_sub_setAverage_closedBall_le [CompleteSpace E]
    (hf : IntegrableOn f (closedBall c r))
    (hM : ∀ y ρ, closedBall y ρ ⊆ closedBall c r →
      ⨍⁻ x in closedBall y ρ, ‖f x - ⨍ z in closedBall y ρ, f z ∂volume‖ₑ ∂volume ≤ M)
    (s : ℝ) :
    volume {x ∈ closedBall c r | s < ‖f x - ⨍ y in closedBall c r, f y ∂volume‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 ^ (Fintype.card ι + 1) * M)))) *
        volume (closedBall c r) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rcases lt_or_ge r 0 with hr | hr
    · simp [closedBall_eq_empty.2 hr]
    have hQ (q : ℤ × (ι → ℤ)) : dyadicCube q.1 q.2 = closedBall c r := by
      ext x
      simp [mem_closedBall, Subsingleton.elim x c, hr]
    simpa only [hQ (0, 0)] using volume_lt_norm_sub_setAverage_le (q₀ := (0, 0)) (f := f)
      (by simpa only [hQ (0, 0)] using hf)
      (fun q _ => by simpa only [hQ q] using hM c r subset_rfl) s
  rcases le_or_gt r 0 with hr | hr
  · rw [(subsingleton_closedBall c hr).measure_zero volume, mul_zero]
    exact (measure_mono_null (sep_subset _ _)
      ((subsingleton_closedBall c hr).measure_zero _)).le
  set e := cubeEquiv c hr
  set B := closedBall c r
  have hmap := map_cubeEquiv (c := c) hr
  have ha := ofReal_inv_two_mul_pow_ne_zero (ι := ι) hr
  have hvol (S : Set (ι → ℝ)) :
      volume (e ⁻¹' S) = ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * volume S := by
    rw [← e.map_apply, hmap, _root_.smul_apply, smul_eq_mul]
  have hB : e ⁻¹' B =ᵐ[volume] dyadicCube 0 0 := by
    rw [preimage_cubeEquiv_closedBall_self hr, closure_dyadicCube]
    exact (dyadicCube_ae_eq_closedBall 0 0).symm
  have havg : ⨍ y in dyadicCube 0 0, (f ∘ e) y ∂volume = ⨍ y in B, f y ∂volume := by
    rw [← setAverage_congr hB]
    exact setAverage_comp_preimage_of_map_eq_smul hmap ha ENNReal.ofReal_ne_top f B
  have hJN := volume_lt_norm_sub_setAverage_le (q₀ := (0, 0))
    (integrableOn_comp_cubeEquiv hr hf) (setLAverage_comp_cubeEquiv_le hr hM) s
  rw [havg] at hJN
  rw [← ENNReal.mul_le_mul_iff_right ha ENNReal.ofReal_ne_top, ← hvol, mul_left_comm, ← hvol]
  calc volume (e ⁻¹' {x ∈ B | s < ‖f x - ⨍ y in B, f y ∂volume‖})
      = volume {x ∈ dyadicCube 0 0 | s < ‖(f ∘ e) x - ⨍ y in B, f y ∂volume‖} :=
        measure_congr (hB.inter
          (Filter.EventuallyEqSet.rfl (s := {x | s < ‖(f ∘ e) x - ⨍ y in B, f y ∂volume‖})))
    _ ≤ _ := hJN
    _ = _ := by rw [measure_congr hB]

/-- *Exponential integrability of functions of bounded mean oscillation* on a cube. Let {lean}`f` be
integrable on the closed sup-norm ball $`\operatorname{closedBall}(c, r) \subseteq \mathbb{R}^n`,
with mean oscillation $`\frac{1}{|B|} \int_B \|f - f_B\| \le M` on every closed ball
$`B \subseteq \operatorname{closedBall}(c, r)`. If $`\rho = \exp(2^{n+1} \sigma M) < 2`, then

$`\int_{\operatorname{closedBall}(c, r)} \exp(\sigma \|f - f_{\operatorname{closedBall}(c, r)}\|) \le (1 + 2\rho / (2 - \rho)) |\operatorname{closedBall}(c, r)|`.
-/
private theorem setLIntegral_exp_mul_norm_sub_setAverage_closedBall_volume_le [CompleteSpace E]
    (hf : IntegrableOn f (closedBall c r))
    (hM : ∀ y ρ, closedBall y ρ ⊆ closedBall c r →
      ⨍⁻ x in closedBall y ρ, ‖f x - ⨍ z in closedBall y ρ, f z ∂volume‖ₑ ∂volume ≤ M)
    {σ : ℝ} (hρ : Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) < 2) :
    ∫⁻ x in closedBall c r,
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in closedBall c r, f y ∂volume‖)) ≤
      ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) /
        (2 - Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)))) * volume (closedBall c r) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rcases lt_or_ge r 0 with hr | hr
    · simp [closedBall_eq_empty.2 hr]
    have hQ (q : ℤ × (ι → ℤ)) : dyadicCube q.1 q.2 = closedBall c r := by
      ext x
      simp [mem_closedBall, Subsingleton.elim x c, hr]
    simpa only [hQ (0, 0)] using setLIntegral_exp_mul_norm_sub_setAverage_volume_le
      (q₀ := (0, 0)) (f := f) (by simpa only [hQ (0, 0)] using hf)
      (fun q _ => by simpa only [hQ q] using hM c r subset_rfl) hρ
  rcases le_or_gt r 0 with hr | hr
  · rw [setLIntegral_measure_zero _ _ ((subsingleton_closedBall c hr).measure_zero _)]
    exact zero_le
  set e := cubeEquiv c hr
  set B := closedBall c r
  have hmap := map_cubeEquiv (c := c) hr
  have ha := ofReal_inv_two_mul_pow_ne_zero (ι := ι) hr
  have hB : e ⁻¹' B =ᵐ[volume] dyadicCube 0 0 := by
    rw [preimage_cubeEquiv_closedBall_self hr, closure_dyadicCube]
    exact (dyadicCube_ae_eq_closedBall 0 0).symm
  have havg : ⨍ y in dyadicCube 0 0, (f ∘ e) y ∂volume = ⨍ y in B, f y ∂volume := by
    rw [← setAverage_congr hB]
    exact setAverage_comp_preimage_of_map_eq_smul hmap ha ENNReal.ofReal_ne_top f B
  have hJN := setLIntegral_exp_mul_norm_sub_setAverage_volume_le (q₀ := (0, 0))
    (integrableOn_comp_cubeEquiv hr hf) (setLAverage_comp_cubeEquiv_le hr hM) hρ
  rw [havg] at hJN
  have hint := setLIntegral_comp_preimage_of_map_eq_smul hmap
    (fun x => ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in B, f y ∂volume‖))) B
  have hvol : volume (e ⁻¹' B) = ENNReal.ofReal ((2 * r) ^ Fintype.card ι)⁻¹ * volume B := by
    rw [← e.map_apply, hmap, _root_.smul_apply, smul_eq_mul]
  rw [← ENNReal.mul_le_mul_iff_right ha ENNReal.ofReal_ne_top, ← hint, mul_left_comm, ← hvol]
  calc ∫⁻ x in e ⁻¹' B, ENNReal.ofReal (Real.exp (σ * ‖f (e x) - ⨍ y in B, f y ∂volume‖))
      = ∫⁻ x in dyadicCube 0 0,
          ENNReal.ofReal (Real.exp (σ * ‖(f ∘ e) x - ⨍ y in B, f y ∂volume‖)) :=
        setLIntegral_congr hB
    _ ≤ _ := hJN
    _ = _ := by rw [measure_congr hB]

/-- *The John–Nirenberg inequality* on a cube, for any additive Haar measure. Let {lean}`f` be
integrable on the closed sup-norm ball $`\operatorname{closedBall}(c, r) \subseteq \mathbb{R}^n`,
with mean oscillation $`\frac{1}{|B|} \int_B \|f - f_B\| \le M` on every closed ball
$`B \subseteq \operatorname{closedBall}(c, r)`. Then for every {lean}`s`,

$`\mu(\{x \in \operatorname{closedBall}(c, r) : \|f(x) - f_{\operatorname{closedBall}(c, r)}\| > s\}) \le 2 \exp(-(\log 2) s / (2^{n+1} M)) \mu(\operatorname{closedBall}(c, r))`.
-/
theorem measure_lt_norm_sub_setAverage_closedBall_le [CompleteSpace E]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure]
    (hf : IntegrableOn f (closedBall c r) μ)
    (hM : ∀ y ρ, closedBall y ρ ⊆ closedBall c r →
      ⨍⁻ x in closedBall y ρ, ‖f x - ⨍ z in closedBall y ρ, f z ∂μ‖ₑ ∂μ ≤ M)
    (s : ℝ) :
    μ {x ∈ closedBall c r | s < ‖f x - ⨍ y in closedBall c r, f y ∂μ‖} ≤
      ENNReal.ofReal (2 * Real.exp (-(Real.log 2 * s / (2 ^ (Fintype.card ι + 1) * M)))) *
        μ (closedBall c r) := by
  obtain ⟨a, hμ, havg, hfv, hMv⟩ := exists_eq_smul_volume_and_setLAverage_le
    (fun p : (ι → ℝ) × ℝ => closedBall p.1 p.2) hf (fun p => hM p.1 p.2)
  rw [havg, hμ, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]
  exact mul_le_mul_right
    (volume_lt_norm_sub_setAverage_closedBall_le hfv (fun y ρ => hMv (y, ρ)) s) a

/-- *Exponential integrability of functions of bounded mean oscillation* on a cube, for any additive
Haar measure. Let {lean}`f` be integrable on the closed sup-norm ball
$`\operatorname{closedBall}(c, r) \subseteq \mathbb{R}^n`, with mean oscillation
$`\frac{1}{|B|} \int_B \|f - f_B\| \le M` on every closed ball
$`B \subseteq \operatorname{closedBall}(c, r)`. If $`\rho = \exp(2^{n+1} \sigma M) < 2`, then

$`\int_{\operatorname{closedBall}(c, r)} \exp(\sigma \|f - f_{\operatorname{closedBall}(c, r)}\|) \, d\mu \le (1 + 2\rho / (2 - \rho)) \mu(\operatorname{closedBall}(c, r))`.
-/
theorem setLIntegral_exp_mul_norm_sub_setAverage_closedBall_le [CompleteSpace E]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure]
    (hf : IntegrableOn f (closedBall c r) μ)
    (hM : ∀ y ρ, closedBall y ρ ⊆ closedBall c r →
      ⨍⁻ x in closedBall y ρ, ‖f x - ⨍ z in closedBall y ρ, f z ∂μ‖ₑ ∂μ ≤ M)
    {σ : ℝ} (hρ : Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) < 2) :
    ∫⁻ x in closedBall c r,
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in closedBall c r, f y ∂μ‖)) ∂μ ≤
      ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)) /
        (2 - Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M)))) * μ (closedBall c r) := by
  obtain ⟨a, hμ, havg, hfv, hMv⟩ := exists_eq_smul_volume_and_setLAverage_le
    (fun p : (ι → ℝ) × ℝ => closedBall p.1 p.2) hf (fun p => hM p.1 p.2)
  rw [havg, hμ, Measure.restrict_smul, lintegral_smul_measure, _root_.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_right
    (setLIntegral_exp_mul_norm_sub_setAverage_closedBall_volume_le
      hfv (fun y ρ => hMv (y, ρ)) hρ) a

end ClosedBall

section EuclideanBall

/-! ### Euclidean balls

In $`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`, with any additive Haar measure $`\mu`,
suppose $`f` has mean oscillation at most $`M` on every Euclidean ball inside $`B(x_0, R)`. Let
$`s = \sqrt{n}` and let $`Q_0` be the cube of half-side $`r_0 = R / (2s)` centred at $`x_0`. For a
cube $`Q \subseteq Q_0` of half-side $`\rho`, its centre is at sup distance at most $`r_0 - \rho`
from $`x_0`, hence at Euclidean distance at most $`s(r_0 - \rho)`. Thus the Euclidean ball $`B` of
radius $`2s\rho` about that centre contains $`Q` and lies in $`B(x_0, R)`, since
$`2s\rho + s(r_0 - \rho) \le 2sr_0 = R`. Since $`B` lies in the cube of half-side $`2s\rho` about
the same centre, $`\mu B \le (2s)^n \mu Q`, and comparing mean oscillations on $`Q \subseteq B`
shows that $`f` has mean oscillation at most $`2 (2s)^n M` on every cube inside $`Q_0`. The
John–Nirenberg inequality on $`Q_0`, read through the measurable equivalence {name}`WithLp.ofLp`
between {forward_lean}`EuclideanSpace ℝ ι` and $`\iota \to \mathbb{R}` (which pushes $`\mu` forward
to a positive finite multiple of {name (full := MeasureTheory.MeasureSpace.volume)}`volume`, and
therefore preserves averages), then gives exponential integrability on $`Q_0`, and hence on the
Euclidean ball $`B(x_0, r_0) \subseteq Q_0`. This ball contains the cube of half-side $`r_0 / s`, so
$`\mu Q_0 \le s^n \mu B(x_0, r_0)`, and the averages of $`f` over $`Q_0` and over $`B(x_0, r_0)`
differ by at most $`s^n` times the mean oscillation on $`Q_0`. -/

open Metric WithLp EuclideanSpace

/-- *Mean oscillation on cubes from mean oscillation on Euclidean balls.* Let {lean}`f` have mean
oscillation at most {lean}`M` on every Euclidean ball inside $`B(x_0, R)`. Then on every cube $`Q`
of positive half-side inside the cube of half-side $`R / (2\sqrt{n})` centred at {lean}`x₀`, the
mean oscillation of {lean}`f` is at most $`2 (2\sqrt{n})^n M`. -/
private theorem setLAverage_preimage_closedBall_le [Nonempty ι] [CompleteSpace E]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {a : ℝ≥0∞}
    (he : μ.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = a • volume)
    {f : EuclideanSpace ℝ ι → E} {x₀ : EuclideanSpace ℝ ι} {R : ℝ}
    (hf : IntegrableOn f (ball x₀ R) μ)
    (hM : ∀ y s, ball y s ⊆ ball x₀ R →
      ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z ∂μ‖ₑ ∂μ ≤ M)
    {y : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : closedBall y ρ ⊆ closedBall (ofLp x₀) (R / (2 * √(Fintype.card ι)))) :
    ⨍⁻ x in ofLp ⁻¹' closedBall y ρ, ‖f x - ⨍ z in ofLp ⁻¹' closedBall y ρ, f z ∂μ‖ₑ ∂μ ≤
      2 * ENNReal.ofReal ((2 * √(Fintype.card ι)) ^ Fintype.card ι) * M := by
  set n := Fintype.card ι
  set s := √(n : ℝ)
  have hs : 0 < s := sqrt_card_pos
  set r₀ := R / (2 * s)
  set Q := ofLp ⁻¹' closedBall y ρ
  set z : EuclideanSpace ℝ ι := toLp 2 y
  set B := ball z (2 * s * ρ)
  -- Cube inclusion controls both the half-side and the distance between the centres.
  have hdist : dist z x₀ + s * ρ ≤ s * r₀ := by
    have hcenter := mul_le_mul_of_nonneg_left
      ((closedBall_subset_closedBall_iff hρ.le).1 hy) hs.le
    have hd : dist z x₀ ≤ s * dist y (ofLp x₀) :=
      PiLp.dist_le_sqrt_card_mul_dist_ofLp z x₀
    nlinarith
  have hQB : Q ⊆ B := (PiLp.preimage_ofLp_closedBall_subset_closedBall z ρ).trans
    (closedBall_subset_ball (by nlinarith))
  have hBR : B ⊆ ball x₀ R := ball_subset_ball' <| by
    have hscale : 2 * s * r₀ = R := by
      simp only [r₀]
      field_simp
    nlinarith [dist_nonneg (x := z) (y := x₀)]
  have hBQ : B ⊆ ofLp ⁻¹' closedBall y (2 * s * ρ) :=
    ball_subset_closedBall.trans (PiLp.closedBall_subset_preimage_ofLp_closedBall z _)
  have hratio : μ B / μ Q ≤ ENNReal.ofReal ((2 * s) ^ n) := by
    refine ENNReal.div_le_of_le_mul ((measure_mono hBQ).trans_eq ?_)
    rw [measure_preimage_ofLp_closedBall he _ (by positivity),
      measure_preimage_ofLp_closedBall he _ hρ.le, mul_left_comm (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 3
    ring
  calc ⨍⁻ x in Q, ‖f x - ⨍ z in Q, f z ∂μ‖ₑ ∂μ
      ≤ 2 * ⨍⁻ x in Q, ‖f x - ⨍ z in B, f z ∂μ‖ₑ ∂μ :=
        setLAverage_enorm_sub_setAverage_le (hf.mono_set (hQB.trans hBR)) _
    _ ≤ 2 * (μ B / μ Q * ⨍⁻ x in B, ‖f x - ⨍ z in B, f z ∂μ‖ₑ ∂μ) := by
        gcongr
        exact setLAverage_le_div_mul_setLAverage_of_subset hQB measure_ball_lt_top.ne
    _ ≤ 2 * (ENNReal.ofReal ((2 * s) ^ n) * M) := by
        gcongr
        exact hM _ _ hBR
    _ = _ := (mul_assoc _ _ _).symm

/-- The John–Nirenberg inequality on the cube $`Q_0` of half-side $`R / (2\sqrt{n})` centred at
{lean}`x₀`, for a function of mean oscillation at most {lean}`M` on the Euclidean balls inside
$`B(x_0, R)`. -/
private theorem setLIntegral_exp_preimage_closedBall_le [Nonempty ι] [CompleteSpace E]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {a : ℝ≥0∞} (ha : a ≠ 0)
    (ha' : a ≠ ⊤) (he : μ.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = a • volume)
    {f : EuclideanSpace ℝ ι → E} {x₀ : EuclideanSpace ℝ ι} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (ball x₀ R) μ)
    (hM : ∀ y s, ball y s ⊆ ball x₀ R →
      ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z ∂μ‖ₑ ∂μ ≤ M)
    {M' : ℝ≥0} (hM' : 2 * ENNReal.ofReal ((2 * √(Fintype.card ι)) ^ Fintype.card ι) * M ≤ M')
    {σ : ℝ} (hρ : Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M')) < 2) :
    ∫⁻ x in ofLp ⁻¹' closedBall (ofLp x₀) (R / (2 * √(Fintype.card ι))),
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ofLp ⁻¹' closedBall (ofLp x₀)
          (R / (2 * √(Fintype.card ι))), f y ∂μ‖)) ∂μ ≤
      ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M')) /
        (2 - Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M')))) *
        μ (ofLp ⁻¹' closedBall (ofLp x₀) (R / (2 * √(Fintype.card ι)))) := by
  set e := (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  set r₀ := R / (2 * √(Fintype.card ι : ℝ))
  have hs : 0 < √(Fintype.card ι : ℝ) := sqrt_card_pos
  have _ : 0 < r₀ := by positivity
  -- `f` read in the coordinates `ι → ℝ`.
  set g : (ι → ℝ) → E := fun y => f (toLp 2 y) with hg_def
  have hge : ∀ x, g (e x) = f x := fun x => by
    simp only [hg_def, e, MeasurableEquiv.toLp_symm_apply, toLp_ofLp]
  have hpre (S : Set (ι → ℝ)) : e ⁻¹' S = ofLp ⁻¹' S := by
    rw [MeasurableEquiv.coe_toLp_symm]
  -- The cube lies in `B(x₀, R)`, since its points are within `√n r₀ = R / 2` of `x₀`.
  have hQR : ofLp ⁻¹' closedBall (ofLp x₀) r₀ ⊆ ball x₀ R :=
    (PiLp.preimage_ofLp_closedBall_subset_closedBall x₀ r₀).trans <| closedBall_subset_ball <| by
      simp only [r₀]
      field_simp
      linarith
  have hg : IntegrableOn g (closedBall (ofLp x₀) r₀) := by
    have h : IntegrableOn g (closedBall (ofLp x₀) r₀) (μ.map e) := by
      rw [integrableOn_map_equiv, hpre, Function.comp_def]
      simp_rw [hge]
      exact hf.mono_set hQR
    rwa [he, IntegrableOn, Measure.restrict_smul, integrable_smul_measure ha ha'] at h
  have hMg : ∀ y ρ, closedBall y ρ ⊆ closedBall (ofLp x₀) r₀ →
      ⨍⁻ x in closedBall y ρ, ‖g x - ⨍ z in closedBall y ρ, g z ∂volume‖ₑ ∂volume ≤ M' := by
    intro y ρ hy
    rcases le_or_gt ρ 0 with hρ0 | hρ0
    · rw [setLAverage_eq, setLIntegral_measure_zero _ _
        ((subsingleton_closedBall y hρ0).measure_zero _), ENNReal.zero_div]
      exact zero_le
    rw [← setLAverage_enorm_sub_setAverage_comp_preimage_of_map_eq_smul he ha ha', hpre]
    simp_rw [hge]
    exact (setLAverage_preimage_closedBall_le he hf hM hρ0 hy).trans hM'
  have havg : ⨍ y in closedBall (ofLp x₀) r₀, g y ∂volume =
      ⨍ x in ofLp ⁻¹' closedBall (ofLp x₀) r₀, f x ∂μ := by
    rw [← setAverage_comp_preimage_of_map_eq_smul he ha ha' g, hpre]
    simp_rw [hge]
  have hJN := setLIntegral_exp_mul_norm_sub_setAverage_closedBall_le hg hMg hρ
  rw [havg] at hJN
  have hint := setLIntegral_comp_preimage_of_map_eq_smul he
    (fun y => ENNReal.ofReal (Real.exp (σ * ‖g y -
      ⨍ x in ofLp ⁻¹' closedBall (ofLp x₀) r₀, f x ∂μ‖))) (closedBall (ofLp x₀) r₀)
  rw [hpre] at hint
  simp_rw [hge] at hint
  calc ∫⁻ x in ofLp ⁻¹' closedBall (ofLp x₀) r₀,
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ofLp ⁻¹' closedBall (ofLp x₀) r₀, f y ∂μ‖)) ∂μ
      = a * ∫⁻ y in closedBall (ofLp x₀) r₀, ENNReal.ofReal (Real.exp (σ * ‖g y -
          ⨍ x in ofLp ⁻¹' closedBall (ofLp x₀) r₀, f x ∂μ‖)) := hint
    _ ≤ a * (ENNReal.ofReal (1 + 2 * Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M')) /
          (2 - Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M')))) *
          volume (closedBall (ofLp x₀) r₀)) := by gcongr
    _ = _ := by rw [mul_left_comm, ← measure_preimage_ofLp he]

/-- The ball $`B(x_0, R / (2\sqrt{n}))` lies in $`B(x_0, R)`. -/
private theorem ball_div_two_mul_sqrt_card_subset (x₀ : EuclideanSpace ℝ ι) (R : ℝ) :
    ball x₀ (R / (2 * √(Fintype.card ι))) ⊆ ball x₀ R := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Fintype.card_eq_zero]
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (div_nonpos_of_nonpos_of_nonneg hR (by positivity))]
    exact empty_subset _
  refine ball_subset_ball (div_le_self hR.le ?_)
  nlinarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ Fintype.card ι by exact_mod_cast Fintype.card_pos)]

/-- The averages of {lean}`f` over the cube $`Q` of half-side $`r_0 = R / (2\sqrt{n})` centred at
{lean}`x₀` and over the Euclidean ball $`B(x_0, r_0) \subseteq Q` differ by at most
$`\sqrt{n}^n M'`, where {lean}`M'` bounds the mean oscillation of {lean}`f` on cubes inside $`Q`. -/
private theorem norm_setAverage_preimage_closedBall_sub_setAverage_ball_le [Nonempty ι]
    [CompleteSpace E] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {a : ℝ≥0∞}
    (he : μ.map (MeasurableEquiv.toLp 2 (ι → ℝ)).symm = a • volume)
    {f : EuclideanSpace ℝ ι → E} {x₀ : EuclideanSpace ℝ ι} {R : ℝ} (hR : 0 < R)
    (hf : IntegrableOn f (ball x₀ R) μ)
    (hM : ∀ y s, ball y s ⊆ ball x₀ R →
      ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z ∂μ‖ₑ ∂μ ≤ M)
    {M' : ℝ≥0} (hM' : 2 * ENNReal.ofReal ((2 * √(Fintype.card ι)) ^ Fintype.card ι) * M ≤ M') :
    ‖(⨍ y in ofLp ⁻¹' closedBall (ofLp x₀) (R / (2 * √(Fintype.card ι))), f y ∂μ) -
        ⨍ y in ball x₀ (R / (2 * √(Fintype.card ι))), f y ∂μ‖ ≤
      √(Fintype.card ι) ^ Fintype.card ι * M' := by
  set n := Fintype.card ι
  set s := √(n : ℝ)
  have hs : 0 < s := sqrt_card_pos
  set r₀ := R / (2 * s)
  have hr₀ : 0 < r₀ := by positivity
  set Q := ofLp ⁻¹' closedBall (ofLp x₀) r₀
  set B := ball x₀ r₀
  have hBQ : B ⊆ Q :=
    ball_subset_closedBall.trans (PiLp.closedBall_subset_preimage_ofLp_closedBall x₀ _)
  have hQB : μ Q ≤ ENNReal.ofReal (s ^ n) * μ B := measure_preimage_ofLp_closedBall_le μ x₀ r₀
  have hQtop : μ Q ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hQB
  have hBR : B ⊆ ball x₀ R := ball_div_two_mul_sqrt_card_subset x₀ R
  have hB0 : μ B ≠ 0 := (measure_ball_pos μ x₀ hr₀).ne'
  have hosc : ⨍⁻ x in Q, ‖f x - ⨍ y in Q, f y ∂μ‖ₑ ∂μ ≤ M' :=
    (setLAverage_preimage_closedBall_le he hf hM hr₀ subset_rfl).trans hM'
  have h : ‖(⨍ y in B, f y ∂μ) - ⨍ y in Q, f y ∂μ‖ₑ ≤ ENNReal.ofReal (s ^ n) * M' :=
    (enorm_setAverage_sub_le_of_subset hBQ hB0 hQtop (hf.mono_set hBR).1 _).trans <| by
      gcongr
      exact ENNReal.div_le_of_le_mul hQB
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity)] at h
  rw [norm_sub_rev]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The John–Nirenberg inequality on the Euclidean ball $`B(x_0, R / (2\sqrt{n}))`, with explicit
constants, for a function of mean oscillation at most {lean}`M` on the Euclidean balls inside
$`B(x_0, R)`. -/
private theorem setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_nonneg [Nonempty ι]
    [CompleteSpace E] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {f : EuclideanSpace ℝ ι → E} {x₀ : EuclideanSpace ℝ ι} {R : ℝ}
    (hf : IntegrableOn f (ball x₀ R) μ)
    (hM : ∀ y s, ball y s ⊆ ball x₀ R →
      ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z ∂μ‖ₑ ∂μ ≤ M)
    {M' : ℝ≥0} (hM' : 2 * ENNReal.ofReal ((2 * √(Fintype.card ι)) ^ Fintype.card ι) * M ≤ M')
    {σ : ℝ} (hσ : 0 ≤ σ) (hρ : Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M')) < 2) :
    ∫⁻ x in ball x₀ (R / (2 * √(Fintype.card ι))),
        ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ball x₀ (R / (2 * √(Fintype.card ι))),
          f y ∂μ‖)) ∂μ ≤
      ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι *
        Real.exp (σ * (√(Fintype.card ι) ^ Fintype.card ι * M')) *
        (1 + 2 * Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M')) /
          (2 - Real.exp (σ * (2 ^ (Fintype.card ι + 1) * M'))))) *
        μ (ball x₀ (R / (2 * √(Fintype.card ι)))) := by
  obtain ⟨a, ha, ha', he⟩ := exists_map_toLp_symm_eq_smul μ
  have hs : 0 < √(Fintype.card ι : ℝ) := sqrt_card_pos
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.2 (div_nonpos_of_nonpos_of_nonneg hR (by positivity)),
      Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  set n := Fintype.card ι
  set s := √(n : ℝ)
  set r₀ := R / (2 * s)
  set Q := ofLp ⁻¹' closedBall (ofLp x₀) r₀
  set B := ball x₀ r₀
  set ρ := Real.exp (σ * (2 ^ (n + 1) * M'))
  have hBQ : B ⊆ Q :=
    ball_subset_closedBall.trans (PiLp.closedBall_subset_preimage_ofLp_closedBall x₀ _)
  have hQB : μ Q ≤ ENNReal.ofReal (s ^ n) * μ B := measure_preimage_ofLp_closedBall_le μ x₀ r₀
  have hJN := setLIntegral_exp_preimage_closedBall_le ha ha' he hR hf hM hM' hρ
  -- The averages of `f` over `B` and over `Q` differ by at most `sⁿ M'`.
  have hd : ‖(⨍ y in Q, f y ∂μ) - ⨍ y in B, f y ∂μ‖ ≤ s ^ n * M' :=
    norm_setAverage_preimage_closedBall_sub_setAverage_ball_le he hR hf hM hM'
  calc ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in B, f y ∂μ‖)) ∂μ
      ≤ ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * (s ^ n * M'))) *
          ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in Q, f y ∂μ‖)) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← mul_add]
        gcongr
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by rw [add_comm]; gcongr)
    _ = ENNReal.ofReal (Real.exp (σ * (s ^ n * M'))) *
          ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in Q, f y ∂μ‖)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (σ * (s ^ n * M'))) *
          ∫⁻ x in Q, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in Q, f y ∂μ‖)) ∂μ := by
        gcongr
    _ ≤ ENNReal.ofReal (Real.exp (σ * (s ^ n * M'))) *
          (ENNReal.ofReal (1 + 2 * ρ / (2 - ρ)) * (ENNReal.ofReal (s ^ n) * μ B)) := by
        gcongr
        exact hJN.trans (by gcongr)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

/-- The constants of the John–Nirenberg inequality on Euclidean balls. Let $`s \ge 0`, $`K > 0`, and
$`A = \log (3 / 2) / (2^{n+2} K)`. If $`\sigma M \le A`, then the ratio
$`\rho = \exp(\sigma(2^{n+1}, M'))`, with $`M' = 2 K M`, is at most $`3 / 2`, so
$`1 + 2\rho / (2 - \rho) \le 7`; and the constant
$`s^n \exp(\sigma s^n M') (1 + 2\rho / (2 - \rho))` is at most $`s^n \exp(2 s^n K A) \cdot 7`. -/
private theorem exp_mul_le_and_const_le {n : ℕ} {s K M σ : ℝ} (hs : 0 ≤ s) (hK : 0 < K)
    (hσM : σ * M ≤ Real.log (3 / 2) / (2 ^ (n + 2) * K)) :
    Real.exp (σ * (2 ^ (n + 1) * (2 * K * M))) ≤ 3 / 2 ∧
      s ^ n * Real.exp (σ * (s ^ n * (2 * K * M))) *
          (1 + 2 * Real.exp (σ * (2 ^ (n + 1) * (2 * K * M))) /
            (2 - Real.exp (σ * (2 ^ (n + 1) * (2 * K * M))))) ≤
        s ^ n * Real.exp (s ^ n * (2 * K) * (Real.log (3 / 2) / (2 ^ (n + 2) * K))) * 7 := by
  set A := Real.log (3 / 2) / (2 ^ (n + 2) * K)
  set ρ := Real.exp (σ * (2 ^ (n + 1) * (2 * K * M)))
  have hρ : ρ ≤ 3 / 2 := by
    have hkey : σ * (2 ^ (n + 1) * (2 * K * M)) ≤ Real.log (3 / 2) := by
      calc σ * (2 ^ (n + 1) * (2 * K * M)) = 2 ^ (n + 2) * K * (σ * M) := by ring
        _ ≤ 2 ^ (n + 2) * K * A := by gcongr
        _ = Real.log (3 / 2) := by simp only [A]; field_simp
    calc ρ ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.2 hkey
      _ = 3 / 2 := Real.exp_log (by norm_num)
  have hexp : σ * (s ^ n * (2 * K * M)) ≤ s ^ n * (2 * K) * A := by
    calc σ * (s ^ n * (2 * K * M)) = s ^ n * (2 * K) * (σ * M) := by ring
      _ ≤ s ^ n * (2 * K) * A := by gcongr
  have hC₁ : 1 + 2 * ρ / (2 - ρ) ≤ 7 := by
    have : 2 * ρ / (2 - ρ) ≤ 6 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have : 0 < 2 - ρ := by linarith
  exact ⟨hρ, by gcongr⟩

/-- *The John–Nirenberg inequality on Euclidean balls.* There are constants $`A > 0` and $`C`,
depending only on the dimension $`n`, such that the following holds for every additive Haar measure
$`\mu` on $`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`. Let $`f : \mathbb{R}^n \to E` be
integrable on the ball $`B(x_0, R)`, with mean oscillation $`\frac{1}{|B|} \int_B \|f - f_B\| \le M`
on every ball $`B \subseteq B(x_0, R)`. If $`\sigma M \le A`, then on the concentric ball
$`B' = B(x_0, R / (2\sqrt{n}))`,

$`\int_{B'} \exp (\sigma \|f - f_{B'}\|) \le C |B'|`. -/
theorem exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {f : EuclideanSpace ℝ ι → E} {x₀ : EuclideanSpace ℝ ι} {R : ℝ} {M : ℝ≥0} {σ : ℝ},
      IntegrableOn f (ball x₀ R) μ →
      (∀ y s, ball y s ⊆ ball x₀ R →
        ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z ∂μ‖ₑ ∂μ ≤ M) →
      σ * M ≤ A →
      ∫⁻ x in ball x₀ (R / (2 * √(Fintype.card ι))),
          ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ball x₀ (R / (2 * √(Fintype.card ι))),
            f y ∂μ‖)) ∂μ ≤
        C * μ (ball x₀ (R / (2 * √(Fintype.card ι)))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In dimension `0` the ball `B(x₀, R / 0) = B(x₀, 0)` is empty.
    refine ⟨1, one_pos, 0, fun {E} _ _ _ μ _ f x₀ R M σ _ _ _ => ?_⟩
    simp [Fintype.card_eq_zero]
  set n := Fintype.card ι
  set s := √(n : ℝ)
  have hs : 1 ≤ s := Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
  set K := (2 * s) ^ n
  have hK : 0 < K := by positivity
  set A := Real.log (3 / 2) / (2 ^ (n + 2) * K)
  have hA : 0 < A := div_pos (Real.log_pos (by norm_num)) (by positivity)
  set C : ℝ≥0 := (s ^ n * Real.exp (s ^ n * (2 * K) * A) * 7).toNNReal
  have hCK : (C : ℝ) = s ^ n * Real.exp (s ^ n * (2 * K) * A) * 7 :=
    Real.coe_toNNReal _ (by positivity)
  have hC : 1 ≤ (C : ℝ) := hCK ▸ one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hs) (Real.one_le_exp (by positivity))) (by norm_num)
  refine ⟨A, hA, C, fun {E} _ _ _ μ _ f x₀ R M σ hf hM hσM => ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal]
  set B := ball x₀ (R / (2 * s))
  rcases le_or_gt σ 0 with hσ | hσ
  · calc ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in B, f y ∂μ‖)) ∂μ
        ≤ ∫⁻ _ in B, 1 ∂μ := lintegral_mono fun x => ENNReal.ofReal_le_one.2
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hσ (norm_nonneg _)))
      _ = μ B := by rw [setLIntegral_const, one_mul]
      _ ≤ ENNReal.ofReal C * μ B := le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hC)
  set M' : ℝ≥0 := 2 * K.toNNReal * M
  have hM'K : (M' : ℝ) = 2 * K * M := by
    simp only [M', NNReal.coe_mul, Real.coe_toNNReal _ hK.le, NNReal.coe_ofNat]
  have hM' : 2 * ENNReal.ofReal K * M ≤ M' := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := M'), hM'K,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat]
  -- With `M' = 2 K M`, the John–Nirenberg ratio `exp (σ 2ⁿ⁺¹ M')` is at most `3 / 2` and the
  -- constant of the explicit estimate is at most `C`.
  obtain ⟨hρ, hfinal⟩ := exp_mul_le_and_const_le (n := n) (s := s) (by positivity) hK hσM
  rw [← hM'K] at hρ hfinal
  refine (setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_nonneg hf hM hM' hσ.le
    (by linarith)).trans ?_
  gcongr
  exact hfinal.trans_eq hCK.symm

/-- *The John–Nirenberg inequality for functions of bounded mean oscillation.* There are constants
$`A > 0` and $`C`, depending only on the dimension $`n`, such that the following holds for every
additive Haar measure $`\mu` on $`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`. If
$`f : \mathbb{R}^n \to E` is locally integrable with $`\|f\|_{\mathrm{BMO}} \le M` and
$`\sigma M \le A`, then on every ball $`B`,

$`\int_B \exp (\sigma \|f - f_B\|) \le C |B|`. -/
theorem exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_bmoSeminorm_le :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {f : EuclideanSpace ℝ ι → E} {M : ℝ≥0} {σ : ℝ},
      LocallyIntegrable f μ → bmoSeminorm f μ ≤ M → σ * M ≤ A →
      ∀ (x₀ : EuclideanSpace ℝ ι) (r : ℝ),
        ∫⁻ x in ball x₀ r, ENNReal.ofReal (Real.exp (σ * ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖)) ∂μ ≤
          C * μ (ball x₀ r) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- `ℝⁿ` is a point, so the oscillation vanishes and `C = 1` works.
    refine ⟨1, one_pos, 1, fun {E} _ _ _ μ _ f M σ _ _ _ x₀ r => ?_⟩
    have hsub : Subsingleton (EuclideanSpace ℝ ι) := inferInstance
    by_cases h0 : μ (ball x₀ r) = 0
    · simp [Measure.restrict_eq_zero.2 h0]
    by_cases htop : μ (ball x₀ r) = ∞
    · simp [htop]
    have hfc : f = fun _ ↦ f x₀ := funext fun y ↦ congrArg f (Subsingleton.elim _ _)
    rw [hfc, setAverage_const h0 htop]
    simp
  obtain ⟨A, hA, C, h⟩ := exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le (ι := ι)
  refine ⟨A, hA, C, fun {E} _ _ _ μ _ f M σ hf hM hσ x₀ r => ?_⟩
  have hR : 2 * √(Fintype.card ι : ℝ) * r / (2 * √(Fintype.card ι : ℝ)) = r := by
    field_simp
  have := h (x₀ := x₀) (R := 2 * √(Fintype.card ι : ℝ) * r)
    ((hf.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    (fun y s _ => (setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ y s).trans hM) hσ
  rwa [hR] at this

/-- *Moser's crossover estimate.* There are constants $`A > 0` and $`C`, depending only on the
dimension $`n`, such that the following holds for every additive Haar measure $`\mu` on
$`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`. Let $`f : \mathbb{R}^n \to \mathbb{R}` be
integrable on the ball $`B(x_0, R)`, with mean oscillation $`\frac{1}{|B|} \int_B |f - f_B| \le M`
on every ball $`B \subseteq B(x_0, R)`. If $`|\sigma| M \le A`, then on the concentric ball
$`B' = B(x_0, R / (2\sqrt{n}))`,

$`\left(\int_{B'} \exp(\sigma f)\right) \left(\int_{B'} \exp(-\sigma f)\right) \le C |B'|^2`.

For $`f = \log u`, with $`u` positive, this compares the averages of $`u^{\sigma}` and of
$`u^{-\sigma}` over $`B'`: it is the step of Moser's proof of the Harnack inequality that links the
bounds for positive powers of a supersolution to those for its negative powers. -/
theorem exists_setLIntegral_exp_mul_mul_setLIntegral_exp_neg_mul_ball_le :
    ∃ A : ℝ, 0 < A ∧ ∃ C : ℝ≥0, ∀ {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {f : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {R : ℝ} {M : ℝ≥0} {σ : ℝ},
      IntegrableOn f (ball x₀ R) μ →
      (∀ y s, ball y s ⊆ ball x₀ R →
        ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z ∂μ‖ₑ ∂μ ≤ M) →
      |σ| * M ≤ A →
      (∫⁻ x in ball x₀ (R / (2 * √(Fintype.card ι))), ENNReal.ofReal (Real.exp (σ * f x)) ∂μ) *
          ∫⁻ x in ball x₀ (R / (2 * √(Fintype.card ι))),
            ENNReal.ofReal (Real.exp (-(σ * f x))) ∂μ ≤
        C * μ (ball x₀ (R / (2 * √(Fintype.card ι)))) ^ 2 := by
  obtain ⟨A, hA, C, h⟩ := exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le (ι := ι)
  refine ⟨A, hA, C ^ 2, fun {μ} _ f x₀ R M σ hf hM hσM => ?_⟩
  set B := ball x₀ (R / (2 * √(Fintype.card ι)))
  set c := ⨍ y in B, f y ∂μ
  set I := ∫⁻ x in B, ENNReal.ofReal (Real.exp (|σ| * ‖f x - c‖)) ∂μ
  have hI : I ≤ C * μ B := h hf hM hσM
  -- `exp (τ f) ≤ exp (τ c) exp (|τ| |f - c|)` pointwise.
  have hle (τ : ℝ) (hτ : |τ| = |σ|) :
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (τ * f x)) ∂μ ≤
        ENNReal.ofReal (Real.exp (τ * c)) * I := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hτ]
    gcongr
    calc τ * f x = τ * c + τ * (f x - c) := by ring
      _ ≤ τ * c + |τ| * ‖f x - c‖ := by
          rw [Real.norm_eq_abs, ← abs_mul]
          gcongr
          exact le_abs_self _
  have hneg := hle (-σ) (abs_neg σ)
  simp only [neg_mul] at hneg
  calc (∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * f x)) ∂μ) *
        ∫⁻ x in B, ENNReal.ofReal (Real.exp (-(σ * f x))) ∂μ
      ≤ (ENNReal.ofReal (Real.exp (σ * c)) * I) * (ENNReal.ofReal (Real.exp (-(σ * c))) * I) := by
        gcongr
        exact hle σ rfl
    _ = I ^ 2 := by
        rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul, sq]
    _ ≤ (C * μ B) ^ 2 := by gcongr
    _ = ((C ^ 2 : ℝ≥0) : ℝ≥0∞) * μ B ^ 2 := by
        rw [ENNReal.coe_pow, mul_pow]

/-! ### The distribution form

Markov's inequality for $`\exp (\sigma \|f - f_B\|)` turns exponential integrability into
exponential decay of the distribution function: at the rate $`\sigma = A / M`,
$`|\{x \in B : \|f(x) - f_B\| > t\}| \le \exp(-\sigma t) \int_B \exp(\sigma \|f - f_B\|) \le C \exp(-A t / M) |B|`.
-/

omit [NormedSpace ℝ E] in
/-- *Markov's inequality for $`\exp (\sigma \|f - c\|)`.* If $`\sigma \ge 0` and
$`\int_B \exp (\sigma \|f - c\|) \le C |B|`, then
$`|\{x \in B : \|f(x) - c\| > t\}| \le C \exp(-\sigma t) |B|` for every {lean}`t`. -/
private theorem measure_lt_norm_sub_le_of_setLIntegral_exp_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {B : Set X} {f : X → E} (hf : AEStronglyMeasurable f (μ.restrict B)) (c : E)
    {σ : ℝ} (hσ : 0 ≤ σ) {C : ℝ≥0}
    (h : ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ ≤ C * μ B) (t : ℝ) :
    μ {x ∈ B | t < ‖f x - c‖} ≤ ENNReal.ofReal (C * Real.exp (-(σ * t))) * μ B := by
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (σ * ‖f x - c‖))) (μ.restrict B) :=
    (((hf.sub aestronglyMeasurable_const).norm.aemeasurable.const_mul σ).exp).ennreal_ofReal
  have hinv : (ENNReal.ofReal (Real.exp (σ * t)))⁻¹ = ENNReal.ofReal (Real.exp (-(σ * t))) := by
    rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  calc μ {x ∈ B | t < ‖f x - c‖}
      ≤ μ.restrict B
          {x | ENNReal.ofReal (Real.exp (σ * t)) ≤ ENNReal.ofReal (Real.exp (σ * ‖f x - c‖))} := by
        refine le_trans ?_ (Measure.le_restrict_apply _ _)
        refine measure_mono fun x hx => ⟨?_, hx.1⟩
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by gcongr; exact hx.2.le))
    _ ≤ (∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ) /
          ENNReal.ofReal (Real.exp (σ * t)) :=
        meas_ge_le_lintegral_div hmeas (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top
    _ ≤ C * μ B / ENNReal.ofReal (Real.exp (σ * t)) := by gcongr
    _ = ENNReal.ofReal (C * Real.exp (-(σ * t))) * μ B := by
        rw [div_eq_mul_inv, hinv, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        ring

/-- The rate $`\sigma = A / M` satisfies $`\sigma M \le A`, including when $`M = 0`. -/
private theorem div_mul_le_of_nonneg {A : ℝ} (hA : 0 ≤ A) (M : ℝ) : A / M * M ≤ A := by
  rcases eq_or_ne M 0 with h0 | h0
  · simp [h0, hA]
  · exact (div_mul_cancel₀ A h0).le

/-- *The John–Nirenberg inequality on Euclidean balls, distribution form.* There are constants
$`C_1` and $`C_2 > 0`, depending only on the dimension $`n`, such that the following holds for every
additive Haar measure $`\mu` on $`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`. Let
$`f : \mathbb{R}^n \to E` be integrable on the ball $`B(x_0, R)`, with mean oscillation
$`\frac{1}{|B|} \int_B \|f - f_B\| \le M` on every ball $`B \subseteq B(x_0, R)`. Then on the
concentric ball $`B' = B(x_0, R / (2\sqrt{n}))`, for every $`t`,

$`|\{x \in B' : \|f(x) - f_{B'}\| > t\}| \le C_1 \exp(-C_2 t / M) |B'|`.

When $`M = 0`, Lean's convention $`t / 0 = 0` makes the exponent $`0`, and the bound reads
$`C_1 |B'|`. -/
theorem exists_measure_lt_norm_sub_setAverage_ball_le :
    ∃ C₁ : ℝ≥0, ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {f : EuclideanSpace ℝ ι → E} {x₀ : EuclideanSpace ℝ ι} {R : ℝ} {M : ℝ≥0},
      IntegrableOn f (ball x₀ R) μ →
      (∀ y s, ball y s ⊆ ball x₀ R →
        ⨍⁻ x in ball y s, ‖f x - ⨍ z in ball y s, f z ∂μ‖ₑ ∂μ ≤ M) →
      ∀ t : ℝ, μ {x ∈ ball x₀ (R / (2 * √(Fintype.card ι))) |
          t < ‖f x - ⨍ y in ball x₀ (R / (2 * √(Fintype.card ι))), f y ∂μ‖} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(C₂ * t / M))) *
          μ (ball x₀ (R / (2 * √(Fintype.card ι)))) := by
  obtain ⟨A, hA, C, hJN⟩ := exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le (ι := ι)
  refine ⟨C, A, hA, fun {E} _ _ _ μ _ f x₀ R M hf hM t => ?_⟩
  -- Markov's inequality at the rate `σ = A / M`.
  have h := measure_lt_norm_sub_le_of_setLIntegral_exp_le
    (hf.mono_set (ball_div_two_mul_sqrt_card_subset x₀ R)).aestronglyMeasurable _
    (div_nonneg hA.le M.coe_nonneg) (hJN hf hM (div_mul_le_of_nonneg hA.le M)) t
  rwa [div_mul_eq_mul_div] at h

/-- *The John–Nirenberg inequality for functions of bounded mean oscillation.* There are constants
$`C_1` and $`C_2 > 0`, depending only on the dimension $`n`, such that the following holds for every
additive Haar measure $`\mu` on $`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`. If
$`f : \mathbb{R}^n \to E` is locally integrable, then on every ball $`B` and for every $`t`,

$`|\{x \in B : \|f(x) - f_B\| > t\}| \le C_1 \exp(-C_2 t / \|f\|_{\mathrm{BMO}}) |B|`.

When $`\|f\|_{\mathrm{BMO}}` is $`0` or $`\infty`, the real number
$`\operatorname{toReal}(\operatorname{bmoSeminorm}(f, \mu))` in the exponent is $`0`, so Lean's
convention $`t / 0 = 0` makes the exponent $`0`, and the bound reads $`C_1 |B|`. -/
theorem exists_measure_lt_norm_sub_setAverage_ball_le_exp_bmoSeminorm :
    ∃ C₁ : ℝ≥0, ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
      {f : EuclideanSpace ℝ ι → E}, LocallyIntegrable f μ →
      ∀ (x₀ : EuclideanSpace ℝ ι) (r t : ℝ),
        μ {x ∈ ball x₀ r | t < ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(C₂ * t / (bmoSeminorm f μ).toReal))) *
            μ (ball x₀ r) := by
  obtain ⟨A, hA, C, hJN⟩ :=
    exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_bmoSeminorm_le (ι := ι)
  refine ⟨max C 1, A, hA, fun {E} _ _ _ μ _ f hf x₀ r t => ?_⟩
  rcases eq_or_ne (bmoSeminorm f μ) ∞ with htop | htop
  · rw [show (bmoSeminorm f μ).toReal = 0 by simp [htop], div_zero, neg_zero, Real.exp_zero,
      mul_one]
    exact (measure_mono (sep_subset _ _)).trans
      (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (by simp)))
  -- Markov's inequality at the rate `σ = A / ‖f‖_{BMO}`.
  have h := measure_lt_norm_sub_le_of_setLIntegral_exp_le (C := max C 1)
    ((hf.integrableOn_isCompact (isCompact_closedBall x₀ r)).mono_set
      ball_subset_closedBall).aestronglyMeasurable _
    (div_nonneg hA.le (bmoSeminorm f μ).toNNReal.coe_nonneg)
    ((hJN hf (ENNReal.coe_toNNReal htop).ge (div_mul_le_of_nonneg hA.le _) x₀ r).trans
      (by gcongr; exact le_max_left _ _)) t
  rwa [div_mul_eq_mul_div, ENNReal.coe_toNNReal_eq_toReal] at h

/-! ### The $`L^p` form

Since $`t^p \le (p / \sigma)^p \exp (\sigma t)` for $`t \ge 0` and $`\sigma > 0`, exponential
integrability of $`\sigma \|f - f_B\|` at the rate $`\sigma = A / \|f\|_{\mathrm{BMO}}` controls
every power $`\|f - f_B\|^p`, with a constant of order $`\|f\|_{\mathrm{BMO}}^p`. -/

section Lp

open Filter Topology

/-- The $`L^p` form of the John–Nirenberg inequality for a fixed positive bound $`M` on the BMO
seminorm. -/
private theorem exists_setLAverage_enorm_sub_setAverage_rpow_le_of_bmoSeminorm_le
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {f : EuclideanSpace ℝ ι → E}
      {M : ℝ≥0}, LocallyIntegrable f μ → 0 < M → bmoSeminorm f μ ≤ M →
      ∀ (x₀ : EuclideanSpace ℝ ι) (r : ℝ),
        ⨍⁻ x in ball x₀ r, ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖ₑ ^ p ∂μ ≤ C * (M : ℝ≥0∞) ^ p := by
  obtain ⟨A, hA, C₀, hJN⟩ :=
    exists_setLIntegral_exp_mul_norm_sub_setAverage_ball_le_of_bmoSeminorm_le (ι := ι)
  set K : ℝ := (p / A) ^ p
  -- `C₀ + 1` rather than `C₀` keeps the constant positive.
  refine ⟨K.toNNReal * (C₀ + 1), mul_pos (Real.toNNReal_pos.2 (by positivity))
    (add_pos_of_nonneg_of_pos zero_le one_pos), fun {E} _ _ _ μ _ f M hf hM0 hfM x₀ r => ?_⟩
  set B := ball x₀ r
  set c := ⨍ y in B, f y ∂μ
  -- John–Nirenberg at the rate `σ = A / M`.
  set σ := A / M
  have hσ : 0 < σ := div_pos hA (NNReal.coe_pos.2 hM0)
  have hint :
      ∫⁻ x in B, ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ ≤ (C₀ + 1 : ℝ≥0) * μ B :=
    (hJN hf hfM (div_mul_cancel₀ A (NNReal.coe_ne_zero.2 hM0.ne')).le x₀ r).trans
      (by gcongr; exact_mod_cast le_self_add)
  -- Pointwise, `‖v‖ ^ p ≤ (p / σ) ^ p exp (σ ‖v‖) = K M ^ p exp (σ ‖v‖)`.
  have hpt (x : EuclideanSpace ℝ ι) : ‖f x - c‖ₑ ^ p ≤
      ENNReal.ofReal (K * (M : ℝ) ^ p) * ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs ‖f x - c‖ hp.le hσ.ne'
    rw [abs_norm, abs_of_pos hσ] at h
    have hpσ : p / σ = p / A * M := by
      simp only [σ]
      field_simp [hA.ne', NNReal.coe_ne_zero.2 hM0.ne']
    rwa [hpσ, Real.mul_rpow (by positivity) M.coe_nonneg] at h
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ x in B, ‖f x - c‖ₑ ^ p ∂μ
      ≤ ∫⁻ x in B, ENNReal.ofReal (K * (M : ℝ) ^ p) *
          ENNReal.ofReal (Real.exp (σ * ‖f x - c‖)) ∂μ := lintegral_mono hpt
    _ ≤ ENNReal.ofReal (K * (M : ℝ) ^ p) * ((C₀ + 1 : ℝ≥0) * μ B) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = (K.toNNReal * (C₀ + 1) : ℝ≥0) * (M : ℝ≥0∞) ^ p * μ B := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg M.coe_nonneg hp.le,
          ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
        ring

/-- *The John–Nirenberg inequality in $`L^p` form.* For every exponent $`0 < p` there is a constant
$`C`, depending only on the dimension $`n \ge 1` and on {lean}`p`, such that the following holds for
every additive Haar measure $`\mu` on $`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`. If
$`f : \mathbb{R}^n \to E` is locally integrable, then on every ball $`B`

$`\frac{1}{|B|} \int_B \|f - f_B\|^p \le C \|f\|_{\mathrm{BMO}}^p`. -/
theorem exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow {p : ℝ}
    (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {f : EuclideanSpace ℝ ι → E},
      LocallyIntegrable f μ → ∀ (x₀ : EuclideanSpace ℝ ι) (r : ℝ),
        ⨍⁻ x in ball x₀ r, ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖ₑ ^ p ∂μ ≤
          C * bmoSeminorm f μ ^ p := by
  obtain ⟨C, hC0, hC⟩ := exists_setLAverage_enorm_sub_setAverage_rpow_le_of_bmoSeminorm_le
    (ι := ι) hp
  refine ⟨C, fun {E} _ _ _ μ _ f hf x₀ r => ?_⟩
  rcases eq_or_ne (bmoSeminorm f μ) ∞ with htop | htop
  · rw [htop, ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC0.ne')]
    exact le_top
  -- For finite `‖f‖_{BMO} = m`, apply the bound with `M = m + ε` and let `ε → 0`.
  set m := (bmoSeminorm f μ).toNNReal
  have hm : bmoSeminorm f μ = m := (ENNReal.coe_toNNReal htop).symm
  have hlim : Tendsto (fun ε : ℝ≥0 => (C : ℝ≥0∞) * ((m + ε : ℝ≥0) : ℝ≥0∞) ^ p) (𝓝[>] 0)
      (𝓝 (C * (m : ℝ≥0∞) ^ p)) := by
    have hc : Continuous fun ε : ℝ≥0 => ((m + ε : ℝ≥0) : ℝ≥0∞) ^ p :=
      ENNReal.continuous_rpow_const.comp
        (ENNReal.continuous_coe.comp (continuous_const.add continuous_id))
    have h := hc.tendsto 0
    rw [add_zero] at h
    exact (ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)).mono_left nhdsWithin_le_nhds
  rw [hm]
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hC hf
    (add_pos_of_nonneg_of_pos zero_le hε) ?_ x₀ r)
  rw [hm]
  exact_mod_cast le_self_add

/-- *Functions of bounded mean oscillation are locally in every $`L^p`, $`p < \infty`.* On
$`\mathbb{R}^n` = {forward_lean}`EuclideanSpace ℝ ι`, $`n \ge 1`, with an additive Haar measure, a
function of bounded mean oscillation lies in $`L^p` of every ball for every finite exponent
{lean}`p`. -/
theorem MemBMO.memLp_restrict_ball [CompleteSpace E]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {f : EuclideanSpace ℝ ι → E}
    (hf : MemBMO f μ) {p : ℝ≥0∞} (hp : p ≠ ∞) (x₀ : EuclideanSpace ℝ ι) (r : ℝ) :
    MemLp f p (μ.restrict (ball x₀ r)) := by
  have hfm : AEStronglyMeasurable f (μ.restrict (ball x₀ r)) :=
    hf.locallyIntegrable.aestronglyMeasurable.restrict
  rcases eq_or_ne p 0 with rfl | hp0
  · refine memLp_zero_iff.2 ⟨hfm, (measure_mono (Set.subset_univ _)).trans_lt ?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  have hB : μ (ball x₀ r) ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure (μ.restrict (ball x₀ r)) := isFiniteMeasure_restrict.2 hB
  set c := ⨍ y in ball x₀ r, f y ∂μ
  -- `f - c` lies in `Lᵖ(B)` by the `Lᵖ` form of the John–Nirenberg inequality.
  have hsub : MemLp (fun x => f x - c) p (μ.restrict (ball x₀ r)) := by
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp
      (hfm.sub aestronglyMeasurable_const)).2 ?_
    obtain ⟨C, hC⟩ := exists_setLAverage_enorm_sub_setAverage_rpow_le_mul_bmoSeminorm_rpow
      (ι := ι) (ENNReal.toReal_pos hp0 hp)
    rw [← measure_mul_setLAverage _ hB]
    exact ENNReal.mul_lt_top hB.lt_top ((hC hf.locallyIntegrable x₀ r).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hf.bmoSeminorm_ne_top)))
  convert hsub.add (memLp_const c) using 1
  ext x
  simp

end Lp

end EuclideanBall

end TauCeti
