/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.Probability.InfinitelyDivisible.LevyTriplet
public import TauCeti.Data.Real.Truncation
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lévy–Khintchine exponent of a triplet

For a Lévy–Khintchine triplet $`T = (b, \sigma^2, \nu)` with truncation $`x \cdot 1_{|x| \le 1}`,
the Lévy–Khintchine exponent is
$`\psi(t) = i b t - \sigma^2 t^2 / 2 + \int (e^{itx} - 1 - i t x 1_{|x| \le 1}) \, d\nu(x)`, and a
law $`\mu` on $`\mathbb{R}` has triplet $`T` when its characteristic function is $`\exp \circ \psi`.

The integrand $`\operatorname{levyIntegrand}(t, x) = e^{itx} - 1 - i t x 1_{|x| \le 1}`, written
with the truncation {name}`Real.truncate`, $`\operatorname{truncate}(1, x) = x 1_{|x| \le 1}`, is at
most $`(t^2 / 2 + 2) \min 1 x^2` in norm: on $`|x| \le 1` it is the second-order Taylor remainder of
$`e^{itx}`, at most $`t^2 x^2 / 2`, and on $`|x| > 1` it is $`e^{itx} - 1`, at most $`2`. Hence it
is integrable against every measure that integrates $`\min 1 x^2`, in particular against the Lévy
measure of a triplet, and the exponent is continuous by dominated convergence.

## Main definitions

* {forward_lean}`TauCeti.levyIntegrand t x`: the integrand $`e^{itx} - 1 - i t x 1_{|x| \le 1}`.
* {forward_lean}`TauCeti.LevyTriplet.exponent T t`: the Lévy–Khintchine exponent $`\psi(t)` of $`T`.
* {forward_lean}`TauCeti.HasLevyTriplet μ T`: $`\operatorname{charFun}(\mu, t) = \exp(\psi(t))` for
  every $`t`.

## Main results

* {forward}`TauCeti.norm_levyIntegrand_le`:
  $`\|\operatorname{levyIntegrand}(t, x)\| \le (t^2 / 2 + 2) \min 1 x^2`.
* {forward}`TauCeti.integrable_levyIntegrand`: the integrand is integrable against every measure
  integrating $`\min 1 x^2`, and {forward}`TauCeti.LevyTriplet.integrable_levyIntegrand` against the
  Lévy measure of a triplet.
* {forward}`TauCeti.LevyTriplet.exponent_zero`, {forward}`TauCeti.LevyTriplet.exponent_neg`,
  {forward}`TauCeti.LevyTriplet.continuous_exponent`: $`\psi(0) = 0`,
  $`\psi(-t) = \overline{\psi(t)}`, and $`\psi` is continuous.
* {forward}`TauCeti.LevyTriplet.exponent_smul`: the exponent of $`c \cdot T` is $`c` times the
  exponent of $`T`.
* {forward}`TauCeti.LevyTriplet.exponent_eq_of_isFiniteMeasure`: for a finite Lévy measure, the
  exponent with the truncation term integrated separately.
* {forward}`TauCeti.HasLevyTriplet.isProbabilityMeasure`: a measure with a triplet is a probability
  measure.
* {forward}`TauCeti.HasLevyTriplet.measure_eq`: a triplet determines its law.

The integrand bound, the integrability and the properties of the exponent are adapted from the
lean-CKMA project (https://github.com/bjbraams/lean-CKMA), file
CKMA/Probability/InfinitelyDivisible/Exponent.lean.

## References

* O. Kallenberg, _Foundations of Modern Probability_, 3rd ed., Springer, 2021, Corollary 7.6,
  p. 151: the source of the truncation $`1_{|x| \le 1}` used here.
* A. Klenke, _Probability Theory_, 2nd ed., Springer, 2014, Definition 16.16 and Theorem 16.17.
  Klenke truncates with $`1_{|x| < 1}`; the two drifts differ by $`\int_{|x| = 1} x \, d\nu`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- The Lévy–Khintchine integrand $`e^{itx} - 1 - i t x 1_{|x| \le 1}` at frequency {lean}`t` and
jump size {lean}`x`, with the truncation {name}`Real.truncate`,
$`\operatorname{truncate}(1, x) = x 1_{|x| \le 1}`. -/
def levyIntegrand (t x : ℝ) : ℂ :=
  cexp (t * x * I) - 1 - (t : ℂ) * (Real.truncate 1 x : ℂ) * I

/-- Unfolding {name}`levyIntegrand`. -/
theorem levyIntegrand_def (t x : ℝ) :
    levyIntegrand t x = cexp (t * x * I) - 1 - (t : ℂ) * (Real.truncate 1 x : ℂ) * I :=
  (rfl)

/-- The Lévy–Khintchine integrand vanishes at frequency $`0`. -/
@[simp]
theorem levyIntegrand_zero_left (x : ℝ) : levyIntegrand 0 x = 0 := by
  simp [levyIntegrand_def]

/-- The Lévy–Khintchine integrand vanishes at jump size $`0`. -/
@[simp]
theorem levyIntegrand_zero_right (t : ℝ) : levyIntegrand t 0 = 0 := by
  simp [levyIntegrand_def]

/-- Conjugating the Lévy–Khintchine integrand reverses the frequency. -/
@[simp]
theorem conj_levyIntegrand (t x : ℝ) :
    starRingEnd ℂ (levyIntegrand t x) = levyIntegrand (-t) x := by
  have hexp : starRingEnd ℂ (cexp (t * x * I)) = cexp ((-t : ℝ) * x * I) := by
    rw [← exp_conj]
    simp
  rw [levyIntegrand_def, levyIntegrand_def]
  simp [hexp]

/-- The Lévy–Khintchine integrand is Borel measurable in the jump size. -/
@[fun_prop]
theorem measurable_levyIntegrand (t : ℝ) : Measurable (levyIntegrand t) := by
  rw [funext (levyIntegrand_def t)]
  fun_prop

/-- The Lévy–Khintchine integrand is continuous in the frequency. -/
@[fun_prop]
theorem continuous_levyIntegrand_left (x : ℝ) : Continuous fun t : ℝ ↦ levyIntegrand t x := by
  simp only [levyIntegrand_def]
  fun_prop

/-- The Lévy–Khintchine integrand is continuous in the jump size away from $`|x| = 1`. -/
@[fun_prop]
theorem continuousAt_levyIntegrand_right (t : ℝ) {x : ℝ} (hx : |x| ≠ 1) :
    ContinuousAt (levyIntegrand t) x := by
  rw [funext (levyIntegrand_def t)]
  have := Real.continuousAt_truncate hx
  fun_prop

/-- *Quadratic bound for the Lévy–Khintchine integrand*:
$`\|e^{itx} - 1 - i t x 1_{|x| \le 1}\| \le (t^2 / 2 + 2) \min 1 x^2`. -/
theorem norm_levyIntegrand_le (t x : ℝ) :
    ‖levyIntegrand t x‖ ≤ (t ^ 2 / 2 + 2) * min 1 (x ^ 2) := by
  have ht : 0 ≤ t ^ 2 / 2 := by positivity
  by_cases hx : |x| ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) hx
    have h := norm_exp_ofReal_mul_I_sub_sum_le 2 (t * x)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add, ofReal_mul,
      Nat.factorial_two, Nat.cast_ofNat, sq_abs] at h
    rw [levyIntegrand_def, Real.truncate_of_abs_le hx, min_eq_right hx2, sub_sub]
    calc _ ≤ (t * x) ^ 2 / 2 := h
      _ ≤ (t ^ 2 / 2 + 2) * x ^ 2 := by nlinarith [sq_nonneg x]
  · have hx2 : 1 ≤ x ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ (le_of_lt (lt_of_not_ge hx))
    rw [levyIntegrand_def, Real.truncate_of_lt_abs (lt_of_not_ge hx), ofReal_zero, mul_zero,
      zero_mul, sub_zero, min_eq_left hx2, mul_one]
    calc _ ≤ ‖cexp (t * x * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [← ofReal_mul, norm_exp_ofReal_mul_I, norm_one]; norm_num
      _ ≤ t ^ 2 / 2 + 2 := by linarith

/-- A measure {lean}`ν` with $`\int^{-} \min 1 x^2 \, d\nu < \infty` integrates $`\min 1 x^2`. -/
theorem integrable_min_one_sq {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) ν :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (ae_of_all _ fun x ↦ le_min zero_le_one (sq_nonneg x))).1 hν.ne

/-- The Lévy–Khintchine integrand is integrable against every measure {lean}`ν` with
$`\int^{-} \min 1 x^2 \, d\nu < \infty`. -/
theorem integrable_levyIntegrand {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) (t : ℝ) :
    Integrable (levyIntegrand t) ν :=
  ((integrable_min_one_sq hν).const_mul (t ^ 2 / 2 + 2)).mono'
    (measurable_levyIntegrand t).aestronglyMeasurable
    (ae_of_all _ (norm_levyIntegrand_le t))

/-- For every measure {lean}`ν` with $`\int^{-} \min 1 x^2 \, d\nu < \infty`, the integral of the
Lévy–Khintchine integrand against {lean}`ν` is continuous in the frequency. -/
theorem continuous_integral_levyIntegrand {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) :
    Continuous fun t : ℝ ↦ ∫ x, levyIntegrand t x ∂ν := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  refine continuousAt_of_dominated
    (bound := fun x ↦ ((|t₀| + 1) ^ 2 / 2 + 2) * min 1 (x ^ 2))
    (Eventually.of_forall fun t ↦ (measurable_levyIntegrand t).aestronglyMeasurable) ?_
    ((integrable_min_one_sq hν).const_mul _)
    (ae_of_all _ fun x ↦ (continuous_levyIntegrand_left x).continuousAt)
  filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
  refine ae_of_all _ fun x ↦ (norm_levyIntegrand_le t x).trans ?_
  have ht' : |t| ≤ |t₀| + 1 := by
    have := abs_sub_abs_le_abs_sub t t₀
    rw [Metric.mem_ball, Real.dist_eq] at ht
    linarith
  have : t ^ 2 ≤ (|t₀| + 1) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg t) ht' 2
  gcongr

namespace LevyTriplet

/-- The Lévy measure of a triplet integrates $`\min 1 x^2`. -/
theorem integrable_min_one_sq (T : LevyTriplet) :
    Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) T.levyMeasure :=
  TauCeti.integrable_min_one_sq T.lintegral_min_lt_top

/-- The Lévy–Khintchine integrand is integrable against the Lévy measure of every triplet. -/
theorem integrable_levyIntegrand (T : LevyTriplet) (t : ℝ) :
    Integrable (levyIntegrand t) T.levyMeasure :=
  TauCeti.integrable_levyIntegrand T.lintegral_min_lt_top t

/-- The Lévy–Khintchine exponent
$`\psi(t) = i b t - \sigma^2 t^2 / 2 + \int (e^{itx} - 1 - i t x 1_{|x| \le 1}) \, d\nu(x)` of a
triplet $`T = (b, \sigma^2, \nu)`. -/
def exponent (T : LevyTriplet) (t : ℝ) : ℂ :=
  T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, levyIntegrand t x ∂T.levyMeasure

/-- Unfolding {name}`LevyTriplet.exponent`. -/
theorem exponent_def (T : LevyTriplet) (t : ℝ) :
    T.exponent t =
      T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, levyIntegrand t x ∂T.levyMeasure :=
  (rfl)

/-- The Lévy–Khintchine exponent vanishes at frequency $`0`. -/
@[simp]
theorem exponent_zero (T : LevyTriplet) : T.exponent 0 = 0 := by
  simp [exponent_def]

/-- The Lévy–Khintchine exponent at $`-t` is the conjugate of the exponent at {lean}`t`. -/
@[simp]
theorem exponent_neg (T : LevyTriplet) (t : ℝ) :
    T.exponent (-t) = starRingEnd ℂ (T.exponent t) := by
  simp only [exponent_def, map_add, map_sub, map_mul, map_div₀, map_pow, conj_ofReal, conj_I,
    map_ofNat, ← integral_conj, conj_levyIntegrand, ofReal_neg]
  ring

/-- The Lévy–Khintchine exponent is continuous. -/
@[fun_prop]
theorem continuous_exponent (T : LevyTriplet) : Continuous T.exponent :=
  (by fun_prop : Continuous fun t : ℝ ↦ T.drift * t * I - (T.gaussVar : ℂ) * t ^ 2 / 2).add
    (continuous_integral_levyIntegrand T.lintegral_min_lt_top)

/-- *The exponent of a scaled triplet.* The Lévy–Khintchine exponent of $`c \cdot T` is {lean}`c`
times the exponent of {lean}`T`, by linearity of the integral. -/
@[simp]
theorem exponent_smul (c : ℝ≥0) (T : LevyTriplet) (u : ℝ) :
    (c • T).exponent u = c * T.exponent u := by
  simp only [exponent_def, smul_drift, smul_gaussVar, smul_levyMeasure,
    integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  push_cast
  ring

/-- *Finite Lévy measures.* When the Lévy measure $`\nu` of $`T = (b, \sigma^2, \nu)` is finite, the
truncation term integrates separately and
$`\psi(t) = i (b - \int x 1_{|x| \le 1} \, d\nu) t - \sigma^2 t^2 / 2 + \int (e^{itx} - 1) \, d\nu(x)`.
-/
theorem exponent_eq_of_isFiniteMeasure (T : LevyTriplet) [IsFiniteMeasure T.levyMeasure]
    (t : ℝ) :
    T.exponent t = ((T.drift - ∫ x, Real.truncate 1 x ∂T.levyMeasure : ℝ) : ℂ) * t * I -
      (T.gaussVar : ℂ) * t ^ 2 / 2 + ∫ x, (cexp (t * x * I) - 1) ∂T.levyMeasure := by
  have htrunc : Integrable (fun x ↦ (Real.truncate 1 x : ℂ)) T.levyMeasure :=
    (Integrable.of_bound (Real.measurable_truncate 1).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simp [Real.abs_truncate_le zero_le_one x])).ofReal
  have hsplit : (fun x : ℝ ↦ cexp (t * x * I) - 1) =
      fun x ↦ levyIntegrand t x + t * I * (Real.truncate 1 x : ℂ) := by
    funext x
    rw [levyIntegrand_def]
    ring
  rw [hsplit, integral_add (T.integrable_levyIntegrand t) (htrunc.const_mul _),
    integral_const_mul, integral_complex_ofReal, exponent_def]
  push_cast
  ring

/-- The normalized symmetric second difference cancels the drift and the truncation term.
For fixed {lean}`h`, the remaining jump integrand is $`O(x^2)` at the origin. -/
theorem exponent_sub_add_div_two (T : LevyTriplet) (t h : ℝ) :
    T.exponent t - (T.exponent (t + h) + T.exponent (t - h)) / 2 =
      (T.gaussVar : ℂ) / 2 * ↑(h ^ 2) +
        ∫ x, ↑(1 - Real.cos (h * x)) * cexp (t * x * I) ∂T.levyMeasure := by
  have hdiff (x : ℝ) : ↑(1 - Real.cos (h * x)) * cexp (t * x * I) =
      levyIntegrand t x - (levyIntegrand (t + h) x + levyIntegrand (t - h) x) / 2 := by
    simp only [levyIntegrand_def, ofReal_sub, ofReal_one, ofReal_cos, ofReal_mul, ofReal_add,
      Complex.cos]
    simp only [sub_eq_add_neg, add_mul, neg_mul, Complex.exp_add]
    ring
  simp_rw [hdiff]
  have hp := T.integrable_levyIntegrand (t + h)
  have hm := T.integrable_levyIntegrand (t - h)
  have havg := (hp.add hm).div_const 2
  simp only [Pi.add_apply] at havg
  rw [integral_sub (T.integrable_levyIntegrand t) havg, integral_div, integral_add hp hm]
  simp only [exponent_def, ofReal_pow, ofReal_add, ofReal_sub]
  ring

end LevyTriplet

/-- A measure {lean}`μ` on $`\mathbb{R}` has Lévy–Khintchine triplet {lean}`T` when its
characteristic function is $`\exp \circ \psi` for the Lévy–Khintchine exponent $`\psi` of {lean}`T`.
-/
def HasLevyTriplet (μ : Measure ℝ) (T : LevyTriplet) : Prop :=
  ∀ t, charFun μ t = cexp (T.exponent t)

/-- Unfolding {name}`HasLevyTriplet`. -/
theorem hasLevyTriplet_iff {μ : Measure ℝ} {T : LevyTriplet} :
    HasLevyTriplet μ T ↔ ∀ t, charFun μ t = cexp (T.exponent t) :=
  (Iff.rfl)

/-- A measure with a Lévy–Khintchine triplet has characteristic function $`\exp \circ \psi`. -/
theorem HasLevyTriplet.charFun_eq {μ : Measure ℝ} {T : LevyTriplet} (h : HasLevyTriplet μ T)
    (t : ℝ) : charFun μ t = cexp (T.exponent t) :=
  h t

/-- A measure with a Lévy–Khintchine triplet is a probability measure, since its total mass is
$`\operatorname{charFun}(\mu, 0) = \exp(\psi(0)) = 1`. -/
theorem HasLevyTriplet.isProbabilityMeasure {μ : Measure ℝ} {T : LevyTriplet}
    (h : HasLevyTriplet μ T) : IsProbabilityMeasure μ := by
  have h0 : μ Set.univ = 1 := by
    simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using h.charFun_eq 0
  exact ⟨h0⟩

/-- *Uniqueness.* A Lévy–Khintchine triplet determines its law: two measures with the same
triplet have the same characteristic function $`\exp \circ \psi`, hence are equal. -/
theorem HasLevyTriplet.measure_eq {μ ν : Measure ℝ} {T : LevyTriplet} (hμ : HasLevyTriplet μ T)
    (hν : HasLevyTriplet ν T) : μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  exact Measure.ext_of_charFun <| funext fun t ↦ by rw [hμ.charFun_eq, hν.charFun_eq]

end TauCeti
