/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Exponent
import TauCeti.Probability.Distributions.Affine
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine images of laws with a Lévy–Khintchine triplet

If a law $`\mu` on $`\mathbb{R}` has the Lévy–Khintchine triplet $`T = (b, \sigma^2, \nu)` and
$`a \ne 0`, then the image of $`\mu` under $`x \mapsto a x + d` has the triplet
$`(b', a^2 \sigma^2, \nu \circ (a \cdot)^{-1})` with drift
$`b' = a b + d + a \int x \left(1\{|x| \le 1 / |a|\} - 1\{|x| \le 1\}\right) d\nu`. The correction
to the drift comes from the truncation $`x 1\{|x| \le 1\}` in the Lévy–Khintchine integrand: the
jump $`a x` of the image is truncated where $`|x| \le 1 / |a|`, and the jump $`x` of $`\mu` where
$`|x| \le 1`. The integrand $`x \left(1\{|x| \le 1 / |a|\} - 1\{|x| \le 1\}\right)` vanishes near
$`0` and is bounded, so it is integrable against every Lévy measure.

The triplet of an $`n`-fold convolution power, the other operation of Klenke's Lemma 16.24, is
{name (scope := "TauCeti.Probability.InfinitelyDivisible.Existence")}`TauCeti.HasLevyTriplet.iidSumLaw`.

## Main definitions

* {forward}`TauCeti.LevyTriplet.mapAffine` applied to $`T`, $`ha` and $`d`: the triplet of the image
  under $`x \mapsto a x + d` of a law with triplet $`T`, for $`a \ne 0`.

## Main results

* {forward}`TauCeti.LevyTriplet.exponent_mapAffine`: its exponent at $`t` is $`\psi(a t) + i d t`.
* {forward}`TauCeti.HasLevyTriplet.map_mul_add`: the image of a law with triplet $`T` under
  $`x \mapsto a x + d` has triplet {forward}`TauCeti.LevyTriplet.mapAffine` applied to $`T`, $`ha`
  and $`d`.
* {forward}`TauCeti.HasLevyTriplet.map_affine`: the same for $`a > 0`, with the components spelled
  out.

## References

* A. Klenke, _Probability Theory_, 2nd ed., Springer, 2014, Lemma 16.24, p. 383. Klenke
  truncates with $`1\{|x| < 1\}`; here the truncation is $`1\{|x| \le 1\}`.
-/

public section

noncomputable section

open MeasureTheory Complex Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The drift correction $`x \left(1\{|x| \le r\} - 1\{|x| \le 1\}\right)` of an affine image is
bounded by a multiple of $`\min 1 x^2` when $`r > 0`: it vanishes for {lean}`|x| ≤ min 1 r` and is
at most {lean}`max 1 r` in absolute value. -/
theorem abs_mul_indicator_sub_indicator_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |x * ((Icc (-r) r).indicator 1 x - (Icc (-1) 1).indicator 1 x)| ≤
      max 1 r / min 1 r ^ 2 * min 1 (x ^ 2) := by
  have hm : 0 < min 1 r := lt_min one_pos hr
  simp only [indicator_apply, mem_Icc, ← abs_le, Pi.one_apply]
  -- Where both indicators agree the left side vanishes; otherwise `min 1 r < |x| ≤ max 1 r`.
  have key {s s' : ℝ} (hs : |x| ≤ s) (hs' : s' < |x|) (hss : min 1 r ≤ s') (hsM : s ≤ max 1 r) :
      |x| ≤ max 1 r / min 1 r ^ 2 * min 1 (x ^ 2) := by
    have hx2 : min 1 r ^ 2 ≤ min 1 (x ^ 2) := by
      rw [← min_self (min 1 r ^ 2)]
      refine min_le_min ?_ ?_
      · exact pow_le_one₀ hm.le (min_le_left _ _)
      · rw [← sq_abs x]; exact pow_le_pow_left₀ hm.le (hss.trans hs'.le) 2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc |x| * min 1 r ^ 2 ≤ max 1 r * min 1 r ^ 2 := by gcongr; exact hs.trans hsM
      _ ≤ max 1 r * min 1 (x ^ 2) := by gcongr
  split_ifs with h₁ h₂ h₂
  · simp only [sub_self, mul_zero, abs_zero]; positivity
  · rw [sub_zero, mul_one]
    exact key h₁ (not_le.1 h₂) (min_le_left _ _) (le_max_right _ _)
  · rw [zero_sub, mul_neg_one, abs_neg]
    exact key h₂ (not_le.1 h₁) (min_le_right _ _) (le_max_left _ _)
  · simp only [sub_self, mul_zero, abs_zero]; positivity

/-- The drift correction $`x \left(1\{|x| \le r\} - 1\{|x| \le 1\}\right)` is integrable against
every measure integrating $`\min 1 x^2`, for $`r > 0`. -/
theorem integrable_mul_indicator_sub_indicator {ν : Measure ℝ}
    (hν : ∫⁻ x, ENNReal.ofReal (min 1 (x ^ 2)) ∂ν < ∞) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ x * ((Icc (-r) r).indicator 1 x - (Icc (-1) 1).indicator 1 x)) ν :=
  ((integrable_min_one_sq hν).const_mul _).mono'
    (by fun_prop (disch := measurability)) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_indicator_sub_indicator_le hr x)

/-- The Lévy–Khintchine integrand of a dilated jump: $`e^{i t a x} - 1 - i t (a x) 1\{|a x| \le 1\}`
is the integrand at frequency $`a t` and jump {lean}`x`, minus
$`i t a x \left(1\{|x| \le 1 / |a|\} - 1\{|x| \le 1\}\right)`. -/
theorem levyIntegrand_mul_right (a t x : ℝ) :
    levyIntegrand t (a * x) = levyIntegrand (a * t) x -
      ((t * a * (x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x)) : ℝ) :
        ℂ) * I := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h : |a * x| ≤ 1 ↔ |x| ≤ |a|⁻¹ := by
    rw [abs_mul]
    simpa using (le_inv_mul_iff₀ (a := |x|) (b := 1) (abs_pos.2 ha)).symm
  simp only [levyIntegrand_def, Real.truncate_apply, indicator_apply, mem_Icc, ← abs_le,
    Pi.one_apply, h]
  split_ifs <;> push_cast <;> ring_nf

namespace LevyTriplet

/-- The image of a Lévy measure under $`x \mapsto a x` integrates $`\min 1 y^2`, since
$`\min 1 (a x)^2 \le \max 1 a^2 \min 1 x^2`. -/
theorem lintegral_min_map_mul_lt_top (T : LevyTriplet) (a : ℝ) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂T.levyMeasure.map (a * ·) < ∞ := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  have hle (x : ℝ) : min 1 ((a * x) ^ 2) ≤ max 1 (a ^ 2) * min 1 (x ^ 2) := by
    rcases le_total (x ^ 2) 1 with hx | hx
    · rw [min_eq_right hx, mul_pow]
      exact (min_le_right _ _).trans (by gcongr; exact le_max_right _ _)
    · rw [min_eq_left hx, mul_one]
      exact (min_le_left _ _).trans (le_max_left _ _)
  calc ∫⁻ x, ENNReal.ofReal (min 1 ((a * x) ^ 2)) ∂T.levyMeasure
      ≤ ∫⁻ x, ENNReal.ofReal (max 1 (a ^ 2)) * ENNReal.ofReal (min 1 (x ^ 2)) ∂T.levyMeasure :=
        lintegral_mono fun x ↦ by
          rw [← ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]
          exact ENNReal.ofReal_le_ofReal (hle x)
    _ < ∞ := by
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top T.lintegral_min_lt_top

/-- The triplet of the image under $`x \mapsto a x + d` ($`a \ne 0`) of a law with triplet
$`T = (b, \sigma^2, \nu)`: drift
$`a b + d + a \int x \left(1\{|x| \le 1 / |a|\} - 1\{|x| \le 1\}\right) d\nu`, Gaussian variance
$`a^2 \sigma^2` and Lévy measure the image of $`\nu` under $`x \mapsto a x`. -/
def mapAffine (T : LevyTriplet) {a : ℝ} (ha : a ≠ 0) (d : ℝ) : LevyTriplet where
  drift := a * T.drift + d +
    a * ∫ x, x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x) ∂T.levyMeasure
  gaussVar := (a ^ 2).toNNReal * T.gaussVar
  levyMeasure := T.levyMeasure.map (a * ·)
  measure_zero := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    convert T.measure_zero using 2
    ext x
    simp [ha]
  lintegral_min_lt_top := T.lintegral_min_map_mul_lt_top a

variable (T : LevyTriplet) {a : ℝ} (ha : a ≠ 0) (d : ℝ)

/-- The drift of {lean}`T.mapAffine ha d` is
$`a b + d + a \int x \left(1\{|x| \le 1 / |a|\} - 1\{|x| \le 1\}\right) d\nu`.
-/
@[simp]
theorem mapAffine_drift : (T.mapAffine ha d).drift = a * T.drift + d +
    a * ∫ x, x * ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x)
      ∂T.levyMeasure :=
  (rfl)

/-- The Gaussian variance of {lean}`T.mapAffine ha d` is $`a^2 \sigma^2`, with $`a^2` as a
nonnegative real. -/
theorem mapAffine_gaussVar :
    (T.mapAffine ha d).gaussVar = (a ^ 2).toNNReal * T.gaussVar :=
  (rfl)

/-- The Gaussian variance of {lean}`T.mapAffine ha d` is $`a^2 \sigma^2`, as a real number. -/
@[simp]
theorem coe_mapAffine_gaussVar : ((T.mapAffine ha d).gaussVar : ℝ) = a ^ 2 * T.gaussVar := by
  rw [mapAffine_gaussVar, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg a)]

/-- The Lévy measure of {lean}`T.mapAffine ha d` is the image of $`\nu` under $`x \mapsto a x`. -/
@[simp]
theorem mapAffine_levyMeasure : (T.mapAffine ha d).levyMeasure = T.levyMeasure.map (a * ·) :=
  (rfl)

/-- The exponent of the affine-image triplet: $`\psi'(t) = \psi(a t) + i d t`. -/
@[simp]
theorem exponent_mapAffine (t : ℝ) :
    (T.mapAffine ha d).exponent t = T.exponent (a * t) + d * t * I := by
  have hint := integrable_mul_indicator_sub_indicator T.lintegral_min_lt_top
    (inv_pos.2 (abs_pos.2 ha))
  have hlevy : ∫ y, levyIntegrand t y ∂T.levyMeasure.map (a * ·) =
      ∫ x, levyIntegrand (a * t) x ∂T.levyMeasure - (t * a * ∫ x, x *
        ((Icc (-|a|⁻¹) |a|⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x) ∂T.levyMeasure : ℝ) *
          I := by
    rw [integral_map (by fun_prop) (measurable_levyIntegrand t).aestronglyMeasurable]
    simp_rw [levyIntegrand_mul_right a t]
    rw [integral_sub (T.integrable_levyIntegrand _) ?_, integral_mul_const, integral_complex_ofReal,
      integral_const_mul]
    exact ((hint.const_mul (t * a)).ofReal (𝕜 := ℂ)).mul_const I
  rw [exponent_def, exponent_def, mapAffine_levyMeasure, hlevy, mapAffine_drift,
    coe_mapAffine_gaussVar]
  push_cast
  ring

end LevyTriplet

namespace HasLevyTriplet

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- *Affine images.* If {lean}`μ` has triplet {lean}`T` and $`a \ne 0`, the image of {lean}`μ` under
$`x \mapsto a x + d` has triplet {lean}`T.mapAffine ha d`: Gaussian variance $`a^2 \sigma^2`, Lévy
measure the image of $`\nu` under $`x \mapsto a x`, and drift
$`a b + d + a \int x \left(1\{|x| \le 1 / |a|\} - 1\{|x| \le 1\}\right) d\nu`. -/
theorem map_mul_add (h : HasLevyTriplet μ T) {a : ℝ} (ha : a ≠ 0) (d : ℝ) :
    HasLevyTriplet (μ.map fun x ↦ a * x + d) (T.mapAffine ha d) := hasLevyTriplet_iff.2 fun t ↦ by
  have hAffine : (fun x ↦ a * x + d) = fun x ↦ d + a * x := funext fun _ ↦ add_comm _ _
  rw [hAffine, Probability.charFun_map_affine, h.charFun_eq, LevyTriplet.exponent_mapAffine,
    Complex.exp_add, mul_comm]

/-- *Affine images*, for $`a > 0`. If {lean}`μ` has triplet $`T = (b, \sigma^2, \nu)` and $`a > 0`,
the image of {lean}`μ` under $`x \mapsto a x + d` has Gaussian variance $`a^2 \sigma^2`, Lévy
measure the image of $`\nu` under $`x \mapsto a x`, and drift
$`a b + d + a \int x \left(1\{|x| \le 1/a\} - 1\{|x| \le 1\}\right) d\nu`. -/
theorem map_affine (h : HasLevyTriplet μ T) {a : ℝ} (ha : 0 < a) (d : ℝ) :
    ∃ T' : LevyTriplet, HasLevyTriplet (μ.map fun x ↦ a * x + d) T' ∧
      (T'.gaussVar : ℝ) = a ^ 2 * T.gaussVar ∧
      T'.levyMeasure = T.levyMeasure.map (fun x ↦ a * x) ∧
      T'.drift = a * T.drift + d +
        a * ∫ x, x * ((Icc (-a⁻¹) a⁻¹).indicator 1 x - (Icc (-1) 1).indicator 1 x)
          ∂T.levyMeasure :=
  ⟨T.mapAffine ha.ne' d, h.map_mul_add ha.ne' d, LevyTriplet.coe_mapAffine_gaussVar _ _ _,
    LevyTriplet.mapAffine_levyMeasure _ _ _, by rw [LevyTriplet.mapAffine_drift, abs_of_pos ha]⟩

end HasLevyTriplet

end TauCeti
