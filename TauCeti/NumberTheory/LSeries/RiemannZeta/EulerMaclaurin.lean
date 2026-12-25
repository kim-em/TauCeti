/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeriesComplex
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Algebra.Order.Floor.Semifield
import TauCeti.Analysis.MellinTransform.Sawtooth
import TauCeti.Analysis.SpecialFunctions.Integrals.ComplexPower
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import scripts.DocRoles

set_option doc.verso true

/-!
# The continuation of $`\zeta` by the first-order Euler–Maclaurin formula

Write $`B_1(\{x\}) = \{x\} - 1/2` for the sawtooth function, the periodic Bernoulli function
{forward_lean}`bernoulliFun 1 (Int.fract x)`. For real $`a > 0` and complex $`s` with
$`0 < \operatorname{Re} s` and $`s \ne 1`, the Riemann zeta function is
$`\zeta(s) = \sum_{1 \le n \le a} n^{-s} + \frac{a^{1-s}}{s - 1} + B_1(\{a\}) a^{-s} - s \int_a^\infty B_1(\{x\}) x^{-s-1} \, dx`,
the integral converging absolutely with
$`\left|\int_a^\infty B_1(\{x\}) x^{-s-1} \, dx\right| \le \frac{a^{-\sigma}}{2\sigma}`,
$`\sigma = \operatorname{Re} s`.

This is the classical continuation of $`\zeta` to the half-plane $`0 < \operatorname{Re} s` and the
starting point of explicit bounds for $`\zeta` in the critical strip: the finite sum is the main
term, $`a^{1-s}/(s - 1)` carries the pole, and the tail integral is controlled by the bound above.
The point $`a` is free, so the length of the sum can be chosen according to the height
$`\operatorname{Im} s`.

The absolute convergence of the tail integral and its bound are
{name}`TauCeti.integrableOn_sawtooth_mul_cpow` and
{name}`TauCeti.norm_integral_sawtooth_mul_cpow_le` in
{module}`TauCeti.Analysis.MellinTransform.Sawtooth`.

## Main results

* {forward}`TauCeti.riemannZeta_eq_sum_add_integral_sawtooth`: the formula above for every $`a > 0`.
* {forward}`TauCeti.riemannZeta_eq_sum_add_integral_sawtooth_natCast` and
  {forward}`TauCeti.riemannZeta_eq_sum_add_integral_sawtooth_natCast_add_half`: its cases at an
  integer $`a = N \ge 1`, where $`B_1(\{N\}) = -1/2`, and at a half-integer $`a = N + 1/2`, where
  $`B_1(\{a\}) = 0`.
* {forward}`TauCeti.riemannZeta_eq_one_add_inv_sub_integral_fract`: the case $`a = 1`, written with
  the fractional part, $`\zeta(s) = 1 + (s - 1)^{-1} - s \int_1^\infty \{x\} x^{-s-1} \, dx`.
* {forward}`TauCeti.riemannZeta₀_eq_one_sub_mul_integral`: the same at $`a = 1` for
  {name}`riemannZeta₀`, on all of $`0 < \operatorname{Re} s`.
* {forward}`TauCeti.riemannZeta_re_eq_one_add_inv_sub_mul_integral`: its real form at real
  $`\sigma > 0`, $`\sigma \ne 1`.
* {forward}`TauCeti.riemannZeta₁_eq_add_mul_sum_sawtooth` and
  {forward}`TauCeti.riemannZeta₀_eq_one_half_sub_integral_sawtooth`: integral formulas for Mathlib's
  entire functions {name}`riemannZeta₁` and {name}`riemannZeta₀`, the extensions of
  $`(s - 1) \zeta(s)` and $`\zeta(s) - (s - 1)^{-1}` from $`s \ne 1` (with values $`1` and $`\gamma`
  at $`s = 1`). The formulas hold on all of $`0 < \operatorname{Re} s`, including $`s = 1`.
* {forward}`TauCeti.eulerMascheroniConstant_eq_sum_sub_log_add_sawtooth` and
  {forward}`TauCeti.integral_Ioi_bernoulliFun_one_fract_div_sq`: their derivative and value at
  $`s = 1`,
  $`\gamma = \sum_{1 \le n \le a} \frac{1}{n} - \log a + \frac{B_1(\{a\})}{a} - \int_a^\infty \frac{B_1(\{x\})}{x^2} \, dx`
  and $`\int_1^\infty \frac{B_1(\{x\})}{x^2} \, dx = \frac{1}{2} - \gamma`.

The proof applies the first-order Euler–Maclaurin formula with real endpoints to $`x \mapsto x^{-s}`
on $`[a, b]`. This shows that the right side does not depend on $`a`; for $`1 < \operatorname{Re} s`
it tends to $`\zeta(s)` along the integers $`a = N \to \infty`. At $`a = 1`, after subtracting the
pole $`(s - 1)^{-1}`, both sides are holomorphic on $`0 < \operatorname{Re} s`, so the identity
theorem extends the formula for {name}`riemannZeta₀` from $`1 < \operatorname{Re} s`; restoring the
pole gives the formula for $`\zeta` at every cut point.

## References

* E. C. Titchmarsh, _The Theory of the Riemann Zeta-Function_, 2nd ed., §2.1.
-/

public section

open Complex Filter MeasureTheory
open scoped Topology

namespace TauCeti

/-- The right side of the Euler–Maclaurin formula for $`\zeta(s)` cut at {lean}`a`, without the
polar term $`a^{1-s}/(s - 1)`. For $`a > 0` it is holomorphic on $`0 < \operatorname{Re} s`. -/
private noncomputable def sawtoothReg (a : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) + bernoulliFun 1 (Int.fract a) * (a : ℂ) ^ (-s) -
    s * ∫ x in Set.Ioi a, (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1))

/-- The right side of the Euler–Maclaurin formula for $`\zeta(s)` cut at {lean}`a`:
{lean}`sawtoothReg a s` plus the polar term $`a^{1-s}/(s - 1)`. -/
private noncomputable def zetaSawtooth (a : ℝ) (s : ℂ) : ℂ :=
  sawtoothReg a s + (a : ℂ) ^ (1 - s) / (s - 1)

/-- The first-order Euler–Maclaurin formula on $`[a, b]` for $`x \mapsto x^{-s}` shows that the cut
point does not matter. -/
private theorem zetaSawtooth_eq_of_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ}
    (hs : 0 < s.re) (hs₁ : s ≠ 1) : zetaSawtooth a s = zetaSawtooth b s := by
  have hs₀ : -s ≠ 0 := neg_ne_zero.mpr fun h ↦ by simp [h] at hs
  have hpos {t : ℝ} (ht : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le hab] at ht; exact ha.trans_le ht.1
  have hderiv {t : ℝ} (ht : 0 < t) :
      deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t = -s * (t : ℂ) ^ (-(s + 1)) := by
    rw [Complex.deriv_ofReal_cpow_const _ ht.ne', neg_sub_left, add_comm]
  have hcont : ContinuousOn (fun t : ℝ ↦ -s * (t : ℂ) ^ (-(s + 1))) (Set.uIcc a b) :=
    continuousOn_const.mul fun t ht ↦
      (continuousAt_ofReal_cpow_const _ _ (Or.inr (hpos ht).ne')).continuousWithinAt
  have hEM := sum_Ioc_floor_eq_eulerMaclaurin_one (f := fun x : ℝ ↦ (x : ℂ) ^ (-s)) ha.le hab
    (fun t ht ↦ (hasDerivAt_ofReal_cpow_const (ha.trans_le ht.1).ne' hs₀).differentiableAt)
    ((hcont.congr fun t ht ↦ hderiv (hpos ht)).intervalIntegrable)
  have hint : ∫ t in a..b, (bernoulliFun 1 (Int.fract t) : ℂ) *
        deriv (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t =
      -s * ∫ t in a..b, (bernoulliFun 1 (Int.fract t) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hderiv (hpos ht)]
    ring
  have hsplit := intervalIntegral.integral_interval_add_Ioi (integrableOn_sawtooth_mul_cpow ha hs)
    (integrableOn_sawtooth_mul_cpow (ha.trans_le hab) hs)
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) +
        ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℂ) ^ (-s) := by
    have hIcc (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := Finset.Icc_add_one_left_eq_Ioc 0 n
    rw [hIcc, hIcc, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hab)]
  simp only [ofReal_natCast, real_smul] at hEM
  rw [hint, integral_cpow_neg_of_pos ha (ha.trans_le hab) hs₁] at hEM
  have h1s : (1 - s) = -(s - 1) := by ring
  have hs₁' : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  unfold zetaSawtooth sawtoothReg
  rw [hsum, hEM, ← hsplit, h1s, div_neg]
  field_simp
  ring

/-- On $`1 < \operatorname{Re} s` the right side of the formula is $`\zeta(s)`: it does not depend
on the cut point, and along the integers $`N \to \infty` its sum tends to $`\zeta(s)` while its
other terms tend to $`0`. -/
private theorem zetaSawtooth_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaSawtooth 1 s = riemannZeta s := by
  have hs₀ : 0 < s.re := zero_lt_one.trans hs
  have hs₁ : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    have hS : Summable fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s := by
      simpa using (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    refine (hS.hasSum.tendsto_sum_nat).congr fun N ↦ ?_
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [cpow_neg, one_div, Nat.cast_add, Nat.cast_one, add_comm]
  have hpole : Tendsto (fun N : ℕ ↦ ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1)) atTop (𝓝 0) := by
    have h := (tendsto_natCast_cpow_neg_atTop (y := s - 1) (by simpa using hs)).const_mul (s - 1)⁻¹
    rw [mul_zero] at h
    refine h.congr fun N ↦ ?_
    rw [ofReal_natCast, neg_sub, div_eq_inv_mul]
  have hboundary : Tendsto (fun N : ℕ ↦
      (bernoulliFun 1 (Int.fract (N : ℝ)) : ℂ) * ((N : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have h := (tendsto_natCast_cpow_neg_atTop hs₀).const_mul (bernoulliFun 1 0 : ℂ)
    rw [mul_zero] at h
    refine h.congr fun N ↦ ?_
    rw [ofReal_natCast, Int.fract_natCast]
  have htail : Tendsto (fun N : ℕ ↦ s * ∫ x in Set.Ioi (N : ℝ),
      (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := ((tendsto_natCast_cpow_neg_atTop hs₀).const_mul
      ((‖s‖ / (2 * s.re) : ℝ) : ℂ)).norm
    rw [mul_zero, norm_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos hN, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), neg_re]
    calc _ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / (2 * s.re)) :=
          mul_le_mul_of_nonneg_left (norm_integral_sawtooth_mul_cpow_le hN' hs₀) (norm_nonneg _)
      _ = ‖s‖ / (2 * s.re) * (N : ℝ) ^ (-s.re) := by ring
  have hlim : Tendsto (fun N : ℕ ↦ zetaSawtooth N s) atTop (𝓝 (riemannZeta s)) := by
    have h := ((hsum.add hpole).add hboundary).sub htail
    rw [add_zero, add_zero, sub_zero] at h
    refine h.congr fun N ↦ ?_
    simp only [zetaSawtooth, sawtoothReg, Nat.floor_natCast]
    ring
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact zetaSawtooth_eq_of_le one_pos (by exact_mod_cast hN) hs₀ hs₁

/-- The right side of the formula cut at $`1`, where the sum is $`1` and $`B_1(\{1\}) = -1/2`. -/
private theorem zetaSawtooth_one_eq (z : ℂ) :
    zetaSawtooth 1 z = 1 + 1 / (z - 1) - 1 / 2 -
      z * ∫ x in Set.Ioi (1 : ℝ), (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(z + 1)) := by
  simp only [zetaSawtooth, sawtoothReg, Nat.floor_one, Finset.Icc_self, Finset.sum_singleton,
    Nat.cast_one, ofReal_one, one_cpow, Int.fract_one, bernoulliFun_one]
  push_cast
  ring

/-- *The formula for {name}`riemannZeta₀` cut at $`1`.* For every {lean}`s` with
$`0 < \operatorname{Re} s`,
$`\operatorname{riemannZeta}_0(s) = \frac{1}{2} - s \int_1^\infty B_1(\{x\}) x^{-s-1} \, dx`.
Mathlib's {name}`riemannZeta₀` is the entire extension of $`\zeta(s) - (s - 1)^{-1}` from
$`s \ne 1`, with value $`\gamma` at $`s = 1`; the integral formula holds at $`s = 1` too. Both sides
are holomorphic on $`0 < \operatorname{Re} s`, so the identity theorem extends the formula from
$`1 < \operatorname{Re} s`. -/
theorem riemannZeta₀_eq_one_half_sub_integral_sawtooth {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s = 1 / 2 -
      s * ∫ x in Set.Ioi (1 : ℝ), (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hR : AnalyticOnNhd ℂ (fun z ↦ 1 / 2 -
      z * ∫ x in Set.Ioi (1 : ℝ), (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(z + 1)))
      {z : ℂ | 0 < z.re} :=
    ((differentiableOn_const _).sub (differentiableOn_id.mul
      (differentiableOn_integral_mul_cpow_of_isBigO one_pos isBigO_sawtooth))).analyticOnNhd hopen
  refine (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hopen
    |>.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt 0).isPreconnected
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) ?_) hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z (hz : 1 < z.re)
  have hz₁ : z ≠ 1 := fun h ↦ by simp [h] at hz
  have h := zetaSawtooth_one_of_one_lt_re hz
  rw [zetaSawtooth_one_eq, riemannZeta_eq_inv_sub_add hz₁, one_div (z - 1)] at h
  linear_combination -h

/-- On $`0 < \operatorname{Re} s`, $`s \ne 1`, the right side of the formula cut at $`1` is
$`\zeta(s)`: restore the pole in {name}`TauCeti.riemannZeta₀_eq_one_half_sub_integral_sawtooth`. -/
private theorem zetaSawtooth_one {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    zetaSawtooth 1 s = riemannZeta s := by
  rw [zetaSawtooth_one_eq, riemannZeta_eq_inv_sub_add hs₁,
    riemannZeta₀_eq_one_half_sub_integral_sawtooth hs, one_div (s - 1)]
  ring

/-- *The continuation of $`\zeta` by the first-order Euler–Maclaurin formula.* For real $`a > 0` and
$`0 < \operatorname{Re} s`, $`s \ne 1`,
$`\zeta(s) = \sum_{1 \le n \le a} n^{-s} + \frac{a^{1-s}}{s - 1} + B_1(\{a\}) a^{-s} - s \int_a^\infty B_1(\{x\}) x^{-s-1} \, dx`,
where $`B_1(\{x\}) = \{x\} - 1/2` is the sawtooth, the periodic Bernoulli function
{forward_lean}`bernoulliFun 1 (Int.fract x)`. The integral converges absolutely
({name}`TauCeti.integrableOn_sawtooth_mul_cpow`) and has norm at most
$`a^{-\operatorname{Re} s}/(2 \operatorname{Re} s)`
({name}`TauCeti.norm_integral_sawtooth_mul_cpow_le`). -/
theorem riemannZeta_eq_sum_add_integral_sawtooth {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re)
    (hs₁ : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) + (a : ℂ) ^ (1 - s) / (s - 1) +
      bernoulliFun 1 (Int.fract a) * (a : ℂ) ^ (-s) -
      s * ∫ x in Set.Ioi a, (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have h : zetaSawtooth a s = zetaSawtooth 1 s := by
    rcases le_total a 1 with h | h
    · exact zetaSawtooth_eq_of_le ha h hs hs₁
    · exact (zetaSawtooth_eq_of_le one_pos h hs hs₁).symm
  rw [← zetaSawtooth_one hs hs₁, ← h, zetaSawtooth, sawtoothReg]
  ring

/-- The Euler–Maclaurin formula for $`\zeta(s)` cut at an integer $`N \ge 1`, where
$`B_1(\{N\}) = -1/2`:
$`\zeta(s) = \sum_{n \le N} n^{-s} + \frac{N^{1-s}}{s - 1} - \frac{N^{-s}}{2} - s \int_N^\infty B_1(\{x\}) x^{-s-1} \, dx`
for $`0 < \operatorname{Re} s`, $`s \ne 1`. -/
theorem riemannZeta_eq_sum_add_integral_sawtooth_natCast {N : ℕ} (hN : N ≠ 0) {s : ℂ}
    (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
      (N : ℂ) ^ (-s) / 2 -
      s * ∫ x in Set.Ioi (N : ℝ), (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  rw [riemannZeta_eq_sum_add_integral_sawtooth (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) hs hs₁,
    Nat.floor_natCast, Int.fract_natCast, bernoulliFun_one, ofReal_natCast]
  push_cast
  ring

/-- The Euler–Maclaurin formula for $`\zeta(s)` cut at a half-integer $`a = N + 1/2`, where
$`B_1(\{a\}) = 0`:
$`\zeta(s) = \sum_{n \le N} n^{-s} + \frac{a^{1-s}}{s - 1} - s \int_a^\infty B_1(\{x\}) x^{-s-1} \, dx`
for $`0 < \operatorname{Re} s`, $`s \ne 1`. -/
theorem riemannZeta_eq_sum_add_integral_sawtooth_natCast_add_half (N : ℕ) {s : ℂ}
    (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
      ((N : ℂ) + 1 / 2) ^ (1 - s) / (s - 1) -
      s * ∫ x in Set.Ioi ((N : ℝ) + 1 / 2),
        (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  rw [riemannZeta_eq_sum_add_integral_sawtooth (a := (N : ℝ) + 1 / 2) (by positivity) hs hs₁]
  simp [bernoulliFun_one]

/-- *The fractional-part formula for {name}`riemannZeta₀`.* For every {lean}`s` with
$`\operatorname{Re} s > 0`,
$`\operatorname{riemannZeta}_0(s) = 1 - s \int_1^\infty \{x\} x^{-s-1} \, dx`, the integral
converging absolutely. -/
theorem riemannZeta₀_eq_one_sub_mul_integral {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₀ s =
      1 - s * ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hs₀ : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [integral_fract_mul_cpow_eq_integral_sawtooth_add one_pos hs, ofReal_one, one_cpow,
    riemannZeta₀_eq_one_half_sub_integral_sawtooth hs]
  field_simp
  ring

/-- The Euler–Maclaurin formula for $`\zeta(s)` cut at $`1`, written with the fractional part:
$`\zeta(s) = 1 + (s - 1)^{-1} - s \int_1^\infty \{x\} x^{-s-1} \, dx` for
$`0 < \operatorname{Re} s`, $`s \ne 1`, the integral converging absolutely. -/
theorem riemannZeta_eq_one_add_inv_sub_integral_fract {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    riemannZeta s = 1 + (s - 1)⁻¹ -
      s * ∫ x in Set.Ioi (1 : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  rw [riemannZeta_eq_inv_sub_add hs₁, riemannZeta₀_eq_one_sub_mul_integral hs]
  ring

/-- The real form of {name}`TauCeti.riemannZeta_eq_one_add_inv_sub_integral_fract`: for real
$`\sigma > 0`, $`\sigma \ne 1`,
$`\operatorname{Re} \zeta(\sigma) = 1 + (\sigma - 1)^{-1} - \sigma \int_1^\infty x^{-1-\sigma} \{x\} \, dx`.
-/
theorem riemannZeta_re_eq_one_add_inv_sub_mul_integral {σ : ℝ} (hσ : 0 < σ)
    (hσ₁ : σ ≠ 1) :
    (riemannZeta σ).re =
      1 + (σ - 1)⁻¹ - σ * ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - σ) * Int.fract t := by
  have h := riemannZeta_eq_one_add_inv_sub_integral_fract (s := σ) (by simpa using hσ)
    (by exact_mod_cast hσ₁)
  have hI : ∫ t in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) =
      ((∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - σ) * Int.fract t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have hexp : -((σ : ℂ) + 1) = ((-1 - σ : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← ofReal_cpow (by linarith : (0 : ℝ) ≤ t), ← ofReal_mul, mul_comm]
  rw [hI] at h
  have h' : riemannZeta σ = ((1 + (σ - 1)⁻¹ - σ *
      ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - σ) * Int.fract t : ℝ) : ℂ) := by
    rw [h]
    push_cast
    ring
  rw [h', ofReal_re]

/-! ### The regularized formula and the Euler–Mascheroni constant -/

/-- *The regularized Euler–Maclaurin formula.* For real $`a > 0` and every {lean}`s` with
$`0 < \operatorname{Re} s`,
$`\operatorname{riemannZeta}_1(s) = a^{1-s} + (s - 1) \left(\sum_{1 \le n \le a} n^{-s} + B_1(\{a\}) a^{-s} - s I\right)`
with $`I = \int_a^\infty B_1(\{x\}) x^{-s-1} \, dx`. Mathlib's {name}`riemannZeta₁` is the entire
extension of $`(s - 1) \zeta(s)` from $`s \ne 1`, with value $`1` at $`s = 1` (where
$`(s - 1) \zeta(s)` itself is $`0`); the integral formula holds at $`s = 1` too. -/
theorem riemannZeta₁_eq_add_mul_sum_sawtooth {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = (a : ℂ) ^ (1 - s) + (s - 1) * (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) +
      bernoulliFun 1 (Int.fract a) * (a : ℂ) ^ (-s) -
      s * ∫ x in Set.Ioi a, (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-(s + 1))) := by
  rcases eq_or_ne s 1 with rfl | hs₁
  · simp [riemannZeta₁_one]
  have hs₁' : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  have h : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs₁]
    field_simp
  rw [h, riemannZeta_eq_sum_add_integral_sawtooth ha hs hs₁]
  field_simp
  ring

/-- *The Euler–Mascheroni constant by the first-order Euler–Maclaurin formula.* For real $`a > 0`,
$`\gamma = \sum_{1 \le n \le a} \frac{1}{n} - \log a + \frac{B_1(\{a\})}{a} - \int_a^\infty \frac{B_1(\{x\})}{x^2} \, dx`.
This is the derivative at $`s = 1` of the regularized formula
{name}`TauCeti.riemannZeta₁_eq_add_mul_sum_sawtooth`, since
{forward_lean}`deriv riemannZeta₁ 1 = γ`. -/
theorem eulerMascheroniConstant_eq_sum_sub_log_add_sawtooth {a : ℝ} (ha : 0 < a) :
    Real.eulerMascheroniConstant = ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℝ)⁻¹ - Real.log a +
      bernoulliFun 1 (Int.fract a) / a -
      ∫ x in Set.Ioi a, bernoulliFun 1 (Int.fract x) / x ^ 2 := by
  have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  have heq : riemannZeta₁ =ᶠ[𝓝 1] fun z ↦ (a : ℂ) ^ (1 - z) + (z - 1) * sawtoothReg a z := by
    filter_upwards [hmem] with z hz
    simpa only [sawtoothReg] using riemannZeta₁_eq_add_mul_sum_sawtooth ha hz
  have hd₁ : HasDerivAt (fun z : ℂ ↦ (a : ℂ) ^ (1 - z)) (-(Real.log a : ℂ)) 1 := by
    simpa [ofReal_log ha.le] using ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub
      (hasDerivAt_id (1 : ℂ))).const_cpow (Or.inl (ofReal_ne_zero.mpr ha.ne'))
  have hsum : Differentiable ℂ fun s : ℂ ↦ ∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s) :=
    Differentiable.fun_sum fun n hn ↦ differentiable_id.neg.const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)))
  have hbd : Differentiable ℂ fun s : ℂ ↦ (bernoulliFun 1 (Int.fract a) : ℂ) * (a : ℂ) ^ (-s) :=
    (differentiable_id.neg.const_cpow (Or.inl (ofReal_ne_zero.mpr ha.ne'))).const_mul _
  have hreg : DifferentiableOn ℂ (sawtoothReg a) {s : ℂ | 0 < s.re} := by
    unfold sawtoothReg
    exact (hsum.differentiableOn.add hbd.differentiableOn).sub
      (differentiableOn_id.mul (differentiableOn_integral_mul_cpow_of_isBigO ha isBigO_sawtooth))
  have hd₂ : HasDerivAt (fun z : ℂ ↦ (z - 1) * sawtoothReg a z) (sawtoothReg a 1) 1 := by
    simpa using ((hasDerivAt_id (1 : ℂ)).sub_const (1 : ℂ)).fun_mul
      (hreg.differentiableAt hmem).hasDerivAt
  have hγ : (Real.eulerMascheroniConstant : ℂ) = -(Real.log a : ℂ) + sawtoothReg a 1 := by
    rw [← deriv_riemannZeta₁_one, heq.deriv_eq, (hd₁.fun_add hd₂).deriv]
  have hI : ∫ x in Set.Ioi a, (bernoulliFun 1 (Int.fract x) : ℂ) * (x : ℂ) ^ (-((1 : ℂ) + 1)) =
      ((∫ x in Set.Ioi a, bernoulliFun 1 (Int.fract x) / x ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp : -((1 : ℂ) + 1) = -(2 : ℕ) := by norm_num
    rw [hexp, cpow_neg, cpow_natCast]
    push_cast
    ring
  have hval : sawtoothReg a 1 = ((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℝ)⁻¹ +
      bernoulliFun 1 (Int.fract a) / a -
      ∫ x in Set.Ioi a, bernoulliFun 1 (Int.fract x) / x ^ 2 : ℝ) : ℂ) := by
    rw [sawtoothReg, one_mul, hI, cpow_neg_one]
    simp_rw [cpow_neg_one]
    push_cast
    ring
  rw [hval] at hγ
  have h : Real.eulerMascheroniConstant = -Real.log a + (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℝ)⁻¹ +
      bernoulliFun 1 (Int.fract a) / a -
      ∫ x in Set.Ioi a, bernoulliFun 1 (Int.fract x) / x ^ 2) := by
    exact_mod_cast hγ
  rw [h]
  ring

/-- $`\int_1^\infty \frac{B_1(\{x\})}{x^2} \, dx = \frac{1}{2} - \gamma`, the case $`a = 1` of
{name}`TauCeti.eulerMascheroniConstant_eq_sum_sub_log_add_sawtooth`. -/
theorem integral_Ioi_bernoulliFun_one_fract_div_sq :
    ∫ x in Set.Ioi (1 : ℝ), bernoulliFun 1 (Int.fract x) / x ^ 2 =
      1 / 2 - Real.eulerMascheroniConstant := by
  have h := eulerMascheroniConstant_eq_sum_sub_log_add_sawtooth one_pos
  have hB : bernoulliFun 1 0 = -1 / 2 := by
    rw [bernoulliFun_one]
    norm_num
  rw [Nat.floor_one, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, inv_one, Real.log_one,
    Int.fract_one, hB] at h
  linarith

end TauCeti
