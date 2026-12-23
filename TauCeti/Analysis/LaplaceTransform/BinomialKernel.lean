/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.MeasureTheory.Integral.Exp.Decay
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplace integrals of a binomial kernel

For $`\operatorname{Re} a > 0` and complex $`c`, the integral

$`F(w) = \int_0^\infty e^{-t} t^{a - 1} (1 + w t)^c \, dt`

converges for $`w` in every closed sector $`|\arg w| \le \pi - \delta`, $`\delta > 0`. With
$`w = 1/z` it is $`\Gamma(a) z^a U(a, a + c + 1, z)`, the integral form of Tricomi's function (DLMF
13.4.4), and with $`c = a - 1` and $`w = 1/(2z)` it is the integral factor of $`K_{a - 1/2}(z)` and
of the Hankel functions. Expanding the kernel by the binomial series and integrating termwise gives
an asymptotic expansion as $`w \to 0`,

$`F(w) = \sum_{k < N} \binom{c}{k} \Gamma(a + k) w^k + O(|w|^N)`,

uniformly in the sector. The sector form of Watson's lemma proved in
{module -checked}`TauCeti.Analysis.LaplaceTransform.Watson.Basic` covers only
$`|\arg w| \le \pi / 2 - \delta`; for the present kernel the larger sector is reached without
rotating the path of integration, because $`1 + w t` stays away from $`0` there and the kernel has
polynomial growth. The series itself diverges for $`w \ne 0` unless $`c` is a natural number.

The binomial series of $`(1 + u)^c` converges for $`|u| < 1`, but in general not throughout the
sector, so the termwise integration rests on a bound of its remainder for all $`u` in the sector,
$`O(|u|^N (1 + |u|)^{\max 0 (\operatorname{Re} c)})`
({name}`Complex.exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le`).

## Main results

* {forward}`Complex.integrableOn_exp_neg_mul_cpow_mul_one_add_mul_cpow`: convergence of the
  integral.
* {forward}`Complex.isBigO_integral_exp_neg_mul_cpow_mul_one_add_mul_cpow_sub_sum`: its expansion as
  $`w \to 0` in the sector.

## References

* _NIST Digital Library of Mathematical Functions_, 13.4.4 and 13.7.3,
  {url}`https://dlmf.nist.gov/13`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Complex

/-- On the sector {lean}`|arg w| ≤ π - δ` and for $`|w| \le 1`, the integrand of the remainder is at
most $`C |w|^N` times the dominating function. -/
private theorem norm_exp_neg_mul_cpow_mul_remainder_le {a c w : ℂ} {N : ℕ} {C δ t : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ u : ℂ, |arg u| ≤ π - δ →
      ‖(1 + u) ^ c - ∑ k ∈ Finset.range N, Ring.choose c k * u ^ k‖ ≤
        C * (‖u‖ ^ N * (1 + ‖u‖) ^ max 0 c.re))
    (hw : |arg w| ≤ π - δ) {R : ℝ} (hR : 1 ≤ R) (hwR : ‖w‖ ≤ R) (ht : 0 < t) :
    ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
        ((1 + w * t) ^ c - ∑ k ∈ Finset.range N, Ring.choose c k * (w * t) ^ k)‖ ≤
      C * R ^ max 0 c.re * ‖w‖ ^ N *
        (Real.exp (-t) * t ^ (a.re + N - 1) * (1 + t) ^ max 0 c.re) := by
  have hnorm : ‖w * t‖ = ‖w‖ * t := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
  have h := hbound (w * t) (by rwa [arg_mul_ofReal w ht])
  rw [hnorm] at h
  have hone : 1 + ‖w‖ * t ≤ R * (1 + t) := by nlinarith
  rw [norm_mul, norm_exp_neg_mul_cpow a ht,
    show a.re + N - 1 = a.re - 1 + N by ring, Real.rpow_add_natCast ht.ne']
  calc Real.exp (-t) * t ^ (a.re - 1) * _
      ≤ Real.exp (-t) * t ^ (a.re - 1) *
          (C * ((‖w‖ * t) ^ N * (R * (1 + t)) ^ max 0 c.re)) := by
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
        gcongr
    _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_pow]
        ring

/-- *Convergence of the Laplace integral of a binomial kernel.* For $`\operatorname{Re} a > 0` and
{lean}`w` off the negative real axis, $`t \mapsto e^{-t} t^{a - 1} (1 + w t)^c` is integrable on
$`(0, \infty)`. -/
theorem integrableOn_exp_neg_mul_cpow_mul_one_add_mul_cpow {a : ℂ} (ha : 0 < a.re) (c : ℂ)
    {w : ℂ} (hw : arg w ≠ π) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (1 + w * t) ^ c)
      (Ioi 0) := by
  have harg : |arg w| < π := abs_lt.2 ⟨neg_pi_lt_arg w, (arg_le_pi w).lt_of_ne hw⟩
  obtain ⟨C, hC, hbound⟩ :=
    exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le c 0 (sub_pos.2 harg)
  have hG := TauCeti.integrableOn_exp_neg_mul_mul_rpow_mul_one_add_rpow one_pos
    (by linarith : -1 < a.re - 1) (max 0 c.re)
  simp only [one_mul] at hG
  refine (hG.const_mul (C * (1 + ‖w‖) ^ max 0 c.re)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  simpa using norm_exp_neg_mul_cpow_mul_remainder_le (a := a) hC hbound (by simp)
    (by simp : 1 ≤ 1 + ‖w‖) (by simp) ht

/-- *The Laplace integral of a binomial kernel near $`w = 0`.* For $`\operatorname{Re} a > 0` and
$`\delta > 0`,
$`\int_0^\infty e^{-t} t^{a - 1} (1 + w t)^c \, dt = \sum_{k < N} \binom{c}{k} \Gamma(a + k) w^k + O(|w|^N)`
as $`w \to 0` in the sector $`|\arg w| \le \pi - \delta`. -/
theorem isBigO_integral_exp_neg_mul_cpow_mul_one_add_mul_cpow_sub_sum {a : ℂ} (ha : 0 < a.re)
    (c : ℂ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun w : ℂ ↦ (∫ t in Ioi (0 : ℝ),
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) * (1 + w * t) ^ c) -
      ∑ k ∈ Finset.range N, Ring.choose c k * Gamma (a + k) * w ^ k)
      =O[𝓝 0 ⊓ 𝓟 {w | |arg w| ≤ π - δ}] fun w ↦ w ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_one_add_cpow_sub_sum_le_of_abs_arg_le c N hδ
  have hG := TauCeti.integrableOn_exp_neg_mul_mul_rpow_mul_one_add_rpow one_pos
    (by linarith [N.cast_nonneg (α := ℝ)] : -1 < a.re + N - 1) (max 0 c.re)
  simp only [one_mul] at hG
  refine Asymptotics.IsBigO.of_bound (C * ∫ t in Ioi (0 : ℝ),
    Real.exp (-t) * t ^ (a.re + N - 1) * (1 + t) ^ max 0 c.re) ?_
  filter_upwards [mem_inf_of_left (Metric.closedBall_mem_nhds (0 : ℂ) one_pos),
    mem_inf_of_right (mem_principal_self _)] with w hw1 (hw : |arg w| ≤ π - δ)
  have hwπ : arg w ≠ π := fun h ↦ by
    rw [h, abs_of_pos Real.pi_pos] at hw
    linarith
  -- the terms of the expansion are multiples of moments of the Gamma integral
  have hterm (k : ℕ) :
      IntegrableOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
        (Ring.choose c k * (w * t) ^ k)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
        (Ring.choose c k * (w * t) ^ k) = Ring.choose c k * Gamma (a + k) * w ^ k := by
    have hak : 0 < (a + k).re := by
      rw [add_re, natCast_re]
      positivity
    have heq : (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1) *
        (Ring.choose c k * (w * t) ^ k)) = fun t : ℝ ↦
          Ring.choose c k * w ^ k * ((t : ℂ) ^ (a - 1) * (t : ℂ) ^ k * cexp (-(1 * t))) := by
      ext t
      rw [ofReal_exp, ofReal_neg, one_mul, mul_pow]
      ring
    have hone : 0 < (1 : ℂ).re := by simp
    rw [heq, integral_const_mul, integral_cpow_mul_pow_mul_exp_neg_mul_Ioi hak hone, one_cpow]
    exact ⟨(integrableOn_cpow_mul_pow_mul_exp_neg_mul_Ioi hak hone).const_mul _, by ring⟩
  rw [← Finset.sum_congr rfl fun k _ ↦ (hterm k).2,
    ← integral_finsetSum _ fun k _ ↦ (hterm k).1,
    ← integral_sub (integrableOn_exp_neg_mul_cpow_mul_one_add_mul_cpow ha c hwπ)
      (integrable_finsetSum _ fun k _ ↦ (hterm k).1), norm_pow]
  calc _ ≤ ∫ t in Ioi (0 : ℝ), C * ‖w‖ ^ N *
        (Real.exp (-t) * t ^ (a.re + N - 1) * (1 + t) ^ max 0 c.re) := by
        refine norm_integral_le_of_norm_le (hG.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [← Finset.mul_sum, ← mul_sub]
        simpa using norm_exp_neg_mul_cpow_mul_remainder_le (a := a) hC hbound hw le_rfl
          (by simpa using hw1) ht
    _ = _ := by rw [integral_const_mul]; ring

end Complex
