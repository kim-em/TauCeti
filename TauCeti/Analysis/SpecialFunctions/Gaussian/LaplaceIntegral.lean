/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import scripts.DocRoles

set_option doc.verso true

/-!
# Half-line Gaussian–Laplace integrals

This file develops integrability, vertical-strip norm bounds, positive scaling, and complex
differentiation with respect to both the Laplace parameter and the Mellin exponent for half-line
integrals of the form

  $`\int_{(0, \infty)} (u : \mathbb{C})^{s - 1} \exp(-b u^2 - z u)\, du`

with complex quadratic rate $`b : \mathbb{C}` ($`0 < \operatorname{Re} b`), Mellin exponent
$`s : \mathbb{C}`, and linear Laplace parameter $`z : \mathbb{C}`, alongside real majorants for
$`b \ge 0`. Completing the square on $`-\operatorname{Re}(b) u^2 - \operatorname{Re}(z) u` absorbs
the linear term into half the Gaussian weight, so the integral converges on $`(0, \infty)` whenever
$`0 < \operatorname{Re} b` and $`0 < \operatorname{Re} s` for every $`z : \mathbb{C}`, defines an
entire function of $`z` whose derivative shifts $`s - 1` to $`s` with a minus sign, and defines a
holomorphic function of $`s` on the open right half-plane {lean}`{s : ℂ | 0 < s.re}` whose
derivative inserts {forward_lean}`Complex.log u` into the integrand.

Writing $`L_s(z)` for the integral, integrating the derivative of $`u \mapsto u^s e^{-b u^2 - z u}`
over $`(0, \infty)`, whose boundary values vanish, gives the three-term recurrence
$`2 b L_{s+2}(z) + z L_{s+1}(z) = s L_s(z)`. Since $`L_s' = -L_{s+1}` and hence $`L_s'' = L_{s+2}`,
this is the second-order differential equation $`2 b L_s''(z) - z L_s'(z) = s L_s(z)`.

At $`b = 1 / 2` and $`s = a + 1 / 2`, this integral is the half-line Laplace kernel of Weber's
parabolic cylinder function $`U(a, z)` (DLMF 12.5.1), providing both its differential-equation
derivative shifts and the termwise shifted integrals of the Laplace–Hermite rotational series.

## Main results

* {forward}`TauCeti.integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi`:
  $`u \mapsto u^s \exp(-b u^2 - c u)` is integrable on $`(0, \infty)` for $`0 < b` and $`-1 < s`.
* {forward}`TauCeti.integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi_of_pos`,
  {forward}`TauCeti.integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi_of_nonneg`: tail integrability
  on $`(a, \infty)` ($`0 < a`) for $`0 < b` with arbitrary $`(s, c)` and for $`0 \le b` when
  $`0 < c` or $`0 \le c \land s < -1`.
* {forward}`TauCeti.norm_cpow_mul_cexp_neg_mul_sq_sub_mul`: pointwise norm formula on $`(0, \infty)`
  for $`(u : \mathbb{C})^s \exp(-b u^2 - z u)`.
* {forward}`TauCeti.integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`,
  {forward}`TauCeti.integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_of_pos`: complex integrability
  on $`(0, \infty)` for $`0 < \operatorname{Re} b` and $`0 < \operatorname{Re} s`, and on
  $`(a, \infty)` ($`0 < a`) for $`0 < \operatorname{Re} b` and any $`s`.
* {forward}`TauCeti.norm_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_le_add`: vertical-strip norm
  bound on $`\sigma_1 \le \operatorname{Re} s \le \sigma_2` ($`0 < \sigma_1`) by the sum of the two
  real endpoint integrals.
* {forward}`TauCeti.integral_cpow_mul_cexp_neg_mul_sq_mul_sq_sub_mul_Ioi_eq_cpow_mul_integral`:
  positive scaling $`v = c u` ($`0 < c`) pulls out $`(c : \mathbb{C})^{-s}` and replaces
  $`(b c^2, z)` by $`(b, z / c)`.
* {forward}`TauCeti.hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`,
  {forward}`TauCeti.differentiable_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`: derivative in
  $`z : \mathbb{C}` and entireness on $`\mathbb{C}` for $`0 < \operatorname{Re} b` and
  $`0 < \operatorname{Re} s`.
* {forward}`TauCeti.hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_left`,
  {forward}`TauCeti.differentiableOn_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`: derivative and
  holomorphy in $`s` on {lean}`{s : ℂ | 0 < s.re}` for $`0 < \operatorname{Re} b` and any
  $`z : \mathbb{C}`.
* {forward}`TauCeti.integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_add_two`: the recurrence
  $`2 b L_{s+2}(z) + z L_{s+1}(z) = s L_s(z)` for $`0 < \operatorname{Re} b` and
  $`0 < \operatorname{Re} s`.
* {forward}`TauCeti.deriv_deriv_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi`: the differential
  equation $`2 b L_s''(z) - z L_s'(z) = s L_s(z)`.

## References

* _NIST Digital Library of Mathematical Functions_, [§12.5(i)](https://dlmf.nist.gov/12.5.i).

The integration by parts behind the recurrence follows B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/ParabolicCylinder/EquationAndIntegrals.lean (the source's integration-by-parts lemma for
parabolic cylinder moments), there for $`b = 1 / 2`.
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- On $`(0, \infty)`, $`u \mapsto u^s \exp(-b u^2 - c u)` is integrable whenever $`0 < b` and
$`-1 < s`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi {b s : ℝ} (hb : 0 < b) (hs : -1 < s)
    (c : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ s * rexp (-b * u ^ 2 - c * u)) (Ioi 0) := by
  have hmaj : IntegrableOn
      (fun u : ℝ => rexp (c ^ 2 / (2 * b)) * (u ^ s * rexp (-(b / 2) * u ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hb) hs).const_mul _
  refine hmaj.mono'
    (by fun_prop : Measurable fun u : ℝ => u ^ s * rexp (-b * u ^ 2 - c * u)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (by positivity)]
  calc u ^ s * rexp (-b * u ^ 2 - c * u)
      ≤ u ^ s * (rexp (c ^ 2 / (2 * b)) * rexp (-(b / 2) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left (exp_neg_mul_sq_sub_mul_le hb c u) (by positivity)
    _ = rexp (c ^ 2 / (2 * b)) * (u ^ s * rexp (-(b / 2) * u ^ 2)) := by ring

/-- For $`0 < a` and $`0 < b`, $`u \mapsto u^s \exp(-b u^2 - c u)` is integrable on $`(a, \infty)`
for every real exponent {lean}`s` and linear parameter {lean}`c`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi_of_pos {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (s c : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ s * rexp (-b * u ^ 2 - c * u)) (Ioi a) := by
  set m := max s 0
  have hm : -1 < m := lt_of_lt_of_le neg_one_lt_zero (le_max_right s 0)
  have hmaj : IntegrableOn
      (fun u : ℝ => a ^ (s - m) * (u ^ m * rexp (-b * u ^ 2 - c * u))) (Ioi a) :=
    ((integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb hm c).mono_set
      (Ioi_subset_Ioi ha.le)).const_mul _
  refine hmaj.mono'
    (by fun_prop : Measurable fun u : ℝ => u ^ s * rexp (-b * u ^ 2 - c * u)).aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
  have hu0 : 0 < u := ha.trans hu
  rw [Real.norm_of_nonneg (by positivity)]
  calc u ^ s * rexp (-b * u ^ 2 - c * u)
      ≤ (a ^ (s - m) * u ^ m) * rexp (-b * u ^ 2 - c * u) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_sub_mul_rpow hu0
            (Real.rpow_le_rpow_of_nonpos ha hu.le (sub_nonpos.2 (le_max_left s 0))))
          (Real.exp_pos _).le
    _ = a ^ (s - m) * (u ^ m * rexp (-b * u ^ 2 - c * u)) := by ring

/-- For $`0 < a` and $`0 \le b`, $`u \mapsto u^s \exp(-b u^2 - c u)` is integrable on $`(a, \infty)`
whenever $`0 < c`, or $`0 \le c` and $`s < -1`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi_of_nonneg {a b s c : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 < c ∨ (0 ≤ c ∧ s < -1)) :
    IntegrableOn (fun u : ℝ => u ^ s * rexp (-b * u ^ 2 - c * u)) (Ioi a) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos ha hc).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
  have hu0 : 0 < u := ha.trans hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])) (by positivity)

private theorem re_neg_mul_sq_sub_mul (b z : ℂ) (u : ℝ) :
    (-b * (u : ℂ) ^ 2 - z * u).re = -b.re * u ^ 2 - z.re * u := by
  simp [sq]

/-- For $`0 < u` and any $`b s z : \mathbb{C}`, the norm of
{lean}`(u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)` is
{lean}`u ^ s.re * Real.exp (-b.re * u ^ 2 - z.re * u)`. -/
theorem norm_cpow_mul_cexp_neg_mul_sq_sub_mul (b s z : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)‖ =
      u ^ s.re * rexp (-b.re * u ^ 2 - z.re * u) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp,
    re_neg_mul_sq_sub_mul]

/-- For {lean}`0 < b.re` and {lean}`0 < s.re`, the complex Gaussian–Laplace integrand
{lean}`fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)` is integrable on
$`(0, \infty)` for every $`z : \mathbb{C}`. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b s : ℂ} (hb : 0 < b.re)
    (hs : 0 < s.re) (z : ℂ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u))
      (Ioi 0) := by
  have hmaj := integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb (s := s.re - 1) (by linarith)
    z.re
  refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_cpow_mul_cexp_neg_mul_sq_sub_mul b (s - 1) z hu]
  simp

/-- For $`0 < a` and {lean}`0 < b.re`,
{lean}`fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)` is integrable on
$`(a, \infty)` for every $`s z : \mathbb{C}`. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_of_pos {a : ℝ} {b : ℂ} (ha : 0 < a)
    (hb : 0 < b.re) (s z : ℂ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u))
      (Ioi a) := by
  have hmaj := integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi_of_pos ha hb (s.re - 1) z.re
  refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : a < u)
  rw [norm_cpow_mul_cexp_neg_mul_sq_sub_mul b (s - 1) z (ha.trans hu)]
  simp

/-- On any vertical strip $`\sigma_1 \le \operatorname{Re} s \le \sigma_2` ($`0 < \sigma_1`,
{lean}`0 < b.re`), the norm of the complex Gaussian–Laplace integral is bounded by the sum of the
two real endpoint integrals at {lean}`σ₁` and {lean}`σ₂`. -/
theorem norm_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_le_add {b s : ℂ} {σ₁ σ₂ : ℝ}
    (hb : 0 < b.re) (hσ₁ : 0 < σ₁) (hlo : σ₁ ≤ s.re) (hhi : s.re ≤ σ₂) (z : ℂ) :
    ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)‖ ≤
      (∫ u in Ioi (0 : ℝ), u ^ (σ₁ - 1) * rexp (-b.re * u ^ 2 - z.re * u)) +
        ∫ u in Ioi (0 : ℝ), u ^ (σ₂ - 1) * rexp (-b.re * u ^ 2 - z.re * u) := by
  have hint₁ := integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb (s := σ₁ - 1) (by linarith) z.re
  have hint₂ := integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb (s := σ₂ - 1) (by linarith) z.re
  rw [← integral_add hint₁ hint₂]
  refine norm_integral_le_of_norm_le (hint₁.add hint₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_cpow_mul_cexp_neg_mul_sq_sub_mul b (s - 1) z hu, Complex.sub_re, Complex.one_re,
    ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_add_rpow_of_mem_Icc hu ⟨by linarith, by linarith⟩) (Real.exp_pos _).le

/-- Positive rescaling $`v = c \cdot u` ($`0 < c`) in the half-line Gaussian–Laplace integral: for
every $`b s z : \mathbb{C}`, $`\int_{u > 0} u^{s - 1} \exp (-(b c^2) u^2 - z u) du` equals
$`c^{-s} \int_{v > 0} v^{s - 1} \exp (-b v^2 - (z / c) v) dv`. -/
theorem integral_cpow_mul_cexp_neg_mul_sq_mul_sq_sub_mul_Ioi_eq_cpow_mul_integral {c : ℝ}
    (hc : 0 < c) (b s z : ℂ) :
    (∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (s - 1) * cexp (-(b * (c : ℂ) ^ 2) * (u : ℂ) ^ 2 - z * u)) =
      (c : ℂ) ^ (-s) * ∫ v in Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) * cexp (-b * (v : ℂ) ^ 2 - (z / c) * v) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hm := mellin_comp_mul_left
    (fun v : ℝ => cexp (-b * (v : ℂ) ^ 2 - (z / c) * v)) s hc
  simp only [mellin, smul_eq_mul] at hm
  rw [← hm]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  congr 2
  push_cast
  field_simp

/-- For {lean}`0 < b.re` and {lean}`0 < s.re`, the Gaussian–Laplace integral
{lean}`fun w : ℂ => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)` has
complex derivative {lean}`-∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)` at
every $`z : \mathbb{C}`. -/
theorem hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b s : ℂ} (hb : 0 < b.re)
    (hs : 0 < s.re) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u))
      (-∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u)) z := by
  have hball : Metric.ball z 1 ∈ 𝓝 z := Metric.ball_mem_nhds z zero_lt_one
  have hb_int : IntegrableOn
      (fun u : ℝ => u ^ s.re * rexp (-b.re * u ^ 2 - (z.re - 1) * u)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi hb (by linarith) (z.re - 1)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi 0))
    (F := fun w (u : ℝ) => (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u))
    (F' := fun w (u : ℝ) => -((u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - w * u)))
    (bound := fun u : ℝ => u ^ s.re * rexp (-b.re * u ^ 2 - (z.re - 1) * u))
    hball
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop))
    (integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs z)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_ hb_int ?_
  · simpa only [integral_neg] using h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w hw
    have hw_re : z.re - 1 < w.re := (RCLike.re_mem_Ioo_of_mem_ball hw).1
    rw [norm_neg, norm_cpow_mul_cexp_neg_mul_sq_sub_mul b s w hu]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w _
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hid : HasDerivAt (fun ξ : ℂ => ξ * (u : ℂ)) (u : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (u : ℂ)
    have hexp : HasDerivAt (fun ξ : ℂ => -b * (u : ℂ) ^ 2 - ξ * u) (-(u : ℂ)) w :=
      hid.const_sub (-b * (u : ℂ) ^ 2)
    have hcpow : (u : ℂ) ^ s = (u : ℂ) ^ (s - 1) * (u : ℂ) :=
      calc (u : ℂ) ^ s = (u : ℂ) ^ ((s - 1) + 1) := by rw [sub_add_cancel]
        _ = (u : ℂ) ^ (s - 1) * (u : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hu0
        _ = (u : ℂ) ^ (s - 1) * (u : ℂ) := by rw [Complex.cpow_one]
    convert hexp.cexp.const_mul ((u : ℂ) ^ (s - 1)) using 1
    rw [hcpow]
    ring

/-- For {lean}`0 < b.re` and {lean}`0 < s.re`, the Gaussian–Laplace integral
{lean}`fun z : ℂ => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)` is an
entire function on $`\mathbb{C}`. -/
theorem differentiable_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b s : ℂ} (hb : 0 < b.re)
    (hs : 0 < s.re) :
    Differentiable ℂ fun z : ℂ =>
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u) :=
  fun z => (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs z).differentiableAt

/-- For {lean}`0 < b.re`, {lean}`0 < s₀.re`, and any $`z : \mathbb{C}`, differentiating the
Gaussian–Laplace integral with respect to the Mellin exponent $`s` at {lean}`s₀` inserts a factor
{forward_lean}`Complex.log u` into the integrand. -/
theorem hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_left {b s₀ : ℂ} (hb : 0 < b.re)
    (hs₀ : 0 < s₀.re) (z : ℂ) :
    HasDerivAt
      (fun s : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u))
      (∫ u in Ioi (0 : ℝ),
        Complex.log u * (u : ℂ) ^ (s₀ - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)) s₀ := by
  let f : ℝ → ℂ := fun u => cexp (-b * (u : ℂ) ^ 2 - z * u)
  have hf_cont : Continuous f := by fun_prop
  have hf_loc : LocallyIntegrableOn f (Ioi 0) :=
    hf_cont.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hf_top : f =O[atTop] fun u : ℝ => rexp (-(b.re / 2) * u) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨rexp (z.re ^ 2 / (2 * b.re)), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u (hu : 1 ≤ u)
    have hu_sq : u ≤ u ^ 2 := by nlinarith
    rw [Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le, re_neg_mul_sq_sub_mul]
    refine (exp_neg_mul_sq_sub_mul_le hb z.re u).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
  have hf_rpow : f =O[atTop] fun u : ℝ => u ^ (-(s₀.re + 1)) :=
    hf_top.trans (isLittleO_exp_neg_mul_rpow_atTop (half_pos hb) _).isBigO
  have hf_bot : f =O[𝓝[>] 0] fun u : ℝ => u ^ (-(0 : ℝ)) := by
    simp_rw [neg_zero, Real.rpow_zero]
    exact Asymptotics.isBigO_const_of_tendsto hf_cont.continuousWithinAt one_ne_zero
  have hm := (mellin_hasDerivAt_of_isBigO_rpow hf_loc hf_rpow (lt_add_one s₀.re) hf_bot hs₀).2
  simp only [mellin, smul_eq_mul] at hm
  refine hm.congr_deriv (setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_)
  rw [Complex.real_smul, Complex.ofReal_log hu.le]
  ring

/-- For {lean}`0 < b.re` and any $`z : \mathbb{C}`, the Mellin parameter map
{lean}`fun s : ℂ => ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)` is
holomorphic on the open right half-plane {lean}`{s : ℂ | 0 < s.re}`. -/
theorem differentiableOn_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b : ℂ} (hb : 0 < b.re)
    (z : ℂ) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u))
      {s : ℂ | 0 < s.re} :=
  fun _ hs =>
    (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_left hb hs z).differentiableAt
      |>.differentiableWithinAt

/-- *Recurrence of the half-line Gaussian–Laplace integrals*: for {lean}`0 < b.re` and
{lean}`0 < s.re`, with $`L_s(z) = \int_0^\infty u^{s-1} e^{-b u^2 - z u}\, du`, one has
$`2 b L_{s+2}(z) + z L_{s+1}(z) = s L_s(z)` for every $`z : \mathbb{C}`. -/
theorem integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_add_two {b s : ℂ} (hb : 0 < b.re)
    (hs : 0 < s.re) (z : ℂ) :
    2 * b * (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + 1) * cexp (-b * (u : ℂ) ^ 2 - z * u)) +
        z * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - z * u) =
      s * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u) := by
  set E : ℝ → ℂ := fun u => cexp (-b * (u : ℂ) ^ 2 - z * u) with hE
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hint (k : ℂ) (hk : 0 < k.re) : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (k - 1) * E u)
      (Ioi 0) := integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hk z
  have h₀ := hint s hs
  have h₁ : IntegrableOn (fun u : ℝ => (u : ℂ) ^ s * E u) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using hint (s + 1) (by simp; linarith)
  have h₂ : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s + 1) * E u) (Ioi 0) := by
    have h := hint (s + 2) (by simp; linarith)
    rwa [show s + 2 - 1 = s + 1 by ring] at h
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => (u : ℂ) ^ s * E u)
      (s * ((u : ℂ) ^ (s - 1) * E u) - 2 * b * ((u : ℂ) ^ (s + 1) * E u) -
        z * ((u : ℂ) ^ s * E u)) u := fun u (hu : 0 < u) => by
    have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
    -- The exponent `-b w² - z w` has derivative `-2 b w - z`.
    have hq : HasDerivAt (fun w : ℂ => -b * w ^ 2 - z * w) (-b * (2 * (u : ℂ)) - z) (u : ℂ) := by
      simpa using ((hasDerivAt_pow 2 (u : ℂ)).const_mul (-b)).fun_sub
        ((hasDerivAt_id' (u : ℂ)).const_mul z)
    have h := (hasDerivAt_ofReal_cpow_const hu.ne' hs0).mul hq.cexp.comp_ofReal
    refine h.congr_deriv ?_
    rw [cpow_add _ _ hu0, cpow_one]
    simp only [hE]
    ring
  have hcont : ContinuousWithinAt (fun u : ℝ => (u : ℂ) ^ s * E u) (Ici 0) 0 :=
    ((continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).mul (by fun_prop)).continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_integrableOn hcont hderiv
    (((h₀.const_mul s).sub (h₂.const_mul (2 * b))).sub (h₁.const_mul z)) h₁
  rw [integral_sub ?_ (h₁.const_mul z), integral_sub (h₀.const_mul s) (h₂.const_mul (2 * b)),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  · simp only [ofReal_zero, zero_cpow hs0, zero_mul, neg_zero] at h
    linear_combination -h
  · exact (h₀.const_mul s).sub (h₂.const_mul (2 * b))

/-- *The differential equation of the half-line Gaussian–Laplace integral*: for {lean}`0 < b.re` and
{lean}`0 < s.re`, the entire function $`L_s(z) = \int_0^\infty u^{s-1} e^{-b u^2 - z u}\, du`
satisfies $`2 b L_s''(z) - z L_s'(z) = s L_s(z)`. -/
theorem deriv_deriv_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi {b s : ℂ}
    (hb : 0 < b.re) (hs : 0 < s.re) (z : ℂ) :
    2 * b * deriv^[2] (fun w : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)) z -
      z * deriv (fun w : ℂ =>
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)) z =
      s * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - z * u) := by
  have hs₁ : 0 < (s + 1).re := by simp; linarith
  -- `L_s′ = -L_{s+1}` everywhere, so `L_s′′ = L_{s+2}`.
  have hd : deriv (fun w : ℂ =>
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2 - w * u)) =
      fun w => -∫ u in Ioi (0 : ℝ), (u : ℂ) ^ s * cexp (-b * (u : ℂ) ^ 2 - w * u) :=
    funext fun w => (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs w).deriv
  have hd₁ := (hasDerivAt_integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs₁ z).fun_neg
  simp only [add_sub_cancel_right, neg_neg] at hd₁
  rw [Function.iterate_succ_apply, Function.iterate_one, hd, hd₁.deriv]
  beta_reduce
  linear_combination integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_add_two hb hs z

end TauCeti
