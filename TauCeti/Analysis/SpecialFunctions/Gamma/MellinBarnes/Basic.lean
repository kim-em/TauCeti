/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Beta.Substitution
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.MeasureTheory.Integral.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mellin–Barnes integral of $`(1 + z)^{-a}` and Barnes's first lemma

For $`0 < \operatorname{Re} s < \operatorname{Re} a` the Mellin transform of
$`t \mapsto (1 + t)^{-a}` is Euler's Beta integral of the second kind (DLMF 5.12.3),

$`\int_0^\infty t^{s - 1} (1 + t)^{-a} \, dt = \Gamma(s) \Gamma(a - s) / \Gamma(a)`,

obtained from the Beta integral over $`[0, 1]` by the substitution $`t = u / (1 - u)`. This adapts
the real-variable proof of
{name (scope := "TauCeti.Analysis.SpecialFunctions.Beta.Basic")}`TauCeti.integral_rpow_mul_one_add_rpow`
to complex parameters. On every vertical line $`\operatorname{Re} s = \sigma` avoiding the poles of
both factors the product $`\Gamma(s) \Gamma(a - s)` is integrable, since $`\Gamma(\sigma + i y)`
decays faster than every power of $`|y|` while $`\Gamma(a - \sigma - i y)` is bounded. For
$`0 < \sigma < \operatorname{Re} a`, Mellin inversion then gives the Mellin–Barnes integral of the
binomial,

$`\Gamma(a) (1 + u)^{-a} = \frac{1}{2\pi} \int \Gamma(\sigma + i y) \Gamma(a - \sigma - i y) u^{-\sigma - i y} \, dy`
for $`u > 0`.

Stirling's vertical estimates ({name}`TauCeti.exists_norm_Gamma_vertical_line_le` and
{name}`TauCeti.exists_norm_Gamma_sub_I_le`) sharpen the vertical decay to
$`\|\Gamma(\sigma + i y) \Gamma(a - \sigma - i y)\| = O((1 + |y|)^{\operatorname{Re} a - 1} e^{-\pi |y|})`,
so the slit-plane holomorphy of the Mellin–Barnes kernel
({name}`TauCeti.analyticOnNhd_integral_cpow_neg_smul`) and the positive-axis identity principle
{name}`AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq` continue the representation to the whole cut
plane {forward_lean}`z ∈ Complex.slitPlane`:

$`(2\pi)^{-1} \int_{\mathbb{R}} \Gamma(\sigma + i y) \Gamma(a - \sigma - i y) z^{-(\sigma + i y)} dy = \Gamma(a) (1 + z)^{-a}`.

Inserting Euler's Beta integral of the second kind into the vertical integral of a four-Gamma
product and swapping the two integrations by Fubini's theorem proves *Barnes's first lemma*
(DLMF 5.13.3): for $`a, b, c, d` in the open right half-plane,

$`\frac{1}{2\pi} \int \Gamma(a + i y) \Gamma(b + i y) \Gamma(c - i y) \Gamma(d - i y) \, dy = \Gamma(a + c) \Gamma(a + d) \Gamma(b + c) \Gamma(b + d) / \Gamma(a + b + c + d)`,

together with its general form on any vertical line $`\operatorname{Re} s = \sigma` separating the
left and right pole sequences
($`\max(-\operatorname{Re} a, -\operatorname{Re} b) < \sigma < \min(\operatorname{Re} c, \operatorname{Re} d)`).

## Main results

* {forward}`Complex.hasMellin_one_add_cpow_neg`: the Mellin transform of $`(1 + t)^{-a}` converges
  at every $`s` with $`0 < \operatorname{Re} s < \operatorname{Re} a` and equals
  $`\Gamma(s) \Gamma(a - s) / \Gamma(a)` there.
* {forward}`Complex.integrableOn_cpow_mul_one_add_cpow_neg`,
  {forward}`Complex.integral_cpow_mul_one_add_cpow_neg`: the same Beta integral as an integrable
  function and a set integral on $`(0, \infty)`.
* {forward}`Complex.hasMellin_one_add_mul_cpow_neg`: the dilated form, the Mellin transform of
  $`(1 + x t)^{-a}` for $`t > 0` is $`t^{-s} \Gamma(s) \Gamma(a - s) / \Gamma(a)`.
* {forward}`Complex.integral_norm_cpow_mul_one_add_mul_cpow_neg`: the norm of the Mellin integrand
  of $`(1 + x t)^{-a}` integrates to
  $`t^{-\operatorname{Re} s} \|\Gamma(\operatorname{Re} s) \Gamma(\operatorname{Re} a - \operatorname{Re} s) / \Gamma(\operatorname{Re} a)\|`.
* {forward}`Complex.verticalIntegrable_Gamma_mul_Gamma_sub`,
  {forward}`Complex.integrable_Gamma_mul_Gamma_sub_mul_cpow_neg`,
  {forward}`Complex.integrable_Gamma_add_mul_Gamma_neg_mul_cpow`: vertical integrability of
  $`\Gamma(s) \Gamma(a - s)` and its slit-plane Mellin–Barnes integrands.
* {forward}`Complex.mellinInv_Gamma_mul_Gamma_sub`,
  {forward}`Complex.integral_cpow_neg_mul_Gamma_mul_Gamma_sub`: Mellin inversion of
  $`\Gamma(s) \Gamma(a - s)` on a vertical line $`\operatorname{Re} s = \sigma` with
  $`0 < \sigma < \operatorname{Re} a` is $`\Gamma(a) (1 + u)^{-a}` for $`u > 0`.
* {forward}`Complex.integral_Gamma_mul_Gamma_sub_mul_cpow_neg`,
  {forward}`Complex.integral_Gamma_add_mul_Gamma_neg_mul_cpow`: the Mellin–Barnes integral
  representation of $`\Gamma(a) (1 + z)^{-a}` on {name}`Complex.slitPlane`, in both sign
  conventions.
* {forward}`Complex.integrable_Gamma_mul_Gamma_mul_Gamma_mul_Gamma`: integrability of
  $`y \mapsto \Gamma(a + i y) \Gamma(b + i y) \Gamma(c - i y) \Gamma(d - i y)` away from the poles
  of the four factors.
* {forward}`Complex.integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma`: *Barnes's first lemma* (DLMF
  5.13.3) on $`i \mathbb{R}` for $`a, b, c, d` in the open right half-plane.
* {forward}`Complex.integral_Gamma_add_mul_Gamma_add_mul_Gamma_sub_mul_Gamma_sub`: Barnes's first
  lemma on a general separating vertical line $`\operatorname{Re} s = \sigma`.

## References

* NIST Digital Library of Mathematical Functions, equations 5.12.3 and 5.13.3, and §15.6 (the
  Mellin–Barnes integrals 15.6.6–15.6.7).
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, §§12.41, 14.5, and 14.52.
* G. E. Andrews, R. Askey, and R. Roy, _Special Functions_, §2.4 (Theorem 2.4.2).
-/

public section

open Real Set MeasureTheory Filter
open Complex hiding exp continuous_exp log

namespace Complex

/-- *Euler's Beta integral of the second kind* (DLMF 5.12.3). For
$`0 < \operatorname{Re} s < \operatorname{Re} a` the Mellin transform of $`t \mapsto (1 + t)^{-a}`
converges at {lean}`s` and equals $`\Gamma(s) \Gamma(a - s) / \Gamma(a)`. -/
theorem hasMellin_one_add_cpow_neg {s a : ℂ} (hs : 0 < s.re) (hsa : s.re < a.re) :
    HasMellin (fun t : ℝ ↦ (1 + (t : ℂ)) ^ (-a)) s (Gamma s * Gamma (a - s) / Gamma a) := by
  have has : 0 < (a - s).re := by simpa using hsa
  -- the Beta integrand on `(0, 1)`, as an integrable function on `Ioo 0 1`
  have hbeta : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * (1 - (u : ℂ)) ^ (a - s - 1))
      (Ioo 0 1) := by
    have h := betaIntegral_convergent hs has
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.mono_set Ioo_subset_Ioc_self
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    have hchart := (TauCeti.integrableOn_Ioi_iff_integrableOn_div_one_sub
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (1 + (t : ℂ)) ^ (-a))
      (ρ := 0) zero_lt_one).2
    simpa only [zero_div] using
      hchart (hbeta.congr_fun
        (fun u hu ↦ (inv_sq_smul_div_cpow_smul_one_add_cpow s a hu.2).symm) measurableSet_Ioo)
  · rw [mellin]
    have hchart := TauCeti.integral_Ioi_eq_integral_div_one_sub
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (1 + (t : ℂ)) ^ (-a)) (ρ := 0) zero_lt_one
    simp only [zero_div] at hchart
    rw [hchart, setIntegral_congr_fun measurableSet_Ioo
      (fun u hu ↦ inv_sq_smul_div_cpow_smul_one_add_cpow s a hu.2),
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      ← betaIntegral, betaIntegral_eq_Gamma_mul_div _ _ hs has, add_sub_cancel]

/-- For $`0 < \operatorname{Re} s < \operatorname{Re} a`, the integrand $`u^{s - 1} (1 + u)^{-a}` of
Euler's Beta integral of the second kind is integrable on $`(0, \infty)`. -/
theorem integrableOn_cpow_mul_one_add_cpow_neg {s a : ℂ} (hs : 0 < s.re) (hsa : s.re < a.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * (1 + (u : ℂ)) ^ (-a)) (Ioi 0) := by
  simpa [MellinConvergent] using (hasMellin_one_add_cpow_neg hs hsa).1

/-- *Euler's Beta integral of the second kind* (DLMF 5.12.3), as a set integral: for
$`0 < \operatorname{Re} s < \operatorname{Re} a`,
$`\int_0^\infty u^{s - 1} (1 + u)^{-a} \, du = \Gamma(s) \Gamma(a - s) / \Gamma(a)`. -/
theorem integral_cpow_mul_one_add_cpow_neg {s a : ℂ} (hs : 0 < s.re) (hsa : s.re < a.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * (1 + (u : ℂ)) ^ (-a) =
      Gamma s * Gamma (a - s) / Gamma a := by
  simpa [mellin] using (hasMellin_one_add_cpow_neg hs hsa).2

/-- The scaled Beta integral of the second kind: for $`t > 0` and
$`0 < \operatorname{Re} s < \operatorname{Re} a`, the Mellin transform of
$`x \mapsto (1 + x t)^{-a}` at {lean}`s` is $`t^{-s} \Gamma(s) \Gamma(a - s) / \Gamma(a)`. -/
theorem hasMellin_one_add_mul_cpow_neg {s a : ℂ} (hs : 0 < s.re) (hsa : s.re < a.re)
    {t : ℝ} (ht : 0 < t) :
    HasMellin (fun x : ℝ ↦ (1 + (x : ℂ) * t) ^ (-a)) s
      ((t : ℂ) ^ (-s) * (Gamma s * Gamma (a - s) / Gamma a)) := by
  simpa only [ofReal_mul, smul_eq_mul] using (hasMellin_one_add_cpow_neg hs hsa).comp_mul_right ht

/-- The norm of the scaled Mellin integrand of $`(1 + x t)^{-a}` integrates to
$`t^{-\operatorname{Re} s} \|\Gamma(\operatorname{Re} s) \Gamma(\operatorname{Re} a - \operatorname{Re} s) / \Gamma(\operatorname{Re} a)\|`,
by the same Beta integral at the real parts. -/
theorem integral_norm_cpow_mul_one_add_mul_cpow_neg {s a : ℂ} (hs : 0 < s.re)
    (hsa : s.re < a.re) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) * (1 + (x : ℂ) * t) ^ (-a)‖ =
      t ^ (-s.re) * ‖Gamma s.re * Gamma (a.re - s.re) / Gamma a.re‖ := by
  -- the real integrand `x^{Re s - 1} (1 + x t)^{-Re a}`
  set r : ℝ → ℝ := fun x ↦ x ^ (s.re - 1) * (1 + x * t) ^ (-a.re)
  have hnorm : ∀ x ∈ Ioi (0 : ℝ),
      ‖(x : ℂ) ^ (s - 1) * (1 + (x : ℂ) * t) ^ (-a)‖ = r x := fun x hx ↦ by
    have hbase : (1 + (x : ℂ) * t) = ((1 + x * t : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, hbase, norm_cpow_eq_rpow_re_of_pos hx,
      norm_cpow_eq_rpow_re_of_pos (by have := mul_pos (show (0 : ℝ) < x from hx) ht; linarith)]
    simp [r]
  have hreal : ∀ x ∈ Ioi (0 : ℝ),
      (x : ℂ) ^ ((s.re : ℂ) - 1) • (1 + (x : ℂ) * t) ^ (-(a.re : ℂ)) = ((r x : ℝ) : ℂ) :=
    fun x hx ↦ by
      have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
      have h1 : (0 : ℝ) ≤ 1 + x * t := by positivity
      simp only [r, smul_eq_mul, ofReal_mul, ofReal_cpow hx0, ofReal_cpow h1]
      push_cast
      ring_nf
  obtain ⟨-, hval⟩ := hasMellin_one_add_mul_cpow_neg (s := s.re) (a := a.re) (by simpa)
    (by simpa) ht
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hreal, integral_complex_ofReal] at hval
  have hr0 : 0 ≤ ∫ x : ℝ in Ioi 0, r x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦ by
      have := mul_pos (show (0 : ℝ) < x from hx) ht
      exact mul_nonneg (rpow_nonneg (le_of_lt hx) _) (rpow_nonneg (by linarith) _)
  rw [setIntegral_congr_fun measurableSet_Ioi hnorm, ← abs_of_nonneg hr0, ← Real.norm_eq_abs,
    ← norm_real, hval, norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  simp

/-- On every vertical line $`\operatorname{Re} s = \sigma` with neither {lean}`σ` nor
$`\operatorname{Re} a - \sigma` a nonpositive integer, the product $`\Gamma(s) \Gamma(a - s)` is
integrable. -/
theorem verticalIntegrable_Gamma_mul_Gamma_sub {a : ℂ} {σ : ℝ} (hσ : ∀ n : ℕ, σ ≠ -n)
    (haσ : ∀ n : ℕ, a.re - σ ≠ -n) :
    VerticalIntegrable (fun s ↦ Gamma s * Gamma (a - s)) σ :=
  (verticalIntegrable_Gamma hσ).mul_Gamma_comp haσ (by fun_prop) fun y ↦ by simp

/-- *The Mellin–Barnes integral of $`(1 + u)^{-a}`.* On every vertical line
$`\operatorname{Re} s = \sigma` with $`0 < \sigma < \operatorname{Re} a`, Mellin inversion of
$`\Gamma(s) \Gamma(a - s)` gives $`\Gamma(a) (1 + u)^{-a}` for $`u > 0`:
$`\frac{1}{2\pi} \int u^{-(\sigma + i y)} \Gamma(\sigma + i y) \Gamma(a - \sigma - i y) \, dy = \Gamma(a) (1 + u)^{-a}`.
-/
theorem mellinInv_Gamma_mul_Gamma_sub {a : ℂ} {σ : ℝ} (hσ : 0 < σ) (hσa : σ < a.re) {u : ℝ}
    (hu : 0 < u) :
    mellinInv σ (fun s ↦ Gamma s * Gamma (a - s)) u = Gamma a * (1 + (u : ℂ)) ^ (-a) := by
  have hΓa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos (hσ.trans hσa)
  have hline : ∀ y : ℝ, Gamma (σ + y * I) * Gamma (a - (σ + y * I)) =
      mellin (fun t : ℝ ↦ Gamma a • (1 + (t : ℂ)) ^ (-a)) (σ + y * I) := by
    intro y
    rw [mellin_const_smul, (hasMellin_one_add_cpow_neg (by simpa using hσ)
      (by simpa using hσa)).2, smul_eq_mul, mul_div_cancel₀ _ hΓa]
  have hint : VerticalIntegrable (mellin fun t : ℝ ↦ Gamma a • (1 + (t : ℂ)) ^ (-a)) σ :=
    (verticalIntegrable_Gamma_mul_Gamma_sub (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])
      (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])).congr (Eventually.of_forall hline)
  have hconv := (hasMellin_one_add_cpow_neg (s := σ) (a := a) (by simpa using hσ)
    (by simpa using hσa)).1.const_smul (Gamma a)
  have hcont : ContinuousAt (fun t : ℝ ↦ Gamma a • (1 + (t : ℂ)) ^ (-a)) u := by
    refine ((continuousAt_cpow_const ?_).comp (f := fun t : ℝ ↦ 1 + (t : ℂ))
      (by fun_prop)).const_smul (Gamma a)
    rw [← ofReal_one, ← ofReal_add]
    exact ofReal_mem_slitPlane.mpr (by linarith)
  rw [mellinInv]
  simp_rw [hline]
  rw [← mellinInv, mellinInv_mellin_eq σ _ hu hconv hint hcont]
  exact smul_eq_mul _ _

/-- *The Mellin–Barnes integral of $`(1 + u)^{-a}`*, as an unnormalised vertical integral: on every
line $`\operatorname{Re} s = \sigma` with $`0 < \sigma < \operatorname{Re} a`,
$`\int u^{-(\sigma + i y)} \Gamma(\sigma + i y) \Gamma(a - \sigma - i y) \, dy = 2\pi \Gamma(a) (1 + u)^{-a}`
for $`u > 0`. -/
theorem integral_cpow_neg_mul_Gamma_mul_Gamma_sub {a : ℂ} {σ : ℝ} (hσ : 0 < σ) (hσa : σ < a.re)
    {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, (u : ℂ) ^ (-(σ + y * I)) * (Gamma (σ + y * I) * Gamma (a - (σ + y * I))) =
      2 * π * (Gamma a * (1 + (u : ℂ)) ^ (-a)) := by
  have h := mellinInv_Gamma_mul_Gamma_sub hσ hσa hu
  rw [mellinInv, real_smul] at h
  simp only [smul_eq_mul] at h
  rw [← h, ← mul_assoc,
    show (2 * π : ℂ) * ((1 / (2 * π) : ℝ) : ℂ) = 1 by push_cast; field_simp, one_mul]

/-- Continuity and $`O((1 + |y|)^{\operatorname{Re} a - 1} e^{-\pi |y|})` decay of
$`y \mapsto \Gamma(\sigma + i y) \Gamma(a - \sigma - i y)` along any vertical line
$`\operatorname{Re} s = \sigma` avoiding the poles of both Gamma factors. -/
private theorem continuous_and_norm_Gamma_mul_Gamma_sub_le {a : ℂ} {σ : ℝ}
    (hσ : ∀ n : ℕ, σ ≠ -n) (haσ : ∀ n : ℕ, a.re - σ ≠ -n) :
    Continuous (fun y : ℝ ↦ Gamma (σ + y * I) * Gamma (a - (σ + y * I))) ∧
      ∃ C > 0, ∀ y : ℝ, ‖Gamma (σ + y * I) * Gamma (a - (σ + y * I))‖ ≤
        C * (1 + |y|) ^ (a.re - 1) * Real.exp (-π * |y|) := by
  have hsub (y : ℝ) : a - ((σ : ℂ) + y * I) = (a - σ) - y * I := by ring
  have hcont : Continuous fun y : ℝ ↦ Gamma (σ + y * I) * Gamma (a - (σ + y * I)) := by
    simp only [hsub]
    exact (continuous_Gamma_add_mul_I (w := σ) (by simpa using hσ)).mul
      (continuous_Gamma_sub_mul_I (w := a - σ) (by simpa [sub_re] using haσ))
  obtain ⟨C₁, hC₁, h₁⟩ := TauCeti.exists_norm_Gamma_vertical_line_le hσ
  obtain ⟨C₂, hC₂, h₂⟩ := TauCeti.exists_norm_Gamma_sub_I_le (w := a - σ)
    (by simpa [sub_re] using haσ)
  refine ⟨hcont, C₁ * C₂, mul_pos hC₁ hC₂, fun y ↦ ?_⟩
  have h2y : ‖Gamma (a - σ - y * I)‖ ≤
      C₂ * (1 + |y|) ^ (a.re - σ - 1 / 2) * Real.exp (-(π / 2) * |y|) := by
    simpa [sub_re] using h₂ y
  have hdeg : (σ - 1 / 2) + (a.re - σ - 1 / 2) = a.re - 1 := by ring
  have hrate : (-(π / 2) + -(π / 2)) * |y| = -π * |y| := by ring
  rw [hsub, norm_mul]
  refine (TauCeti.mul_le_mul_one_add_abs_rpow_mul_exp (norm_nonneg _) (norm_nonneg _) (h₁ y)
    h2y).trans_eq ?_
  rw [hdeg, hrate]

/-- For {lean}`z ∈ Complex.slitPlane` and $`\sigma : \mathbb{R}` avoiding the poles of $`\Gamma(s)`
and $`\Gamma(a - s)`, the Mellin–Barnes integrand
$`y \mapsto \Gamma(\sigma + i y) \Gamma(a - (\sigma + i y)) z^{-(\sigma + i y)}` is integrable on
$`\mathbb{R}`. -/
theorem integrable_Gamma_mul_Gamma_sub_mul_cpow_neg {a z : ℂ} {σ : ℝ}
    (hσ : ∀ n : ℕ, σ ≠ -n) (haσ : ∀ n : ℕ, a.re - σ ≠ -n) (hz : z ∈ slitPlane) :
    Integrable fun y : ℝ ↦ Gamma (σ + y * I) * Gamma (a - (σ + y * I)) * z ^ (-(σ + y * I)) := by
  obtain ⟨hcont, C, _, hbound⟩ := continuous_and_norm_Gamma_mul_Gamma_sub_le hσ haσ
  exact (TauCeti.integrable_cpow_neg_smul_of_norm_le_exp_neg_mul_abs
    hcont.aestronglyMeasurable ⟨C, a.re - 1, Eventually.of_forall hbound⟩ σ
    (abs_arg_lt_pi_of_mem_slitPlane hz)).congr
      (Eventually.of_forall fun y ↦ by simp only [smul_eq_mul]; ring)

/-- *Mellin–Barnes integral representation of $`(1 + z)^{-a}`* on the slit plane: for
$`0 < \sigma < \operatorname{Re} a` and {lean}`z ∈ Complex.slitPlane`,
$`(2\pi)^{-1} \int_{\mathbb{R}} \Gamma(\sigma + i y) \Gamma(a - (\sigma + i y)) z^{-(\sigma + i y)} dy = \Gamma(a) (1 + z)^{-a}`.
-/
theorem integral_Gamma_mul_Gamma_sub_mul_cpow_neg {a z : ℂ} {σ : ℝ} (hσ : 0 < σ) (hσa : σ < a.re)
    (hz : z ∈ slitPlane) :
    (2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, Gamma (σ + y * I) * Gamma (a - (σ + y * I)) * z ^ (-(σ + y * I)) =
      Gamma a * (1 + z) ^ (-a) := by
  obtain ⟨hcont, C, _, hbound⟩ := continuous_and_norm_Gamma_mul_Gamma_sub_le (a := a) (σ := σ)
    (fun n _ ↦ by linarith [n.cast_nonneg (α := ℝ)])
    (fun n _ ↦ by linarith [n.cast_nonneg (α := ℝ)])
  have hanL : AnalyticOnNhd ℂ (fun w : ℂ ↦ (2 * π : ℂ)⁻¹ *
      ∫ y : ℝ, Gamma (σ + y * I) * Gamma (a - (σ + y * I)) * w ^ (-(σ + y * I))) slitPlane :=
    analyticOnNhd_const.mul <|
      ((TauCeti.analyticOnNhd_integral_cpow_neg_smul hcont.aestronglyMeasurable
        ⟨C, a.re - 1, Eventually.of_forall hbound⟩ σ).mono
          fun _ hw ↦ ⟨hw, abs_arg_lt_pi_of_mem_slitPlane hw⟩).congr isOpen_slitPlane fun _ _ ↦
        integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
  have hanR : AnalyticOnNhd ℂ (fun w : ℂ ↦ Gamma a * (1 + w) ^ (-a)) slitPlane :=
    DifferentiableOn.analyticOnNhd (fun w hw ↦
      (((differentiableAt_id.const_add 1).cpow (differentiableAt_const _)
        (by simpa using TauCeti.ofReal_add_mem_slitPlane hw zero_le_one)).const_mul
        _).differentiableWithinAt) isOpen_slitPlane
  refine hanL.eqOn_slitPlane_of_ofReal_pos_eq hanR (fun r hr ↦ ?_) hz
  have hm := mellinInv_Gamma_mul_Gamma_sub hσ hσa hr
  rw [mellinInv, real_smul, one_div] at hm
  rw [← hm]
  push_cast
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)

/-- Positive-exponent companion to {name}`Complex.integrable_Gamma_mul_Gamma_sub_mul_cpow_neg`:
$`y \mapsto \Gamma(a + (\sigma + i y)) \Gamma(-(\sigma + i y)) z^{\sigma + i y}` is integrable on
$`\mathbb{R}` whenever $`-\sigma` and $`\operatorname{Re} a + \sigma` avoid the nonpositive integers
and {lean}`z ∈ Complex.slitPlane`. -/
theorem integrable_Gamma_add_mul_Gamma_neg_mul_cpow {a z : ℂ} {σ : ℝ}
    (hσ : ∀ n : ℕ, -σ ≠ -n) (haσ : ∀ n : ℕ, a.re + σ ≠ -n) (hz : z ∈ slitPlane) :
    Integrable fun y : ℝ ↦
      Gamma (a + (σ + y * I)) * Gamma (-(σ + y * I)) * z ^ ((σ : ℂ) + y * I) := by
  have h := (TauCeti.integrable_neg_add_mul_I_iff
    (fun s _ ↦ Gamma (a - s) * Gamma s * z ^ (-s)) σ).mpr <|
    (integrable_Gamma_mul_Gamma_sub_mul_cpow_neg (a := a) (z := z) (σ := -σ)
      hσ (by simpa [sub_neg_eq_add] using haσ) hz).congr
      (Eventually.of_forall fun y ↦ by dsimp only; ring)
  simpa only [sub_neg_eq_add, neg_neg] using h

/-- Positive-exponent form of the Mellin–Barnes integral of $`(1 + z)^{-a}`: for
$`-\operatorname{Re} a < \sigma < 0` and {lean}`z ∈ Complex.slitPlane`,
$`(2\pi)^{-1} \int_{\mathbb{R}} \Gamma(a + (\sigma + i y)) \Gamma(-(\sigma + i y)) z^{\sigma + i y} dy = \Gamma(a) (1 + z)^{-a}`.
-/
theorem integral_Gamma_add_mul_Gamma_neg_mul_cpow {a z : ℂ} {σ : ℝ} (hσ : σ < 0)
    (haσ : -a.re < σ) (hz : z ∈ slitPlane) :
    (2 * π : ℂ)⁻¹ *
        ∫ y : ℝ, Gamma (a + (σ + y * I)) * Gamma (-(σ + y * I)) * z ^ (σ + y * I) =
      Gamma a * (1 + z) ^ (-a) := by
  rw [← integral_Gamma_mul_Gamma_sub_mul_cpow_neg (a := a) (z := z) (σ := -σ)
    (neg_pos.2 hσ) (by linarith) hz]
  congr 1
  have h := TauCeti.integral_neg_add_mul_I
    (fun s _ ↦ Gamma (a - s) * Gamma s * z ^ (-s)) σ
  simp only [sub_neg_eq_add, neg_neg] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

/-- The product $`y \mapsto \Gamma(b + i y) \Gamma(d - i y)` is integrable on $`\mathbb{R}` whenever
neither $`\operatorname{Re} b` nor $`\operatorname{Re} d` is a nonpositive integer. -/
theorem integrable_Gamma_add_mul_Gamma_sub {b d : ℂ} (hb : ∀ n : ℕ, b.re ≠ -n)
    (hd : ∀ n : ℕ, d.re ≠ -n) :
    Integrable fun y : ℝ ↦ Gamma (b + y * I) * Gamma (d - y * I) := by
  have h := (verticalIntegrable_Gamma_mul_Gamma_sub (a := b + d) hb
    (by simpa using hd)).comp_add_left b.im
  refine h.congr (Eventually.of_forall fun y ↦ ?_)
  have hb' : (b.re : ℂ) + ↑(b.im + y) * I = b + y * I := by
    apply Complex.ext <;> simp
  have hd' : b + d - ((b.re : ℂ) + ↑(b.im + y) * I) = d - y * I := by
    rw [hb']
    ring
  dsimp
  rw [hd', hb']

/-- Shifted form of {name}`integral_cpow_neg_mul_Gamma_mul_Gamma_sub`: for
$`\operatorname{Re} b > 0`, $`\operatorname{Re} d > 0`, and $`u > 0`,
$`\int u^{-(b + i y)} \Gamma(b + i y) \Gamma(d - i y) \, dy = 2\pi \Gamma(b + d) (1 + u)^{-(b + d)}`.
-/
theorem integral_cpow_neg_mul_Gamma_add_mul_Gamma_sub {b d : ℂ} (hb : 0 < b.re) (hd : 0 < d.re)
    {u : ℝ} (hu : 0 < u) :
    ∫ y : ℝ, (u : ℂ) ^ (-(b + y * I)) * (Gamma (b + y * I) * Gamma (d - y * I)) =
      2 * π * (Gamma (b + d) * (1 + (u : ℂ)) ^ (-(b + d))) := by
  have hcongr (y : ℝ) :
      (u : ℂ) ^ (-(b + y * I)) * (Gamma (b + y * I) * Gamma (d - y * I)) =
        (u : ℂ) ^ (-((b.re : ℂ) + ↑(b.im + y) * I)) *
          (Gamma ((b.re : ℂ) + ↑(b.im + y) * I) *
            Gamma (b + d - ((b.re : ℂ) + ↑(b.im + y) * I))) := by
    have hb' : (b.re : ℂ) + ↑(b.im + y) * I = b + y * I := by
      apply Complex.ext <;> simp
    have hd' : b + d - ((b.re : ℂ) + ↑(b.im + y) * I) = d - y * I := by
      rw [hb']
      ring
    rw [hd', hb']
  simp_rw [hcongr]
  rw [integral_add_left_eq_self
    (fun t : ℝ ↦ (u : ℂ) ^ (-((b.re : ℂ) + t * I)) *
      (Gamma ((b.re : ℂ) + t * I) * Gamma (b + d - ((b.re : ℂ) + t * I)))) b.im]
  exact integral_cpow_neg_mul_Gamma_mul_Gamma_sub hb (by simp; linarith) hu

/-- The four-Gamma integrand of Barnes's first lemma is integrable on $`\mathbb{R}` whenever none of
$`\operatorname{Re} a`, $`\operatorname{Re} b`, $`\operatorname{Re} c`, $`\operatorname{Re} d` is a
nonpositive integer. -/
theorem integrable_Gamma_mul_Gamma_mul_Gamma_mul_Gamma {a b c d : ℂ}
    (ha : ∀ n : ℕ, a.re ≠ -n) (hb : ∀ n : ℕ, b.re ≠ -n) (hc : ∀ n : ℕ, c.re ≠ -n)
    (hd : ∀ n : ℕ, d.re ≠ -n) :
    Integrable fun y : ℝ ↦
      Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c - y * I) * Gamma (d - y * I) := by
  obtain ⟨Cb, hCb⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow hb 0
  obtain ⟨Cd, hCd⟩ := exists_norm_Gamma_le_mul_inv_one_add_sq_pow hd 0
  have h_ac := integrable_Gamma_add_mul_Gamma_sub ha hc
  have h_bd_cont : Continuous fun y : ℝ ↦ Gamma (b + y * I) * Gamma (d - y * I) :=
    (continuous_Gamma_add_mul_I hb).mul (continuous_Gamma_sub_mul_I hd)
  have h_bd_bdd : ∀ y : ℝ, ‖Gamma (b + y * I) * Gamma (d - y * I)‖ ≤ Cb * Cd := by
    intro y
    have hb_eq : b + y * I = (b.re : ℂ) + ↑(b.im + y) * I := by
      apply Complex.ext <;> simp
    have hd_eq : d - y * I = (d.re : ℂ) + ↑(d.im - y) * I := by
      apply Complex.ext <;> simp [sub_eq_add_neg]
    have hb0 : ‖Gamma (b + y * I)‖ ≤ Cb := by simpa [hb_eq] using hCb (b.im + y)
    have hd0 : ‖Gamma (d - y * I)‖ ≤ Cd := by simpa [hd_eq] using hCd (d.im - y)
    rw [norm_mul]
    exact mul_le_mul hb0 hd0 (norm_nonneg _) ((norm_nonneg _).trans hb0)
  refine (h_ac.mul_bdd h_bd_cont.aestronglyMeasurable (Eventually.of_forall h_bd_bdd)).congr
    (Eventually.of_forall fun y ↦ by ring)

/-- Joint integrability on $`(0, \infty) \times \mathbb{R}` of the Fubini kernel used to prove
Barnes's first lemma. -/
private theorem integrable_barnesKernel {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) :
    Integrable
      (fun p : ℝ × ℝ ↦ ((p.1 : ℂ) ^ (c - p.2 * I - 1) * (1 + (p.1 : ℂ)) ^ (-(a + c))) *
        (Gamma (b + p.2 * I) * Gamma (d - p.2 * I)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hf₁ : Integrable
      (fun u : ℝ ↦ ‖(u : ℂ) ^ (c - 1) * (1 + (u : ℂ)) ^ (-(a + c))‖)
      (volume.restrict (Ioi (0 : ℝ))) := by
    exact (integrableOn_cpow_mul_one_add_cpow_neg (s := c) (a := a + c) hc
      (by simp; linarith)).norm
  have hf₂ : Integrable (fun y : ℝ ↦ ‖Gamma (b + y * I) * Gamma (d - y * I)‖) :=
    (integrable_Gamma_add_mul_Gamma_sub
      (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])
      (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])).norm
  refine (hf₁.mul_prod hf₂).mono' ?_ ?_
  · have hmeas_eq : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
        volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
      simpa [Measure.volume_eq_prod] using
        Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (Ioi 0) univ
    rw [hmeas_eq]
    refine ContinuousOn.aestronglyMeasurable (continuousOn_of_forall_continuousAt fun p hp ↦ ?_)
      (measurableSet_Ioi.prod MeasurableSet.univ)
    have hu : 0 < p.1 := hp.1
    have hc1 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (c - p.2 * I - 1)) p :=
      ContinuousAt.cpow (continuous_ofReal.continuousAt.comp continuousAt_fst) (by fun_prop)
        (ofReal_mem_slitPlane.mpr hu)
    have hc2 : ContinuousAt (fun p : ℝ × ℝ ↦ (1 + (p.1 : ℂ)) ^ (-(a + c))) p := by
      refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
      rw [← ofReal_one, ← ofReal_add]
      exact ofReal_mem_slitPlane.mpr (by linarith)
    have hc3 : ContinuousAt (fun p : ℝ × ℝ ↦ Gamma (b + p.2 * I)) p :=
      (continuous_Gamma_add_mul_I
        (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])).continuousAt.comp continuousAt_snd
    have hc4 : ContinuousAt (fun p : ℝ × ℝ ↦ Gamma (d - p.2 * I)) p :=
      (continuous_Gamma_sub_mul_I
        (fun n h ↦ by linarith [n.cast_nonneg' (α := ℝ)])).continuousAt.comp continuousAt_snd
    exact (hc1.mul hc2).mul (hc3.mul hc4)
  · filter_upwards [TauCeti.ae_of_ae_fst (ae_restrict_mem measurableSet_Ioi)] with p (hu : 0 < p.1)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hu,
      norm_cpow_eq_rpow_re_of_pos hu]
    have hre : (c - (p.2 : ℂ) * I - 1).re = (c - 1).re := by simp
    rw [hre]

/-- *Barnes's first lemma* ([DLMF 5.13.3](https://dlmf.nist.gov/5.13.E3)). For $`a, b, c, d` in the
open right half-plane,
$`\frac{1}{2\pi} \int \Gamma(a + i y) \Gamma(b + i y) \Gamma(c - i y) \Gamma(d - i y) \, dy = \Gamma(a + c) \Gamma(a + d) \Gamma(b + c) \Gamma(b + d) / \Gamma(a + b + c + d)`.
-/
theorem integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma {a b c d : ℂ} (ha : 0 < a.re)
    (hb : 0 < b.re) (hc : 0 < c.re) (hd : 0 < d.re) :
    (2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c - y * I) *
        Gamma (d - y * I) =
      Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) / Gamma (a + b + c + d) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℂ := fun u y ↦
    ((u : ℂ) ^ (c - y * I - 1) * (1 + (u : ℂ)) ^ (-(a + c))) *
      (Gamma (b + y * I) * Gamma (d - y * I))
  have hF : Integrable (Function.uncurry F) (μ.prod volume) := integrable_barnesKernel ha hb hc hd
  -- Integrating in `u` first yields `(Γ(a + c))⁻¹` times the four-Gamma integral.
  have h_u_first : ∫ y : ℝ, ∫ u, F u y ∂μ =
      (Gamma (a + c))⁻¹ * ∫ y : ℝ,
        Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c - y * I) * Gamma (d - y * I) := by
    have hinner (y : ℝ) : ∫ u, F u y ∂μ =
        (Gamma (a + c))⁻¹ *
          (Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c - y * I) * Gamma (d - y * I)) := by
      have hm := (hasMellin_one_add_cpow_neg (s := c - y * I) (a := a + c)
        (by simpa using hc) (by simp; linarith)).2
      have hsub : a + c - (c - (y : ℂ) * I) = a + y * I := by ring
      simp only [mellin, smul_eq_mul, hsub] at hm
      simp only [F, μ, integral_mul_const, hm]
      ring
    simp_rw [hinner, integral_const_mul]
  -- Integrating in `y` first evaluates to `2π Γ(b + d) Γ(b + c) Γ(a + d) / Γ(a + b + c + d)`.
  have h_y_first : ∫ u, (∫ y : ℝ, F u y) ∂μ =
      2 * π * Gamma (b + d) * (Gamma (b + c) * Gamma (a + d) / Gamma (a + b + c + d)) := by
    have hinner : ∀ᵐ u ∂μ, ∫ y : ℝ, F u y =
        2 * π * Gamma (b + d) *
          ((u : ℂ) ^ (b + c - 1) * (1 + (u : ℂ)) ^ (-(a + b + c + d))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hsplit (y : ℝ) : F u y =
          ((u : ℂ) ^ (b + c - 1) * (1 + (u : ℂ)) ^ (-(a + c))) *
            ((u : ℂ) ^ (-(b + y * I)) * (Gamma (b + y * I) * Gamma (d - y * I))) := by
        have hexp : c - (y : ℂ) * I - 1 = (b + c - 1) + (-(b + y * I)) := by ring
        simp only [F, hexp, cpow_add _ _ (ofReal_ne_zero.mpr hu.ne')]
        ring
      have h1pow : (1 + (u : ℂ)) ^ (-(a + c)) * (1 + (u : ℂ)) ^ (-(b + d)) =
          (1 + (u : ℂ)) ^ (-(a + b + c + d)) := by
        rw [← cpow_add _ _ (by exact_mod_cast (by positivity : (1 : ℝ) + u ≠ 0))]
        congr 1
        ring
      simp_rw [hsplit]
      rw [integral_const_mul, integral_cpow_neg_mul_Gamma_add_mul_Gamma_sub hb hd hu]
      calc ((u : ℂ) ^ (b + c - 1) * (1 + (u : ℂ)) ^ (-(a + c))) *
              (2 * π * (Gamma (b + d) * (1 + (u : ℂ)) ^ (-(b + d))))
          = 2 * π * Gamma (b + d) *
              ((u : ℂ) ^ (b + c - 1) * ((1 + (u : ℂ)) ^ (-(a + c)) *
                (1 + (u : ℂ)) ^ (-(b + d)))) := by ring
        _ = 2 * π * Gamma (b + d) *
              ((u : ℂ) ^ (b + c - 1) * (1 + (u : ℂ)) ^ (-(a + b + c + d))) := by rw [h1pow]
    rw [integral_congr_ae hinner, integral_const_mul]
    have hm := (hasMellin_one_add_cpow_neg (s := b + c) (a := a + b + c + d)
      (by simp; linarith) (by simp; linarith)).2
    have hsub : a + b + c + d - (b + c) = a + d := by ring
    simp only [mellin, smul_eq_mul, hsub] at hm
    exact congrArg (2 * π * Gamma (b + d) * ·) hm
  have hswap : ∫ u, (∫ y : ℝ, F u y) ∂μ = ∫ y : ℝ, ∫ u, F u y ∂μ := integral_integral_swap hF
  rw [h_y_first, h_u_first] at hswap
  have hΓac : Gamma (a + c) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2pi : (2 * π : ℂ) ≠ 0 := by norm_num [Real.pi_ne_zero]
  calc (2 * π : ℂ)⁻¹ * ∫ y : ℝ, Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c - y * I) *
          Gamma (d - y * I)
      = (2 * π : ℂ)⁻¹ * Gamma (a + c) * ((Gamma (a + c))⁻¹ *
          ∫ y : ℝ, Gamma (a + y * I) * Gamma (b + y * I) * Gamma (c - y * I) *
            Gamma (d - y * I)) := by
          rw [mul_assoc, mul_inv_cancel_left₀ hΓac]
    _ = (2 * π : ℂ)⁻¹ * Gamma (a + c) *
          (2 * π * Gamma (b + d) * (Gamma (b + c) * Gamma (a + d) / Gamma (a + b + c + d))) := by
          rw [← hswap]
    _ = Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
          Gamma (a + b + c + d) := by
          field_simp [h2pi]

/-- *Barnes's first lemma* on a general vertical line $`\operatorname{Re} s = \sigma` separating the
poles of $`\Gamma(a + s) \Gamma(b + s)` from those of $`\Gamma(c - s) \Gamma(d - s)`: for
$`\max(-\operatorname{Re} a, -\operatorname{Re} b) < \sigma < \min(\operatorname{Re} c, \operatorname{Re} d)`,
$`\frac{1}{2\pi} \int \Gamma(a + \sigma + i y) \Gamma(b + \sigma + i y) \Gamma(c - \sigma - i y) \Gamma(d - \sigma - i y) \, dy = \Gamma(a + c) \Gamma(a + d) \Gamma(b + c) \Gamma(b + d) / \Gamma(a + b + c + d)`.
-/
theorem integral_Gamma_add_mul_Gamma_add_mul_Gamma_sub_mul_Gamma_sub {a b c d : ℂ} {σ : ℝ}
    (ha : -a.re < σ) (hb : -b.re < σ) (hc : σ < c.re) (hd : σ < d.re) :
    (2 * π : ℂ)⁻¹ * ∫ y : ℝ,
        Gamma (a + (σ + y * I)) * Gamma (b + (σ + y * I)) *
          Gamma (c - (σ + y * I)) * Gamma (d - (σ + y * I)) =
      Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) / Gamma (a + b + c + d) := by
  have h := integral_Gamma_mul_Gamma_mul_Gamma_mul_Gamma
    (a := a + σ) (b := b + σ) (c := c - σ) (d := d - σ)
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
  have hcongr (y : ℝ) :
      Gamma (a + (σ + y * I)) * Gamma (b + (σ + y * I)) *
          Gamma (c - (σ + y * I)) * Gamma (d - (σ + y * I)) =
        Gamma (a + σ + y * I) * Gamma (b + σ + y * I) *
          Gamma (c - σ - y * I) * Gamma (d - σ - y * I) := by
    simp only [← add_assoc, sub_add_eq_sub_sub]
  have hsum : a + (σ : ℂ) + (b + σ) + (c - σ) + (d - σ) = a + b + c + d := by ring
  simp_rw [hcongr]
  simpa only [add_add_sub_cancel, hsum] using h

end Complex
