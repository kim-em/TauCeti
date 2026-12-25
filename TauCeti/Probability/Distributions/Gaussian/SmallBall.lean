/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.HasLaw
import scripts.DocRoles

set_option doc.verso true

/-!
# Small-ball bounds for real Gaussian laws

Because {forward_lean (ns := ProbabilityTheory.HasLaw)}`gaussianPDFReal μ v` never exceeds its value
$`(\sqrt{2 \cdot \pi \cdot v})^{-1}` at the mean, every nondegenerate real Gaussian law
{forward_lean (ns := ProbabilityTheory.HasLaw)}`gaussianReal μ v` ($`v \ne 0`) is dominated by
$`(\sqrt{2 \cdot \pi \cdot v})^{-1}` times Lebesgue measure. Specializing to intervals and
$`\mathcal{l}^{\infty}` boxes gives small-ball (anti-concentration) estimates for one-dimensional
real Gaussian laws and finite products of independent Gaussian coordinates. In the other direction,
since the density decreases with the distance to the mean, the mass of an interval
$`[x - \delta, x + \delta]` is at least its length times the density at its point farthest from the
mean; this is the local estimate behind lower bounds for Gaussian probabilities of small balls, as
in large deviations of Gaussian laws with vanishing variance.

At the degenerate boundary $`v = 0`,
{forward_lean (ns := ProbabilityTheory.HasLaw)}`gaussianReal μ 0` is $`\operatorname{dirac}(\mu)`,
which assigns mass $`1` to $`\{\mu\}` while
{forward_lean (ns := ProbabilityTheory.HasLaw)}`MeasureTheory.volume ({μ} : Set ℝ) = 0`; the
positive-variance hypothesis $`v \ne 0` is therefore sharp.

## Main statements

* {forward}`TauCeti.Probability.gaussianReal_apply_le` — Lebesgue domination
  $`\operatorname{gaussianReal}(\mu, v)(s) \le \operatorname{ofReal}((\sqrt{2 \cdot \pi \cdot v})^{-1}) \cdot \operatorname{volume}(s)`
  for $`v \ne 0`.
* {forward}`TauCeti.Probability.measureReal_gaussianReal_le` — real-valued counterpart for sets of
  finite Lebesgue measure.
* {forward}`TauCeti.Probability.gaussianReal_Icc_le`,
  {forward}`TauCeti.Probability.gaussianReal_closedBall_le`, and
  {forward}`TauCeti.Probability.gaussianReal_Icc_neg_le` — interval and symmetric small-ball bounds
  $`\operatorname{gaussianReal}(\mu, v)([x - r, x + r]) \le \operatorname{ofReal}(\sqrt{2 / (\pi \cdot v)} \cdot r)`.
* {forward}`TauCeti.Probability.ofReal_mul_le_gaussianReal_Icc` — the lower small-ball bound: the
  mass of $`[x - \delta, x + \delta]` is at least $`2\delta` times the density at distance
  $`|x - \mu| + \delta` from the mean.
* {forward}`TauCeti.Probability.pi_gaussianReal_forall_abs_sub_le_le` and
  {forward}`TauCeti.Probability.pi_gaussianReal_zero_one_forall_abs_le_le` — $`\mathcal{l}^{\infty}`
  box small-ball bounds for product Gaussian measures over a finite index type.
* {forward}`ProbabilityTheory.HasLaw.measure_abs_sub_le_le_of_gaussianReal`,
  {forward}`ProbabilityTheory.HasLaw.measure_forall_abs_sub_le_le_of_pi_gaussianReal`, and
  {forward}`ProbabilityTheory.HasLaw.measure_forall_abs_le_le_of_pi_gaussianReal_zero_one` —
  random-variable small-ball bounds under {name}`ProbabilityTheory.HasLaw`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- At nonzero variance, {lean}`gaussianReal μ v` is dominated by
$`(\sqrt{2 \cdot \pi \cdot v})^{-1}` times Lebesgue measure on every subset of $`\mathbb{R}`
(measurable or not). The hypothesis $`v \ne 0` is required because
{lean}`gaussianReal μ 0 = Measure.dirac μ` gives mass $`1` to the Lebesgue-null singleton
$`\{\mu\}`. -/
theorem gaussianReal_apply_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    gaussianReal μ v s ≤ ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume s := by
  rw [gaussianReal_apply μ hv s]
  calc
    ∫⁻ x in s, gaussianPDF μ v x
      ≤ ∫⁻ _ in s, ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ :=
        lintegral_mono fun x ↦ gaussianPDF_le μ v x
    _ = ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume s := by
        rw [lintegral_const, Measure.restrict_apply_univ]

/-- Real-valued Lebesgue domination for {lean}`gaussianReal μ v` on sets of finite Lebesgue measure.
Finiteness {lean}`volume s ≠ ∞` is required because {lean}`(volume : Measure ℝ).real Set.univ = 0`
while {lean}`(gaussianReal μ v).real Set.univ = 1`. -/
theorem measureReal_gaussianReal_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs : volume s ≠ ∞) :
    (gaussianReal μ v).real s ≤ (√(2 * π * (v : ℝ)))⁻¹ * volume.real s := by
  have htop : ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs
  have h := ENNReal.toReal_mono htop (gaussianReal_apply_le μ hv s)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h

/-- Small-ball bound for {lean}`gaussianReal μ v` on any closed interval $`[a, b]` (when $`b < a`,
both sides vanish). -/
theorem gaussianReal_Icc_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a b : ℝ) :
    gaussianReal μ v (Icc a b) ≤ ENNReal.ofReal ((b - a) / √(2 * π * (v : ℝ))) := by
  calc
    gaussianReal μ v (Icc a b)
      ≤ ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹ * volume (Icc a b) :=
        gaussianReal_apply_le μ hv (Icc a b)
    _ = ENNReal.ofReal ((b - a) / √(2 * π * (v : ℝ))) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]

/-- Small-ball bound for {lean}`gaussianReal μ v` ($`v \ne 0`) on any closed ball $`[x - r, x + r]`:
the mass is at most {lean}`√(2 / (π * v)) * r` (and $`0` when $`r \le 0`), uniformly in the center
{lean}`x` and mean {lean}`μ`. -/
theorem gaussianReal_closedBall_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x r : ℝ) :
    gaussianReal μ v (Metric.closedBall x r) ≤ ENNReal.ofReal (√(2 / (π * (v : ℝ))) * r) := by
  have : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hconst : (2 : ℝ) * r / √(2 * π * (v : ℝ)) = √(2 / (π * (v : ℝ))) * r := by
    have hsqrt : √(2 / (π * (v : ℝ))) = 2 / √(2 * π * (v : ℝ)) := by
      have harg : (2 : ℝ) / (π * (v : ℝ)) = (2 : ℝ) ^ 2 / (2 * π * (v : ℝ)) := by
        field_simp
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
    rw [hsqrt, div_mul_eq_mul_div]
  rw [Real.closedBall_eq_Icc]
  refine (gaussianReal_Icc_le μ hv (x - r) (x + r)).trans_eq ?_
  rw [← hconst]
  congr 1
  ring

/-- Symmetric small-ball bound for {lean}`gaussianReal μ v` ($`v \ne 0`) on $`[-r, r]`. -/
theorem gaussianReal_Icc_neg_le (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    gaussianReal μ v (Icc (-r) r) ≤ ENNReal.ofReal (√(2 / (π * (v : ℝ))) * r) := by
  simpa [Real.closedBall_eq_Icc] using gaussianReal_closedBall_le μ hv 0 r

/-- Symmetric small-ball bound for the standard Gaussian law {lean}`gaussianReal 0 1` on $`[-r, r]`.
-/
theorem gaussianReal_zero_one_Icc_neg_le (r : ℝ) :
    gaussianReal 0 1 (Icc (-r) r) ≤ ENNReal.ofReal (√(2 / π) * r) := by
  simpa using gaussianReal_Icc_neg_le 0 one_ne_zero r

/-- Lower small-ball bound: the mass of {lean}`gaussianReal μ v` on $`[x - \delta, x + \delta]` is
at least the length $`2\delta` of the interval times the Gaussian density at distance
$`|x - \mu| + \delta` from the mean, written with the centred density {lean}`gaussianPDFReal 0 v`.
-/
theorem ofReal_mul_le_gaussianReal_Icc (μ x : ℝ) (v : ℝ≥0) (δ : ℝ) :
    ENNReal.ofReal (gaussianPDFReal 0 v (|x - μ| + δ) * (2 * δ)) ≤
      gaussianReal μ v (Icc (x - δ) (x + δ)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hvol : volume (Icc (x - δ) (x + δ)) = ENNReal.ofReal (2 * δ) := by
    simpa only [Real.closedBall_eq_Icc] using Real.volume_closedBall x δ
  rw [gaussianReal_of_var_ne_zero μ hv, withDensity_apply _ measurableSet_Icc,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← hvol, ← setLIntegral_const]
  refine setLIntegral_mono (measurable_gaussianPDF μ v) fun y hy => ?_
  rw [← Real.closedBall_eq_Icc] at hy
  have hy' : |y - μ| ≤ |x - μ| + δ := by
    calc |y - μ| ≤ |y - x| + |x - μ| := abs_sub_le y x μ
      _ ≤ δ + |x - μ| := by
        gcongr
        exact Real.dist_eq y x ▸ Metric.mem_closedBall.1 hy
      _ = |x - μ| + δ := add_comm _ _
  -- Centre the density; by evenness it depends only on `|y - μ|`, where it is decreasing.
  have hpdf : gaussianPDFReal μ v y = gaussianPDFReal 0 v |y - μ| := by
    rw [← zero_add μ, ← gaussianPDFReal_sub, zero_add]
    rcases abs_choice (y - μ) with h | h
    · rw [h]
    · rw [h, gaussianPDFReal_zero_neg]
  simp only [gaussianPDF_def, hpdf]
  exact ENNReal.ofReal_le_ofReal
    (antitoneOn_gaussianPDFReal 0 v (abs_nonneg _) ((abs_nonneg _).trans hy') hy')

/-- Small-ball bound for an $`\mathcal{l}^{\infty}` box under a finite product of nondegenerate real
Gaussian laws. -/
theorem pi_gaussianReal_forall_abs_sub_le_le {ι : Type*} [Fintype ι] (μ : ι → ℝ)
    {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) (x r : ι → ℝ) :
    (Measure.pi fun i ↦ gaussianReal (μ i) (v i)) {y | ∀ i, |y i - x i| ≤ r i} ≤
      ∏ i, ENNReal.ofReal (√(2 / (π * (v i : ℝ))) * r i) := by
  have hset : {y : ι → ℝ | ∀ i, |y i - x i| ≤ r i} =
      Set.univ.pi fun i ↦ Metric.closedBall (x i) (r i) := by
    ext y
    simp [Metric.mem_closedBall, Real.dist_eq]
  rw [hset, Measure.pi_pi]
  exact Finset.prod_le_prod fun i _ ↦ gaussianReal_closedBall_le (μ i) (hv i) (x i) (r i)

/-- Cube small-ball bound for a finite product of standard Gaussian laws {lean}`gaussianReal 0 1`:
the $`\mathcal{l}^{\infty}` ball of radius {lean}`r` has measure at most
$`(\sqrt{2 / \pi} \cdot r)^{|\iota|}`. -/
theorem pi_gaussianReal_zero_one_forall_abs_le_le (ι : Type*) [Fintype ι] (r : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1) {y | ∀ i, |y i| ≤ r} ≤
      ENNReal.ofReal (√(2 / π) * r) ^ Fintype.card ι := by
  simpa using pi_gaussianReal_forall_abs_sub_le_le (ι := ι) (fun _ ↦ 0) (fun _ ↦ one_ne_zero)
    (fun _ ↦ 0) (fun _ ↦ r)

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Small-ball bound for a real random variable with law {lean}`gaussianReal μ v` ($`v \ne 0`),
uniformly in the center {lean}`x`. -/
theorem measure_abs_sub_le_le_of_gaussianReal {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (hv : v ≠ 0) (x r : ℝ) :
    P {ω | |X ω - x| ≤ r} ≤ ENNReal.ofReal (√(2 / (π * (v : ℝ))) * r) := by
  have hset : {y : ℝ | |y - x| ≤ r} = Metric.closedBall x r := by
    ext y
    simp [Metric.mem_closedBall, Real.dist_eq]
  have hmeas : MeasurableSet {y : ℝ | |y - x| ≤ r} := by
    rw [hset]
    exact Metric.isClosed_closedBall.measurableSet
  rw [hX.measure_eq hmeas, hset]
  exact gaussianReal_closedBall_le μ hv x r

/-- Box small-ball bound for a random vector whose coordinates have independent nondegenerate real
Gaussian laws $`\operatorname{gaussianReal}(\mu(i), v(i))`. -/
theorem measure_forall_abs_sub_le_le_of_pi_gaussianReal {ι : Type*} [Fintype ι]
    {X : Ω → ι → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hX : HasLaw X (Measure.pi fun i ↦ gaussianReal (μ i) (v i)) P)
    (hv : ∀ i, v i ≠ 0) (x r : ι → ℝ) :
    P {ω | ∀ i, |X ω i - x i| ≤ r i} ≤
      ∏ i, ENNReal.ofReal (√(2 / (π * (v i : ℝ))) * r i) := by
  have hmeas : MeasurableSet {y : ι → ℝ | ∀ i, |y i - x i| ≤ r i} :=
    MeasurableSet.univ_pi' (t := fun i ↦ {z : ℝ | |z - x i| ≤ r i}) fun i ↦
      measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
  rw [hX.measure_eq hmeas]
  exact pi_gaussianReal_forall_abs_sub_le_le μ hv x r

/-- Cube small-ball bound for a random vector whose coordinates are independent standard Gaussians:
$`P(\forall i, |X(\omega, i)| \le r) \le (\sqrt{2 / \pi} \cdot r)^{|\iota|}`. -/
theorem measure_forall_abs_le_le_of_pi_gaussianReal_zero_one {ι : Type*} [Fintype ι]
    {X : Ω → ι → ℝ} (hX : HasLaw X (Measure.pi fun _ : ι ↦ gaussianReal 0 1) P) (r : ℝ) :
    P {ω | ∀ i, |X ω i| ≤ r} ≤ ENNReal.ofReal (√(2 / π) * r) ^ Fintype.card ι := by
  simpa using hX.measure_forall_abs_sub_le_le_of_pi_gaussianReal (fun _ ↦ one_ne_zero)
    (fun _ ↦ 0) (fun _ ↦ r)

end ProbabilityTheory.HasLaw
