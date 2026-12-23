/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Measure.Haar.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import scripts.DocRoles

set_option doc.verso true

/-!
# Decay estimates for harmonic functions on concentric balls

Let $`E` be a finite-dimensional real inner product space of dimension $`n`, with an additive Haar
measure $`\mu`, and let $`u : E \to F` be harmonic on the ball $`B_R = \operatorname{ball}(x_0, R)`.
This file proves the two decay estimates on concentric balls $`B_{\rho} \subseteq B_R` that a
harmonic function satisfies:

$`\int_{B_{\rho}} \|u\|^2 \le 2^n (\rho / R)^n \int_{B_R} \|u\|^2`,

$`\int_{B_{\rho}} \|u - u_{\rho}\|^2 \le 2^{3n + 8} (n + 1)^2 (\rho / R)^{n + 2} \int_{B_R} \|u - c\|^2`

for every $`0 \le \rho \le R` and every constant $`c`, where $`u_{\rho}` is the average of $`u` over
$`B_{\rho}`. The constants depend only on the dimension. The first estimate says that the $`L^2`
mass of $`u` on small balls decays like the volume, as it would for a bounded function; the second
says that the $`L^2` mean oscillation decays two orders faster, as it would for a Lipschitz
function.

These are the decay estimates of the frozen problem in the Campanato approach to elliptic
regularity, when the frozen operator is the Laplacian. There a solution of a perturbed equation,
such as Poisson's equation or an equation with variable coefficients, is compared on each ball with
the harmonic function having the same boundary values. The decay exponents $`n` and $`n + 2` feed
the iteration lemma
{name (scope := "TauCeti.Analysis.SpecificLimits.DecayIteration")}`TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add`,
whose output is a growth bound that Campanato's characterization of Hölder continuity
({name (scope := "TauCeti.MeasureTheory.Function.Campanato")}`TauCeti.MeasureTheory.exists_holderWith_ae_eq_iff_forall_setAverage_norm_sub_le`)
turns into a Hölder estimate. The function $`u` is only assumed square integrable on the open ball
$`B_R`, as for a harmonic function with prescribed $`H^1` boundary values.

## The argument

Everything rests on the mean-value property on balls
({name}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_eq`). Combined with the Cauchy–Schwarz
inequality it gives the pointwise bound $`\mu(B(y, s)) \|u(y)\|^2 \le \int_{B(y, s)} \|u\|^2`, so
$`\|u\|^2` is bounded on $`B_{R/2}` by $`2^n / \mu(B_R)` times $`\int_{B_R} \|u\|^2`; integrating
this bound over $`B_{\rho}` gives the first estimate.

For the second, comparing the mean values of $`u` over two balls $`B(y, s)` and $`B(z, s)` of the
same radius leaves only the integrals of $`u` over the two differences, each contained in a
spherical shell of width $`\|y - z\|` (the comparison behind Nelson's proof of Liouville's theorem).
If $`\|u\| \le M` on both balls this gives the Lipschitz bound
$`\|u y - u z\| \le 2^n n M \|y - z\| / s` for $`\|y - z\| \le s`, the difference form of the
interior gradient estimate. Letting $`s \to \infty` gives Liouville's theorem; values in an
incomplete normed space are first embedded isometrically in its completion. Applied to $`u - c`,
with $`M` from the pointwise bound, the Lipschitz bound controls the oscillation of $`u` on
$`B_{\rho}` by $`(\rho / R)` times the $`L^2` norm of $`u - c` on $`B_R`, for $`\rho \le R / 8`. For
larger $`\rho` the estimate follows from replacing the average $`u_{\rho}` by $`c`
({name}`TauCeti.setIntegral_norm_sub_setAverage_sq_le`).

The same Lipschitz bound, with the pointwise bound taken from the $`L^1` form of the mean-value
property ({name}`InnerProductSpace.HarmonicOnNhd.norm_le_inv_measureReal_mul_integral_norm`), bounds
the oscillation pointwise: for $`8 \rho \le R`, every value of $`u` on $`B_{\rho}` lies within
$`2^{2n + 3} n (\rho / R) \mathop{⨍}_{B_R} \|u - c\|` of $`u_{\rho}`. Since the right-hand side only
involves the $`L^1` mean, which Jensen's inequality bounds by every $`L^{\gamma}` mean with
$`\gamma \ge 1`, the mean oscillation in $`L^{\gamma}` decays one order faster than the volume:

$`\mathop{⨍}_{B_{\rho}} \|u - u_{\rho}\|^{\gamma} \le (2^{3n + 4} (n + 1) (\rho / R))^{\gamma} \mathop{⨍}_{B_R} \|u - c\|^{\gamma}`

for $`\|u - c\|^{\gamma}` integrable on $`B_R`. This is the decay needed when only $`L^{\gamma}`
integrability with $`\gamma < 2` is available. Its case $`\gamma = 1`, multiplied by the volumes of
the balls, is the decay of the $`L^1` mean oscillation:

$`\int_{B_{\rho}} \|u - u_{\rho}\| \le 2^{3n + 4} (n + 1) (\rho / R)^{n + 1} \int_{B_R} \|u - c\|`

for $`u` integrable on $`B_R`.

## Linear changes of variables

The estimates survive a linear change of variables, with constants depending on its condition
number. If $`e`, from $`E'` to $`E` over $`\mathbb{R}`, is a continuous linear equivalence with
$`\|e^{-1} x\| \le a \|x\|` and $`\|e y\| \le b \|y\|`, and $`u \circ e` is harmonic on
$`e^{-1}(B_R)`, then $`u` satisfies the three integral estimates with the factors $`(a b)^n`,
$`4 (a b)^{n + 2}` and $`(a b)^{n + 1}` inserted, and the $`L^{\gamma}` estimate with
$`(a b)^{n + 1}` inside the power. The ball $`B_{\rho}` is pulled back into a ball of radius
$`a \rho` and a ball of radius $`R / b` is pushed into $`B_R`, and the harmonic estimates are
applied for the Haar measure $`\mu` pushed forward by $`e^{-1}`, for which $`e` carries one integral
to the other without a Jacobian factor. A second-order operator with constant elliptic coefficients
becomes the Laplacian after such a change of variables, so this is the decay estimate for its
solutions.

The same Lipschitz bound gives the decay of the $`L^{\gamma}` mean oscillation for every
$`\gamma \ge 1`, in averaged form:

$`\mathop{⨍}_{B_{\rho}} \|u - u_{\rho}\|^{\gamma} \le (2^{3n + 4} (n + 1) (a b)^{n + 1} \rho / R)^{\gamma} \mathop{⨍}_{B_R} \|u - c\|^{\gamma}`.

For $`8 a b \rho \le R` any two values of $`u` on $`B_{\rho}` differ by at most
$`2^{2n + 3} n (a b)^{n + 1} (\rho / R) \mathop{⨍}_{B_R} \|u - c\|`, so every value of $`u` on
$`B_{\rho}` lies within that bound of $`u_{\rho}`, and Jensen's inequality bounds that average by
$`(\mathop{⨍}_{B_R} \|u - c\|^{\gamma})^{1/\gamma}`; for larger $`\rho` the average $`u_{\rho}` is
replaced by $`c` ({name}`TauCeti.setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul`). At
$`\gamma = 1`, multiplied by the volumes of the balls, this is the $`L^1` estimate after the change
of variables.

## Main declarations

* {forward}`InnerProductSpace.HarmonicOnNhd.measureReal_ball_mul_norm_sq_le_setIntegral`: the
  pointwise bound $`\mu(B(y, s)) \|u(y)\|^2 \le \int_{B(y, s)} \|u\|^2`.
* {forward}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sq_le`: decay of the $`L^2` mass
  with exponent $`n`.
* {forward}`InnerProductSpace.HarmonicOnNhd.norm_sub_le_of_norm_le`: the Lipschitz bound for a
  bounded harmonic function.
* {forward}`InnerProductSpace.HarmonicOnNhd.lipschitzOnWith_ball_of_norm_le`: a harmonic function
  bounded by $`M` on $`\operatorname{ball}(x, 2 \cdot r)` is Lipschitz on
  $`\operatorname{ball}(x, r)` with constant $`2^n n M / r`.
* {forward}`InnerProductSpace.HarmonicOnNhd.holderOnWith_ball_of_norm_le`: in the same situation,
  $`u` is $`\alpha`-Hölder on $`\operatorname{ball}(x, r)` with constant $`2^{n+1} n M r^{-\alpha}`
  for every $`\alpha \le 1`.
* {forward}`InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le` and
  {forward}`InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le_of_mem_ball`: the interior
  gradient estimate $`\|Du(y)\| \le 2^n n M / \rho`, at the centre of
  $`\operatorname{ball}(y, 2 \rho)` and at the points of $`\operatorname{ball}(x, R - 2 \rho)` for
  $`u` bounded by $`M` on $`\operatorname{ball}(x, R)`.
* {forward}`InnerProductSpace.HarmonicOnNhd.apply_eq_apply_of_bounded` and
  {forward}`InnerProductSpace.HarmonicOnNhd.exists_const_forall_eq_of_bounded`: *Liouville's
  theorem* in every dimension, a bounded harmonic function on $`E` with values in any real normed
  space is constant. Mathlib proves the planar case $`E = \mathbb{C}`
  ({name (scope := "Mathlib.Analysis.Complex.Harmonic.Liouville")}`InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant`).
* {forward}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_sq_le`: decay of
  the $`L^2` mean oscillation with exponent $`n + 2`.
* {forward}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_le`: decay of the
  $`L^1` mean oscillation with exponent $`n + 1`.
* {forward}`InnerProductSpace.HarmonicOnNhd.norm_sub_setAverage_le_mul_setAverage`: the pointwise
  oscillation bound by the $`L^1` mean.
* {forward}`InnerProductSpace.HarmonicOnNhd.setAverage_ball_norm_sub_setAverage_rpow_le`: decay of
  the $`L^{\gamma}` mean oscillation, for every $`\gamma \ge 1`.
* {forward}`TauCeti.setIntegral_ball_norm_sq_le_of_harmonicOnNhd_comp`,
  {forward}`TauCeti.setIntegral_ball_norm_sub_setAverage_sq_le_of_harmonicOnNhd_comp` and
  {forward}`TauCeti.setIntegral_ball_norm_sub_setAverage_le_of_harmonicOnNhd_comp`: the three
  estimates for $`u` when $`u \circ e` is harmonic, $`e` a continuous linear equivalence.
* {forward}`TauCeti.norm_sub_le_of_harmonicOnNhd_comp` and
  {forward}`TauCeti.setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp`: the
  pointwise oscillation bound and the decay of the $`L^{\gamma}` mean oscillation, $`\gamma \ge 1`,
  for $`u` when $`u \circ e` is harmonic.
* {forward}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_sq_le_add`:
  the comparison step of the Campanato approach. A square-integrable $`f` close in $`L^2(B_R)` to a
  harmonic function inherits its decay, up to the distance $`\int_{B_R} \|f - u\|^2`.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Chapter 5 (decay estimates for constant coefficients and the
  Campanato approach to Schauder estimates).
* M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic
  Systems*, Chapter III.
* E. Nelson, _A proof of Liouville's theorem_, Proc. Amer. Math. Soc. 12 (1961), 995.
* L. C. Evans, _Partial Differential Equations_, Section 2.2.3, Theorem 7 (estimates on
  derivatives) and Theorem 8 (Liouville's theorem).
-/

public section

open InnerProductSpace MeasureTheory Metric Module Set
open scoped NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : E → F}

/-- *The pointwise $`L^2` bound for harmonic functions.* If {lean}`u` is harmonic on a neighbourhood
of the closed ball {lean}`closedBall y s`, then the measure of the ball {lean}`ball y s` times
$`\|u(y)\|^2` is at most the integral of $`\|u\|^2` over that ball. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.measureReal_ball_mul_norm_sq_le_setIntegral
    {y : E} {s : ℝ} (hu : HarmonicOnNhd u (closedBall y s)) :
    μ.real (ball y s) * ‖u y‖ ^ 2 ≤ ∫ x in ball y s, ‖u x‖ ^ 2 ∂μ := by
  have hc : ContinuousOn u (closedBall y s) := hu.continuousOn
  have hint2 : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (ball y s) μ :=
    ((hc.norm.pow 2).integrableOn_compact (isCompact_closedBall y s)).mono_set
      ball_subset_closedBall
  have hB : 0 ≤ μ.real (ball y s) := measureReal_nonneg
  -- By the mean-value property, `μ(B) ‖u y‖ = ‖∫_B u‖ ≤ ∫_B ‖u‖`.
  have h1 : μ.real (ball y s) * ‖u y‖ ≤ ∫ x in ball y s, ‖u x‖ ∂μ := by
    calc μ.real (ball y s) * ‖u y‖ = ‖∫ x in ball y s, u x ∂μ‖ := by
          rw [hu.setIntegral_ball_eq, norm_smul, Real.norm_of_nonneg hB]
      _ ≤ _ := norm_integral_le_integral_norm _
  have h2 : μ.real (ball y s) * (μ.real (ball y s) * ‖u y‖ ^ 2) ≤
      μ.real (ball y s) * ∫ x in ball y s, ‖u x‖ ^ 2 ∂μ := by
    calc μ.real (ball y s) * (μ.real (ball y s) * ‖u y‖ ^ 2)
        = (μ.real (ball y s) * ‖u y‖) ^ 2 := by ring
      _ ≤ (∫ x in ball y s, ‖u x‖ ∂μ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ ≤ _ := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq _ _
          measure_ball_lt_top.ne hint2
  rcases hB.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity
  · exact le_of_mul_le_mul_left h2 hpos

/-- If {lean}`u` is harmonic on the ball {lean}`ball x₀ R` and $`\|u\|^2` is integrable there, then
$`\|u\|^2` is bounded on the half ball {lean}`ball x₀ (R / 2)` by
$`2^n / \mu(\operatorname{ball}(0, 1)) R^{-n}` times its integral over {lean}`ball x₀ R`. -/
private lemma norm_sq_le_of_mem_ball_half {x₀ x : E} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball x₀ R)) (hint : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (ball x₀ R) μ)
    (hx : x ∈ ball x₀ (R / 2)) :
    ‖u x‖ ^ 2 ≤ 2 ^ finrank ℝ E * (∫ x in ball x₀ R, ‖u x‖ ^ 2 ∂μ) /
      (R ^ finrank ℝ E * μ.real (ball (0 : E) 1)) := by
  have hω : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  have hsub : closedBall x (R / 2) ⊆ ball x₀ R := by
    intro z hz
    rw [mem_ball] at hx ⊢
    rw [mem_closedBall] at hz
    linarith [dist_triangle z x x₀]
  have h := (hu.mono hsub).measureReal_ball_mul_norm_sq_le_setIntegral (μ := μ)
  have hmono : ∫ z in ball x (R / 2), ‖u z‖ ^ 2 ∂μ ≤ ∫ z in ball x₀ R, ‖u z‖ ^ 2 ∂μ :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity)
      (ball_subset_closedBall.trans hsub).eventuallySubset
  rw [μ.addHaar_real_ball_of_pos x (half_pos hR), div_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc ‖u x‖ ^ 2 * (R ^ finrank ℝ E * μ.real (ball (0 : E) 1))
      = 2 ^ finrank ℝ E *
          (R ^ finrank ℝ E / 2 ^ finrank ℝ E * μ.real (ball (0 : E) 1) * ‖u x‖ ^ 2) := by
        field_simp
    _ ≤ _ := by gcongr; exact h.trans hmono

/-- *Decay of the $`L^2` mass of a harmonic function.* If {lean}`u` is harmonic on the ball
{lean}`ball x₀ R` and $`\|u\|^2` is integrable there, then for every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u\|^2 \le 2^n (\rho / R)^n \int_{\operatorname{ball}(x_0, R)} \|u\|^2`,

where $`n` is the dimension of {lean}`E`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sq_le {x₀ : E} {ρ R : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hint : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (ball x₀ R) μ)
    (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x‖ ^ 2 ∂μ ≤
      2 ^ finrank ℝ E * (ρ / R) ^ finrank ℝ E * ∫ x in ball x₀ R, ‖u x‖ ^ 2 ∂μ := by
  set I := ∫ x in ball x₀ R, ‖u x‖ ^ 2 ∂μ
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [ball_zero, Measure.restrict_empty, integral_zero_measure]
    positivity
  have hR : 0 < R := hρ.trans_le hρR
  have hω : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  rcases le_or_gt (2 * ρ) R with h2 | h2
  · -- On `ball x₀ ρ ⊆ ball x₀ (R / 2)`, `‖u‖²` is bounded by the pointwise estimate.
    calc ∫ x in ball x₀ ρ, ‖u x‖ ^ 2 ∂μ
        ≤ ∫ _ in ball x₀ ρ,
            2 ^ finrank ℝ E * I / (R ^ finrank ℝ E * μ.real (ball (0 : E) 1)) ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
            (integrableOn_const measure_ball_lt_top.ne) ?_
          refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
          exact norm_sq_le_of_mem_ball_half hR hu hint
            (ball_subset_ball (by linarith) hx)
      _ = 2 ^ finrank ℝ E * (ρ / R) ^ finrank ℝ E * I := by
          rw [setIntegral_const, smul_eq_mul, μ.addHaar_real_ball_of_pos x₀ hρ, div_pow]
          field_simp
  · -- For `ρ > R / 2` the factor `2ⁿ (ρ / R)ⁿ` is at least one.
    have hle : (1 : ℝ) ≤ 2 ^ finrank ℝ E * (ρ / R) ^ finrank ℝ E := by
      rw [← mul_pow]
      exact one_le_pow₀ (by rw [← mul_div_assoc, le_div_iff₀ hR]; linarith)
    calc ∫ x in ball x₀ ρ, ‖u x‖ ^ 2 ∂μ ≤ I :=
          setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity)
            (ball_subset_ball hρR).eventuallySubset
      _ ≤ 2 ^ finrank ℝ E * (ρ / R) ^ finrank ℝ E * I := le_mul_of_one_le_left hI hle

/-- Comparing the mean values of {lean}`u` over two balls of the same radius {lean}`s`: if
$`\|u\| \le M` on both, then
$`\mu(\operatorname{ball}(0, s)) \|u(y) - u(z)\| \le 2 M ((s + \operatorname{dist}(y, z))^n - s^n) \mu(\operatorname{ball}(0, 1))`.
-/
private lemma mul_norm_sub_le_of_norm_le (μ : Measure E) [μ.IsAddHaarMeasure] {y z : E}
    {s M : ℝ} (hy : HarmonicOnNhd u (closedBall y s)) (hz : HarmonicOnNhd u (closedBall z s))
    (hM : ∀ x ∈ ball y s ∪ ball z s, ‖u x‖ ≤ M) (hs : 0 < s) :
    s ^ finrank ℝ E * μ.real (ball (0 : E) 1) * ‖u y - u z‖ ≤
      2 * M * (((s + dist y z) ^ finrank ℝ E - s ^ finrank ℝ E) * μ.real (ball (0 : E) 1)) := by
  set n := finrank ℝ E
  set ω := μ.real (ball (0 : E) 1)
  have hiy : IntegrableOn u (ball y s) μ := hy.continuousOn.integrableOn_ball
  have hiz : IntegrableOn u (ball z s) μ := hz.continuousOn.integrableOn_ball
  -- By the mean-value property, `sⁿ ω (u y - u z)` is the difference of the integrals of `u` over
  -- `ball y s` and `ball z s`, in which the integrals over their intersection cancel.
  have hdiff : (s ^ n * ω) • (u y - u z) =
      (∫ x in ball y s \ ball z s, u x ∂μ) - ∫ x in ball z s \ ball y s, u x ∂μ := by
    have hmy := hy.setIntegral_ball_eq (μ := μ)
    have hmz := hz.setIntegral_ball_eq (μ := μ)
    rw [μ.addHaar_real_ball_of_pos y hs] at hmy
    rw [μ.addHaar_real_ball_of_pos z hs] at hmz
    have hy' := integral_inter_add_sdiff (measurableSet_ball (x := z) (ε := s)) hiy
    have hz' := integral_inter_add_sdiff (measurableSet_ball (x := y) (ε := s)) hiz
    rw [inter_comm] at hz'
    rw [smul_sub, ← hmy, ← hmz, ← hy', ← hz']
    abel
  -- Each difference of balls has measure at most `((s + dist y z)ⁿ - sⁿ) ω`.
  have hshell : ∀ a b : E, (∀ x ∈ ball a s, ‖u x‖ ≤ M) →
      ‖∫ x in ball a s \ ball b s, u x ∂μ‖ ≤ M * (((s + dist a b) ^ n - s ^ n) * ω) := by
    intro a b hMa
    refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top_of_subset sdiff_subset
      measure_ball_lt_top.ne) fun x hx ↦ hMa x hx.1).trans ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMa a (mem_ball_self hs))
    gcongr
    exact μ.addHaar_real_ball_sdiff_ball_le a b hs
  calc s ^ n * ω * ‖u y - u z‖ = ‖(s ^ n * ω) • (u y - u z)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖∫ x in ball y s \ ball z s, u x ∂μ‖ + ‖∫ x in ball z s \ ball y s, u x ∂μ‖ := by
        rw [hdiff]; exact norm_sub_le _ _
    _ ≤ M * (((s + dist y z) ^ n - s ^ n) * ω) + M * (((s + dist y z) ^ n - s ^ n) * ω) := by
        refine add_le_add (hshell y z fun x hx ↦ hM x (Or.inl hx)) ?_
        rw [dist_comm y z]
        exact hshell z y fun x hx ↦ hM x (Or.inr hx)
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- *The Lipschitz bound for bounded harmonic functions.* Let {lean}`u` be harmonic on
neighbourhoods of the closed balls {lean}`closedBall y s` and {lean}`closedBall z s`, with $`0 < s`,
and let $`\|u\| \le M` on the open balls {lean}`ball y s` and {lean}`ball z s`. Then

$`\|u y - u z\| \le 2^n n M \operatorname{dist} y z / s`,

where $`n` is the dimension of {lean}`E`. This is the difference form of the interior gradient
estimate $`|\nabla u| \le C M / s` for harmonic functions. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.norm_sub_le_of_norm_le {y z : E} {s M : ℝ}
    (hy : HarmonicOnNhd u (closedBall y s)) (hz : HarmonicOnNhd u (closedBall z s))
    (hM : ∀ x ∈ ball y s ∪ ball z s, ‖u x‖ ≤ M) (hs : 0 < s) :
    ‖u y - u z‖ ≤ 2 ^ finrank ℝ E * finrank ℝ E * M * dist y z / s := by
  by_cases hyz : dist y z ≤ s
  swap
  · -- Far apart, the trivial bound `2 M` is already below the right-hand side.
    have hMy := hM y (Or.inl (mem_ball_self hs))
    have hMz := hM z (Or.inr (mem_ball_self hs))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hMy
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with hn | hn
    · have : Subsingleton E := finrank_zero_iff.mp hn
      simp [Subsingleton.elim y z]
    · rw [le_div_iff₀ hs]
      have h2 : (2 : ℝ) ≤ 2 ^ finrank ℝ E * finrank ℝ E := by
        calc (2 : ℝ) = 2 ^ 1 * 1 := by norm_num
          _ ≤ _ := by
            gcongr
            · norm_num
            · exact hn
            · exact_mod_cast hn
      have hd := not_le.mp hyz
      calc ‖u y - u z‖ * s ≤ (2 * M) * dist y z := by
            gcongr
            exact (norm_sub_le _ _).trans (by linarith)
        _ ≤ _ := by gcongr
  borelize E
  have hmain := mul_norm_sub_le_of_norm_le Measure.addHaar hy hz hM hs
  set n := finrank ℝ E
  set ω := (Measure.addHaar : Measure E).real (ball 0 1)
  set d := dist y z
  have hω : 0 < ω := measureReal_ball_pos _ 0 one_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (Or.inl (mem_ball_self hs)))
  have hd : 0 ≤ d := dist_nonneg
  rw [le_div_iff₀ hs]
  -- In dimension `0` both points coincide; otherwise `(s + d)ⁿ - sⁿ ≤ n d (2 s)ⁿ⁻¹`.
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h : ω * ‖u y - u z‖ ≤ 0 := by simpa [hn] using hmain
    simpa [hn] using mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right h hω) hs.le
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [hk] at hmain ⊢
  have hpow : (s + d) ^ (k + 1) - s ^ (k + 1) ≤ d * (k + 1) * (2 * s) ^ k := by
    refine (le_abs_self _).trans ((abs_pow_sub_pow_le (s + d) s (k + 1)).trans ?_)
    simp only [add_sub_cancel_left, Nat.add_sub_cancel, Nat.cast_succ]
    gcongr <;> grind
  have hmain' : s ^ (k + 1) * ω * ‖u y - u z‖ ≤
      s ^ (k + 1) * ω * (2 ^ (k + 1) * (k + 1) * M * d / s) := by
    refine hmain.trans ?_
    calc 2 * M * (((s + d) ^ (k + 1) - s ^ (k + 1)) * ω)
        ≤ 2 * M * (d * (k + 1) * (2 * s) ^ k * ω) := by gcongr
      _ = _ := by field_simp; ring
  have := le_of_mul_le_mul_left hmain' (by positivity)
  rw [le_div_iff₀ hs] at this
  push_cast
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- *The interior Lipschitz estimate for bounded harmonic functions.* A harmonic function bounded by
{lean}`M` on {lean}`ball x (2 * r)` is Lipschitz on {lean}`ball x r` with constant $`2^n n M / r`,
where $`n` is the dimension of {lean}`E`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.lipschitzOnWith_ball_of_norm_le {x : E} {r M : ℝ}
    (hu : HarmonicOnNhd u (ball x (2 * r))) (hM : ∀ y ∈ ball x (2 * r), ‖u y‖ ≤ M) :
    LipschitzOnWith (2 ^ finrank ℝ E * finrank ℝ E * M / r).toNNReal u (ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    exact lipschitzOnWith_empty _ _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self (by positivity)))
  -- Closed balls of radius `r` around points of `ball x r` lie in `ball x (2 * r)`.
  have hball {y : E} (hy : y ∈ ball x r) : closedBall y r ⊆ ball x (2 * r) := fun w hw ↦ by
    rw [mem_ball] at hy ⊢
    linarith [mem_closedBall.mp hw, dist_triangle w y x]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  have h := (hu.mono (hball hy)).norm_sub_le_of_norm_le (hu.mono (hball hz))
    (fun w hw ↦ hM w (hw.elim (fun h ↦ hball hy (ball_subset_closedBall h))
      (fun h ↦ hball hz (ball_subset_closedBall h)))) hr
  rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact h.trans_eq (by ring)

omit [MeasurableSpace E] [BorelSpace E] in
/-- *The interior Hölder estimates for bounded harmonic functions.* A harmonic function bounded by
{lean}`M` on {lean}`ball x (2 * r)` is {lean}`α`-Hölder on {lean}`ball x r` with constant
$`2^{n+1} n M r^{-\alpha}` for every exponent $`\alpha \le 1`, where $`n` is the dimension of
{lean}`E`. The prefactor $`2^{n+1} n` does not depend on {lean}`α`, and every term scales like
{lean}`u` under $`u \mapsto u(x + r \cdot)`. At $`\alpha = 1` this is, up to a factor $`2`, the
Lipschitz bound {name}`InnerProductSpace.HarmonicOnNhd.lipschitzOnWith_ball_of_norm_le`; for smaller
{lean}`α` it follows from that bound by {name}`HolderOnWith.of_le`, since {lean}`ball x r` has
diameter at most {lean}`2 * r`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.holderOnWith_ball_of_norm_le {x : E} {r M : ℝ}
    {α : ℝ≥0} (hu : HarmonicOnNhd u (ball x (2 * r))) (hM : ∀ y ∈ ball x (2 * r), ‖u y‖ ≤ M)
    (hα : α ≤ 1) :
    HolderOnWith (2 ^ (finrank ℝ E + 1) * finrank ℝ E * M * r ^ (-(α : ℝ))).toNNReal α u
      (ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr]
    exact holderOnWith_empty _ _ _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self (by positivity)))
  have hD (y : E) (hy : y ∈ ball x r) (z : E) (hz : z ∈ ball x r) :
      edist y z ≤ (2 * r).toNNReal :=
    (edist_le_ofReal (by positivity)).2
      (by linarith [dist_triangle_right y z x, mem_ball.1 hy, mem_ball.1 hz])
  refine ((hu.lipschitzOnWith_ball_of_norm_le hM).holderOnWith.of_le hD hα).mono_const ?_
  have hL : 0 ≤ 2 ^ finrank ℝ E * finrank ℝ E * M / r := by positivity
  have hC : 0 ≤ 2 ^ (finrank ℝ E + 1) * finrank ℝ E * M * r ^ (-(α : ℝ)) := by positivity
  have h2r : 0 ≤ 2 * r := by positivity
  rw [← NNReal.coe_le_coe]
  push_cast [Real.coe_toNNReal _ hL, Real.coe_toNNReal _ hC, Real.coe_toNNReal _ h2r]
  -- `(2 r)^(1-α) / r = 2^(1-α) r^(-α)`, and `2^(1-α) ≤ 2`.
  have hpow : (2 * r) ^ (1 - (α : ℝ)) / r = 2 ^ (1 - (α : ℝ)) * r ^ (-(α : ℝ)) := by
    rw [Real.mul_rpow zero_le_two hr.le, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
    field_simp
  have h2 : (2 : ℝ) ^ (1 - (α : ℝ)) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two
      (show 1 - (α : ℝ) ≤ 1 by linarith [α.coe_nonneg])
  calc 2 ^ finrank ℝ E * finrank ℝ E * M / r * (2 * r) ^ (1 - (α : ℝ))
      = 2 ^ finrank ℝ E * finrank ℝ E * M * ((2 * r) ^ (1 - (α : ℝ)) / r) := by ring
    _ = 2 ^ finrank ℝ E * finrank ℝ E * M * r ^ (-(α : ℝ)) * 2 ^ (1 - (α : ℝ)) := by
        rw [hpow]
        ring
    _ ≤ 2 ^ finrank ℝ E * finrank ℝ E * M * r ^ (-(α : ℝ)) * 2 := by gcongr
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual Fréchet derivative of a harmonic function bounded by {lean}`M` on
{lean}`ball x (2 * ρ)` has norm at most $`2^n n M / \rho`, where $`n` is the domain dimension. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le {x : E} {ρ M : ℝ}
    (hu : HarmonicOnNhd u (ball x (2 * ρ)))
    (hM : ∀ y ∈ ball x (2 * ρ), ‖u y‖ ≤ M) (hρ : 0 < ρ) :
    ‖fderiv ℝ u x‖ ≤ 2 ^ finrank ℝ E * finrank ℝ E / ρ * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self (by positivity)))
  have h := norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hρ)
    (hu.lipschitzOnWith_ball_of_norm_le hM)
  rw [Real.coe_toNNReal _ (by positivity)] at h
  exact h.trans_eq (by ring)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The gradient bound away from the centre: a harmonic function bounded by {lean}`M` on
{lean}`ball x R` has $`\|Du(y)\| \le 2^n n M / \rho` at every
$`y \in \operatorname{ball}(x, R - 2 \rho)`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le_of_mem_ball
    {x y : E} {R M ρ : ℝ} (hu : HarmonicOnNhd u (ball x R))
    (hM : ∀ z ∈ ball x R, ‖u z‖ ≤ M) (hρ : 0 < ρ) (hy : y ∈ ball x (R - 2 * ρ)) :
    ‖fderiv ℝ u y‖ ≤ 2 ^ finrank ℝ E * finrank ℝ E / ρ * M := by
  have hsub : ball y (2 * ρ) ⊆ ball x R :=
    ball_subset_ball' (by linarith [mem_ball.mp hy])
  exact (hu.mono hsub).norm_fderiv_le_of_norm_le (fun z hz ↦ hM z (hsub hz)) hρ

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
open Filter in
/-- *Liouville's theorem.* A bounded harmonic function on a finite-dimensional real inner
product space, with values in a real normed space, is constant. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.apply_eq_apply_of_bounded
    (hu : HarmonicOnNhd u univ) (hb : Bornology.IsBounded (range u)) (y z : E) : u y = u z := by
  -- Pass to the completion of `F`, where the Lipschitz bound is available.
  set L : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  have hL (w : F) : ‖L w‖ = ‖w‖ := UniformSpace.Completion.norm_coe w
  have hLu : HarmonicOnNhd (L ∘ u) univ := hu.comp_CLM L
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  set A : ℝ := 2 ^ finrank ℝ E * finrank ℝ E * M * dist y z
  have hbound : ∀ᶠ s in atTop, ‖u y - u z‖ ≤ A / s := by
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [← hL, map_sub]
    exact (hLu.mono (subset_univ _)).norm_sub_le_of_norm_le (hLu.mono (subset_univ _))
      (fun w _ ↦ (hL (u w)).trans_le (hM _ (mem_range_self w))) hs
  have h0 : ‖u y - u z‖ ≤ 0 := ge_of_tendsto (tendsto_id.const_div_atTop A) hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace F] in
/-- *Liouville's theorem.* A bounded harmonic function on a finite-dimensional real inner
product space, with values in a real normed space, is equal to a constant. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.exists_const_forall_eq_of_bounded
    (hu : HarmonicOnNhd u univ) (hb : Bornology.IsBounded (range u)) : ∃ c, ∀ x, u x = c :=
  ⟨u 0, fun x ↦ hu.apply_eq_apply_of_bounded hb x 0⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- On {lean}`ball x₀ ρ` with $`8 \rho \le R`, a function harmonic on {lean}`ball x₀ R` with
$`\|u - c\| \le M` on {lean}`ball x₀ (R / 2)` oscillates by at most $`2^{n+3} n M \rho / R`. -/
private lemma norm_sub_le_of_mem_ball_of_eight_mul_le {x₀ y z : E} {ρ R M : ℝ} {c : F}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hM : ∀ x ∈ ball x₀ (R / 2), ‖u x - c‖ ≤ M)
    (hρ : 0 < ρ) (h8 : 8 * ρ ≤ R) (hy : y ∈ ball x₀ ρ) (hz : z ∈ ball x₀ ρ) :
    ‖u y - u z‖ ≤ 2 ^ (finrank ℝ E + 3) * finrank ℝ E * M * ρ / R := by
  rw [mem_ball] at hy hz
  have hR : 0 < R := by linarith
  -- Both balls of radius `R / 4` about `y` and `z` lie in `ball x₀ (R / 2)`.
  have hcl : ∀ w, dist w x₀ < ρ → closedBall w (R / 4) ⊆ ball x₀ R := fun w hw x hx ↦ by
    rw [mem_closedBall] at hx
    rw [mem_ball]
    linarith [dist_triangle x w x₀]
  have hop : ∀ w, dist w x₀ < ρ → ball w (R / 4) ⊆ ball x₀ (R / 2) := fun w hw x hx ↦ by
    rw [mem_ball] at hx ⊢
    linarith [dist_triangle x w x₀]
  have hyz : dist y z < 2 * ρ := by linarith [dist_triangle_right y z x₀]
  have hv : HarmonicOnNhd (fun x ↦ u x - c) (ball x₀ R) := hu.sub (harmonicOnNhd_const c)
  have h := (hv.mono (hcl y hy)).norm_sub_le_of_norm_le (hv.mono (hcl z hz))
    (fun x hx ↦ hM x (hx.elim (hop y hy ·) (hop z hz ·))) (by positivity)
  rw [sub_sub_sub_cancel_right] at h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_ball_self (half_pos hR)))
  refine h.trans ?_
  calc 2 ^ finrank ℝ E * finrank ℝ E * M * dist y z / (R / 4)
      ≤ 2 ^ finrank ℝ E * finrank ℝ E * M * (2 * ρ) / (R / 4) := by gcongr
    _ = _ := by field_simp; ring

/-- For $`8 \rho \le R`, a bound $`\|u - c\| \le M` on {lean}`ball x₀ (R / 2)` keeps every value of
{lean}`u` on {lean}`ball x₀ ρ` within $`2^{n + 3} n M \rho / R` of its average over that ball. -/
private lemma norm_sub_setAverage_le_of_mem_ball_of_eight_mul_le {x₀ y : E} {ρ R M : ℝ} {c : F}
    (hu : HarmonicOnNhd u (ball x₀ R)) (hM : ∀ x ∈ ball x₀ (R / 2), ‖u x - c‖ ≤ M)
    (hρ : 0 < ρ) (h8 : 8 * ρ ≤ R) (hy : y ∈ ball x₀ ρ) :
    ‖u y - ⨍ z in ball x₀ ρ, u z ∂μ‖ ≤ 2 ^ (finrank ℝ E + 3) * finrank ℝ E * M * ρ / R := by
  have hiu : IntegrableOn u (ball x₀ ρ) μ :=
    (hu.mono (closedBall_subset_ball (by linarith))).continuousOn.integrableOn_ball
  have h := Convex.set_average_mem (convex_closedBall (u y) _) isClosed_closedBall
    (measure_ball_pos μ x₀ hρ).ne' measure_ball_lt_top.ne
    ((ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact norm_sub_le_of_mem_ball_of_eight_mul_le hu hM hρ h8 hy hz) hiu
  rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at h

/-- The decay of the mean oscillation for small balls, $`8 \rho \le R`, with constant
$`2^{3n + 6} n^2`. -/
private lemma setIntegral_ball_norm_sub_setAverage_sq_le_of_eight_mul_le {x₀ : E} {ρ R : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ R)) {c : F}
    (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ 2) (ball x₀ R) μ) (hρ : 0 < ρ) (h8 : 8 * ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ ≤
      2 ^ (3 * finrank ℝ E + 6) * finrank ℝ E ^ 2 * (ρ / R) ^ (finrank ℝ E + 2) *
        ∫ x in ball x₀ R, ‖u x - c‖ ^ 2 ∂μ := by
  set n := finrank ℝ E with hn
  set I := ∫ x in ball x₀ R, ‖u x - c‖ ^ 2 ∂μ
  have hR : 0 < R := by linarith
  have hω : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  -- The pointwise bound on `ball x₀ (R / 2)` bounds `‖u - c‖` there by `M`, and so the
  -- oscillation of `u` on `ball x₀ ρ` by `L`.
  set M := √(2 ^ n * I / (R ^ n * μ.real (ball (0 : E) 1)))
  have hM2 : M ^ 2 = 2 ^ n * I / (R ^ n * μ.real (ball (0 : E) 1)) :=
    Real.sq_sqrt (by positivity)
  have hv : HarmonicOnNhd (fun x ↦ u x - c) (ball x₀ R) := hu.sub (harmonicOnNhd_const c)
  set L := 2 ^ (n + 3) * n * M * ρ / R
  -- Every value of `u` on `ball x₀ ρ` therefore lies within `L` of the average.
  have hdev : ∀ y ∈ ball x₀ ρ, ‖u y - ⨍ z in ball x₀ ρ, u z ∂μ‖ ≤ L := fun y hy ↦
    norm_sub_setAverage_le_of_mem_ball_of_eight_mul_le hu
      (fun x hx ↦ Real.le_sqrt_of_sq_le (norm_sq_le_of_mem_ball_half hR hv hint hx)) hρ h8 hy
  calc ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ
      ≤ ∫ _ in ball x₀ ρ, L ^ 2 ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          (integrableOn_const measure_ball_lt_top.ne) ?_
        refine (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (hdev x hx) 2
    _ = _ := by
        rw [setIntegral_const, smul_eq_mul, μ.addHaar_real_ball_of_pos x₀ hρ, ← hn]
        simp only [L, div_pow, mul_pow, hM2]
        field_simp
        ring

/-- *Decay of the $`L^2` mean oscillation of a harmonic function.* If {lean}`u` is harmonic on the
ball {lean}`ball x₀ R` and $`\|u - c\|^2` is integrable there for some constant {lean}`c`, then for
every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u - u_{\rho}\|^2 \le 2^{3n + 8} (n + 1)^2 (\rho / R)^{n + 2} \int_{\operatorname{ball}(x_0, R)} \|u - c\|^2`,

where $`u_{\rho}` is the average of {lean}`u` over {lean}`ball x₀ ρ` and $`n` is the dimension of
{lean}`E`. Taking for {lean}`c` the average of {lean}`u` over {lean}`ball x₀ R` gives the Campanato
decay estimate of the mean oscillation. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_sq_le
    {x₀ : E} {ρ R : ℝ} (hu : HarmonicOnNhd u (ball x₀ R)) {c : F}
    (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ 2) (ball x₀ R) μ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ ≤
      2 ^ (3 * finrank ℝ E + 8) * (finrank ℝ E + 1) ^ 2 * (ρ / R) ^ (finrank ℝ E + 2) *
        ∫ x in ball x₀ R, ‖u x - c‖ ^ 2 ∂μ := by
  set n := finrank ℝ E with hn
  set I := ∫ x in ball x₀ R, ‖u x - c‖ ^ 2 ∂μ
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [ball_zero, Measure.restrict_empty, integral_zero_measure]
    positivity
  have hR : 0 < R := hρ.trans_le hρR
  rcases le_or_gt (8 * ρ) R with h8 | h8
  · refine (setIntegral_ball_norm_sub_setAverage_sq_le_of_eight_mul_le hu hint hρ h8).trans ?_
    gcongr <;> simp [← hn]
  -- For `ρ > R / 8`, compare with the constant `c` and use `(ρ / R)^(n + 2) ≥ 8^-(n + 2)`.
  have hiu : IntegrableOn u (ball x₀ R) μ := by
    have hm : AEStronglyMeasurable (fun x ↦ u x - c) (μ.restrict (ball x₀ R)) :=
      (hu.continuousOn.sub continuousOn_const).aestronglyMeasurable measurableSet_ball
    have : IsFiniteMeasure (μ.restrict (ball x₀ R)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h := ((memLp_two_iff_integrable_sq_norm hm).2 hint).integrable one_le_two
    exact (h.add (integrableOn_const (C := c) measure_ball_lt_top.ne)).congr
      (ae_of_all _ fun x ↦ by simp)
  have hle : 4 ≤ 2 ^ (3 * n + 8) * ((n : ℝ) + 1) ^ 2 * (ρ / R) ^ (n + 2) := by
    have h8' : (1 : ℝ) / 8 ≤ ρ / R := by
      rw [div_le_div_iff₀ (by norm_num) hR]; linarith
    calc (4 : ℝ) = 2 ^ (3 * n + 8) * 1 * (1 / 8) ^ (n + 2) := by
          rw [one_div, inv_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ
      ≤ 4 * ∫ x in ball x₀ ρ, ‖u x - c‖ ^ 2 ∂μ :=
        setIntegral_norm_sub_setAverage_sq_le measure_ball_lt_top.ne
          (hiu.mono_set (ball_subset_ball hρR)) (hint.mono_set (ball_subset_ball hρR))
    _ ≤ 4 * I := by
        gcongr
        exact setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity)
          (ball_subset_ball hρR).eventuallySubset
    _ ≤ _ := by gcongr

/-! ### The pointwise oscillation bound -/

/-- *The pointwise oscillation bound.* If {lean}`u` is harmonic and integrable on the ball
{lean}`ball x₀ R`, then for $`8 \rho \le R` every value of {lean}`u` on {lean}`ball x₀ ρ` lies
within $`2^{2n + 3} n (\rho / R) \mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|` of the average
of {lean}`u` over {lean}`ball x₀ ρ`, for every constant {lean}`c`, where $`n` is the dimension of
{lean}`E`. The right-hand side involves only the $`L^1` mean of $`u - c`, so this bounds the
oscillation of {lean}`u` on {lean}`ball x₀ ρ` in every $`L^{\gamma}` mean. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.norm_sub_setAverage_le_mul_setAverage
    {x₀ y : E} {ρ R : ℝ} (hu : HarmonicOnNhd u (ball x₀ R)) (hi : IntegrableOn u (ball x₀ R) μ)
    (c : F) (h8 : 8 * ρ ≤ R) (hy : y ∈ ball x₀ ρ) :
    ‖u y - ⨍ z in ball x₀ ρ, u z ∂μ‖ ≤
      2 ^ (2 * finrank ℝ E + 3) * finrank ℝ E * (ρ / R) * ⨍ x in ball x₀ R, ‖u x - c‖ ∂μ := by
  set n := finrank ℝ E with hn
  have hρ : 0 < ρ := pos_of_mem_ball hy
  have hR : 0 < R := by linarith
  have hω : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  have hv : HarmonicOnNhd (fun x ↦ u x - c) (ball x₀ R) := hu.sub (harmonicOnNhd_const c)
  have hiv : IntegrableOn (fun x ↦ u x - c) (ball x₀ R) μ :=
    hi.sub (integrableOn_const measure_ball_lt_top.ne)
  -- The mean-value bound on `ball x₀ (R / 2)` bounds `‖u - c‖` there by `M`.
  set M := (μ.real (ball (0 : E) (R / 2)))⁻¹ * ∫ x in ball x₀ R, ‖u x - c‖ ∂μ
  have hM : ∀ x ∈ ball x₀ (R / 2), ‖u x - c‖ ≤ M := fun x hx ↦
    hv.norm_le_inv_measureReal_mul_integral_norm hiv (half_pos hR) fun z hz ↦ by
      rw [mem_ball] at hx ⊢
      rw [mem_closedBall] at hz
      linarith [dist_triangle z x x₀]
  refine (norm_sub_setAverage_le_of_mem_ball_of_eight_mul_le hu hM hρ h8 hy).trans_eq ?_
  rw [setAverage_eq (f := fun x ↦ ‖u x - c‖), smul_eq_mul, μ.addHaar_real_ball_of_pos x₀ hR]
  simp only [M, μ.addHaar_real_ball_of_pos 0 (half_pos hR), ← hn, div_pow]
  field_simp
  ring

omit [BorelSpace E] in
/-- In a zero-dimensional space {lean}`u` is constant, so it equals its average on every nonempty
ball. -/
private lemma sub_setAverage_ball_eq_zero_of_subsingleton [Subsingleton E] {x₀ x : E} {ρ : ℝ}
    (hx : x ∈ ball x₀ ρ) : u x - ⨍ y in ball x₀ ρ, u y ∂μ = 0 :=
  eNorm_eq_zero.1 (enorm_sub_setAverage_eq_zero_of_subsingleton x
    (measure_ball_pos μ x₀ (pos_of_mem_ball hx)).ne' measure_ball_lt_top.ne)

/-! ### Linear changes of variables -/

section LinearChange

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {e : E' ≃L[ℝ] E}

variable {a b : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] in
/-- In a nontrivial space, the bounds $`\|e^{-1} x\| \le a \|x\|` and $`\|e y\| \le b \|y\|` force
$`a, b > 0`. -/
private lemma pos_and_pos_of_norm_le [Nontrivial E] (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖)
    (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) : 0 < a ∧ 0 < b := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨pos_of_mul_pos_left ((norm_pos_iff.2 (e.symm.map_ne_zero_iff.2 hx)).trans_le (hae x))
    (norm_nonneg x), pos_of_mul_pos_left
      ((norm_pos_iff.2 hx).trans_le (by simpa using hbe (e.symm x))) (norm_nonneg _)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] in
/-- If $`\|e y\| \le b \|y\|`, then {lean}`e` maps $`\operatorname{ball}(e^{-1}(x_0), R / b)` into
{lean}`ball x₀ R`. -/
private lemma ball_div_subset_preimage_ball (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) (hb : 0 < b) (x₀ : E)
    (R : ℝ) : ball (e.symm x₀) (R / b) ⊆ e ⁻¹' ball x₀ R := fun y hy ↦ by
  simpa [Real.coe_toNNReal _ hb.le, mul_div_cancel₀ _ hb.ne'] using
    (AddMonoidHomClass.lipschitz_of_bound e b hbe).mapsTo_ball (by simpa using hb) _ _ hy

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] in
/-- If $`\|e^{-1} x\| \le a \|x\|`, then $`e^{-1}` maps {lean}`ball x₀ ρ` into
$`\operatorname{ball}(e^{-1}(x_0), a(\rho))`. -/
private lemma preimage_ball_subset_ball_mul (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (ha : 0 < a) (x₀ : E)
    (ρ : ℝ) : e ⁻¹' ball x₀ ρ ⊆ ball (e.symm x₀) (a * ρ) := fun y hy ↦ by
  simpa [Real.coe_toNNReal _ ha.le] using
    (AddMonoidHomClass.lipschitz_of_bound e.symm a hae).mapsTo_ball (by simpa using ha) _ _ hy

omit [FiniteDimensional ℝ E] in
/-- *Decay of the $`L^2` mass after a linear change of variables.* Let {lean}`e : E' ≃L[ℝ] E` be a
continuous linear equivalence with {lean}`∀ x, ‖e.symm x‖ ≤ a * ‖x‖` and $`\|e y\| \le b \|y\|`, and
let $`u \circ e` be harmonic on {lean}`e ⁻¹' ball x₀ R`, with $`\|u\|^2` integrable on
{lean}`ball x₀ R`. Then for every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u\|^2 \le 2^n (a b)^n (\rho / R)^n \int_{\operatorname{ball}(x_0, R)} \|u\|^2`,

where $`n` is the dimension of {lean}`E`. The constant depends on {lean}`e` only through the bound
{lean}`a * b` for its condition number. -/
theorem setIntegral_ball_norm_sq_le_of_harmonicOnNhd_comp (e : E' ≃L[ℝ] E)
    (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) {x₀ : E}
    {ρ R : ℝ} (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R))
    (hint : IntegrableOn (fun x ↦ ‖u x‖ ^ 2) (ball x₀ R) μ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x‖ ^ 2 ∂μ ≤
      2 ^ finrank ℝ E * (a * b) ^ finrank ℝ E * (ρ / R) ^ finrank ℝ E *
        ∫ x in ball x₀ R, ‖u x‖ ^ 2 ∂μ := by
  set n := finrank ℝ E
  set I := ∫ x in ball x₀ R, ‖u x‖ ^ 2 ∂μ
  have hI : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun _ _ ↦ by positivity
  have hmono : ∫ x in ball x₀ ρ, ‖u x‖ ^ 2 ∂μ ≤ I :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity)
      (ball_subset_ball hρR).eventuallySubset
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In a zero-dimensional space all the powers are `1`.
    simpa [n, finrank_zero_of_subsingleton] using hmono
  obtain ⟨ha, hb⟩ := pos_and_pos_of_norm_le hae hbe
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [ball_zero, Measure.restrict_empty, integral_zero_measure]
    positivity
  have hR : 0 < R := hρ.trans_le hρR
  rcases le_or_gt (a * ρ) (R / b) with hle | hlt
  · -- Pull the integrals back along `e` and apply the harmonic estimate for `μ.map e.symm`.
    set ν := μ.map e.symm
    -- `e` carries `ν` to `μ`, so it transports integrals over preimages without a Jacobian.
    have hmp : MeasurePreserving e ν μ := e.measurePreserving_map_symm μ
    have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    -- The bounds on `e` and `e.symm` make them Lipschitz, which compares the balls.
    have hsub := ball_div_subset_preimage_ball hbe hb x₀ R
    have hsup := preimage_ball_subset_ball_mul hae ha x₀ ρ
    have hint' : IntegrableOn (fun y ↦ ‖(u ∘ e) y‖ ^ 2) (e ⁻¹' ball x₀ R) ν :=
      (hmp.integrableOn_comp_preimage hemb (f := fun x ↦ ‖u x‖ ^ 2)).2 hint
    have hdec := (hu.mono hsub).setIntegral_ball_norm_sq_le (μ := ν) (hint'.mono_set hsub)
      (by positivity) hle
    rw [e.toLinearEquiv.finrank_eq] at hdec
    calc ∫ x in ball x₀ ρ, ‖u x‖ ^ 2 ∂μ
        = ∫ y in e ⁻¹' ball x₀ ρ, ‖(u ∘ e) y‖ ^ 2 ∂ν :=
          (hmp.setIntegral_preimage_emb hemb (fun x ↦ ‖u x‖ ^ 2) _).symm
      _ ≤ ∫ y in ball (e.symm x₀) (a * ρ), ‖(u ∘ e) y‖ ^ 2 ∂ν :=
          setIntegral_mono_set (hint'.mono_set ((ball_subset_ball hle).trans hsub))
            (ae_of_all _ fun _ ↦ by positivity) hsup.eventuallySubset
      _ ≤ 2 ^ n * (a * ρ / (R / b)) ^ n * ∫ y in ball (e.symm x₀) (R / b), ‖(u ∘ e) y‖ ^ 2 ∂ν :=
          hdec
      _ ≤ 2 ^ n * (a * ρ / (R / b)) ^ n * ∫ y in e ⁻¹' ball x₀ R, ‖(u ∘ e) y‖ ^ 2 ∂ν := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hint' (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset
      _ = _ := by
          -- `MeasurePreserving.setIntegral_preimage_emb` matches the goal only after unfolding
          -- `∘`, so state the pullback of `I` in the form in which it appears here.
          have hI' : ∫ y in e ⁻¹' ball x₀ R, ‖(u ∘ e) y‖ ^ 2 ∂ν = I :=
            hmp.setIntegral_preimage_emb hemb (fun x ↦ ‖u x‖ ^ 2) _
          rw [hI']
          field_simp
          ring
  · -- For `a ρ > R / b` the factor `2ⁿ (a b)ⁿ (ρ / R)ⁿ` is at least one.
    have h1 : 1 ≤ 2 ^ n * (a * b) ^ n * (ρ / R) ^ n := by
      rw [← mul_pow, ← mul_pow]
      refine one_le_pow₀ ?_
      rw [div_lt_iff₀ hb] at hlt
      rw [← mul_div_assoc, le_div_iff₀ hR]
      nlinarith
    exact hmono.trans (le_mul_of_one_le_left hI h1)

/-- *Decay of the $`L^2` mean oscillation after a linear change of variables.* Let
{lean}`e : E' ≃L[ℝ] E` be a continuous linear equivalence with {lean}`∀ x, ‖e.symm x‖ ≤ a * ‖x‖` and
$`\|e y\| \le b \|y\|`, and let $`u \circ e` be harmonic on {lean}`e ⁻¹' ball x₀ R`, with
$`\|u - c\|^2` integrable on {lean}`ball x₀ R` for some constant {lean}`c`. Then for every
$`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u - u_{\rho}\|^2 \le C (a b)^{n + 2} (\rho / R)^{n + 2} \int_{\operatorname{ball}(x_0, R)} \|u - c\|^2`
with $`C = 2^{3n + 10} (n + 1)^2`,

where $`u_{\rho}` is the average of {lean}`u` over {lean}`ball x₀ ρ` and $`n` is the dimension of
{lean}`E`. -/
theorem setIntegral_ball_norm_sub_setAverage_sq_le_of_harmonicOnNhd_comp (e : E' ≃L[ℝ] E)
    (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖)
    {x₀ : E} {ρ R : ℝ} (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R)) {c : F}
    (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ 2) (ball x₀ R) μ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ ≤
      2 ^ (3 * finrank ℝ E + 10) * (finrank ℝ E + 1) ^ 2 * (a * b) ^ (finrank ℝ E + 2) *
        (ρ / R) ^ (finrank ℝ E + 2) * ∫ x in ball x₀ R, ‖u x - c‖ ^ 2 ∂μ := by
  set n := finrank ℝ E with hn
  set I := ∫ x in ball x₀ R, ‖u x - c‖ ^ 2 ∂μ
  -- `u` is continuous on `ball x₀ R`, so `u - c'` is square integrable there for every `c'`.
  have hcont : ContinuousOn u (ball x₀ R) := by
    refine (hu.continuousOn.comp e.symm.continuous.continuousOn fun x hx ↦ ?_).congr
      fun x _ ↦ by simp
    simpa using hx
  have hfin : IsFiniteMeasure (μ.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmeas : AEStronglyMeasurable u (μ.restrict (ball x₀ R)) :=
    hcont.aestronglyMeasurable measurableSet_ball
  have hL2 : MemLp (fun x ↦ u x - c) 2 (μ.restrict (ball x₀ R)) :=
    (memLp_two_iff_integrable_sq_norm (hmeas.sub aestronglyMeasurable_const)).2 hint
  have hint_c : ∀ c' : F, IntegrableOn (fun x ↦ ‖u x - c'‖ ^ 2) (ball x₀ R) μ := fun c' ↦ by
    have h : MemLp (fun x ↦ u x - c') 2 (μ.restrict (ball x₀ R)) :=
      (hL2.add (memLp_const (c - c'))).congr_norm (hmeas.sub aestronglyMeasurable_const)
        (ae_of_all _ fun x ↦ by simp)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have hiu : IntegrableOn u (ball x₀ ρ) μ :=
    IntegrableOn.mono_set (((hL2.integrable one_le_two).add (integrable_const c)).congr
      (ae_of_all _ fun x ↦ by simp)) (ball_subset_ball hρR)
  -- Comparing with the constant `c` gives the estimate whenever the factor is at least `4`.
  have hfour : ∀ K : ℝ, 4 ≤ K →
      ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ ≤ K * I := fun K hK ↦
    calc ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ
        ≤ 4 * ∫ x in ball x₀ ρ, ‖u x - c‖ ^ 2 ∂μ :=
          setIntegral_norm_sub_setAverage_sq_le measure_ball_lt_top.ne hiu
            (hint.mono_set (ball_subset_ball hρR))
      _ ≤ 4 * I := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity)
            (ball_subset_ball hρR).eventuallySubset
      _ ≤ K * I := by gcongr
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In a zero-dimensional space `u` is constant, so the left side vanishes.
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [sub_setAverage_ball_eq_zero_of_subsingleton (μ := μ) (u := u) hx]]
    simp only [hn, finrank_zero_of_subsingleton, zero_add]
    positivity
  obtain ⟨ha, hb⟩ := pos_and_pos_of_norm_le hae hbe
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [ball_zero, Measure.restrict_empty, integral_zero_measure]
    positivity
  have hR : 0 < R := hρ.trans_le hρR
  rcases le_or_gt (a * ρ) (R / b) with hle | hlt
  · -- Compare with the average `c'` of `u ∘ e` over `ball (e.symm x₀) (a ρ)` for `μ.map e.symm`,
    -- pull the integrals back along `e`, and apply the harmonic estimate for that measure.
    set ν := μ.map e.symm
    set c' := ⨍ y in ball (e.symm x₀) (a * ρ), (u ∘ e) y ∂ν
    -- `e` carries `ν` to `μ`, so it transports integrals over preimages without a Jacobian.
    have hmp : MeasurePreserving e ν μ := e.measurePreserving_map_symm μ
    have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    -- The bounds on `e` and `e.symm` make them Lipschitz, which compares the balls.
    have hsub := ball_div_subset_preimage_ball hbe hb x₀ R
    have hsup := preimage_ball_subset_ball_mul hae ha x₀ ρ
    have hint' : IntegrableOn (fun y ↦ ‖(u ∘ e) y - c‖ ^ 2) (e ⁻¹' ball x₀ R) ν :=
      (hmp.integrableOn_comp_preimage hemb (f := fun x ↦ ‖u x - c‖ ^ 2)).2 hint
    have hint'' : IntegrableOn (fun y ↦ ‖(u ∘ e) y - c'‖ ^ 2) (e ⁻¹' ball x₀ R) ν :=
      (hmp.integrableOn_comp_preimage hemb (f := fun x ↦ ‖u x - c'‖ ^ 2)).2 (hint_c c')
    have hdec := (hu.mono hsub).setIntegral_ball_norm_sub_setAverage_sq_le (μ := ν)
      (hint'.mono_set hsub) (by positivity) hle
    rw [e.toLinearEquiv.finrank_eq] at hdec
    calc ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ 2 ∂μ
        ≤ 4 * ∫ x in ball x₀ ρ, ‖u x - c'‖ ^ 2 ∂μ :=
          setIntegral_norm_sub_setAverage_sq_le measure_ball_lt_top.ne hiu
            ((hint_c c').mono_set (ball_subset_ball hρR))
      _ = 4 * ∫ y in e ⁻¹' ball x₀ ρ, ‖(u ∘ e) y - c'‖ ^ 2 ∂ν :=
          congrArg (4 * ·) (hmp.setIntegral_preimage_emb hemb (fun x ↦ ‖u x - c'‖ ^ 2) _).symm
      _ ≤ 4 * ∫ y in ball (e.symm x₀) (a * ρ), ‖(u ∘ e) y - c'‖ ^ 2 ∂ν := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact setIntegral_mono_set (hint''.mono_set ((ball_subset_ball hle).trans hsub))
            (ae_of_all _ fun _ ↦ by positivity) hsup.eventuallySubset
      _ ≤ 4 * (2 ^ (3 * n + 8) * (n + 1) ^ 2 * (a * ρ / (R / b)) ^ (n + 2) *
            ∫ y in ball (e.symm x₀) (R / b), ‖(u ∘ e) y - c‖ ^ 2 ∂ν) := by
          gcongr
      _ ≤ 4 * (2 ^ (3 * n + 8) * (n + 1) ^ 2 * (a * ρ / (R / b)) ^ (n + 2) *
            ∫ y in e ⁻¹' ball x₀ R, ‖(u ∘ e) y - c‖ ^ 2 ∂ν) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
          exact setIntegral_mono_set hint' (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset
      _ = _ := by
          -- `MeasurePreserving.setIntegral_preimage_emb` matches the goal only after unfolding
          -- `∘`, so state the pullback of `I` in the form in which it appears here.
          have hI' : ∫ y in e ⁻¹' ball x₀ R, ‖(u ∘ e) y - c‖ ^ 2 ∂ν = I :=
            hmp.setIntegral_preimage_emb hemb (fun x ↦ ‖u x - c‖ ^ 2) _
          rw [hI']
          field_simp
          ring
  · -- For `a ρ > R / b` compare with the constant `c`; the factor is then at least `4`.
    have h1 : 1 ≤ (a * b * (ρ / R)) ^ (n + 2) := by
      refine one_le_pow₀ ?_
      rw [div_lt_iff₀ hb] at hlt
      rw [← mul_div_assoc, le_div_iff₀ hR]
      nlinarith
    have h4 : 4 ≤ 2 ^ (3 * n + 10) * ((n : ℝ) + 1) ^ 2 * (a * b) ^ (n + 2) * (ρ / R) ^ (n + 2) := by
      rw [mul_assoc _ ((a * b) ^ (n + 2)), ← mul_pow]
      have h2 : (4 : ℝ) ≤ 2 ^ (3 * n + 10) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (3 * n + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
      calc (4 : ℝ) = 4 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    exact hfour _ h4

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] in
/-- In a nontrivial space, the bounds $`\|e^{-1} x\| \le a \|x\|` and $`\|e y\| \le b \|y\|` force
$`1 \le a b`. -/
private lemma one_le_mul_of_norm_le [Nontrivial E] (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖)
    (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) : 1 ≤ a * b := by
  obtain ⟨-, hb⟩ := pos_and_pos_of_norm_le hae hbe
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h : ‖x‖ ≤ b * (a * ‖x‖) := by
    simpa using (hbe (e.symm x)).trans (mul_le_mul_of_nonneg_left (hae x) hb.le)
  nlinarith

/-- If $`\|e^{-1} x\| \le a \|x\|`, then the Haar measure $`\mu` pushed forward by $`e^{-1}` gives
{lean}`ball 0 s` at least the {lean}`μ`-measure of {lean}`ball 0 (s / a)`. -/
private lemma mul_measureReal_ball_le_measureReal_map_symm_ball
    (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    (s / a) ^ finrank ℝ E * μ.real (ball (0 : E) 1) ≤ (μ.map e.symm).real (ball (0 : E') s) := by
  rw [← μ.addHaar_real_ball_of_pos 0 (by positivity), measureReal_def, measureReal_def,
    Measure.map_apply e.symm.continuous.measurable measurableSet_ball]
  refine ENNReal.toReal_mono ?_ (measure_mono fun y hy ↦ ?_)
  · rw [← Measure.map_apply e.symm.continuous.measurable measurableSet_ball]
    exact measure_ball_lt_top.ne
  · rw [mem_ball, dist_zero_right] at hy
    rw [mem_preimage, mem_ball, dist_zero_right]
    calc ‖e.symm y‖ ≤ a * ‖y‖ := hae y
      _ < a * (s / a) := mul_lt_mul_of_pos_left hy ha
      _ = s := by field_simp

omit [CompleteSpace F] in
/-- The mean-value bound after a linear change of variables: on
$`\operatorname{ball}(e^{-1}(x_0), R / (2 b))`,
$`\|u \circ e - c\| \le (2 a b)^n \mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|`. -/
private lemma norm_comp_sub_le_of_harmonicOnNhd_comp (e : E' ≃L[ℝ] E)
    (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) (ha : 0 < a) (hb : 0 < b)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R))
    (hi : IntegrableOn u (ball x₀ R) μ) (c : F) {z : E'} (hz : z ∈ ball (e.symm x₀) (R / b / 2)) :
    ‖(u ∘ e) z - c‖ ≤ (2 * (a * b)) ^ finrank ℝ E * ⨍ y in ball x₀ R, ‖u y - c‖ ∂μ := by
  set n := finrank ℝ E with hn
  -- Pull back along `e`, with the Haar measure `ν = μ.map e⁻¹`, which `e` carries to `μ`; there
  -- `u ∘ e` is harmonic on the ball `ball (e⁻¹ x₀) (R / b)`.
  set ν := μ.map e.symm
  have hmp : MeasurePreserving e ν μ := e.measurePreserving_map_symm μ
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  set r := R / b with hr_def
  have hr : 0 < r := by positivity
  have hsub := ball_div_subset_preimage_ball hbe hb x₀ R
  have hic : IntegrableOn (fun y ↦ u y - c) (ball x₀ R) μ :=
    hi.sub (integrableOn_const measure_ball_lt_top.ne)
  have hiv : IntegrableOn (fun y ↦ (u ∘ e) y - c) (ball (e.symm x₀) r) ν :=
    ((hmp.integrableOn_comp_preimage hemb (f := fun y ↦ u y - c)).2 hic).mono_set hsub
  set I := ∫ y in ball x₀ R, ‖u y - c‖ ∂μ with hI_def
  have hI : ∫ y in ball (e.symm x₀) r, ‖(u ∘ e) y - c‖ ∂ν ≤ I :=
    (setIntegral_mono_set ((hmp.integrableOn_comp_preimage hemb (f := fun y ↦ ‖u y - c‖)).2
      hic.norm) (ae_of_all _ fun _ ↦ norm_nonneg _) hsub.eventuallySubset).trans_eq
        (hmp.setIntegral_preimage_emb hemb (fun y ↦ ‖u y - c‖) _)
  have hmv := ((hu.mono hsub).sub (harmonicOnNhd_const c)).norm_le_inv_measureReal_mul_integral_norm
    (x := z) hiv (half_pos hr) fun w hw ↦ by
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hw
      linarith [dist_triangle w z (e.symm x₀)]
  have hν := mul_measureReal_ball_le_measureReal_map_symm_ball (μ := μ) hae ha (half_pos hr)
  have hω : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  refine hmv.trans ?_
  rw [setAverage_eq, smul_eq_mul, μ.addHaar_real_ball_of_pos x₀ hR, ← hn, ← hI_def]
  calc (ν.real (ball (0 : E') (r / 2)))⁻¹ * ∫ y in ball (e.symm x₀) r, ‖(u ∘ e) y - c‖ ∂ν
      ≤ ((r / 2 / a) ^ n * μ.real (ball (0 : E) 1))⁻¹ * I := by
        gcongr
    _ = _ := by
        rw [hr_def, show R / b / 2 / a = R / (2 * (a * b)) by field_simp, div_pow]
        field_simp

/-- *The oscillation of a harmonic function after a linear change of variables.* Let
{lean}`e : E' ≃L[ℝ] E` be a continuous linear equivalence with {lean}`∀ x, ‖e.symm x‖ ≤ a * ‖x‖` and
$`\|e y\| \le b \|y\|`, and let $`u \circ e` be harmonic on {lean}`e ⁻¹' ball x₀ R`, with {lean}`u`
integrable on {lean}`ball x₀ R`. If $`8 a b \rho \le R`, then for every constant {lean}`c` any two
values of {lean}`u` on {lean}`ball x₀ ρ` differ by at most

$`2^{2n + 3} n (a b)^{n + 1} (\rho / R) \mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|`,

where $`n` is the dimension of {lean}`E`. This pointwise bound is what controls the mean oscillation
of {lean}`u` on {lean}`ball x₀ ρ` in every $`L^{\gamma}` at once. -/
theorem norm_sub_le_of_harmonicOnNhd_comp (e : E' ≃L[ℝ] E) (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖)
    (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) {x₀ : E} {ρ R : ℝ} (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R))
    (hi : IntegrableOn u (ball x₀ R) μ) (c : F) (h8 : 8 * (a * b * ρ) ≤ R)
    {y z : E} (hy : y ∈ ball x₀ ρ) (hz : z ∈ ball x₀ ρ) :
    ‖u y - u z‖ ≤ 2 ^ (2 * finrank ℝ E + 3) * finrank ℝ E * (a * b) ^ (finrank ℝ E + 1) *
      (ρ / R) * ⨍ x in ball x₀ R, ‖u x - c‖ ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [Subsingleton.elim y z, sub_self, norm_zero, Module.finrank_zero_of_subsingleton]
    simp
  set n := finrank ℝ E
  obtain ⟨ha, hb⟩ := pos_and_pos_of_norm_le hae hbe
  have hρ : 0 < ρ := pos_of_mem_ball hy
  have hR : 0 < R := by nlinarith [mul_pos (mul_pos ha hb) hρ]
  have hn' : finrank ℝ E' = n := e.toLinearEquiv.finrank_eq
  have h8' : 8 * (a * ρ) ≤ R / b := by
    rw [le_div_iff₀ hb]
    linarith [show 8 * (a * ρ) * b = 8 * (a * b * ρ) by ring]
  -- The Lipschitz bound for harmonic functions on `ball (e⁻¹ x₀) (R / b)`, which contains
  -- `e⁻¹(ball x₀ ρ)` in its concentric ball of radius `a ρ`, with the mean-value bound there.
  have hsup := preimage_ball_subset_ball_mul hae ha x₀ ρ
  have h := norm_sub_le_of_mem_ball_of_eight_mul_le
    (hu.mono (ball_div_subset_preimage_ball hbe hb x₀ R))
    (fun w hw ↦ norm_comp_sub_le_of_harmonicOnNhd_comp e hae hbe ha hb hR hu hi c hw)
    (mul_pos ha hρ) h8' (hsup (show e.symm y ∈ e ⁻¹' ball x₀ ρ by simpa using hy))
    (hsup (show e.symm z ∈ e ⁻¹' ball x₀ ρ by simpa using hz))
  simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, hn'] at h
  refine h.trans_eq ?_
  field_simp
  ring

/-- The pointwise form of the decay after a linear change of variables in the main case
$`8 a \rho \le R / b`: every value of {lean}`u` on {lean}`ball x₀ ρ` lies within
$`2^{2n + 3} n (a b)^{n + 1} (\rho / R) \mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|` of the
average of {lean}`u` over that ball. -/
private lemma norm_sub_setAverage_le_of_harmonicOnNhd_comp_of_le (e : E' ≃L[ℝ] E)
    (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) (hb : 0 < b)
    {x₀ : E} {ρ R : ℝ} (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R))
    (hi : IntegrableOn u (ball x₀ R) μ) (c : F)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (h8 : 8 * (a * ρ) ≤ R / b) {x : E} (hx : x ∈ ball x₀ ρ) :
    ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ≤
      2 ^ (2 * finrank ℝ E + 3) * finrank ℝ E * (a * b) ^ (finrank ℝ E + 1) * (ρ / R) *
        ⨍ y in ball x₀ R, ‖u y - c‖ ∂μ := by
  have h8' : 8 * (a * b * ρ) ≤ R := by
    rw [le_div_iff₀ hb] at h8
    linarith [show 8 * (a * ρ) * b = 8 * (a * b * ρ) by ring]
  -- The oscillation of `u` on `ball x₀ ρ` is at most `L`.
  set L := 2 ^ (2 * finrank ℝ E + 3) * finrank ℝ E * (a * b) ^ (finrank ℝ E + 1) * (ρ / R) *
    ⨍ y in ball x₀ R, ‖u y - c‖ ∂μ
  have hosc : ∀ x' ∈ ball x₀ ρ, ‖u x' - u x‖ ≤ L := fun x' hx' ↦
    norm_sub_le_of_harmonicOnNhd_comp e hae hbe hu hi c h8' hx' hx
  -- So `u x` lies within `L` of the average of `u` over `ball x₀ ρ`.
  have h := Convex.set_average_mem (convex_closedBall (u x) L) isClosed_closedBall
    (measure_ball_pos μ x₀ hρ).ne' measure_ball_lt_top.ne
    ((ae_restrict_mem measurableSet_ball).mono fun x' hx' ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact hosc x' hx') (hi.mono_set (ball_subset_ball hρR))
  rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at h

/-- The $`L^{\gamma}` decay after a linear change of variables in the main case
$`8 a \rho \le R / b`, from the pointwise bound and Jensen's inequality
$`(\mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|)^{\gamma} \le \mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|^{\gamma}`.
-/
private lemma setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp_of_le
    (e : E' ≃L[ℝ] E) (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) (ha : 0 < a)
    (hb : 0 < b) {x₀ : E} {ρ R γ : ℝ} (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R)) (hγ : 1 ≤ γ)
    {c : F} (hi : IntegrableOn u (ball x₀ R) μ)
    (hic : IntegrableOn (fun x ↦ ‖u x - c‖) (ball x₀ R) μ)
    (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ γ) (ball x₀ R) μ) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (h8 : 8 * (a * ρ) ≤ R / b) :
    ⨍ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ γ ∂μ ≤
      (2 ^ (3 * finrank ℝ E + 4) * (finrank ℝ E + 1) * (a * b) ^ (finrank ℝ E + 1) *
        (ρ / R)) ^ γ * ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := by
  set n := finrank ℝ E
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hR : 0 < R := hρ.trans_le hρR
  have hjensen : (⨍ x in ball x₀ R, ‖u x - c‖ ∂μ) ^ γ ≤ ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ :=
    (convexOn_rpow hγ).map_set_average_le (Real.continuous_rpow_const hγ0.le).continuousOn
      isClosed_Ici (measure_ball_pos μ x₀ hR).ne' measure_ball_lt_top.ne
      (ae_of_all _ fun _ ↦ Set.mem_Ici.2 (norm_nonneg _)) hic hint
  set D := 2 ^ (2 * n + 3) * n * (a * b) ^ (n + 1) * (ρ / R)
  have hD : 0 ≤ D := by positivity
  have hDK : D ≤ 2 ^ (3 * n + 4) * (n + 1) * (a * b) ^ (n + 1) * (ρ / R) := by
    have h2 : (2 : ℝ) ^ (2 * n + 3) * n ≤ 2 ^ (3 * n + 4) * (n + 1) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith) (Nat.cast_nonneg _)
        (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
      (by positivity)
  have hA : 0 ≤ ⨍ x in ball x₀ R, ‖u x - c‖ ∂μ := average_nonneg fun _ ↦ norm_nonneg _
  calc ⨍ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ γ ∂μ
      ≤ (D * ⨍ x in ball x₀ R, ‖u x - c‖ ∂μ) ^ γ := by
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs]
        refine norm_setAverage_le_of_norm_le_const (by positivity) fun x hx ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (norm_sub_setAverage_le_of_harmonicOnNhd_comp_of_le e hae hbe hb hu hi c hρ hρR h8
            hx) hγ0.le
    _ = D ^ γ * (⨍ x in ball x₀ R, ‖u x - c‖ ∂μ) ^ γ := Real.mul_rpow hD hA
    _ ≤ _ := by gcongr

/-- The $`L^{\gamma}` decay after a linear change of variables in the remaining case
$`R / b < 8 a \rho`, where {lean}`ball x₀ ρ` is comparable to {lean}`ball x₀ R`: compare with the
constant {lean}`c` and use
$`2^{\gamma} (R / \rho)^n \le (2^{3n + 4} (n + 1) (a b)^{n + 1} \rho / R)^{\gamma}`, which holds
since $`1 \le a b`. -/
private lemma setAverage_ball_norm_sub_setAverage_rpow_le_of_lt (hb : 0 < b) (hab : 1 ≤ a * b)
    {x₀ : E} {ρ R γ : ℝ} (hγ : 1 ≤ γ) {c : F}
    (hmeas : AEStronglyMeasurable u (μ.restrict (ball x₀ R)))
    (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ γ) (ball x₀ R) μ) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (h8 : R / b < 8 * (a * ρ)) :
    ⨍ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ γ ∂μ ≤
      (2 ^ (3 * finrank ℝ E + 4) * (finrank ℝ E + 1) * (a * b) ^ (finrank ℝ E + 1) *
        (ρ / R)) ^ γ * ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := by
  set n := finrank ℝ E with hn
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hR : 0 < R := hρ.trans_le hρR
  set K := 2 ^ (3 * n + 4) * (n + 1) * (a * b) ^ (n + 1) * (ρ / R)
  have hRlt : R / ρ ≤ 8 * (a * b) := by
    rw [div_lt_iff₀ hb] at h8
    rw [div_le_iff₀ hρ]
    linarith
  have hX : 1 ≤ (8 * (a * b)) ^ n := one_le_pow₀ (by linarith)
  -- `K ≥ 2 (8 a b)ⁿ`, since `a b ρ / R ≥ 1 / 8`, and so `K^γ ≥ 2^γ (8 a b)ⁿ`.
  have hK2 : 2 * (8 * (a * b)) ^ n ≤ K := by
    have h1 : 1 / 8 ≤ a * b * (ρ / R) := by
      rw [← mul_div_assoc, le_div_iff₀ hR]
      rw [div_le_iff₀ hρ] at hRlt
      linarith
    have h8n : (8 : ℝ) ^ n = 2 ^ (3 * n) := by rw [pow_mul]; norm_num
    calc 2 * (8 * (a * b)) ^ n = 2 ^ (3 * n + 4) * 1 * ((a * b) ^ n * (1 / 8)) := by
          rw [mul_pow, h8n]
          ring
      _ ≤ 2 ^ (3 * n + 4) * (n + 1) * ((a * b) ^ n * (a * b * (ρ / R))) := by
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = K := by ring
  have hKγ : 2 ^ γ * (8 * (a * b)) ^ n ≤ K ^ γ :=
    calc 2 ^ γ * (8 * (a * b)) ^ n ≤ 2 ^ γ * ((8 * (a * b)) ^ n) ^ γ := by
          gcongr
          exact Real.self_le_rpow_of_one_le hX hγ
      _ = (2 * (8 * (a * b)) ^ n) ^ γ := (Real.mul_rpow (by norm_num) (by positivity)).symm
      _ ≤ K ^ γ := Real.rpow_le_rpow (by positivity) hK2 hγ0.le
  -- The mean oscillation on `ball x₀ ρ` is at most `2^γ` times the deviation from `c` there.
  have hsub := ball_subset_ball (x := x₀) hρR
  have h2 := setIntegral_norm_sub_setAverage_rpow_le_two_rpow_mul (μ := μ)
    measure_ball_lt_top.ne hγ (hmeas.mono_measure (Measure.restrict_mono hsub le_rfl)) c
    (hint.mono_set hsub)
  have hmono : ∫ x in ball x₀ ρ, ‖u x - c‖ ^ γ ∂μ ≤ ∫ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ by positivity) hsub.eventuallySubset
  have hω : 0 < μ.real (ball (0 : E) 1) := measureReal_ball_pos μ 0 one_pos
  calc ⨍ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ γ ∂μ
      ≤ (μ.real (ball x₀ ρ))⁻¹ * (2 ^ γ * ∫ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ) := by
        rw [setAverage_eq, smul_eq_mul]
        gcongr
        exact h2.trans (by gcongr)
    _ = 2 ^ γ * (R / ρ) ^ n * ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := by
        rw [setAverage_eq, smul_eq_mul, μ.addHaar_real_ball_of_pos x₀ hρ,
          μ.addHaar_real_ball_of_pos x₀ hR, ← hn, div_pow]
        field_simp
    _ ≤ 2 ^ γ * (8 * (a * b)) ^ n * ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := by
        gcongr
        exact average_nonneg fun _ ↦ by positivity
    _ ≤ K ^ γ * ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := by
        gcongr
        exact average_nonneg fun _ ↦ by positivity

/-- *Decay of the $`L^{\gamma}` mean oscillation after a linear change of variables.* Let
{lean}`e : E' ≃L[ℝ] E` be a continuous linear equivalence with {lean}`∀ x, ‖e.symm x‖ ≤ a * ‖x‖` and
$`\|e y\| \le b \|y\|`, let $`u \circ e` be harmonic on {lean}`e ⁻¹' ball x₀ R`, let
$`1 \le \gamma`, and let $`\|u - c\|^{\gamma}` be integrable on {lean}`ball x₀ R` for a constant
{lean}`c`. Then for every $`0 \le \rho \le R`,

$`\mathop{⨍}_{\operatorname{ball}(x_0, \rho)} \|u - u_{\rho}\|^{\gamma} \le (C (a b)^{n + 1} \rho / R)^{\gamma} \mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|^{\gamma}`
with $`C = 2^{3n + 4} (n + 1)`,

where $`u_{\rho}` is the average of {lean}`u` over {lean}`ball x₀ ρ` and $`n` is the dimension of
{lean}`E`: the $`L^{\gamma}` mean oscillation decays like that of a Lipschitz function, with a
constant depending on {lean}`e` only through the bound {lean}`a * b` for its condition number. The
bounds on {lean}`e` force $`a, b > 0` unless {lean}`E` is zero-dimensional; the hypothesis
$`0 \le a b` covers that case. -/
theorem setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp (e : E' ≃L[ℝ] E)
    (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) (hab : 0 ≤ a * b)
    {x₀ : E} {ρ R γ : ℝ} (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R)) (hγ : 1 ≤ γ) {c : F}
    (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ γ) (ball x₀ R) μ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ⨍ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ γ ∂μ ≤
      (2 ^ (3 * finrank ℝ E + 4) * (finrank ℝ E + 1) * (a * b) ^ (finrank ℝ E + 1) *
        (ρ / R)) ^ γ * ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := by
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hJ : 0 ≤ ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := average_nonneg fun _ ↦ by positivity
  have hK : 0 ≤ 2 ^ (3 * finrank ℝ E + 4) * (finrank ℝ E + 1) * (a * b) ^ (finrank ℝ E + 1) *
      (ρ / R) :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hab _)) (div_nonneg hρ (hρ.trans hρR))
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In a zero-dimensional space `u` is constant, so the left side vanishes.
    rw [setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [sub_setAverage_ball_eq_zero_of_subsingleton (μ := μ) (u := u) hx, norm_zero,
        Real.zero_rpow hγ0.ne'], smul_zero]
    exact mul_nonneg (Real.rpow_nonneg hK _) hJ
  obtain ⟨ha, hb⟩ := pos_and_pos_of_norm_le hae hbe
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [ball_zero, Measure.restrict_empty, average_zero_measure]
    exact mul_nonneg (Real.rpow_nonneg hK _) hJ
  -- `u` is continuous on `ball x₀ R`, so `‖u - c‖` and `u` are integrable there.
  have hmeas : AEStronglyMeasurable u (μ.restrict (ball x₀ R)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    refine (hu.continuousOn.comp e.symm.continuous.continuousOn fun x hx ↦ ?_).congr
      fun x _ ↦ by simp
    simpa using hx
  have : IsFiniteMeasure (μ.restrict (ball x₀ R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmc : AEStronglyMeasurable (fun x ↦ u x - c) (μ.restrict (ball x₀ R)) :=
    hmeas.sub aestronglyMeasurable_const
  have hic : IntegrableOn (fun x ↦ ‖u x - c‖) (ball x₀ R) μ := by
    have h := integrable_norm_rpow_of_le hmc zero_le_one hγ0.le hγ hint
    simp only [Real.rpow_one] at h
    exact h
  have hi : IntegrableOn u (ball x₀ R) μ :=
    (((integrable_norm_iff hmc).1 hic).add
      (integrableOn_const (C := c) measure_ball_lt_top.ne)).congr (ae_of_all _ fun x ↦ by simp)
  rcases le_or_gt (8 * (a * ρ)) (R / b) with h8 | h8
  · exact setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp_of_le e hae hbe ha hb
      hu hγ hi hic hint hρ hρR h8
  · exact setAverage_ball_norm_sub_setAverage_rpow_le_of_lt hb (one_le_mul_of_norm_le hae hbe) hγ
      hmeas hint hρ hρR h8

/-- *Decay of the $`L^1` mean oscillation after a linear change of variables.* Let
{lean}`e : E' ≃L[ℝ] E` be a continuous linear equivalence with {lean}`∀ x, ‖e.symm x‖ ≤ a * ‖x‖` and
$`\|e y\| \le b \|y\|`, and let $`u \circ e` be harmonic on {lean}`e ⁻¹' ball x₀ R`, with {lean}`u`
integrable on {lean}`ball x₀ R`. Then for every constant {lean}`c` and every $`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u - u_{\rho}\| \le C (a b)^{n + 1} (\rho / R)^{n + 1} \int_{\operatorname{ball}(x_0, R)} \|u - c\|`
with $`C = 2^{3n + 4} (n + 1)`,

where $`u_{\rho}` is the average of {lean}`u` over {lean}`ball x₀ ρ` and $`n` is the dimension of
{lean}`E`. This is the case $`\gamma = 1` of
{name}`TauCeti.setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp`, multiplied by the
volumes of the balls. The hypothesis $`0 \le a b` covers a zero-dimensional {lean}`E`, where the odd
power $`(a b)^{n + 1}` would otherwise be allowed to be negative. -/
theorem setIntegral_ball_norm_sub_setAverage_le_of_harmonicOnNhd_comp (e : E' ≃L[ℝ] E)
    (hae : ∀ x, ‖e.symm x‖ ≤ a * ‖x‖) (hbe : ∀ y, ‖e y‖ ≤ b * ‖y‖) (hab : 0 ≤ a * b)
    {x₀ : E} {ρ R : ℝ} (hu : HarmonicOnNhd (u ∘ e) (e ⁻¹' ball x₀ R))
    (hi : IntegrableOn u (ball x₀ R) μ) (c : F) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ∂μ ≤
      2 ^ (3 * finrank ℝ E + 4) * (finrank ℝ E + 1) * (a * b) ^ (finrank ℝ E + 1) *
        (ρ / R) ^ (finrank ℝ E + 1) * ∫ x in ball x₀ R, ‖u x - c‖ ∂μ := by
  have h := setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp e hae hbe hab hu
    le_rfl (c := c) (by
      simp_rw [Real.rpow_one]
      exact (hi.sub (integrableOn_const measure_ball_lt_top.ne)).norm) hρ hρR
  simp only [Real.rpow_one] at h
  exact setIntegral_ball_le_of_setAverage_ball_le hρ h

end LinearChange

/-- *Decay of the $`L^{\gamma}` mean oscillation of a harmonic function.* If {lean}`u` is harmonic
on the ball {lean}`ball x₀ R`, $`\gamma \ge 1`, and $`\|u - c\|^{\gamma}` is integrable on
{lean}`ball x₀ R` for a constant {lean}`c`, then for every $`0 \le \rho \le R`,

$`\mathop{⨍}_{\operatorname{ball}(x_0, \rho)} \|u - u_{\rho}\|^{\gamma} \le (2^{3n + 4} (n + 1) (\rho / R))^{\gamma} \mathop{⨍}_{\operatorname{ball}(x_0, R)} \|u - c\|^{\gamma}`,

where $`u_{\rho}` is the average of {lean}`u` over {lean}`ball x₀ ρ` and $`n` is the dimension of
{lean}`E`. This is the case $`e = \operatorname{id}` of
{name}`TauCeti.setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp`. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.setAverage_ball_norm_sub_setAverage_rpow_le
    {x₀ : E} {ρ R γ : ℝ} (hu : HarmonicOnNhd u (ball x₀ R)) (hγ : 1 ≤ γ) {c : F}
    (hint : IntegrableOn (fun x ↦ ‖u x - c‖ ^ γ) (ball x₀ R) μ) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ⨍ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ^ γ ∂μ ≤
      (2 ^ (3 * finrank ℝ E + 4) * (finrank ℝ E + 1) * (ρ / R)) ^ γ *
        ⨍ x in ball x₀ R, ‖u x - c‖ ^ γ ∂μ := by
  simpa using setAverage_ball_norm_sub_setAverage_rpow_le_of_harmonicOnNhd_comp
    (ContinuousLinearEquiv.refl ℝ E) (a := 1) (b := 1) (by simp) (by simp) (by norm_num)
    (by simpa using hu) hγ hint hρ hρR

/-- *Decay of the $`L^1` mean oscillation of a harmonic function.* If {lean}`u` is harmonic and
integrable on the ball {lean}`ball x₀ R`, then for every constant {lean}`c` and every
$`0 \le \rho \le R`,

$`\int_{\operatorname{ball}(x_0, \rho)} \|u - u_{\rho}\| \le 2^{3n + 4} (n + 1) (\rho / R)^{n + 1} \int_{\operatorname{ball}(x_0, R)} \|u - c\|`,

where $`u_{\rho}` is the average of {lean}`u` over {lean}`ball x₀ ρ` and $`n` is the dimension of
{lean}`E`. This is the $`L^1` counterpart of
{name}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_sq_le`: the mean
oscillation decays one order faster than the volume, as for a Lipschitz function. It is the case
$`e = \operatorname{id}` of
{name}`TauCeti.setIntegral_ball_norm_sub_setAverage_le_of_harmonicOnNhd_comp`, so the case
$`\gamma = 1` of {name}`InnerProductSpace.HarmonicOnNhd.setAverage_ball_norm_sub_setAverage_rpow_le`
multiplied by the volumes of the balls. -/
theorem _root_.InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_le
    {x₀ : E} {ρ R : ℝ} (hu : HarmonicOnNhd u (ball x₀ R)) (hi : IntegrableOn u (ball x₀ R) μ)
    (c : F) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) :
    ∫ x in ball x₀ ρ, ‖u x - ⨍ y in ball x₀ ρ, u y ∂μ‖ ∂μ ≤
      2 ^ (3 * finrank ℝ E + 4) * (finrank ℝ E + 1) * (ρ / R) ^ (finrank ℝ E + 1) *
        ∫ x in ball x₀ R, ‖u x - c‖ ∂μ := by
  simpa using setIntegral_ball_norm_sub_setAverage_le_of_harmonicOnNhd_comp
    (ContinuousLinearEquiv.refl ℝ E) (a := 1) (b := 1) (by simp) (by simp) (by norm_num)
    (by simpa using hu) hi c hρ hρR

end TauCeti

namespace InnerProductSpace.HarmonicOnNhd

open MeasureTheory Metric Module Set TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- *Comparison with a harmonic function.* Let {lean}`H` be harmonic on
$`B_r = \operatorname{ball}(x_0, r)` in a space of dimension $`n`, and let {lean}`f` and {lean}`H`
be square integrable on $`B_r`. For $`0 < \rho \le r`, the square mean oscillation
$`\psi(t) = \int_{B_t} \|f - f_{B_t}\|^2` of {lean}`f` decays like that of {lean}`H`, up to the
distance $`\int_{B_r} \|f - H\|^2` between them:
$`\psi(\rho) \le 4D (\rho / r)^{n + 2} \psi(r) + (4D + 2) \int_{B_r} \|f - H\|^2`, where
$`D = 2^{3n + 8} (n + 1)^2` is the constant of
{name}`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_norm_sub_setAverage_sq_le`. -/
theorem setIntegral_ball_norm_sub_setAverage_sq_le_add {f H : E → F}
    {x₀ : E} {ρ r : ℝ} (hH : HarmonicOnNhd H (ball x₀ r)) (hf : MemLp f 2 (μ.restrict (ball x₀ r)))
    (hHm : MemLp H 2 (μ.restrict (ball x₀ r))) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∫ x in ball x₀ ρ, ‖f x - ⨍ y in ball x₀ ρ, f y ∂μ‖ ^ 2 ∂μ ≤
      4 * (2 ^ (3 * finrank ℝ E + 8) * (finrank ℝ E + 1) ^ 2) * (ρ / r) ^ (finrank ℝ E + 2) *
          (∫ x in ball x₀ r, ‖f x - ⨍ y in ball x₀ r, f y ∂μ‖ ^ 2 ∂μ) +
        (4 * (2 ^ (3 * finrank ℝ E + 8) * (finrank ℝ E + 1) ^ 2) + 2) *
          ∫ x in ball x₀ r, ‖f x - H x‖ ^ 2 ∂μ := by
  have hr : 0 < r := hρ.trans_le hρr
  have hD : (0 : ℝ) ≤ 2 ^ (3 * finrank ℝ E + 8) * (finrank ℝ E + 1) ^ 2 := by positivity
  have hq1 : (ρ / r) ^ (finrank ℝ E + 2) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hr).2 hρr)
  have hE0 : 0 ≤ ∫ x in ball x₀ r, ‖f x - H x‖ ^ 2 ∂μ := integral_nonneg fun _ => by positivity
  -- The decay of the harmonic `H` from `B_r` to `B_ρ`, measured about the average of `f`.
  have hcomp := setIntegral_norm_sub_setAverage_sq_le_add_of_subset (ball_subset_ball hρr)
    measure_ball_lt_top.ne hf hHm (by positivity)
    (hH.setIntegral_ball_norm_sub_setAverage_sq_le
      (hHm.integrableOn_norm_sub_sq_of_subset subset_rfl measure_ball_lt_top.ne
        (⨍ y in ball x₀ r, f y ∂μ)) hρ.le hρr)
  refine hcomp.trans ?_
  linear_combination 4 * mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hD) hE0

end InnerProductSpace.HarmonicOnNhd
