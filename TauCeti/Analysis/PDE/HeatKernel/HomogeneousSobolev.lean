/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Fourier
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.RpowMul
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.MeanInequalities
import scripts.DocRoles

set_option doc.verso true

/-!
# Space-time estimates for the heat flow in homogeneous Sobolev seminorms

For $`f \in L^2(E; F)`, with $`F` a complex Hilbert space, and a viscosity $`\nu > 0`, the heat flow
$`t \mapsto e^{\nu t\Delta} f` gains derivatives when integrated in time. On the Fourier side
$`e^{\nu t\Delta}` is the multiplier $`\exp(-4\pi^2\nu t\|\xi\|^2)`, and
$`\int_0^\infty (2\pi\|\xi\|)^2 \exp(-8\pi^2\nu t\|\xi\|^2)\,dt = 1/(2\nu)` for $`\xi \ne 0`. This
file proves, for every $`s \ge 0`:

* the energy identity
  $`\int_0^\infty |e^{\nu t\Delta} f|^2_{\dot H^{s+1}}\,dt = |f|^2_{\dot H^s} / (2\nu)`
  ({forward}`TauCeti.lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq`, in dimension at least
  one; the inequality $`\le` holds in every dimension);
* the Fourier formula for $`|e^{t\Delta} f|^2_{\dot H^s}`
  ({forward}`TauCeti.eHomogeneousSobolevNorm_heatSemigroup_sq`), and at $`s = 0` the $`L^2`
  identities $`\|e^{t\Delta} f\|^2 = \int \exp(-4\pi^2 t \|\xi\|^2)^2 \|\hat f(\xi)\|^2` and
  $`\|f\|^2 - \|e^{t\Delta} f\|^2 = \int (1 - \exp(-4\pi^2 t \|\xi\|^2)^2) \|\hat f(\xi)\|^2`
  ({forward}`TauCeti.enorm_heatSemigroup_sq`,
  {forward}`TauCeti.ofReal_norm_sq_sub_norm_heatSemigroup_sq`);
* the smoothing estimate $`|e^{t\Delta} f|_{\dot H^{s+r}} \le (r / (2et))^{r/2} |f|_{\dot H^s}` for
  $`r \ge 0` ({forward}`TauCeti.eHomogeneousSobolevNorm_heatSemigroup_add_le`);
* the $`L^4`-in-time estimate
  $`\int_0^\infty |e^{\nu t\Delta} f|^4_{\dot H^{s+1/2}}\,dt \le |f|^4_{\dot H^s} / (4\nu)`
  ({forward}`TauCeti.lintegral_eHomogeneousSobolevNorm_heatSemigroup_pow_four_le`).

At $`s = 0` the first is the identity
$`\int_0^\infty \|\nabla e^{\nu t\Delta} f\|^2_2\,dt = \|f\|^2_2 / (2\nu)`. At $`s = 1/2` the second
is the linear estimate of the Fujita–Kato theorem,
$`\|e^{\nu t\Delta} u_0\|_{L^4(0,\infty; \dot H^1)} \le (4\nu)^{-1/4} |u_0|_{\dot H^{1/2}}` for
initial data $`u_0 \in L^2` (with $`|u_0|_{\dot H^{1/2}}` possibly infinite, in which case the bound
is vacuous). This file does not form the homogeneous space $`\dot H^{1/2}` itself; the estimate on
$`L^2` data with finite $`\dot H^{1/2}` seminorm is the motivation for the general statement that
the free heat flow of data in the critical space $`\dot H^{1/2}(\mathbb{R}^3)` lies in
$`L^4(0,\infty; \dot H^1)`, the space in which the Navier–Stokes equations are solved by a
fixed-point argument. Both estimates are invariant under the scaling $`f \mapsto f(\lambda\cdot)`,
$`t \mapsto \lambda^2 t`.

The $`L^4` estimate comes from the pointwise-in-time bound
$`|e^{t\Delta} f|^4_{\dot H^{s+1/2}} \le |f|^2_{\dot H^s} |e^{2t\Delta} f|^2_{\dot H^{s+1}}`
({forward}`TauCeti.eHomogeneousSobolevNorm_heatSemigroup_pow_four_le`), the Cauchy–Schwarz
inequality on the Fourier side, integrated in time with the energy identity at viscosity $`2\nu`.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 5: the Fujita–Kato theorem in $`L^4(0,T; \dot H^1)`.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, AMS, 2022, Theorem 5.4: the Fujita–Kato theorem in
  $`C([0,T]; \dot H^{1/2}) \cap L^4(0,T; \dot H^1)`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set
open scoped ENNReal NNReal FourierTransform

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- *The homogeneous seminorms of the heat flow on the Fourier side.* For $`s \ge 0`,
$`|e^{t\Delta} f|^2_{\dot H^s} = \int (2\pi\|\xi\|)^{2s} \exp(-8\pi^2 t\|\xi\|^2) \|\mathcal{F} f(\xi)\|^2\,d\xi`.
-/
theorem eHomogeneousSobolevNorm_heatSemigroup_sq {s : ℝ} (hs : 0 ≤ s) (t : ℝ≥0)
    (f : Lp F 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) s ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * s) *
        ENNReal.ofReal (exp (-(8 * π ^ 2 * t * ‖ξ‖ ^ 2))) *
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [Lp.eHomogeneousSobolevNorm_sq hs]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_fourier_heatSemigroup t f] with ξ hξ
  rw [hξ, eNorm_smul, Real.eNorm_of_nonneg (exp_pos _).le, mul_pow,
    ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul, ← mul_assoc]
  congr 4
  push_cast
  ring

/-- The $`L^2` norm of a heat flow on the Fourier side:
$`\|e^{t\Delta} f\|^2 = \int \exp(-4\pi^2 t \|\xi\|^2)^2 \|\hat f(\xi)\|^2`. -/
theorem enorm_heatSemigroup_sq (t : ℝ≥0) (f : Lp F 2 (volume : Measure E)) :
    ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f‖ₑ ^ 2 =
      ∫⁻ ξ, ENNReal.ofReal (exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [← Lp.eHomogeneousSobolevNorm_zero, eHomogeneousSobolevNorm_heatSemigroup_sq le_rfl]
  refine lintegral_congr fun ξ ↦ ?_
  rw [mul_zero, ENNReal.rpow_zero, one_mul, ← exp_natCast_mul]
  congr 3
  push_cast
  ring

/-- The energy lost by a heat flow on the Fourier side:
$`\|f\|^2 - \|e^{t\Delta} f\|^2 = \int (1 - \exp(-4\pi^2 t \|\xi\|^2)^2) \|\hat f(\xi)\|^2`. -/
theorem ofReal_norm_sq_sub_norm_heatSemigroup_sq (t : ℝ≥0) (f : Lp F 2 (volume : Measure E)) :
    ENNReal.ofReal (‖f‖ ^ 2 - ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (1 - exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) ^ 2) *
        ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  have hsplit : ‖f‖ₑ ^ 2 = (∫⁻ ξ, ENNReal.ofReal (1 - exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) ^ 2) *
      ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2) +
        ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f‖ₑ ^ 2 := by
    rw [enorm_heatSemigroup_sq, Lp.enorm_sq_eq_lintegral_fourier,
      ← lintegral_add_left' (by fun_prop)]
    refine lintegral_congr fun ξ ↦ ?_
    have he : exp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) ^ 2 ≤ 1 :=
      pow_le_one₀ (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    rw [← add_mul, ← ENNReal.ofReal_add (sub_nonneg.2 he) (by positivity), sub_add_cancel,
      ENNReal.ofReal_one, one_mul]
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, hsplit,
    ENNReal.add_sub_cancel_right (ENNReal.pow_ne_top eNorm_ne_top)]

/-- The heat flow does not increase the homogeneous seminorms:
$`|e^{t\Delta} f|_{\dot H^s} \le |f|_{\dot H^s}`. -/
theorem eHomogeneousSobolevNorm_heatSemigroup_le (s : ℝ) (t : ℝ≥0)
    (f : Lp F 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) s ≤
      Lp.eHomogeneousSobolevNorm f s := by
  rw [Lp.eHomogeneousSobolevNorm_def, Lp.eHomogeneousSobolevNorm_def]
  refine eLpNorm_mono_ae ((by fun_prop : Measurable fun ξ : E ↦ (2 * π * ‖ξ‖) ^ s)
    |>.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [coeFn_fourier_heatSemigroup t f] with ξ hξ
  rw [hξ, smul_comm, norm_smul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

/-- *Smoothing of the heat flow in homogeneous seminorms.* For $`s, r \ge 0` and $`t > 0`,
$`|e^{t\Delta} f|_{\dot H^{s+r}} \le (r / (2et))^{r/2} |f|_{\dot H^s}`. The constant is the maximum
over $`\rho \ge 0` of the Fourier weight $`\rho^r \exp(-t\rho^2)`
({name}`TauCeti.isGreatest_rpow_mul_exp_neg_mul_sq`). At $`s = 0` and $`r = 1` this is
$`\|\nabla e^{t\Delta} f\|_2 \le (2et)^{-1/2} \|f\|_2`. -/
theorem eHomogeneousSobolevNorm_heatSemigroup_add_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    {t : ℝ≥0} (ht : t ≠ 0) (f : Lp F 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) (s + r) ≤
      ENNReal.ofReal ((r / (2 * exp 1 * t)) ^ (r / 2)) * Lp.eHomogeneousSobolevNorm f s := by
  have hconst : ((r / (2 * exp 1 * t)) ^ (r / 2)) ^ 2 = (r / (exp 1 * (2 * t))) ^ r := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1
    · ring
    · push_cast
      ring
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← ENNReal.ofReal_pow (by positivity),
    hconst, eHomogeneousSobolevNorm_heatSemigroup_sq (by positivity),
    Lp.eHomogeneousSobolevNorm_sq hs, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun ξ ↦ ?_
  -- The weight gained from `r` derivatives is `y^r exp(-2ty)` at `y = (2π‖ξ‖)²`.
  have hexp : 8 * π ^ 2 * t * ‖ξ‖ ^ 2 = 2 * t * (2 * π * ‖ξ‖) ^ 2 := by ring
  have hpow : (2 * π * ‖ξ‖) ^ (2 * r) = ((2 * π * ‖ξ‖) ^ 2) ^ r := by
    rw [rpow_mul (by positivity), rpow_two]
  rw [← mul_assoc, mul_add, ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    mul_assoc (_ ^ (2 * s)), mul_comm (_ ^ (2 * s)), hexp,
    ENNReal.ofReal_rpow_of_nonneg (p := 2 * r) (by positivity) (by positivity), hpow,
    ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact rpow_mul_exp_neg_mul_le (by positivity) hr (by positivity)

/-- The time integral of the Fourier weight of $`|e^{\nu t\Delta} f|^2_{\dot H^{s+1}}` at a
frequency of size $`r > 0`:
$`\int_0^\infty (2\pi r)^{2(s+1)} \exp(-8\pi^2\nu t r^2)\,dt = (2\pi r)^{2s} / (2\nu)`. -/
private theorem lintegral_Ioi_weight_mul_exp_eq {ν s : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * r) ^ (2 * (s + 1)) *
        ENNReal.ofReal (exp (-(8 * π ^ 2 * (ν * t) * r ^ 2))) =
      ENNReal.ofReal (2 * ν)⁻¹ * ENNReal.ofReal (2 * π * r) ^ (2 * s) := by
  have hc : 0 < 8 * π ^ 2 * ν * r ^ 2 := by positivity
  have hexp (t : ℝ) : -(8 * π ^ 2 * (ν * t) * r ^ 2) = -(8 * π ^ 2 * ν * r ^ 2) * t := by ring
  have hpow : 2 * (s + 1) = 2 * s + 2 := by ring
  simp_rw [hexp]
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_Ioi_ofReal_exp_neg_mul hc, hpow,
    ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_two, ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (by positivity), mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  congr 2
  field_simp
  ring

/-- The time integral of $`|e^{\nu t\Delta} f|^2_{\dot H^{s+1}}` as a frequency integral of the time
integrals of the Fourier weights. -/
private theorem lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq_lintegral {ν s : ℝ}
    (hν : 0 < ν) (hs : 0 ≤ s) (f : Lp F 2 (volume : Measure E)) :
    ∫⁻ t in Ioi 0, Lp.eHomogeneousSobolevNorm
        (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (ν * t).toNNReal f) (s + 1) ^ 2 =
      ∫⁻ ξ, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * (s + 1)) *
        ENNReal.ofReal (exp (-(8 * π ^ 2 * (ν * t) * ‖ξ‖ ^ 2)))) *
          ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [eHomogeneousSobolevNorm_heatSemigroup_sq (by positivity),
      Real.coe_toNNReal _ (mul_pos hν ht).le]]
  rw [lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun ξ ↦ lintegral_mul_const _ (by fun_prop)

/-- *The energy inequality for the heat flow in homogeneous seminorms.* For $`\nu > 0`, $`s \ge 0`
and $`f \in L^2(E; F)`,
$`\int_0^\infty |e^{\nu t\Delta} f|^2_{\dot H^{s+1}}\,dt \le |f|^2_{\dot H^s} / (2\nu)`. This holds
in every dimension; in dimension at least one it is an equality
({forward}`TauCeti.lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq`). -/
theorem lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_le {ν s : ℝ} (hν : 0 < ν)
    (hs : 0 ≤ s) (f : Lp F 2 (volume : Measure E)) :
    ∫⁻ t in Ioi 0, Lp.eHomogeneousSobolevNorm
        (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (ν * t).toNNReal f) (s + 1) ^ 2 ≤
      ENNReal.ofReal (2 * ν)⁻¹ * Lp.eHomogeneousSobolevNorm f s ^ 2 := by
  rw [lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq_lintegral hν hs,
    Lp.eHomogeneousSobolevNorm_sq hs, ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun ξ ↦ ?_
  rw [← mul_assoc]
  gcongr
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 2 * (s + 1))]
  · exact (lintegral_Ioi_weight_mul_exp_eq hν hs (norm_pos_iff.2 hξ)).le

/-- *The energy identity for the heat flow in homogeneous seminorms.* For $`\nu > 0`, $`s \ge 0` and
$`f \in L^2(E; F)` on a space of dimension at least one,
$`\int_0^\infty |e^{\nu t\Delta} f|^2_{\dot H^{s+1}}\,dt = |f|^2_{\dot H^s} / (2\nu)`. At $`s = 0`
this is $`\int_0^\infty \|\nabla e^{\nu t\Delta} f\|^2_2\,dt = \|f\|^2_2 / (2\nu)`. -/
theorem lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq [Nontrivial E] {ν s : ℝ}
    (hν : 0 < ν) (hs : 0 ≤ s) (f : Lp F 2 (volume : Measure E)) :
    ∫⁻ t in Ioi 0, Lp.eHomogeneousSobolevNorm
        (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (ν * t).toNNReal f) (s + 1) ^ 2 =
      ENNReal.ofReal (2 * ν)⁻¹ * Lp.eHomogeneousSobolevNorm f s ^ 2 := by
  rw [lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_eq_lintegral hν hs,
    Lp.eHomogeneousSobolevNorm_sq hs, ← lintegral_const_mul' _ _ (by finiteness)]
  have h0 : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
    simp [ae_iff]
  refine lintegral_congr_ae (h0.mono fun ξ hξ ↦ ?_)
  dsimp only
  rw [lintegral_Ioi_weight_mul_exp_eq hν hs (norm_pos_iff.2 hξ), mul_assoc]

/-- *The pointwise-in-time bound behind the $`L^4` estimate.* For $`s \ge 0` and $`t \ge 0`,
$`|e^{t\Delta} f|^4_{\dot H^{s+1/2}} \le |f|^2_{\dot H^s} |e^{2t\Delta} f|^2_{\dot H^{s+1}}`. -/
theorem eHomogeneousSobolevNorm_heatSemigroup_pow_four_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ≥0)
    (f : Lp F 2 (volume : Measure E)) :
    Lp.eHomogeneousSobolevNorm (heatSemigroup (p := 2) ENNReal.ofNat_ne_top t f) (s + 1 / 2) ^ 4 ≤
      Lp.eHomogeneousSobolevNorm f s ^ 2 *
        Lp.eHomogeneousSobolevNorm
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (2 * t) f) (s + 1) ^ 2 := by
  have h4 (x : ℝ≥0∞) : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [h4, eHomogeneousSobolevNorm_heatSemigroup_sq (by positivity),
    eHomogeneousSobolevNorm_heatSemigroup_sq (by positivity), Lp.eHomogeneousSobolevNorm_sq hs]
  refine MeasureTheory.sq_lintegral_le (by fun_prop) (by fun_prop)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have he : ENNReal.ofReal (exp (-(8 * π ^ 2 * t * ‖ξ‖ ^ 2))) ^ 2 =
      ENNReal.ofReal (exp (-(8 * π ^ 2 * ((2 * t : ℝ≥0) : ℝ) * ‖ξ‖ ^ 2))) := by
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_natCast_mul]
    congr 2
    push_cast
    ring
  have hw : (ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * (s + 1 / 2))) ^ 2 =
      ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * s) *
        ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 * (s + 1)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    congr 1
    ring
  rw [mul_pow, mul_pow, he, hw]
  exact le_of_eq (by ring)

/-- *The $`L^4`-in-time estimate for the heat flow in homogeneous seminorms.* For $`\nu > 0`,
$`s \ge 0` and $`f \in L^2(E; F)`,
$`\int_0^\infty |e^{\nu t\Delta} f|^4_{\dot H^{s+1/2}}\,dt \le |f|^4_{\dot H^s} / (4\nu)`. At
$`s = 1/2` this is the linear estimate of the Fujita–Kato theorem,
$`\|e^{\nu t\Delta} u_0\|_{L^4(0,\infty; \dot H^1)} \le (4\nu)^{-1/4} |u_0|_{\dot H^{1/2}}`. -/
theorem lintegral_eHomogeneousSobolevNorm_heatSemigroup_pow_four_le {ν s : ℝ} (hν : 0 < ν)
    (hs : 0 ≤ s) (f : Lp F 2 (volume : Measure E)) :
    ∫⁻ t in Ioi 0, Lp.eHomogeneousSobolevNorm
        (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (ν * t).toNNReal f) (s + 1 / 2) ^ 4 ≤
      ENNReal.ofReal (4 * ν)⁻¹ * Lp.eHomogeneousSobolevNorm f s ^ 4 := by
  rcases eq_or_ne (Lp.eHomogeneousSobolevNorm f s) ∞ with hf | hf
  · simp [hf, ENNReal.top_pow, hν]
  calc _ ≤ ∫⁻ t in Ioi 0, Lp.eHomogeneousSobolevNorm f s ^ 2 * Lp.eHomogeneousSobolevNorm
          (heatSemigroup (p := 2) ENNReal.ofNat_ne_top (2 * ν * t).toNNReal f) (s + 1) ^ 2 := by
        refine lintegral_mono fun t ↦ ?_
        rw [mul_assoc, Real.toNNReal_mul zero_le_two, Real.toNNReal_ofNat]
        exact eHomogeneousSobolevNorm_heatSemigroup_pow_four_le hs _ f
    _ ≤ Lp.eHomogeneousSobolevNorm f s ^ 2 *
          (ENNReal.ofReal (2 * (2 * ν))⁻¹ * Lp.eHomogeneousSobolevNorm f s ^ 2) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
        exact lintegral_eHomogeneousSobolevNorm_heatSemigroup_sq_le (by positivity) hs f
    _ = _ := by
        rw [mul_left_comm, ← pow_add, ← mul_assoc]
        norm_num

end TauCeti
