/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.HomogeneousSobolev
public import TauCeti.Analysis.PDE.Wave.TimeExponentTwo
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Strichartz estimates for the wave equation with the homogeneous Sobolev seminorm

On a nontrivial finite-dimensional real inner product space $`E` of dimension $`n`, let
$`D = \sqrt{-\Delta}`, let $`W_+(t) = \exp(itD)` be the half-wave propagator
({name}`TauCeti.halfWavePropagator`) and $`W_-(t) = W_+(-t)`. Let $`(q, r)` be wave-admissible,
$`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 \le q \le \infty` and $`r < \infty`, and let
$`\gamma = n / 2 - n / r - 1 / q` be its scaling-critical regularity. This file proves the
*Strichartz estimates on the whole time line with data in $`\dot H^{\gamma}`*, measured by the
Fourier-side seminorm $`|f|_{\dot H^{\gamma}} = \| \|2\pi\xi\|^{\gamma} \mathcal{F} f \|_{L^2}`
({name}`MeasureTheory.Lp.eHomogeneousSobolevNorm`): for all $`f, g \in L^2(E)`,

* $`\|W_\pm(t) f\|_{L^q_t L^r_x} \le C |f|_{\dot H^{\gamma}}`;
* $`\|\cos(tD) f + D^{-1} \sin(tD) g\|_{L^q_t L^r_x} \le C (|f|_{\dot H^{\gamma}} + |g|_{\dot H^{\gamma - 1}})`
  for the solution of the free wave equation $`\partial_t^2 u = \Delta u` with $`u(0) = f` and
  $`\partial_t u(0) = g`;
* the same bound on every interval of times containing $`0` for every strong solution of the free
  equation, with $`f = u(0)` and $`g = \partial_t u(0)`, and a constant independent of the interval.

For $`2 \le q < \infty` these are
{forward}`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm` and its
companions, and for the pairs $`(\infty, r)`, $`2 \le r < \infty`, where $`\gamma = n / 2 - n / r`,
they are the versions with {lit}`top` in the name, such as
{forward}`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`. At
$`q = 2` admissibility forces $`n \ge 4`, and the pairs $`(2, r)` include the Keel–Tao endpoint
$`r = 2 (n - 1) / (n - 3)`. At the energy pair $`(\infty, 2)` the regularity is $`\gamma = 0`, and
$`|f|_{\dot H^0} = \|f\|_2`. These are the estimates of Tao, Theorem 2.6, for finite $`r`. No
constant depends on $`f` or $`g`; the seminorms may be infinite, in which case the bounds are void.
At $`r = \infty` the Besov estimates of {module}`TauCeti.Analysis.PDE.Wave.HomogeneousStrichartz`
remain the statement, since $`\dot H^{n/2}` is not contained in $`L^{\infty}`; in the plane the
bound at $`(\infty, \infty)` with $`|f|_{\dot H^1}` fails
({name (scope := "TauCeti.Analysis.PDE.Wave.Sobolev.Sharpness")}`TauCeti.not_exists_eLpNorm_top_eLpNorm_top_halfWavePropagator_le_eHomogeneousSobolevNorm`).

## The argument

The same estimates with the Littlewood–Paley form $`(\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}` of
the norm on the right are {module}`TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz` and, at $`q = 2`,
{module}`TauCeti.Analysis.PDE.Wave.TimeExponentTwo`, for the cutoffs of any bump function. By
Plancherel's theorem that form is bounded by $`C |f|_{\dot H^{\gamma}}`
({name}`ContDiffBump.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm`), since the cutoff at scale
$`2^j` lives where $`2\pi\|\xi\| \approx 2^j`.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), Section 6.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q : ℝ≥0} {r : ℝ≥0∞}

/-- A bound by the Littlewood–Paley form of the $`\dot H^s` norm, for the cutoffs of a bump function
{lean}`φ`, is a bound by the seminorm $`|f|_{\dot H^s}`. -/
private theorem exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow
    {X : Lp ℂ 2 (volume : Measure E) → ℝ≥0∞} {s : ℝ} (φ : ContDiffBump (0 : E))
    (h : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f, X f ≤ C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
        ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) :
    ∃ C : ℝ≥0, ∀ f, X f ≤ C * Lp.eHomogeneousSobolevNorm f s := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C₁, hC₁⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) s
  have hm (j : ℤ) := (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine ⟨C * C₁, fun f ↦ (hC _ hm f).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact hC₁ _ hm f

/-- The two-datum form of {name}`exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow`: a bound
by the sum of the Littlewood–Paley forms of the $`\dot H^s` and $`\dot H^{s'}` norms of two data is
a bound by $`|f|_{\dot H^s} + |g|_{\dot H^{s'}}`. -/
private theorem exists_le_mul_eHomogeneousSobolevNorm_add_of_le_tsum_sq_rpow
    {X : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E) → ℝ≥0∞} {s s' : ℝ}
    (φ : ContDiffBump (0 : E))
    (h : ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g, X f g ≤ C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s) *
          ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
        (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ s') *
          ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ))) :
    ∃ C : ℝ≥0, ∀ f g, X f g ≤
      C * (Lp.eHomogeneousSobolevNorm f s + Lp.eHomogeneousSobolevNorm g s') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C₁, hC₁⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) s
  obtain ⟨C₂, hC₂⟩ := φ.exists_tsum_sq_rpow_le_mul_eHomogeneousSobolevNorm (F := ℂ) s'
  have hm (j : ℤ) := (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine ⟨C * (C₁ + C₂), fun f g ↦ (hC _ hm f g).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  calc _ ≤ C₁ * Lp.eHomogeneousSobolevNorm f s + C₂ * Lp.eHomogeneousSobolevNorm g s' :=
        add_le_add (hC₁ _ hm f) (hC₂ _ hm g)
    _ ≤ (C₁ + C₂ : ℝ≥0) * Lp.eHomogeneousSobolevNorm f s +
          (C₁ + C₂ : ℝ≥0) * Lp.eHomogeneousSobolevNorm g s' := by
        gcongr
        exacts [le_self_add, le_add_self]
    _ = _ := (mul_add _ _ _).symm

/-- The bump function equal to $`1` on the unit ball and supported in the ball of radius $`2`, used
to transfer the Littlewood–Paley form of the estimates. -/
private def bump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-! ### Pairs with finite time exponent -/

/-- *The Strichartz estimate for the half-wave propagator with the $`\dot H^{\gamma}` seminorm.* Let
{lean}`E` be nontrivial of dimension $`n`, let $`(q, r)` be wave-admissible,
$`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 \le q < \infty` and $`r < \infty`, and let
$`\gamma = n / 2 - n / r - 1 / q`. There is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(t) f\|_{L^q_t L^r_x} \le C |f|_{\dot H^{\gamma}}`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm [Nontrivial E]
    (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) := by
  rcases hq.lt_or_eq with hq | rfl
  · exact exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
      (bump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow hq hqr hr)
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ ↦ by simp [eLpNorm_exponent_zero, AEEqFun.aestronglyMeasurable]⟩
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, div_self (two_ne_zero (α := ℝ))] at hqr ⊢
  have hn : 3 < Module.finrank ℝ E := by
    exact_mod_cast three_lt_of_le_endpoint_of_ne_top (Nat.one_le_cast.2 Module.finrank_pos) hr0
      hr hqr
  exact exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow_of_le_endpoint hn hqr hr)

/-- *The Strichartz estimate for the backward half-wave propagator with the $`\dot H^{\gamma}`
seminorm.* Under the hypotheses of
{name}`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, for
$`W_-(t) = W_+(-t)` there is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(-t) f\|_{L^q_t L^r_x} \le C |f|_{\dot H^{\gamma}}`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_neg_le_eHomogeneousSobolevNorm [Nontrivial E]
    (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) q volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm hq hqr hr
  exact ⟨C, fun f ↦ ((continuous_phasePropagator_apply _ f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_comp_neg).trans_le (hC f)⟩

/-- *The Strichartz estimate for the free wave equation with the
$`\dot H^{\gamma} \times \dot H^{\gamma - 1}` seminorms.* Under the hypotheses of
{name}`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is $`C`
such that for all $`f, g \in L^2(E)`, the solution $`u(t) = \cos(tD) f + D^{-1} \sin(tD) g` of
$`\partial_t^2 u = \Delta u` with $`u(0) = f` and $`\partial_t u(0) = g` satisfies

$`\|u\|_{L^q_t L^r_x} \le C (|f|_{\dot H^{\gamma}} + |g|_{\dot H^{\gamma - 1}})`. -/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm
    [Nontrivial E] (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) q
          volume ≤
        C * (Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) +
          Lp.eHomogeneousSobolevNorm g ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) :=
  exists_le_mul_eHomogeneousSobolevNorm_add_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow_of_two_le
      hq hqr hr)

/-- *The Strichartz estimate for strong solutions of the free wave equation with the
$`\dot H^{\gamma} \times \dot H^{\gamma - 1}` seminorms.* Under the hypotheses of
{name}`TauCeti.exists_eLpNorm_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is $`C`
such that for every interval $`I` containing $`0`, every strong solution $`u` of
$`\partial_t^2 u = \Delta u` on $`I`, with velocity $`u'`, satisfies

$`\|u\|_{L^q(I; L^r_x)} \le C (|u(0)|_{\dot H^{\gamma}} + |u'(0)|_{\dot H^{\gamma - 1}})`. -/
theorem exists_eLpNorm_eLpNorm_le_eHomogeneousSobolevNorm_of_isWaveSolutionOn [Nontrivial E]
    (hq : 2 ≤ q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) q (volume.restrict s) ≤
          C * (Lp.eHomogeneousSobolevNorm (u 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) +
            Lp.eHomogeneousSobolevNorm (u' 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm hq
      hqr hr
  exact ⟨C, fun s _ h0 u u' u'' hu ↦ (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC _ _)⟩

/-! ### The pairs $`(\infty, r)` -/

/-- *The Strichartz estimate for the half-wave propagator at the pairs $`(\infty, r)` with the
$`\dot H^{\gamma}` seminorm.* Let {lean}`E` be nontrivial of dimension $`n`, let $`2 \le r < \infty`
and let $`\gamma = n / 2 - n / r`. There is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(t) f\|_{L^\infty_t L^r_x} \le C |f|_{\dot H^{\gamma}}`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm [Nontrivial E]
    (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) ∞ volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) :=
  exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow hr2 hr)

/-- *The Strichartz estimate for the backward half-wave propagator at the pairs $`(\infty, r)` with
the $`\dot H^{\gamma}` seminorm.* Under the hypotheses of
{name}`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, for
$`W_-(t) = W_+(-t)` there is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(-t) f\|_{L^\infty_t L^r_x} \le C |f|_{\dot H^{\gamma}}`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_eHomogeneousSobolevNorm
    [Nontrivial E] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) ∞ volume ≤
        C * Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) :=
  exists_le_mul_eHomogeneousSobolevNorm_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_tsum_sq_rpow hr2 hr)

/-- *The Strichartz estimate for the free wave equation at the pairs $`(\infty, r)` with the
$`\dot H^{\gamma} \times \dot H^{\gamma - 1}` seminorms.* Under the hypotheses of
{name}`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is
$`C` such that for all $`f, g \in L^2(E)`, the solution $`u(t) = \cos(tD) f + D^{-1} \sin(tD) g` of
$`\partial_t^2 u = \Delta u` with $`u(0) = f` and $`\partial_t u(0) = g` satisfies

$`\|u\|_{L^\infty_t L^r_x} \le C (|f|_{\dot H^{\gamma}} + |g|_{\dot H^{\gamma - 1}})`. -/
theorem
    exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm
    [Nontrivial E] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f g : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) ∞
          volume ≤
        C * (Lp.eHomogeneousSobolevNorm f ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal) +
          Lp.eHomogeneousSobolevNorm g ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1)) :=
  exists_le_mul_eHomogeneousSobolevNorm_add_of_le_tsum_sq_rpow bump
    (bump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow hr2
      hr)

/-- *The Strichartz estimate at the pairs $`(\infty, r)` for strong solutions of the free wave
equation with the $`\dot H^{\gamma} \times \dot H^{\gamma - 1}` seminorms.* Under the hypotheses of
{name}`TauCeti.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_eHomogeneousSobolevNorm`, there is
$`C` such that for every interval $`I` containing $`0`, every strong solution $`u` of
$`\partial_t^2 u = \Delta u` on $`I`, with velocity $`u'`, satisfies

$`\|u\|_{L^\infty(I; L^r_x)} \le C (|u(0)|_{\dot H^{\gamma}} + |u'(0)|_{\dot H^{\gamma - 1}})`. -/
theorem exists_eLpNorm_top_eLpNorm_le_eHomogeneousSobolevNorm_of_isWaveSolutionOn [Nontrivial E]
    (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) ∞ (volume.restrict s) ≤
          C * (Lp.eHomogeneousSobolevNorm (u 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal) +
            Lp.eHomogeneousSobolevNorm (u' 0) ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_eHomogeneousSobolevNorm
      (E := E) hr2 hr
  exact ⟨C, fun s _ h0 u u' u'' hu ↦ (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC _ _)⟩

end TauCeti
