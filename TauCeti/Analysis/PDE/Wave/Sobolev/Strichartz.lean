/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Energy
public import TauCeti.Analysis.PDE.Wave.Strichartz
import TauCeti.Analysis.PDE.Strichartz.LittlewoodPaley
import TauCeti.Analysis.PDE.Wave.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Strichartz estimates for the wave equation with homogeneous Sobolev data

On a nontrivial real inner product space $`E` of dimension $`n`, let $`D = \sqrt{-\Delta}`, let
$`W_+(t) = \exp(itD)` be the half-wave propagator ({name}`TauCeti.halfWavePropagator`), and let
$`P_j`, $`j \in \mathbb{Z}`, be the $`L^2` Fourier multipliers with the homogeneous Littlewood–Paley
cutoffs $`\psi_j` ({name}`ContDiffBump.littlewoodPaley`), supported where $`\|\xi\| \approx 2^j`, as
symbols. Let $`(q, r)` be wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with
$`2 < q < \infty` and $`r < \infty`, and let $`\gamma = n / 2 - n / r - 1 / q` be its
scaling-critical regularity. This file proves the *Strichartz estimates on the whole time line* with
data in the homogeneous Sobolev spaces $`\dot H^\gamma`, whose norm enters in its Littlewood–Paley
form $`(\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`:

* $`\|W_+(t) f\|_{L^q_t L^r_x} \le C (\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`, and the same
  estimate for the backward propagator $`W_-(t) = W_+(-t)`;
* $`\|\cos(tD) f + D^{-1} \sin(tD) g\|_{L^q_t L^r_x}`
  $`\le C ((\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2} + (\sum_j 2^{2j(\gamma - 1)} \|P_j g\|_2^2)^{1/2})`
  for the solution of the free wave equation $`\partial_t^2 u = \Delta u` with data $`u(0) = f` and
  $`\partial_t u(0) = g`, together with the estimates for $`\cos(tD)` and $`D^{-1} \sin(tD)`
  separately. Every strong solution of the free equation on an interval of times containing $`0`
  agrees there with this solution for $`f = u(0)` and $`g = \partial_t u(0)`, so it satisfies the
  estimate on that interval, with a constant independent of the interval.

All these estimates also hold at the pairs $`q = 2`, $`2 (n - 1) / (n - 3) \le r < \infty` in
dimension $`n \ge 4`; they are proved in
{module -checked}`TauCeti.Analysis.PDE.Wave.TimeExponentTwo`. All five estimates also hold in mixed
norm at the pairs $`(\infty, r)` with $`2 \le r < \infty`, with $`\gamma = n / 2 - n / r`; there
they bound the $`L^r` norms of the free waves uniformly in time, as the Sobolev embedding
$`\dot H^\gamma \subseteq L^r` predicts. With those, these are the estimates of Tao, Theorem 2.6,
for finite $`r`. The square sums are at most the $`\dot B^\gamma_{2,1}` and
$`\dot B^{\gamma - 1}_{2,1}` norms of
{module -checked}`TauCeti.Analysis.PDE.Wave.HomogeneousStrichartz`, so for $`r < \infty` these
estimates are stronger. At $`r = \infty` the Littlewood–Paley inequality is not available, and the
Besov estimates remain the statement there; in particular the false embedding
$`\dot H^{n/2} \subseteq L^\infty` is not asserted.

## The argument

The frequency-localized estimates
({name}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le`,
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le` and
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le`) are summed over
the blocks by {name}`ContDiffBump.exists_eLpNorm_eLpNorm_le_mul_tsum_sq_rpow`, and so are the
estimates at the pairs $`(\infty, r)`. At each time, the Littlewood–Paley inequality in $`L^r`
bounds $`\|W_+(t) f\|_r` by the $`L^r` norm of the square function
$`(\sum_j |W_+(t) P_j f|^2)^{1/2}`, since the propagators are Fourier multipliers and commute with
the blocks. Because $`q, r \ge 2`, Minkowski's inequality moves the square sum outside the $`L^r_x`
norm and then outside the $`L^q_t` norm, leaving the square sum of the frequency-localized
estimates. Strong solutions are identified with $`\cos(tD) u(0) + D^{-1} \sin(tD) \partial_t u(0)`
by Duhamel's formula, which bounds their mixed norms by those of this free solution
({name}`TauCeti.IsWaveSolutionOn.eLpNorm_eLpNorm_restrict_le`).

## Main declarations

* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`: the Strichartz
  estimate for $`W_+(t)` with data in $`\dot H^\gamma`.
* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_neg_le_tsum_sq_rpow`: the same
  estimate for $`W_-(t) = W_+(-t)`.
* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow` and
  {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum_sq_rpow`: the estimates
  for $`\cos(tD) f` with $`f \in \dot H^\gamma` and for $`D^{-1} \sin(tD) g` with
  $`g \in \dot H^{\gamma - 1}`.
* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow`:
  the Strichartz estimate for the free wave equation with data $`(f, g)`.
* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn`: the same
  estimate for every strong solution of the free wave equation on an interval of times containing
  $`0`.
* {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_tsum_sq_rpow`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum_sq_rpow`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow`
  and {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn`: the
  estimates at the pairs $`(\infty, r)`, $`2 \le r < \infty`.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), Section 6.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (φ : ContDiffBump (0 : E))
  {q : ℝ≥0} {r : ℝ≥0∞}

/-- {name}`ContDiffBump.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le` for a strongly
continuous family $`T(t)` and a wave-admissible pair $`(q, r)` with $`2 < q` and $`r < \infty`. At
$`r = 0` every mixed norm vanishes; otherwise wave-admissibility gives $`2 \le r`. -/
private theorem exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_waveAdmissible (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) (σ : ℝ)
    (T : ℝ → Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (hT : ∀ x, Continuous fun t ↦ T t x)
    (hcomm : ∀ t (n : Lp ℂ ∞ (volume : Measure E)) x,
      T t (Lp.fourierMultiplierCLM ℂ n x) = Lp.fourierMultiplierCLM ℂ n (T t x))
    (hloc : ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (T t (Lp.fourierMultiplierCLM ℂ m f)) r volume) q volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * ‖f‖ₑ) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (T t f) r volume) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ _ _ ↦ by simp [eLpNorm_exponent_zero, Lp.aestronglyMeasurable]⟩
  obtain ⟨-, -, hr2⟩ := two_le_finrank_of_waveAdmissible hq hr0 hqr Module.finrank_pos
  exact φ.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le
    (by exact_mod_cast hq.le) hr2 hr σ T (fun x ↦ (hT x).aestronglyMeasurable) hcomm hloc

/-- *The Strichartz estimate for the half-wave propagator with data in $`\dot H^\gamma`.* Let
{lean}`E` be nontrivial of dimension $`n`, let $`\psi_j` be the Littlewood–Paley cutoffs built from
{lean}`φ`, and let $`P_j` be the $`L^2` Fourier multiplier with symbol $`\psi_j`. Let $`(q, r)` be
wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 < q < \infty` and $`r < \infty`,
and let $`\gamma = n / 2 - n / r - 1 / q`. There is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(t) f\|_{L^q_t L^r_x} \le C (\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_waveAdmissible hq hqr hr _ _
    (continuous_phasePropagator_apply _)
    (fun t n x ↦ (fourierMultiplierCLM_halfWavePropagator_apply t n x).symm) <|
      φ.exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le hq
        (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm hqr

/-- *The Strichartz estimate for the backward half-wave propagator with data in $`\dot H^\gamma`.*
Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`, for
$`W_-(t) = W_+(-t)` there is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(-t) f\|_{L^q_t L^r_x} \le C (\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_neg_le_tsum_sq_rpow (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum_sq_rpow hq hqr hr
  exact ⟨C, fun m hm f ↦ ((continuous_phasePropagator_apply _ f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_comp_neg).trans_le (hC m hm f)⟩

/-- *The Strichartz estimate for $`\cos(tD)` with data in $`\dot H^\gamma`.* Let {lean}`E` be
nontrivial of dimension $`n`, let $`\psi_j` be the Littlewood–Paley cutoffs built from {lean}`φ`,
and let $`P_j` be the $`L^2` Fourier multiplier with symbol $`\psi_j`. Let $`(q, r)` be
wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 < q < \infty` and $`r < \infty`,
and let $`\gamma = n / 2 - n / r - 1 / q`. There is $`C` such that for every $`f \in L^2(E)`,

$`\|\cos(tD) f\|_{L^q_t L^r_x} \le C (\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`. -/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f) r volume) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_waveAdmissible hq hqr hr _ _
    continuous_waveCosPropagator_apply
    (fun t n x ↦ (fourierMultiplierCLM_waveCosPropagator_apply t n x).symm) <|
      φ.exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le hq
        (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm hqr

/-- *The Strichartz estimate for $`D^{-1} \sin(tD)` with data in $`\dot H^{\gamma - 1}`.* Under the
hypotheses of {name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`, there
is $`C` such that for every $`g \in L^2(E)`,

$`\|D^{-1} \sin(tD) g\|_{L^q_t L^r_x} \le C (\sum_j 2^{2j(\gamma - 1)} \|P_j g\|_2^2)^{1/2}`. -/
theorem exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum_sq_rpow (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveSinPropagator ℂ t g) r volume) q volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_waveAdmissible hq hqr hr _ _
    continuous_waveSinPropagator_apply
    (fun t n x ↦ (fourierMultiplierCLM_waveSinPropagator_apply t n x).symm) <|
      φ.exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le hq
        (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm hqr

/-- *The Strichartz estimate for the free wave equation with data in
$`\dot H^\gamma \times \dot H^{\gamma - 1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`, there is $`C` such
that for all $`f, g \in L^2(E)`, the solution $`u(t) = \cos(tD) f + D^{-1} \sin(tD) g` of
$`\partial_t^2 u = \Delta u` with $`u(0) = f` and $`\partial_t u(0) = g` satisfies

$`\|u\|_{L^q_t L^r_x} \le C ((\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2} + (\sum_j 2^{2j(\gamma - 1)} \|P_j g\|_2^2)^{1/2})`.
-/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow
    (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) q
            volume ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) := by
  obtain ⟨C₁, h₁⟩ := φ.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow hq hqr hr
  obtain ⟨C₂, h₂⟩ := φ.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum_sq_rpow hq hqr hr
  exact ⟨C₁ + C₂, fun m hm f g ↦
    eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le hq hqr (h₁ m hm f) (h₂ m hm g)⟩

/-- *The Strichartz estimate for strong solutions of the free wave equation with homogeneous Sobolev
data.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`, there is $`C` such
that for every interval $`I` containing $`0`, every strong solution $`u` of
$`\partial_t^2 u = \Delta u` on $`I`, with velocity $`u'`, satisfies

$`\|u\|_{L^q(I; L^r_x)} \le C ((\sum_j 2^{2j\gamma} \|P_j u(0)\|_2^2)^{1/2} + (\sum_j 2^{2j(\gamma - 1)} \|P_j u'(0)\|_2^2)^{1/2})`.
-/
theorem exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) q (volume.restrict s) ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) := by
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow hq hqr hr
  exact ⟨C, fun m hm s _ h0 u u' u'' hu ↦
    (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC m hm _ _)⟩

/-! ### The pairs $`(\infty, r)` with $`r < \infty` -/

section TimeExponentTop

/-- *The Strichartz estimate for the half-wave propagator at the pairs $`(\infty, r)` with data in
$`\dot H^\gamma`.* Let {lean}`E` be nontrivial of dimension $`n`, let $`\psi_j` be the
Littlewood–Paley cutoffs built from {lean}`φ`, and let $`P_j` be the $`L^2` Fourier multiplier with
symbol $`\psi_j`. Let $`2 \le r < \infty` and let $`\gamma = n / 2 - n / r`. There is $`C` such that
for every $`f \in L^2(E)`,

$`\|W_+(t) f\|_{L^\infty_t L^r_x} \le C (\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) ∞ volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le le_top hr2 hr _ _
    (fun x ↦ (continuous_phasePropagator_apply _ x).aestronglyMeasurable)
    (fun t n x ↦ (fourierMultiplierCLM_halfWavePropagator_apply t n x).symm) <|
      φ.exists_eLpNorm_top_eLpNorm_halfWavePropagator_littlewoodPaley_le hr2

/-- *The Strichartz estimate for the backward half-wave propagator at the pairs $`(\infty, r)` with
data in $`\dot H^\gamma`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`, for
$`W_-(t) = W_+(-t)` there is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(-t) f\|_{L^\infty_t L^r_x} \le C (\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_tsum_sq_rpow (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) ∞ volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow hr2 hr
  exact ⟨C, fun m hm f ↦ ((continuous_phasePropagator_apply _ f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_comp_neg).trans_le (hC m hm f)⟩

/-- *The Strichartz estimate for $`\cos(tD)` at the pairs $`(\infty, r)` with data in
$`\dot H^\gamma`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`, there is $`C`
such that for every $`f \in L^2(E)`,

$`\|\cos(tD) f\|_{L^\infty_t L^r_x} \le C (\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2}`. -/
theorem exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum_sq_rpow (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f) r volume) ∞ volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le le_top hr2 hr _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (fun t n x ↦ (fourierMultiplierCLM_waveCosPropagator_apply t n x).symm) <|
      φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_littlewoodPaley_le hr2

/-- *The Strichartz estimate for $`D^{-1} \sin(tD)` at the pairs $`(\infty, r)` with data in
$`\dot H^{\gamma - 1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`, there is $`C`
such that for every $`g \in L^2(E)`,

$`\|D^{-1} \sin(tD) g\|_{L^\infty_t L^r_x} \le C (\sum_j 2^{2j(\gamma - 1)} \|P_j g\|_2^2)^{1/2}`.
-/
theorem exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum_sq_rpow (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveSinPropagator ℂ t g) r volume) ∞ volume ≤
          C * (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le le_top hr2 hr _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (fun t n x ↦ (fourierMultiplierCLM_waveSinPropagator_apply t n x).symm) <|
      φ.exists_eLpNorm_top_eLpNorm_waveSinPropagator_littlewoodPaley_le hr2

/-- *The Strichartz estimate for the free wave equation at the pairs $`(\infty, r)` with data in
$`\dot H^\gamma \times \dot H^{\gamma - 1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`, there is $`C`
such that for all $`f, g \in L^2(E)`, the solution $`u(t) = \cos(tD) f + D^{-1} \sin(tD) g` of
$`\partial_t^2 u = \Delta u` with $`u(0) = f` and $`\partial_t u(0) = g` satisfies

$`\|u\|_{L^\infty_t L^r_x} \le C ((\sum_j 2^{2j\gamma} \|P_j f\|_2^2)^{1/2} + (\sum_j 2^{2j(\gamma - 1)} \|P_j g\|_2^2)^{1/2})`.
-/
theorem exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow
    (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) ∞
            volume ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) := by
  obtain ⟨C₁, h₁⟩ := φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum_sq_rpow hr2 hr
  obtain ⟨C₂, h₂⟩ := φ.exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum_sq_rpow hr2 hr
  exact ⟨C₁ + C₂, fun m hm f g ↦
    eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le le_top
      (one_le_two.trans hr2) (h₁ m hm f) (h₂ m hm g)⟩

/-- *The Strichartz estimate at the pairs $`(\infty, r)` for strong solutions of the free wave
equation with homogeneous Sobolev data.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum_sq_rpow`, there is $`C`
such that for every interval $`I` containing $`0`, every strong solution $`u` of
$`\partial_t^2 u = \Delta u` on $`I`, with velocity $`u'`, satisfies

$`\|u\|_{L^\infty(I; L^r_x)} \le C ((\sum_j 2^{2j\gamma} \|P_j u(0)\|_2^2)^{1/2} + (\sum_j 2^{2j(\gamma - 1)} \|P_j u'(0)\|_2^2)^{1/2})`.
-/
theorem exists_eLpNorm_top_eLpNorm_le_tsum_sq_rpow_of_isWaveSolutionOn (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) ∞ (volume.restrict s) ≤
          C * ((∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ) +
            (∑' j : ℤ, (ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ) ^ 2) ^ (2⁻¹ : ℝ)) := by
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum_sq_rpow hr2 hr
  exact ⟨C, fun m hm s _ h0 u u' u'' hu ↦
    (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC m hm _ _)⟩

end TimeExponentTop

end ContDiffBump
