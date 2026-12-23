/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Energy
public import TauCeti.Analysis.PDE.Wave.Strichartz
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.PDE.Strichartz.LittlewoodPaley
import TauCeti.Analysis.PDE.Wave.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Strichartz estimates for the wave equation with Besov data

On a nontrivial real inner product space $`E` of dimension $`n`, let $`D = \sqrt{-\Delta}`, let
$`W_+(t) = \exp(itD)` be the half-wave propagator ({name}`TauCeti.halfWavePropagator`), and let
$`P_j`, $`j \in \mathbb{Z}`, be the $`L^2` Fourier multipliers with the homogeneous Littlewood–Paley
cutoffs $`\psi_j` ({name}`ContDiffBump.littlewoodPaley`), supported where $`\|\xi\| \approx 2^j`, as
symbols. Let $`(q, r)` be wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with
$`2 < q < \infty`, and let $`\gamma = n / 2 - n / r - 1 / q` be its scaling-critical regularity.
This file proves the *Strichartz estimates on the whole time line* with data in homogeneous Besov
spaces, written through the blocks of the data:

* $`\|W_+(t) f\|_{L^q_t L^r_x} \le C \sum_j 2^{j\gamma} \|P_j f\|_2`, in mixed norm and in weak
  form, that is tested against $`G \in L^{q'}_t L^{r'}_x`, and the same estimates for the backward
  propagator $`W_-(t) = W_+(-t)`;
* $`\|\cos(tD) f + D^{-1} \sin(tD) g\|_{L^q_t L^r_x} \le C \left(\sum_j 2^{j\gamma} \|P_j f\|_2 + \sum_j 2^{j(\gamma - 1)} \|P_j g\|_2\right)`
  for the solution of the free wave equation $`\partial_t^2 u = \Delta u` with data $`u(0) = f` and
  $`\partial_t u(0) = g`, together with the estimates for $`\cos(tD)` and $`D^{-1} \sin(tD)`
  separately. Every strong solution of the free equation on an interval of times containing $`0`
  agrees there with this solution for $`f = u(0)` and $`g = \partial_t u(0)`, so it satisfies the
  estimate on that interval, with a constant independent of the interval.

The same estimates hold in mixed norm at the pairs $`(\infty, r)` with $`2 \le r \le \infty`, which
are all wave-admissible, with $`\gamma = n / 2 - n / r`; at $`(\infty, \infty)` this is
$`\gamma = n / 2`. In dimension $`n \ge 4` they also hold in mixed norm at the wave-admissible pairs
$`(2, r)`, that is $`2 (n - 1) / (n - 3) \le r \le \infty`, with $`\gamma = n / 2 - n / r - 1 / 2`;
these are proved in {module -checked}`TauCeti.Analysis.PDE.Wave.TimeExponentTwo`.

The right-hand sides are the norms of the data in $`\dot B^{\gamma}_{2,1}` and
$`\dot B^{\gamma - 1}_{2,1}`. Since these are $`\mathcal{l}^1` sums over the blocks rather than
square functions, the pairs with $`r = \infty` are covered.

## The argument

For the half-wave propagator in weak form, the frequency-localized dual estimate
({name}`ContDiffBump.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le`) bounds the
blocks of $`g = \int W_+(-t) G(t) \, dt`: since the blocks commute with the propagator,
$`P_k g = \int W_+(-t) P_k G(t) \, dt`, and
$`\|P_k g\|_2 \le C 2^{k\gamma} \|G\|_{L^{q'}_t L^{r'}_x}` uniformly in $`k`. That is,
$`g \in \dot B^{-\gamma}_{2,\infty}`. The pairing
$`\int \langle W_+(t) f, G(t) \rangle \, dt = \langle f, g \rangle` of $`f` with $`g` is then
bounded by the duality of the dyadic $`\mathcal{l}^1` and $`\mathcal{l}^{\infty}` norms
({name}`ContDiffBump.exists_enorm_inner_le_mul_tsum`).

For the mixed-norm forms, the frequency-localized mixed-norm estimates for $`W_+(t)`, $`\cos(tD)`
and $`D^{-1} \sin(tD)`
({name}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le`,
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le` and
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le`) are summed over
the blocks by Minkowski's inequality, {name}`ContDiffBump.exists_eLpNorm_eLpNorm_le_mul_tsum`, and
so are the estimates at the pairs $`(\infty, r)` for all three propagators. The estimate for
$`W_-(t)` follows by reversing time. The duality argument does not apply to $`D^{-1} \sin(tD)`
directly: its norm grows like $`|t|`, so $`\int D^{-1} \sin(tD) G(t) \, dt` need not exist for
integrable $`G`. Strong solutions are identified with
$`\cos(tD) u(0) + D^{-1} \sin(tD) \partial_t u(0)` by Duhamel's formula
({name}`TauCeti.IsWaveSolutionOn.eq_waveCosPropagator_add_waveSinPropagator_add_integral`).

## Main declarations

* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum` and
  {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_neg_le_tsum`: the Strichartz
  estimates for $`W_+(t)` and $`W_-(t)` with data in $`\dot B^{\gamma}_{2,1}`, in mixed norm.
* {forward}`ContDiffBump.exists_enorm_integral_inner_halfWavePropagator_le_tsum`: the Strichartz
  estimate for $`W_+(t)` with data in $`\dot B^{\gamma}_{2,1}`, in weak form.
* {forward}`ContDiffBump.exists_enorm_integral_inner_halfWavePropagator_neg_le_tsum`: the same
  estimate for $`W_-(t) = W_+(-t)`.
* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum` and
  {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum`: the estimates for
  $`\cos(tD) f` with $`f \in \dot B^{\gamma}_{2,1}` and for $`D^{-1} \sin(tD) g` with
  $`g \in \dot B^{\gamma - 1}_{2,1}`.
* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum`:
  the Strichartz estimate for the free wave equation with data $`(f, g)`.
* {forward}`ContDiffBump.exists_eLpNorm_eLpNorm_le_tsum_of_isWaveSolutionOn`: the same estimate for
  every strong solution of the free wave equation on an interval of times containing $`0`.
* {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_tsum`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum`,
  {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum`
  and {forward}`ContDiffBump.exists_eLpNorm_top_eLpNorm_le_tsum_of_isWaveSolutionOn`: the estimates
  at the pairs $`(\infty, r)`.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), Section 6.
-/

public section

open scoped ENNReal NNReal InnerProductSpace
open MeasureTheory TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (φ : ContDiffBump (0 : E))
  {p q : ℝ≥0} {r r' : ℝ≥0∞} [r'.HolderConjugate r]

/-- *The Strichartz estimate for the half-wave propagator with data in $`\dot B^{\gamma}_{2,1}`*, in
weak form. Let {lean}`E` be nontrivial of dimension $`n`, let $`\psi_j` be the Littlewood–Paley
cutoffs built from {lean}`φ`, and let $`P_j` be the $`L^2` Fourier multiplier with symbol $`\psi_j`.
Let $`(q, r)` be wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 < q < \infty`,
let {lean}`p` and {lean}`r'` be the Hölder conjugates of {lean}`q` and {lean}`r`, and let
$`\gamma = n / 2 - n / r - 1 / q`. There is $`C` such that for every $`f \in L^2(E)` and every
almost everywhere strongly measurable $`G : \mathbb{R} \to L^2(E)` for which
$`t \mapsto W_+(-t) G(t)` is integrable,

$`\left|\int \langle W_+(t) f, G(t) \rangle \, dt\right| \le C \left(\sum_j 2^{j\gamma} \|P_j f\|_2\right) \|G\|_{L^p_t L^{r'}_x}`.

This is $`\|W_+(t) f\|_{L^q_t L^r_x} \le C \|f\|_{\dot B^{\gamma}_{2,1}}` tested against $`G`. -/
theorem exists_enorm_integral_inner_halfWavePropagator_le_tsum (hq : 2 < q)
    (hpq : p.HolderConjugate q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)),
        AEStronglyMeasurable G → Integrable (fun t ↦ halfWavePropagator ℂ (-t) (G t)) →
        ‖∫ t, ⟪halfWavePropagator ℂ t f, G t⟫_ℂ‖ₑ ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨C, hC⟩ := φ.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le
    (r' := r') hq hpq hqr
  obtain ⟨K, hK⟩ := φ.exists_enorm_inner_le_mul_tsum (F := ℂ)
    ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)
  refine ⟨K * C, fun m hm f G hG hWG ↦ ?_⟩
  -- The pairing is `⟪f, g⟫` with `g = ∫ W₊(-t) G(t) dt`, since `W₊(t)* = W₊(-t)`.
  have hpair : ∫ t, ⟪halfWavePropagator ℂ t f, G t⟫_ℂ =
      ⟪f, ∫ t, halfWavePropagator ℂ (-t) (G t)⟫_ℂ := by
    rw [← integral_inner hWG f]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← adjoint_halfWavePropagator, ContinuousLinearMap.adjoint_inner_right]
  -- The blocks of `g` obey the frequency-localized dual estimate.
  have hblock : ∀ k : ℤ,
      ‖Lp.fourierMultiplierCLM ℂ (m k) (∫ t, halfWavePropagator ℂ (-t) (G t))‖ₑ ≤
        C * eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume *
          ENNReal.ofReal (((2 : ℝ) ^ k) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) := fun k ↦ by
    rw [← ContinuousLinearMap.integral_comp_comm _ hWG]
    simp only [fourierMultiplierCLM_halfWavePropagator_apply]
    refine (hC k (m k) (hm k) G hG).trans_eq ?_
    ring
  rw [hpair]
  refine (hK m hm f _ _ hblock).trans_eq ?_
  push_cast
  ring

/-- *The Strichartz estimate for the backward half-wave propagator with data in
$`\dot B^{\gamma}_{2,1}`*, in weak form: under the hypotheses of
{name}`exists_enorm_integral_inner_halfWavePropagator_le_tsum`, for $`W_-(t) = W_+(-t)`,

$`\left|\int \langle W_+(-t) f, G(t) \rangle \, dt\right| \le C \left(\sum_j 2^{j\gamma} \|P_j f\|_2\right) \|G\|_{L^p_t L^{r'}_x}`

whenever $`t \mapsto W_+(t) G(t)` is integrable. This is
$`\|W_-(t) f\|_{L^q_t L^r_x} \le C \|f\|_{\dot B^{\gamma}_{2,1}}` tested against $`G`. -/
theorem exists_enorm_integral_inner_halfWavePropagator_neg_le_tsum (hq : 2 < q)
    (hpq : p.HolderConjugate q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (f : Lp ℂ 2 (volume : Measure E)) (G : ℝ → Lp ℂ 2 (volume : Measure E)),
        AEStronglyMeasurable G → Integrable (fun t ↦ halfWavePropagator ℂ t (G t)) →
        ‖∫ t, ⟪halfWavePropagator ℂ (-t) f, G t⟫_ℂ‖ₑ ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ) *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨C, hC⟩ := φ.exists_enorm_integral_inner_halfWavePropagator_le_tsum (r' := r') hq hpq hqr
  refine ⟨C, fun m hm f G hG hWG ↦ ?_⟩
  -- Reverse time: `t ↦ G(-t)` has the same mixed norm, since `t ↦ -t` preserves Lebesgue measure.
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have h := hC m hm f (fun t ↦ G (-t)) (hG.comp_quasiMeasurePreserving hneg.quasiMeasurePreserving)
    (by simpa only [neg_neg] using hWG.comp_neg)
  rw [← integral_neg_eq_self, hG.eLpNorm_eLpNorm_comp_neg] at h
  simpa only [neg_neg] using h

/-- {name}`ContDiffBump.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le_of_one_le` for a
wave-admissible pair $`(q, r)` with $`2 < q < \infty`. At $`r = 0` every mixed norm vanishes;
otherwise wave-admissibility gives $`2 \le r`. -/
private theorem exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (σ : ℝ)
    (T : ℝ → Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E))
    (hT : ∀ x, Continuous fun t ↦ T t x)
    (hloc : ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) → ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (T t (Lp.fourierMultiplierCLM ℂ m f)) r volume) q volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) * ‖f‖ₑ) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (T t f) r volume) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ _ _ ↦ by simp [eLpNorm_exponent_zero, Lp.aestronglyMeasurable]⟩
  obtain ⟨-, -, hr2⟩ := two_le_finrank_of_waveAdmissible hq hr0 hqr Module.finrank_pos
  exact φ.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le_of_one_le
    (by exact_mod_cast one_le_two.trans hq.le) (one_le_two.trans hr2) σ T
    (fun x ↦ (hT x).aestronglyMeasurable) hloc

/-- *The Strichartz estimate for the half-wave propagator with data in $`\dot B^{\gamma}_{2,1}`.*
Let {lean}`E` be nontrivial of dimension $`n`, let $`\psi_j` be the Littlewood–Paley cutoffs built
from {lean}`φ`, and let $`P_j` be the $`L^2` Fourier multiplier with symbol $`\psi_j`. Let $`(q, r)`
be wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 < q < \infty`, the exponent
$`r = \infty` included, and let $`\gamma = n / 2 - n / r - 1 / q`. There is $`C` such that for every
$`f \in L^2(E)`,

$`\|W_+(t) f\|_{L^q_t L^r_x} \le C \sum_j 2^{j\gamma} \|P_j f\|_2`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le hq hqr _ _
    (continuous_phasePropagator_apply _) <|
      φ.exists_eLpNorm_eLpNorm_halfWavePropagator_littlewoodPaley_le hq
        (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm hqr

/-- *The Strichartz estimate for the backward half-wave propagator with data in
$`\dot B^{\gamma}_{2,1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum`, for $`W_-(t) = W_+(-t)`
there is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(-t) f\|_{L^q_t L^r_x} \le C \sum_j 2^{j\gamma} \|P_j f\|_2`. -/
theorem exists_eLpNorm_eLpNorm_halfWavePropagator_neg_le_tsum (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_eLpNorm_halfWavePropagator_le_tsum hq hqr
  exact ⟨C, fun m hm f ↦ ((continuous_phasePropagator_apply _ f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_comp_neg).trans_le (hC m hm f)⟩

/-- *The Strichartz estimate for $`\cos(tD)` with data in $`\dot B^{\gamma}_{2,1}`.* Let {lean}`E`
be nontrivial of dimension $`n`, let $`\psi_j` be the Littlewood–Paley cutoffs built from {lean}`φ`,
and let $`P_j` be the $`L^2` Fourier multiplier with symbol $`\psi_j`. Let $`(q, r)` be
wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 < q < \infty`, and let
$`\gamma = n / 2 - n / r - 1 / q`. There is $`C` such that for every $`f \in L^2(E)`,

$`\|\cos(tD) f\|_{L^q_t L^r_x} \le C \sum_j 2^{j\gamma} \|P_j f\|_2`. -/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f) r volume) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le hq hqr _ _
    continuous_waveCosPropagator_apply <|
      φ.exists_eLpNorm_eLpNorm_waveCosPropagator_littlewoodPaley_le hq
        (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm hqr

/-- *The Strichartz estimate for $`D^{-1} \sin(tD)` with data in $`\dot B^{\gamma - 1}_{2,1}`.*
Under the hypotheses of {name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum`, there
is $`C` such that for every $`g \in L^2(E)`,

$`\|D^{-1} \sin(tD) g\|_{L^q_t L^r_x} \le C \sum_j 2^{j(\gamma - 1)} \|P_j g\|_2`. -/
theorem exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveSinPropagator ℂ t g) r volume) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
              ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le hq hqr _ _
    continuous_waveSinPropagator_apply <|
      φ.exists_eLpNorm_eLpNorm_waveSinPropagator_littlewoodPaley_le hq
        (NNReal.HolderConjugate.conjExponent (one_lt_two.trans hq)).symm hqr

/-- *The Strichartz estimate for the free wave equation with data in
$`\dot B^{\gamma}_{2,1} \times \dot B^{\gamma - 1}_{2,1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum`, there is $`C` such that for
all $`f, g \in L^2(E)`, the solution $`u(t) = \cos(tD) f + D^{-1} \sin(tD) g` of
$`\partial_t^2 u = \Delta u` with $`u(0) = f` and $`\partial_t u(0) = g` satisfies

$`\|u\|_{L^q_t L^r_x} \le C \left(\sum_j 2^{j\gamma} \|P_j f\|_2 + \sum_j 2^{j(\gamma - 1)} \|P_j g\|_2\right)`.
-/
theorem exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) q
            volume ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) := by
  obtain ⟨C₁, h₁⟩ := φ.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum hq hqr
  obtain ⟨C₂, h₂⟩ := φ.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum hq hqr
  exact ⟨C₁ + C₂, fun m hm f g ↦
    eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le hq hqr (h₁ m hm f) (h₂ m hm g)⟩

/-- *The Strichartz estimate for strong solutions of the free wave equation.* Under the hypotheses
of {name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum`, there is $`C` such that
for every interval $`I` containing $`0`, every strong solution $`u` of $`\partial_t^2 u = \Delta u`
on $`I`, with velocity $`u'`, satisfies

$`\|u\|_{L^q(I; L^r_x)} \le C \left(\sum_j 2^{j\gamma} \|P_j u(0)\|_2 + \sum_j 2^{j(\gamma - 1)} \|P_j u'(0)\|_2\right)`.
-/
theorem exists_eLpNorm_eLpNorm_le_tsum_of_isWaveSolutionOn (hq : 2 < q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) q (volume.restrict s) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ) := by
  obtain ⟨C, hC⟩ :=
    φ.exists_eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum hq hqr
  exact ⟨C, fun m hm s _ h0 u u' u'' hu ↦
    (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC m hm _ _)⟩

/-! ### The pairs $`(\infty, r)` -/

section TimeExponentTop

/-- *The Strichartz estimate for the half-wave propagator at the pairs $`(\infty, r)` with data in
$`\dot B^{\gamma}_{2,1}`.* Let {lean}`E` be nontrivial of dimension $`n`, let $`\psi_j` be the
Littlewood–Paley cutoffs built from {lean}`φ`, and let $`P_j` be the $`L^2` Fourier multiplier with
symbol $`\psi_j`. Let $`2 \le r \le \infty` and let $`\gamma = n / 2 - n / r`. There is $`C` such
that for every $`f \in L^2(E)`,

$`\|W_+(t) f\|_{L^\infty_t L^r_x} \le C \sum_j 2^{j\gamma} \|P_j f\|_2`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ t f) r volume) ∞ volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) * ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le_of_one_le le_top (one_le_two.trans hr) _ _
    (fun x ↦ (continuous_phasePropagator_apply _ x).aestronglyMeasurable)
    (φ.exists_eLpNorm_top_eLpNorm_halfWavePropagator_littlewoodPaley_le hr)

/-- *The Strichartz estimate for the backward half-wave propagator at the pairs $`(\infty, r)` with
data in $`\dot B^{\gamma}_{2,1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum`, for $`W_-(t) = W_+(-t)`
there is $`C` such that for every $`f \in L^2(E)`,

$`\|W_+(-t) f\|_{L^\infty_t L^r_x} \le C \sum_j 2^{j\gamma} \|P_j f\|_2`. -/
theorem exists_eLpNorm_top_eLpNorm_halfWavePropagator_neg_le_tsum (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (halfWavePropagator ℂ (-t) f) r volume) ∞ volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) * ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum hr
  exact ⟨C, fun m hm f ↦ ((continuous_phasePropagator_apply _ f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_comp_neg).trans_le (hC m hm f)⟩

/-- *The Strichartz estimate for $`\cos(tD)` at the pairs $`(\infty, r)` with data in
$`\dot B^{\gamma}_{2,1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum`, there is $`C` such that
for every $`f \in L^2(E)`,

$`\|\cos(tD) f\|_{L^\infty_t L^r_x} \le C \sum_j 2^{j\gamma} \|P_j f\|_2`. -/
theorem exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f) r volume) ∞ volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal)) * ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le_of_one_le le_top (one_le_two.trans hr) _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_littlewoodPaley_le hr)

/-- *The Strichartz estimate for $`D^{-1} \sin(tD)` at the pairs $`(\infty, r)` with data in
$`\dot B^{\gamma - 1}_{2,1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum`, there is $`C` such that
for every $`g \in L^2(E)`,

$`\|D^{-1} \sin(tD) g\|_{L^\infty_t L^r_x} \le C \sum_j 2^{j(\gamma - 1)} \|P_j g\|_2`. -/
theorem exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveSinPropagator ℂ t g) r volume) ∞ volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 1)) * ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ :=
  φ.exists_eLpNorm_eLpNorm_le_tsum_of_littlewoodPaley_le_of_one_le le_top (one_le_two.trans hr) _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_top_eLpNorm_waveSinPropagator_littlewoodPaley_le hr)

/-- *The Strichartz estimate for the free wave equation at the pairs $`(\infty, r)` with data in
$`\dot B^{\gamma}_{2,1} \times \dot B^{\gamma - 1}_{2,1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum`, there is $`C` such that
for all $`f, g \in L^2(E)`, the solution $`u(t) = \cos(tD) f + D^{-1} \sin(tD) g` of
$`\partial_t^2 u = \Delta u` with $`u(0) = f` and $`\partial_t u(0) = g` satisfies

$`\|u\|_{L^\infty_t L^r_x} \le C \left(\sum_j 2^{j\gamma} \|P_j f\|_2 + \sum_j 2^{j(\gamma - 1)} \|P_j g\|_2\right)`.
-/
theorem exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ f g : Lp ℂ 2 (volume : Measure E),
        eLpNorm (fun t ↦ eLpNorm (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) r volume) ∞
            volume ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) * ‖Lp.fourierMultiplierCLM ℂ (m j) f‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) * ‖Lp.fourierMultiplierCLM ℂ (m j) g‖ₑ) := by
  obtain ⟨C₁, h₁⟩ := φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum hr
  obtain ⟨C₂, h₂⟩ := φ.exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum hr
  exact ⟨C₁ + C₂, fun m hm f g ↦
    eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le le_top
      (one_le_two.trans hr) (h₁ m hm f) (h₂ m hm g)⟩

/-- *The Strichartz estimate at the pairs $`(\infty, r)` for strong solutions of the free wave
equation.* Under the hypotheses of
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_halfWavePropagator_le_tsum`, there is $`C` such that
for every interval $`I` containing $`0`, every strong solution $`u` of $`\partial_t^2 u = \Delta u`
on $`I`, with velocity $`u'`, satisfies

$`\|u\|_{L^\infty(I; L^r_x)} \le C \left(\sum_j 2^{j\gamma} \|P_j u(0)\|_2 + \sum_j 2^{j(\gamma - 1)} \|P_j u'(0)\|_2\right)`.
-/
theorem exists_eLpNorm_top_eLpNorm_le_tsum_of_isWaveSolutionOn (hr : 2 ≤ r) :
    ∃ C : ℝ≥0, ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ (s : Set ℝ) [s.OrdConnected], 0 ∈ s →
      ∀ u u' u'' : ℝ → Lp ℂ 2 (volume : Measure E), IsWaveSolutionOn u u' u'' 0 s →
        eLpNorm (fun t ↦ eLpNorm (u t) r volume) ∞ (volume.restrict s) ≤
          C * (∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal)) * ‖Lp.fourierMultiplierCLM ℂ (m j) (u 0)‖ₑ +
            ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
              Module.finrank ℝ E * (r⁻¹).toReal - 1)) *
                ‖Lp.fourierMultiplierCLM ℂ (m j) (u' 0)‖ₑ) := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_tsum hr
  exact ⟨C, fun m hm s _ h0 u u' u'' hu ↦
    (hu.eLpNorm_eLpNorm_restrict_le h0).trans (hC m hm _ _)⟩

end TimeExponentTop

end ContDiffBump
