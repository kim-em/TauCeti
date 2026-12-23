/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Strichartz.HomogeneousSobolev
public import TauCeti.Analysis.PDE.Wave.Propagator
import TauCeti.Analysis.Fourier.Bernstein
import TauCeti.Analysis.PDE.Strichartz.HomogeneousBesov
import TauCeti.Analysis.PDE.Wave.MixedNorm
import TauCeti.Analysis.PDE.Wave.Sobolev.Strichartz
import TauCeti.Analysis.PDE.Wave.TimeExponentTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Wave evolutions of data in homogeneous Sobolev spaces

On a nontrivial real inner product space $`E` of dimension $`n`, let $`D = \sqrt{-\Delta}` and let
$`P_j`, $`j \in \mathbb{Z}`, be the homogeneous Littlewood–Paley blocks built from a bump function
$`\varphi`. The free wave equation $`\partial_t^2 u = \Delta u` with data $`u(0) = f` and
$`\partial_t u(0) = g` in $`L^2` is solved by $`u(t) = \cos(tD) f + D^{-1} \sin(tD) g`
({name}`TauCeti.waveCosPropagator`, {name}`TauCeti.waveSinPropagator`). For a wave-admissible pair
$`(q, r)` with $`r < \infty` and scaling-critical regularity $`\gamma`, it satisfies the Strichartz
estimate with the norms of the data in the homogeneous Sobolev spaces $`\dot H^{\gamma}` and
$`\dot H^{\gamma - 1}`, in their Littlewood–Paley form
({name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow` and its companions).

This file treats data in these Sobolev spaces themselves, $`\dot H^{\gamma} = \dot B^{\gamma}_{2,2}`
({name}`TauCeti.HomogeneousBesovSpace`), which are spaces of tempered distributions modulo those
with spectrum at the origin, not of $`L^2` functions; for $`\gamma \ne 0` they contain data that are
not $`L^2` functions (through their low frequencies for $`\gamma > 0`, their high frequencies for
$`\gamma < 0`), so $`\cos(tD)` and $`D^{-1} \sin(tD)` have no a priori meaning on them. For
$`f \in \dot H^{\gamma}` and $`g \in \dot H^{\gamma - 1}` the file considers the dyadic series

$`\sum_j \cos(tD) P_j f` and $`\sum_j D^{-1} \sin(tD) P_j g`,

whose pieces are the evolutions of the $`L^2` blocks of the data, and shows that these series
converge in $`L^q_t L^r_x` along the finite sets of scales, to some $`U : \mathbb{R} \to L^r`, with

$`\|U\|_{L^q_t L^r_x} \le C \|f\|_{\dot H^{\gamma}}`, respectively
$`\|U\|_{L^q_t L^r_x} \le C \|g\|_{\dot H^{\gamma - 1}}`,

and $`C` independent of the data. When the data are $`L^2` functions, the limit agrees with
$`\cos(tD) f`, respectively $`D^{-1} \sin(tD) g`, for almost every $`t`, so it extends the $`L^2`
solution of the free wave equation. This holds at the wave-admissible pairs with $`2 < q < \infty`
and $`r < \infty`
({forward}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq`,
{forward}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq`), at the
pairs $`(\infty, r)` with $`2 \le r < \infty` and $`\gamma = n / 2 - n / r`
({forward}`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveCosPropagator_block_sq` and
its $`D^{-1} \sin(tD)` counterpart), and in dimension $`n \ge 4` at the pairs $`(2, r)` from the
endpoint on, with $`r < \infty` and $`\gamma = n / 2 - n / r - 1 / 2`
({forward}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq_of_le_endpoint`
and its $`D^{-1} \sin(tD)` counterpart).

At the pairs $`(\infty, r)` with $`2 \le r < \infty` the series converge at every time, not only in
mixed norm: they converge in $`L^r` uniformly in $`t`, to continuous $`U : \mathbb{R} \to L^r`. The
$`\cos(tD)` evolution of $`f \in \dot H^{\gamma}`, $`\gamma = n / 2 - n / r`, attains its datum,
$`U(0) = \sum_j P_j f` in $`L^r`, so that $`U(t) \to \sum_j P_j f` in $`L^r` as $`t \to 0`
({forward}`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveCosPropagator_block_sq`).
The $`D^{-1} \sin(tD)` evolution of $`g \in \dot H^{\gamma - 1}` has $`U(0) = 0`
({forward}`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveSinPropagator_block_sq`),
and since $`\gamma - 1 < n / 2` it attains the velocity $`g` in the sense of distributions: for
every Schwartz function $`\psi`, $`t \mapsto \int \psi(x) U(t)(x) \, dx` is differentiable at $`0`
with derivative the value at $`\psi` of the realisation of $`g`
({name (scope := "TauCeti.Analysis.PDE.Wave.BesovData")}`ContDiffBump.hasDerivAt_integral_mul_of_tendsto_sum_waveSinPropagator_block`).

These are the counterparts for $`\dot B^{\gamma}_{2,2}` of the dyadic series for data in
$`\dot B^{\gamma}_{2,1}` of {module -checked}`TauCeti.Analysis.PDE.Wave.BesovData`. Since
$`\dot B^{\gamma}_{2,1}` is contained in $`\dot B^{\gamma}_{2,2}`, the data here are more general,
at the price of $`r < \infty`, where the Littlewood–Paley square function is bounded, and, at the
pairs with $`q < \infty`, of convergence in mixed norm only. The pairs $`(q, \infty)` are not
covered: there the Besov space $`\dot B^{\gamma}_{2,1}` is the right space for the data, and the
bound with $`\dot H^{n/2}` at $`(\infty, \infty)` is false
({name (scope := "TauCeti.Analysis.PDE.Wave.Sobolev.Sharpness")}`TauCeti.not_exists_eLpNorm_top_eLpNorm_top_waveCosPropagator_add_waveSinPropagator_le`,
in the plane).

## The argument

The square-sum estimates for $`L^2` data
({name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`,
{name}`ContDiffBump.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum_sq_rpow`,
{name}`ContDiffBump.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow_of_le_endpoint` and
their $`D^{-1} \sin(tD)` counterparts) are the hypothesis of the general convergence theorem for
dyadic series with $`\dot H^{\sigma}` data,
{name}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`, and both
propagators are strongly continuous in $`t`. For the continuity at the pairs $`(\infty, r)`, the
frequency-localized estimates at every time
({name}`ContDiffBump.exists_eLpNorm_waveCosPropagator_littlewoodPaley_le` and its $`D^{-1} \sin(tD)`
counterpart) give the square-sum estimates at every time
({name}`ContDiffBump.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le`), which make the
series converge uniformly in $`t`
({name}`ContDiffBump.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow`);
each block evolves continuously in $`L^r` by Bernstein's inequality
({name}`ContDiffBump.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub`).

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), Section 6.
-/

public section

open Filter MeasureTheory Topology TauCeti
open scoped ENNReal NNReal

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (φ : ContDiffBump (0 : E)) {r : ℝ≥0∞}

/-! ### The pairs $`(q, r)` with $`2 < q < \infty` -/

section Admissible

variable {q : ℝ≥0}

/-- *$`\cos(tD)` on data in $`\dot H^{\gamma}`.* Let $`(q, r)` be wave-admissible,
$`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 < q < \infty` and $`r < \infty`, and let
$`\gamma = n / 2 - n / r - 1 / q`. There is $`C` such that for every
$`f \in \dot H^{\gamma} = \dot B^{\gamma}_{2,2}` the dyadic series $`\sum_j \cos(tD) P_j f`
converges in $`L^q_t L^r_x` to some $`U : \mathbb{R} \to L^r`, with
$`\|U\|_{L^q_t L^r_x} \le C \|f\|_{\dot H^{\gamma}}`, and $`U(t) = \cos(tD) f` for almost every $`t`
when $`f` is an $`L^2` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq [Fact (1 ≤ r)]
    (hq : 2 < q) (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) q volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖f‖ₑ ∧
        ∀ f₀ : Lp ℂ 2 (volume : Measure E), f.toDistr = f₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow
    (by exact_mod_cast one_le_two.trans hq.le) _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow hq hqr hr)

/-- *$`D^{-1} \sin(tD)` on data in $`\dot H^{\gamma - 1}`.* Under the hypotheses of
{name}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq`, there is
$`C` such that for every $`g \in \dot H^{\gamma - 1} = \dot B^{\gamma - 1}_{2,2}` the dyadic series
$`\sum_j D^{-1} \sin(tD) P_j g` converges in $`L^q_t L^r_x` to some $`U : \mathbb{R} \to L^r`, with
$`\|U\|_{L^q_t L^r_x} \le C \|g\|_{\dot H^{\gamma - 1}}`, and $`U(t) = D^{-1} \sin(tD) g` for almost
every $`t` when $`g` is an $`L^2` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq [Fact (1 ≤ r)]
    (hq : 2 < q) (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹ - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) q volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C * ‖g‖ₑ ∧
        ∀ g₀ : Lp ℂ 2 (volume : Measure E), g.toDistr = g₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow
    (by exact_mod_cast one_le_two.trans hq.le) _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum_sq_rpow hq hqr hr)

end Admissible

/-! ### The pairs $`(\infty, r)` -/

/-- *$`\cos(tD)` on data in $`\dot H^{\gamma}` at the pairs $`(\infty, r)`.* Let $`2 \le r < \infty`
and $`\gamma = n / 2 - n / r`. There is $`C` such that for every
$`f \in \dot H^{\gamma} = \dot B^{\gamma}_{2,2}` the dyadic series $`\sum_j \cos(tD) P_j f`
converges in $`L^{\infty}_t L^r_x` to some $`U : \mathbb{R} \to L^r`, with
$`\|U\|_{L^{\infty}_t L^r_x} \le C \|f\|_{\dot H^{\gamma}}`, and $`U(t) = \cos(tD) f` for almost
every $`t` when $`f` is an $`L^2` function. At $`r = 2` this is the energy bound with $`\gamma = 0`.
-/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveCosPropagator_block_sq (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) ∞ volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ volume ≤ C * ‖f‖ₑ ∧
        ∀ f₀ : Lp ℂ 2 (volume : Measure E), f.toDistr = f₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀) :=
  have : Fact (1 ≤ r) := ⟨one_le_two.trans hr2⟩
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow le_top _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_top_eLpNorm_waveCosPropagator_le_tsum_sq_rpow hr2 hr)

/-- *$`D^{-1} \sin(tD)` on data in $`\dot H^{\gamma - 1}` at the pairs $`(\infty, r)`.* Let
$`2 \le r < \infty` and $`\gamma = n / 2 - n / r`. There is $`C` such that for every
$`g \in \dot H^{\gamma - 1} = \dot B^{\gamma - 1}_{2,2}` the dyadic series
$`\sum_j D^{-1} \sin(tD) P_j g` converges in $`L^{\infty}_t L^r_x` to some
$`U : \mathbb{R} \to L^r`, with $`\|U\|_{L^{\infty}_t L^r_x} \le C \|g\|_{\dot H^{\gamma - 1}}`, and
$`U(t) = D^{-1} \sin(tD) g` for almost every $`t` when $`g` is an $`L^2` function. -/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_waveSinPropagator_block_sq (hr2 : 2 ≤ r)
    (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) ∞ volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ volume ≤ C * ‖g‖ₑ ∧
        ∀ g₀ : Lp ℂ 2 (volume : Measure E), g.toDistr = g₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀) :=
  have : Fact (1 ≤ r) := ⟨one_le_two.trans hr2⟩
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow le_top _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_top_eLpNorm_waveSinPropagator_le_tsum_sq_rpow hr2 hr)

/-! ### Continuity in time and the initial data

At the pairs $`(\infty, r)` with $`r < \infty` the square-sum estimates hold at every time, not only
at almost every time, and the evolutions are continuous in time for the $`L^r` distance. -/

/-- *$`\cos(tD)` on data in $`\dot H^{\gamma}`, continuously in time, attaining the datum.* Let
$`2 \le r < \infty` and $`\gamma = n / 2 - n / r`. There is $`C` such that for every
$`f \in \dot H^{\gamma} = \dot B^{\gamma}_{2,2}` the dyadic series $`\sum_j \cos(tD) P_j f`
converges in $`L^r`, uniformly in $`t`, to a continuous $`U : \mathbb{R} \to L^r` with
$`\|U(t)\|_r \le C \|f\|_{\dot H^{\gamma}}` for every $`t`, and $`U(0)` is the sum $`\sum_j P_j f`
of the blocks of $`f` in $`L^r`. So $`U(t) \to \sum_j P_j f` in $`L^r` as $`t \to 0`: the evolution
attains its initial datum. -/
theorem exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveCosPropagator_block_sq
    [Fact (1 ≤ r)] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E), Continuous U ∧
        Tendsto (fun s : Finset ℤ ↦ ⨆ t,
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) atTop
            (𝓝 0) ∧
        (∀ t, ‖U t‖ₑ ≤ C * ‖f‖ₑ) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U 0) - ⇑(∑ j ∈ s, f.block j)) r volume) atTop
          (𝓝 0) := by
  obtain ⟨C, hC⟩ :=
    φ.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow _
      (fun t ↦ waveCosPropagator ℂ t)
      (φ.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le hr2 hr _ _
        (fun t n x ↦ (fourierMultiplierCLM_waveCosPropagator_apply t n x).symm)
        (φ.exists_eLpNorm_waveCosPropagator_littlewoodPaley_le hr2))
      fun j m hm x t₀ ↦ by
        simpa only [← fourierMultiplierCLM_waveCosPropagator_apply] using
          φ.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub hr2 hm
            (continuous_waveCosPropagator_apply x) t₀
  refine ⟨C, fun f ↦ ?_⟩
  obtain ⟨U, hU, hunif, hle⟩ := hC f
  -- At `t = 0` the pieces are the blocks themselves.
  refine ⟨U, hU, hunif, hle, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif
    (fun _ ↦ zero_le) fun s ↦ le_iSup_of_le 0 (le_of_eq ?_)⟩
  simp [waveCosPropagator_zero]

/-- *$`D^{-1} \sin(tD)` on data in $`\dot H^{\gamma - 1}`, continuously in time.* Let
$`2 \le r < \infty` and $`\gamma = n / 2 - n / r`. There is $`C` such that for every
$`g \in \dot H^{\gamma - 1} = \dot B^{\gamma - 1}_{2,2}` the dyadic series
$`\sum_j D^{-1} \sin(tD) P_j g` converges in $`L^r`, uniformly in $`t`, to a continuous
$`U : \mathbb{R} \to L^r` with $`\|U(t)\|_r \le C \|g\|_{\dot H^{\gamma - 1}}` for every $`t`, and
$`U(0) = 0`. Since $`\gamma - 1 < n / 2`, $`U` also attains the velocity $`g` in the sense of
distributions
({name (scope := "TauCeti.Analysis.PDE.Wave.BesovData")}`ContDiffBump.hasDerivAt_integral_mul_of_tendsto_sum_waveSinPropagator_block`).
-/
theorem exists_continuous_tendsto_iSup_eLpNorm_sub_sum_waveSinPropagator_block_sq
    [Fact (1 ≤ r)] (hr2 : 2 ≤ r) (hr : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E), Continuous U ∧
        Tendsto (fun s : Finset ℤ ↦ ⨆ t,
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) atTop
            (𝓝 0) ∧
        (∀ t, ‖U t‖ₑ ≤ C * ‖g‖ₑ) ∧ U 0 = 0 := by
  obtain ⟨C, hC⟩ :=
    φ.exists_continuous_tendsto_iSup_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow _
      (fun t ↦ waveSinPropagator ℂ t)
      (φ.exists_forall_eLpNorm_le_tsum_sq_rpow_of_littlewoodPaley_le hr2 hr _ _
        (fun t n x ↦ (fourierMultiplierCLM_waveSinPropagator_apply t n x).symm)
        (φ.exists_eLpNorm_waveSinPropagator_littlewoodPaley_le hr2))
      fun j m hm x t₀ ↦ by
        simpa only [← fourierMultiplierCLM_waveSinPropagator_apply] using
          φ.tendsto_eLpNorm_fourierMultiplierCLM_littlewoodPaley_sub hr2 hm
            (continuous_waveSinPropagator_apply x) t₀
  refine ⟨C, fun g ↦ ?_⟩
  obtain ⟨U, hU, hunif, hle⟩ := hC g
  refine ⟨U, hU, hunif, hle, ?_⟩
  -- At `t = 0` every partial sum vanishes, so the uniform convergence forces `‖U(0)‖_r = 0`.
  have h0 : Tendsto (fun _ : Finset ℤ ↦ ‖U 0‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hunif (fun _ ↦ zero_le)
      fun s ↦ le_iSup_of_le 0 (le_of_eq ?_)
  · exact eNorm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h0)
  simp only [waveSinPropagator_zero, zero_apply, Finset.sum_const_zero, Lp.eNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
  rw [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]

/-! ### The pairs $`(2, r)` -/

omit [Nontrivial E] in
/-- *$`\cos(tD)` on data in $`\dot H^{\gamma}` at the pairs $`(2, r)`.* Let {lean}`E` have dimension
$`n \ge 4`, let $`1 + (n - 1) / r \le (n - 1) / 2` with $`r < \infty`, the endpoint exponent
included, and let $`\gamma = n / 2 - n / r - 1 / 2`. There is $`C` such that for every
$`f \in \dot H^{\gamma} = \dot B^{\gamma}_{2,2}` the dyadic series $`\sum_j \cos(tD) P_j f`
converges in $`L^2_t L^r_x` to some $`U : \mathbb{R} \to L^r`, with
$`\|U\|_{L^2_t L^r_x} \le C \|f\|_{\dot H^{\gamma}}`, and $`U(t) = \cos(tD) f` for almost every $`t`
when $`f` is an $`L^2` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq_of_le_endpoint
    [Fact (1 ≤ r)] (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hr_top : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ f : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveCosPropagator ℂ t (f.block j))) r volume) 2 volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) 2 volume ≤ C * ‖f‖ₑ ∧
        ∀ f₀ : Lp ℂ 2 (volume : Measure E), f.toDistr = f₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveCosPropagator ℂ t f₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow one_le_two _ _
    (fun x ↦ (continuous_waveCosPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveCosPropagator_le_tsum_sq_rpow_of_le_endpoint hn hr hr_top)

omit [Nontrivial E] in
/-- *$`D^{-1} \sin(tD)` on data in $`\dot H^{\gamma - 1}` at the pairs $`(2, r)`.* Under the
hypotheses of
{name}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveCosPropagator_block_sq_of_le_endpoint`,
there is $`C` such that for every $`g \in \dot H^{\gamma - 1} = \dot B^{\gamma - 1}_{2,2}` the
dyadic series $`\sum_j D^{-1} \sin(tD) P_j g` converges in $`L^2_t L^r_x` to some
$`U : \mathbb{R} \to L^r`, with $`\|U\|_{L^2_t L^r_x} \le C \|g\|_{\dot H^{\gamma - 1}}`, and
$`U(t) = D^{-1} \sin(tD) g` for almost every $`t` when $`g` is an $`L^2` function. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_waveSinPropagator_block_sq_of_le_endpoint
    [Fact (1 ≤ r)] (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤ ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hr_top : r ≠ ∞) :
    ∃ C : ℝ≥0, ∀ g : HomogeneousBesovSpace ℂ φ ((Module.finrank ℝ E : ℝ) / 2 -
        Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹ - 1) 2 2,
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦
          eLpNorm (⇑(U t) - ⇑(∑ j ∈ s, waveSinPropagator ℂ t (g.block j))) r volume) 2 volume)
            atTop (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) 2 volume ≤ C * ‖g‖ₑ ∧
        ∀ g₀ : Lp ℂ 2 (volume : Measure E), g.toDistr = g₀ →
          ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(waveSinPropagator ℂ t g₀) :=
  φ.exists_tendsto_eLpNorm_eLpNorm_sub_sum_apply_block_of_le_tsum_sq_rpow one_le_two _ _
    (fun x ↦ (continuous_waveSinPropagator_apply x).aestronglyMeasurable)
    (φ.exists_eLpNorm_eLpNorm_waveSinPropagator_le_tsum_sq_rpow_of_le_endpoint hn hr hr_top)

end ContDiffBump
