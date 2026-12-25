/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.Integral.Simple
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.BrownianMotion.Integral.Process
import TauCeti.Probability.Finance.SimpleStrategy.Energy
import TauCeti.Probability.Martingale.ContinuousLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence of the Itô integral for square-integrable integrands and the Itô isometry

For a pre-Brownian motion $`W` relative to a filtration and a predictable integrand $`H` with finite
expected square energy on every finite horizon ({name}`TauCeti.BrownianIntegrable`), this file
constructs the Itô integral of $`H` against $`W`, identifies it with the terminal $`L^2` integral
{name}`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral`, and proves the Itô isometry.

* {forward}`TauCeti.BrownianIntegrable.exists_isItoIntegral_approx` and
  {forward}`TauCeti.BrownianIntegrable.exists_isItoIntegral`: when $`W` has almost surely continuous
  paths, $`H` has an Itô integral which is a predictable martingale, approximated simultaneously on
  every finite horizon by one sequence of bounded simple strategies in $`L^2`, uniformly in
  probability on $`[0, T]`, and along a subsequence a.s. uniformly on $`[0, T]`.
* {forward}`TauCeti.Probability.IsItoIntegral.ae_eq_l2Integral`,
  {forward}`TauCeti.Probability.IsItoIntegral.toLp_eq_l2Integral`,
  {forward}`TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_l2Integral`, and
  {forward}`TauCeti.Probability.IsFilteredPreBrownianReal.ae_eq_mul_sub_of_isItoIntegral_indicator_Ioc`:
  every Itô integral of $`H` agrees almost surely (and in $`L^2(P)`) at each horizon $`T` with
  {name (scope := "TauCeti.Probability.BrownianMotion.Integral.L2")}`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral`
  of hW at $`T`, characterizing
  {forward_lean (ns := TauCeti.Probability.IsFilteredPreBrownianReal)}`IsItoIntegral` for
  {forward_lean (ns := TauCeti.Probability.IsFilteredPreBrownianReal)}`BrownianIntegrable`
  integrands, together with the fixed-time $`L^2` $`\mathcal{F} s`-measurable multiplier rule on
  $`(s, u]`.
* {forward}`TauCeti.Probability.IsItoIntegral.martingale`: every adapted Itô integral of $`H` is a
  martingale.
* {forward}`TauCeti.Probability.IsItoIntegral.memLp`,
  {forward}`TauCeti.Probability.IsItoIntegral.eLpNorm_eq`,
  {forward}`TauCeti.Probability.IsItoIntegral.integral_sq`,
  {forward (full := TauCeti.Probability.IsItoIntegral.eLpNorm_sub_eq)}`eLpNorm_sub_eq`,
  {forward (full := TauCeti.Probability.IsItoIntegral.eLpNorm_simpleGains_sub_eq)}`eLpNorm_simpleGains_sub_eq`,
  {forward (full := TauCeti.Probability.IsItoIntegral.integral_mul)}`integral_mul`,
  {forward (full := TauCeti.Probability.IsItoIntegral.integral_sub_sq)}`integral_sub_sq`: $`L^2(P)`
  membership, the Itô isometry (in $`L^2` norm, Bochner square, polarized, $`(s, t]`-increment, and
  elementary-strategy comparison forms).

The integral is the limit of the elementary integrals of bounded simple holdings approximating $`H`
in $`L^2` of the trimmed predictable measure on every finite horizon, identified via
{name (scope := "TauCeti.Probability.BrownianMotion.Integral.L2")}`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral`
of hW. Their elementary integrals converge in $`L^2(P)` at every time to
{name (scope := "TauCeti.Probability.BrownianMotion.Integral.L2")}`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral`
of hW, and, when $`W` has continuous paths,
{name}`MeasureTheory.exists_continuous_martingale_of_cauchySeq_Lp` selects a predictable version
with almost surely continuous paths and uniform approximation on compact horizons. Any Itô integral
agrees almost surely at each time with
{name (scope := "TauCeti.Probability.BrownianMotion.Integral.L2")}`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral`
of hW by {name}`TauCeti.Probability.IsItoIntegral.ae_eq_of_tendstoInMeasure`, which yields the
isometry and, combined with
{name}`TauCeti.Probability.IsFilteredPreBrownianReal.exists_martingale_l2Integral` for an adapted
limit, the martingale property.

Neither usual conditions on the filtration nor path continuity of $`W` are needed for the isometry,
{forward_lean (ns := TauCeti.Probability.IsFilteredPreBrownianReal)}`l2Integral` identification, and
martingale property; only existence uses continuous paths. Adaptedness is needed for the martingale
property because an Itô integral is determined only up to indistinguishability, and an arbitrary
indistinguishable version need not be adapted to a raw filtration.

## References

* I. Karatzas and S. E. Shreve, _Brownian Motion and Stochastic Calculus_, second edition,
  Springer, 1991, §3.2.B (Proposition 3.2.10) and §3.2.D.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I : ℝ≥0 → Ω → ℝ}

private structure ItoIntegralApprox {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W H : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) where
  I : ℝ≥0 → Ω → ℝ
  approx : SimpleHoldingApprox ℱ P W H hW hH
  isItoIntegral : IsItoIntegral ℱ P W H I
  isStronglyPredictable : IsStronglyPredictable ℱ I
  martingale : Martingale I ℱ P
  tendsto_l2_gains : ∀ T : ℝ≥0, Tendsto (fun m ↦
    eLpNorm ((approx.elem m).integral W T - I T) 2 P) atTop (𝓝 0)
  tendsto_unif_inMeasure : ∀ (T : ℝ≥0) (ε : ℝ≥0), 0 < ε → Tendsto (fun m ↦ P {ω | ∃ t ≤ T,
    (ε : ℝ) < ‖(approx.elem m).integral W t ω - I t ω‖}) atTop (𝓝 0)
  subseq : ℕ → ℕ
  strictMono_subseq : StrictMono subseq
  ae_tendstoUniformlyOn : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, TendstoUniformlyOn (fun m t ↦
    (approx.elem (subseq m)).integral W t ω) (fun t ↦ I t ω) atTop (Iic T)

private theorem isItoIntegral_of_tendstoInMeasure
    {hW : IsFilteredPreBrownianReal ℱ W P} {hH : BrownianIntegrable ℱ P H}
    (h : SimpleHoldingApprox ℱ P W H hW hH) (hIcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω)
    (hT : ∀ T : ℝ≥0, TendstoInMeasure P (fun m ↦ Finance.simpleGains (h.elem m).dates
      (h.elem m).n (h.elem m).positions W T) atTop (I T)) :
    IsItoIntegral ℱ P W H I :=
  ⟨hH.isStronglyPredictable, hIcont, fun T ↦
    ⟨fun m ↦ (h.elem m).n, fun m ↦ (h.elem m).dates, fun m ↦ (h.elem m).positions,
      fun m ↦ (h.strictMonoOn_dates m).monotoneOn, fun m ↦ (h.elem m).measurable_positions,
      fun ε hε ↦ by
        simpa only [ElementaryIntegrand.toProcess_eq_simpleHolding] using h.tendsto_energy T ε hε,
      hT T⟩⟩

private theorem exists_itoIntegralApprox
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    Nonempty (ItoIntegralApprox ℱ P W H hW hH) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  obtain ⟨I, hIm, hIp, hIlim, hIunif, φ, hφ, hIpath⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp h.martingale
      (fun m ↦ hcont.mono fun _ hω ↦ (h.elem m).continuous_integral hω)
      h.memLp fun T ↦ (h.tendsto_l2Integral T).cauchySeq
  have hIto : IsItoIntegral ℱ P W H I :=
    isItoIntegral_of_tendstoInMeasure h (hIpath.mono fun _ hpath ↦ hpath.1) fun t ↦ by
      simpa only [ElementaryIntegrand.integral_eq_simpleGains] using
        tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hIlim t).2
  exact ⟨⟨I, h, hIto, hIp, hIm, fun T ↦ (hIlim T).2, hIunif, φ, hφ,
    hIpath.mono fun _ hpath ↦ hpath.2⟩⟩

/-- *Existence and uniform approximation of the $`L^2` Brownian Itô integral*: every
{name}`BrownianIntegrable` integrand against a filtered pre-Brownian motion {lean}`W` with a.s.
continuous paths admits a predictable continuous martingale Itô integral
{name (full := TauCeti.Probability.ItoIntegralApprox.I)}`I` on the raw filtration, together with a
{name}`SimpleHoldingApprox` sequence approximating
{name (full := TauCeti.Probability.ItoIntegralApprox.I)}`I` in $`L^2(P)` at every horizon $`T`,
uniformly in probability on $`[0, T]`, and along a subsequence a.s. uniformly on $`[0, T]`. -/
theorem _root_.TauCeti.BrownianIntegrable.exists_isItoIntegral_approx
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    ∃ (I : ℝ≥0 → Ω → ℝ) (h : SimpleHoldingApprox ℱ P W H hW hH),
      IsItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I ∧ Martingale I ℱ P ∧
      (∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm ((h.elem m).integral W T - I T) 2 P) atTop (𝓝 0)) ∧
      (∀ (T : ℝ≥0) (ε : ℝ≥0), 0 < ε → Tendsto (fun m ↦
        P {ω | ∃ t ≤ T, (ε : ℝ) < ‖(h.elem m).integral W t ω - I t ω‖}) atTop (𝓝 0)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        TendstoUniformlyOn (fun m t ↦ (h.elem (φ m)).integral W t ω)
          (fun t ↦ I t ω) atTop (Iic T) := by
  obtain ⟨h⟩ := exists_itoIntegralApprox hW hcont hH
  exact ⟨h.I, h.approx, h.isItoIntegral, h.isStronglyPredictable, h.martingale,
    h.tendsto_l2_gains, h.tendsto_unif_inMeasure, h.subseq, h.strictMono_subseq,
    h.ae_tendstoUniformlyOn⟩

/-- *Existence of the Itô integral for square-integrable integrands.* Against a pre-Brownian
motion relative to the filtration with almost surely continuous paths, every predictable
integrand with finite expected square energy on every finite horizon has an Itô integral which
is a predictable martingale. No usual conditions on the filtration are assumed. -/
theorem _root_.TauCeti.BrownianIntegrable.exists_isItoIntegral (hH : BrownianIntegrable ℱ P H)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) :
    ∃ I, IsItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I ∧ Martingale I ℱ P := by
  obtain ⟨h⟩ := exists_itoIntegralApprox hW hWc hH
  exact ⟨h.I, h.isItoIntegral, h.isStronglyPredictable, h.martingale⟩

/-- Every Itô integral of a {name}`BrownianIntegrable` integrand agrees {lean}`P`-a.s. at horizon
{lean}`T` with {lean}`hW.l2Integral T`, without assuming path continuity of {lean}`W`. -/
theorem IsItoIntegral.ae_eq_l2Integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) (T : ℝ≥0) :
    I T =ᵐ[P] hW.l2Integral T ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  exact hI.ae_eq_of_tendstoInMeasure hW (fun m ↦ (h.strictMonoOn_dates m).monotoneOn)
    (fun m ↦ (h.elem m).measurable_positions)
    (fun ε hε ↦ by
      simpa only [ElementaryIntegrand.toProcess_eq_simpleHolding] using h.tendsto_energy T ε hε)
    (by
      simpa only [ElementaryIntegrand.integral_eq_simpleGains] using
        h.tendstoInMeasure_l2Integral T)

/-- *Multiplier rule on $`(s, u]` (fixed-time $`L^2` form).* For a square-integrable
{lean}`ℱ s`-measurable random variable {lean}`ξ` (in particular any bounded {lean}`ℱ s`-measurable
random variable), any Itô integral of {lean}`fun t ω ↦ (Ioc s u).indicator (fun _ ↦ ξ ω) t` agrees
almost surely at each time {lean}`t` with {lean}`ξ * (W (min u t) - W (min s t))`. Path continuity
of {lean}`W` is not required. -/
theorem IsFilteredPreBrownianReal.ae_eq_mul_sub_of_isItoIntegral_indicator_Ioc
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {s u : ℝ≥0} (hsu : s ≤ u) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ)
    (hξ₂ : MemLp ξ 2 P)
    (hI : IsItoIntegral ℱ P W (fun t ω ↦ (Ioc s u).indicator (fun _ ↦ ξ ω) t) I) (t : ℝ≥0) :
    I t =ᵐ[P] fun ω ↦ ξ ω * (W (min u t) ω - W (min s t) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := TauCeti.brownianIntegrable_indicator_Ioc hξ hξ₂ (ℱ := ℱ) (P := P) (s := s) (u := u)
  have hL := (hI.ae_eq_l2Integral hW hbi t).trans
    (hW.coeFn_l2Integral_indicator_Ioc t s u hξ (hbi.memLp_predictableMeasure t))
  filter_upwards [hL] with ω hω
  rw [hω]
  by_cases hst : s ≤ t
  · simp [min_eq_left hst, max_eq_right (le_min hsu hst)]
  · have hts : t ≤ s := (not_le.mp hst).le
    simp [min_eq_right hts, min_eq_right (hts.trans hsu), max_eq_left hts]

/-- *L² characterization of Itô integrals.* For a Brownian-integrable integrand {lean}`H`, an almost
surely continuous process {lean}`I` is an Itô integral of {lean}`H` if and only if {lean}`I` at $`T`
agrees almost surely with the terminal $`L^2` integral {lean}`hW.l2Integral` at $`T`, for every
horizon $`T`. Path continuity of {lean}`W` is not required. -/
theorem IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_l2Integral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hIcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) :
    IsItoIntegral ℱ P W H I ↔
      ∀ T : ℝ≥0, I T =ᵐ[P]
        hW.l2Integral T ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H)) := by
  refine ⟨fun hI T ↦ hI.ae_eq_l2Integral hW hH T, fun hT ↦ ?_⟩
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  exact isItoIntegral_of_tendstoInMeasure h hIcont fun T ↦ by
    simpa only [ElementaryIntegrand.integral_eq_simpleGains] using
      (h.tendstoInMeasure_l2Integral T).congr_right (hT T).symm

/-- *The martingale property of the Itô integral.* Against a pre-Brownian motion relative to
the filtration, an adapted Itô integral of a Brownian-integrable integrand is a martingale.
Neither path continuity of the integrator nor usual conditions on the filtration are needed. -/
theorem IsItoIntegral.martingale (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hIa : StronglyAdapted ℱ I) : Martingale I ℱ P := by
  obtain ⟨Z, hZ, hZL, -⟩ :=
    hW.exists_martingale_l2Integral fun t ↦ hH.memLp_predictableMeasure t
  exact hZ.congr hIa fun t ↦ (hZL t).trans (hI.ae_eq_l2Integral hW hH t).symm

/-- An Itô integral of a Brownian-integrable integrand against a pre-Brownian motion relative to
the filtration is square integrable at every time. -/
theorem IsItoIntegral.memLp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (I t) 2 P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (Lp.memLp _).ae_eq (hI.ae_eq_l2Integral hW hH t).symm

/-- *The Itô isometry*, in $`L^2` norms. Against a pre-Brownian motion relative to the filtration,
the $`L^2(P)` norm at time {lean}`t` of an Itô integral of a Brownian-integrable integrand is the
$`L^2` norm of the integrand for Lebesgue time on $`(0,t]` times {lean}`P`. -/
theorem IsItoIntegral.eLpNorm_eq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    eLpNorm (I t) 2 P = eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) := by
  rw [eLpNorm_congr_ae (hI.ae_eq_l2Integral hW hH t)]
  exact hW.eLpNorm_l2Integral t hH.isStronglyPredictable (hH.memLp_predictableMeasure t)

/-- *The Itô isometry.* Against a pre-Brownian motion relative to the filtration, an Itô integral
{lean}`I` of a Brownian-integrable integrand {lean}`H` satisfies
$`E[I_t^2] = E \int_{0,t] H_s^2 d}`. -/
theorem IsItoIntegral.integral_sq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∫ ω, I t ω ^ 2 ∂P = ∫ p, H p.1 p.2 ^ 2 ∂(timeMeasure t).prod P := by
  have hH₂ : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure t).prod P) :=
    (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have h := congrArg (fun x ↦ x.toReal ^ 2) (hI.eLpNorm_eq hW hH t)
  simp only [← integral_norm_sq_eq_toReal_eLpNorm_sq (hI.memLp hW hH t).aestronglyMeasurable,
    ← integral_norm_sq_eq_toReal_eLpNorm_sq hH₂, Real.norm_eq_abs, sq_abs] at h
  exact h

namespace IsItoIntegral

variable {K J : ℝ≥0 → Ω → ℝ}

/-- At every horizon {lean}`T`, the $`L^2(P)` class of {lean}`I T` equals {lean}`hW.l2Integral T`
applied to {lean}`H`, without assuming path continuity of {lean}`W`. -/
theorem toLp_eq_l2Integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) (T : ℝ≥0) :
    (hI.memLp hW hH T).toLp (I T) =
      hW.l2Integral T ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H)) :=
  Lp.ext ((hI.memLp hW hH T).coeFn_toLp.trans (hI.ae_eq_l2Integral hW hH T))

/-- *$`(s, t]`-increment $`L^2`-seminorm Itô isometry*: for $`s \le t`,
{lean}`eLpNorm (I t - I s) 2 P` equals the $`L^2` of {lean}`(timeMeasure t).prod P` seminorm of
$`H \cdot 1_{(s, t]}`, without path continuity of {lean}`W`. -/
theorem eLpNorm_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t) :
    eLpNorm (I t - I s) 2 P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ (Ioc s t).indicator (H · p.2) p.1) 2
        ((timeMeasure t).prod P) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsub : eLpNorm (I t - I s) 2 P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ (Ioi s).indicator (H · p.2) p.1) 2 ((timeMeasure t).prod P) := by
    simpa only [Pi.sub_def, Function.uncurry_def, min_eq_left hst] using
      (hI.indicator_Ioi hW s).eLpNorm_eq hW (hH.indicator_Ioi s) t
  exact hsub.trans (eLpNorm_congr_ae (indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure_prod H s t))

/-- The $`L^2(P)` distance between the elementary gains of a left-measurable $`L^2` simple strategy
on a nondecreasing grid and an Itô integral of {lean}`K` equals the $`L^2` of
{lean}`(timeMeasure T).prod P` distance between their integrands, without assuming path continuity
of {lean}`W`. -/
theorem eLpNorm_simpleGains_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hK : BrownianIntegrable ℱ P K) (hI : IsItoIntegral ℱ P W K I)
    {n : ℕ} {γ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} (hγ : MonotoneOn γ (Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (γ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (T : ℝ≥0) :
    eLpNorm (Finance.simpleGains γ n a W T - I T) 2 P =
      eLpNorm (fun p ↦ Finance.simpleHolding γ n a p.1 p.2 - K p.1 p.2) 2
        ((timeMeasure T).prod P) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hHm := Finance.memLp_simpleHolding_predictableMeasure ha ha₂ T
  rw [eLpNorm_congr_ae
    ((hW.coeFn_l2Integral_simpleHolding hγ ha T hHm).symm.sub
      (hI.ae_eq_l2Integral hW hK T))]
  simpa only [Function.uncurry_def, Pi.sub_def] using
    hW.eLpNorm_l2Integral_sub T (Finance.isStronglyPredictable_simpleHolding ha)
      hK.isStronglyPredictable hHm (hK.memLp_predictableMeasure T)

/-- *Polarized Itô isometry*: $`E[I T \cdot J T] = E[\int_{(0, T]} H K]` for
{name}`BrownianIntegrable` integrands {lean}`H` and {lean}`K`, without assuming path continuity of
{lean}`W`. -/
theorem integral_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J) (T : ℝ≥0) :
    ∫ ω, I T ω * J T ω ∂P = ∫ p, H p.1 p.2 * K p.1 p.2 ∂(timeMeasure T).prod P := by
  have hmap := (hW.l2Integral T).inner_map_map
    ((hK.memLp_predictableMeasure T).toLp (Function.uncurry K))
    ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H))
  rw [← hJ.toLp_eq_l2Integral hW hK T, ← hI.toLp_eq_l2Integral hW hH T,
    L2.inner_def, L2.inner_def] at hmap
  simp only [RCLike.inner_apply, conj_trivial] at hmap
  rw [← integral_congr_ae (((hI.memLp hW hH T).coeFn_toLp.and (hJ.memLp hW hK T).coeFn_toLp).mono
      fun _ ⟨h1, h2⟩ ↦ congrArg₂ (· * ·) h1 h2), hmap,
    integral_congr_ae (((hH.memLp_predictableMeasure T).coeFn_toLp.and
      (hK.memLp_predictableMeasure T).coeFn_toLp).mono fun _ ⟨h1, h2⟩ ↦ congrArg₂ (· * ·) h1 h2)]
  exact ℱ.integral_predictableMeasure P (hH.isStronglyPredictable.mul hK.isStronglyPredictable) T

/-- *$`(s, t]`-increment Bochner-integral Itô isometry*: for $`s \le t`,
$`E[(I t - I s)^2] = E[\int_{(s, t]} H^2]`, without assuming path continuity of {lean}`W`. -/
theorem integral_sub_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p, (Ioc s t).indicator (H · p.2) p.1 ^ 2 ∂(timeMeasure t).prod P := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have heq : ∫ ω, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p, (Ioi s).indicator (H · p.2) p.1 ^ 2 ∂(timeMeasure t).prod P := by
    simpa only [min_eq_left hst] using
      (hI.indicator_Ioi hW s).integral_sq hW (hH.indicator_Ioi s) t
  exact heq.trans (integral_congr_ae
    ((indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure_prod H s t).mono fun _ hp ↦
      congrArg (· ^ 2) hp))

end IsItoIntegral

end TauCeti.Probability
