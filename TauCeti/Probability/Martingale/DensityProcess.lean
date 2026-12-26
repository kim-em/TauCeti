/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Trim
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolute continuity and singularity read off from a density process

Let $`\mu` and $`\nu` be finite measures on $`\Omega`, let $`\mathcal{F}` be a filtration indexed by
$`\mathbb{N}`, and let $`X n : \Omega \to \mathbb{R}\ge0\infty` be $`\mathcal{F} n`-measurable with
$`\mu(s) = \int^-_{s} X(n)(\omega) \, d\nu(\omega)` for every $`\mathcal{F} n`-measurable set $`s`:
each $`X(n)` is a density of $`\mu` with respect to $`\nu` on $`\mathcal{F} n`. Write
$`X = \limsup(X, n)`. When the union of the $`\mathcal{F} n` generates the σ-algebra of $`\Omega`,
the Lebesgue decomposition of $`\mu` with respect to $`\nu` is

$`\mu = \operatorname{withDensity}(\nu, X) + \mu|_{\{X = \infty\}}`, with $`X < \infty`
$`\nu`-almost everywhere,

so $`X` is a version of $`\operatorname{rnDeriv}(\mu, \nu)` and $`\mu|_{\{X = \infty\}}` is
$`\operatorname{singularPart}(\mu, \nu)`. Hence $`\mu \ll \nu` if and only if $`X < \infty`
$`\mu`-almost everywhere, if and only if $`\int^- X \, d\nu = \mu(\operatorname{univ})`; and
$`\mu \perp_m \nu` if and only if $`X = \infty` $`\mu`-almost everywhere, if and only if
$`\int^- X \, d\nu = 0`. Without the generating hypothesis, $`X(n)` still converges in
$`\mathbb{R}\ge0\infty` almost everywhere for $`\mu + \nu`.

This dichotomy decides whether a change of measure on path space given by a nonnegative
martingale is absolutely continuous or singular, as in the conceptual proof of the
Kesten–Stigum theorem.

The proof compares both measures with $`\rho = \mu + \nu`: on $`\mathcal{F} n`, $`(1 + X n)^{-1}` is
a version of the conditional expectation for $`\rho` of the Radon–Nikodym derivative
$`\operatorname{rnDeriv}(\nu, \rho)`, so Lévy's upward theorem
{name}`MeasureTheory.tendsto_ae_condExp` makes $`X(n)` converge $`\rho`-almost everywhere to
$`\operatorname{rnDeriv}(\nu, \rho)^{-1} - 1`.

## Main results

* {forward}`TauCeti.MeasureTheory.ae_tendsto_limsup_of_forall_setLIntegral_eq`: $`X(n)` converges to
  its $`\limsup` almost everywhere for $`\mu + \nu`.
* {forward}`TauCeti.MeasureTheory.eq_withDensity_limsup_add_restrict`: the decomposition above.
* {forward}`TauCeti.MeasureTheory.limsup_ae_eq_rnDeriv` and
  {forward}`TauCeti.MeasureTheory.singularPart_eq_restrict_limsup_eq_top`: its two parts.
* {forward}`TauCeti.MeasureTheory.absolutelyContinuous_iff_ae_limsup_lt_top`,
  {forward}`TauCeti.MeasureTheory.absolutelyContinuous_iff_lintegral_limsup_eq`,
  {forward}`TauCeti.MeasureTheory.mutuallySingular_iff_ae_limsup_eq_top` and
  {forward}`TauCeti.MeasureTheory.mutuallySingular_iff_lintegral_limsup_eq_zero`: the dichotomy.

## References

* R. Lyons and Y. Peres, _Probability on trees and networks_, Cambridge University Press, 2016,
  Lemma 12.2.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → ℝ≥0∞}

/-- The {name}`limsup` of a density process is measurable. -/
private lemma measurable_limsup (hXm : ∀ n, Measurable[ℱ n] (X n)) :
    Measurable fun ω ↦ limsup (fun n ↦ X n ω) atTop :=
  Measurable.limsup fun n ↦ (hXm n).mono (ℱ.le n) le_rfl

/-- The set where the {name}`limsup` of a density process is infinite is measurable. -/
private lemma measurableSet_limsup_eq_top (hXm : ∀ n, Measurable[ℱ n] (X n)) :
    MeasurableSet {ω | limsup (fun n ↦ X n ω) atTop = ∞} :=
  measurable_limsup hXm (measurableSet_singleton _)

/-- On {lean}`ℱ n`, {lean}`(1 + X n)⁻¹` is a version of the conditional expectation for $`\mu + \nu`
of the Radon–Nikodym derivative of {lean}`ν` with respect to $`\mu + \nu`. -/
private lemma toReal_inv_one_add_ae_eq_condExp [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {n : ℕ} (hXm : Measurable[ℱ n] (X n))
    (hX : ∀ s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    (fun ω ↦ ((1 + X n ω)⁻¹).toReal) =ᵐ[μ + ν]
      (μ + ν)[fun ω ↦ (ν.rnDeriv (μ + ν) ω).toReal | ℱ n] := by
  have hYm : Measurable[ℱ n] fun ω ↦ (1 + X n ω)⁻¹ := (measurable_const.add hXm).inv
  have hYm' : Measurable fun ω ↦ (1 + X n ω)⁻¹ := hYm.mono (ℱ.le n) le_rfl
  have hYlt : ∀ ω, (1 + X n ω)⁻¹ < ∞ := fun ω ↦ by simp
  have hXlt : ∀ᵐ ω ∂ν, X n ω < ∞ := by
    refine ae_lt_top (hXm.mono (ℱ.le n) le_rfl) ?_
    rw [← setLIntegral_univ, ← hX _ MeasurableSet.univ]
    exact measure_ne_top _ _
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le n) Measure.integrable_toReal_rnDeriv
    (fun s _ _ ↦ ?_) (fun s hs _ ↦ ?_) hYm.ennreal_toReal.aestronglyMeasurable
  · refine (Integrable.of_bound hYm'.ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)).integrableOn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simp)
  rw [Measure.setIntegral_toReal_rnDeriv (Measure.AbsolutelyContinuous.rfl.add_right' μ),
    integral_toReal hYm'.aemeasurable
    (ae_of_all _ hYlt), measureReal_def]
  congr 1
  rw [Measure.restrict_add, lintegral_add_measure,
    setLIntegral_eq_setLIntegral_mul_of_forall_setLIntegral_eq (ℱ.le n) hXm hX hYm hs,
    ← lintegral_add_left (f := fun ω ↦ (1 + X n ω)⁻¹ * X n ω)
      ((hYm.mul hXm).mono (ℱ.le n) le_rfl), ← setLIntegral_one]
  refine setLIntegral_congr_fun_ae (ℱ.le n s hs) (hXlt.mono fun ω hω _ ↦ ?_)
  rw [← mul_add_one, add_comm (X n ω) 1,
    ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hω.ne⟩)]

/-- Lévy's upward theorem for the density process: $`X(n)` converges almost everywhere for
$`\mu + \nu`, to $`G^{-1} - 1` where $`G` is the conditional expectation of
{lean}`ν.rnDeriv (μ + ν)` given {lean}`⨆ n, ℱ n`. -/
private lemma ae_tendsto_inv_ofReal_condExp_sub_one [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ∀ᵐ ω ∂(μ + ν), Tendsto (fun n ↦ X n ω) atTop (𝓝
      ((ENNReal.ofReal ((μ + ν)[fun ω ↦ (ν.rnDeriv (μ + ν) ω).toReal | ⨆ n, ℱ n] ω))⁻¹ - 1)) := by
  filter_upwards [tendsto_ae_condExp (μ := μ + ν) (ℱ := ℱ)
      fun ω ↦ (ν.rnDeriv (μ + ν) ω).toReal,
    ae_all_iff.2 fun n ↦ toReal_inv_one_add_ae_eq_condExp (hXm n) (hX n)] with ω hω hv
  have hcont : Continuous fun y : ℝ ↦ (ENNReal.ofReal y)⁻¹ - 1 :=
    (ENNReal.continuous_sub_right 1).comp (continuous_inv.comp ENNReal.continuous_ofReal)
  refine ((hcont.tendsto _).comp (hω.congr fun n ↦ (hv n).symm)).congr fun n ↦ ?_
  rw [Function.comp_apply, ENNReal.ofReal_toReal (by simp), inv_inv,
    ENNReal.add_sub_cancel_left ENNReal.one_ne_top]

/-- When the $`\mathcal{F} n` generate the σ-algebra,
$`\limsup X n = \operatorname{rnDeriv}(\nu, \mu + \nu)^{-1} - 1` almost everywhere for $`\mu + \nu`.
-/
private lemma limsup_ae_eq_inv_rnDeriv_sub_one [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    (fun ω ↦ limsup (fun n ↦ X n ω) atTop) =ᵐ[μ + ν]
      fun ω ↦ (ν.rnDeriv (μ + ν) ω)⁻¹ - 1 := by
  have h := ae_tendsto_inv_ofReal_condExp_sub_one hXm hX
  rw [hℱ, condExp_of_stronglyMeasurable le_rfl
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.stronglyMeasurable
    Measure.integrable_toReal_rnDeriv] at h
  filter_upwards [h, Measure.rnDeriv_ne_top ν (μ + ν)] with ω hω hne
  rw [ENNReal.ofReal_toReal hne] at hω
  exact hω.limsup_eq

/-- A density process converges in $`\mathbb{R}\ge0\infty` to its {name}`limsup` almost everywhere
for $`\mu + \nu`, so both {lean}`μ`- and {lean}`ν`-almost everywhere. The filtration need not
generate the σ-algebra. -/
theorem ae_tendsto_limsup_of_forall_setLIntegral_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ∀ᵐ ω ∂(μ + ν), Tendsto (fun n ↦ X n ω) atTop (𝓝 (limsup (fun n ↦ X n ω) atTop)) :=
  (ae_tendsto_inv_ofReal_condExp_sub_one hXm hX).mono fun _ h ↦ h.limsup_eq ▸ h

/-- The {name}`limsup` of a density process of {lean}`μ` with respect to {lean}`ν` is finite
{lean}`ν`-almost everywhere. The filtration need not generate the σ-algebra. -/
theorem ae_limsup_lt_top_of_forall_setLIntegral_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ∀ᵐ ω ∂ν, limsup (fun n ↦ X n ω) atTop < ∞ := by
  have hν : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  -- The conditional density of `ν` given `⨆ n, ℱ n` is positive `ν`-almost everywhere.
  have hpos := condExp_toReal_pos_withDensity (μ := μ + ν) (w := ν.rnDeriv (μ + ν))
    (iSup_le ℱ.le) (Measure.measurable_rnDeriv _ _).aemeasurable
  rw [Measure.withDensity_rnDeriv_eq _ _ hν] at hpos
  filter_upwards [hν.ae_le (ae_tendsto_inv_ofReal_condExp_sub_one hXm hX), hpos] with ω h hpos
  rw [h.limsup_eq]
  exact tsub_le_self.trans_lt (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hpos))

/-- The set where the {name}`limsup` of a density process of {lean}`μ` with respect to {lean}`ν` is
infinite is {lean}`ν`-null. -/
private lemma measure_limsup_eq_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    ν {ω | limsup (fun n ↦ X n ω) atTop = ∞} = 0 :=
  measure_eq_zero_iff_ae_notMem.2 <|
    (ae_limsup_lt_top_of_forall_setLIntegral_eq hXm hX).mono fun _ h ↦ h.ne

/-- *Lebesgue decomposition along a density process.* If the $`\mathcal{F} n` generate the σ-algebra
and $`X(n)` is a density of {lean}`μ` with respect to {lean}`ν` on $`\mathcal{F} n`, then
$`X = \limsup(X, n)` satisfies $`\mu = \operatorname{withDensity}(\nu, X) + \mu|_{\{X = \infty\}}`;
the second summand is singular with respect to {lean}`ν` by
{name}`TauCeti.MeasureTheory.ae_limsup_lt_top_of_forall_setLIntegral_eq`. -/
theorem eq_withDensity_limsup_add_restrict [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ = ν.withDensity (fun ω ↦ limsup (fun n ↦ X n ω) atTop) +
      μ.restrict {ω | limsup (fun n ↦ X n ω) atTop = ∞} := by
  set L := fun ω ↦ limsup (fun n ↦ X n ω) atTop with hLdef
  have hL : Measurable L := measurable_limsup hXm
  have hG := Measure.measurable_rnDeriv ν (μ + ν)
  have hμ : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  have hsum : ∀ᵐ ω ∂(μ + ν), μ.rnDeriv (μ + ν) ω + ν.rnDeriv (μ + ν) ω = 1 := by
    filter_upwards [Measure.rnDeriv_add' μ ν (μ + ν), Measure.rnDeriv_self (μ + ν)]
      with ω h1 h2
    rw [← Pi.add_apply, ← h1, h2]
  calc μ = (μ + ν).withDensity (μ.rnDeriv (μ + ν)) :=
        (Measure.withDensity_rnDeriv_eq μ _ hμ).symm
    _ = (μ + ν).withDensity (ν.rnDeriv (μ + ν) * L +
          {ω | L ω = ∞}.indicator (μ.rnDeriv (μ + ν))) := by
      refine withDensity_congr_ae ?_
      filter_upwards [limsup_ae_eq_inv_rnDeriv_sub_one hℱ hXm hX, hsum] with ω hLω hsum
      -- `hLω` is about the unfolded `limsup`; restate it through the abbreviation `L`.
      replace hLω : L ω = (ν.rnDeriv (μ + ν) ω)⁻¹ - 1 := by simpa only [hLdef] using hLω
      rw [Pi.add_apply, Pi.mul_apply, hLω]
      rcases eq_or_ne (ν.rnDeriv (μ + ν) ω) 0 with h0 | h0
      · rw [indicator_of_mem (by simp [hLω, h0])]
        simp [h0]
      · have hG1 : ν.rnDeriv (μ + ν) ω ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)
        have hS : ω ∉ {ω | L ω = ∞} := by
          simpa [hLω] using ENNReal.sub_ne_top (b := 1) (ENNReal.inv_ne_top.2 h0)
        rw [indicator_of_notMem hS, add_zero, ENNReal.mul_sub fun _ _ ↦ hG1, mul_one,
          ENNReal.mul_inv_cancel h0 hG1, ← hsum, ENNReal.add_sub_cancel_right hG1]
    _ = ν.withDensity L + μ.restrict {ω | L ω = ∞} := by
      rw [withDensity_add_left (hG.mul hL), withDensity_mul _ hG hL,
        withDensity_indicator (s := {ω | L ω = ∞}) (hL (measurableSet_singleton _)),
        ← restrict_withDensity' {ω | L ω = ∞},
        Measure.withDensity_rnDeriv_eq _ _ hν, Measure.withDensity_rnDeriv_eq _ _ hμ]

/-- The restriction of {lean}`μ` to the set where the {name}`limsup` of its density process is
infinite is singular with respect to {lean}`ν`. -/
private lemma restrict_limsup_eq_top_mutuallySingular [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ.restrict {ω | limsup (fun n ↦ X n ω) atTop = ∞} ⟂ₘ ν := by
  have hS := measurableSet_limsup_eq_top hXm
  exact ⟨_, hS.compl, by simp [Measure.restrict_apply hS.compl],
    by simpa using measure_limsup_eq_top hXm hX⟩

/-- If the $`\mathcal{F} n` generate the σ-algebra, the {name}`limsup` of a density process of
{lean}`μ` with respect to {lean}`ν` is a version of the Radon–Nikodym derivative
{lean}`μ.rnDeriv ν`, whether or not $`\mu \ll \nu`. -/
theorem limsup_ae_eq_rnDeriv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    (fun ω ↦ limsup (fun n ↦ X n ω) atTop) =ᵐ[ν] μ.rnDeriv ν :=
  Measure.eq_rnDeriv (measurable_limsup hXm)
    (restrict_limsup_eq_top_mutuallySingular hXm hX)
    ((eq_withDensity_limsup_add_restrict hℱ hXm hX).trans (add_comm _ _))

/-- If the $`\mathcal{F} n` generate the σ-algebra, the singular part of {lean}`μ` with respect to
{lean}`ν` is the restriction of {lean}`μ` to the set where the {name}`limsup` of its density process
is infinite. -/
theorem singularPart_eq_restrict_limsup_eq_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ.singularPart ν = μ.restrict {ω | limsup (fun n ↦ X n ω) atTop = ∞} :=
  (Measure.eq_singularPart (measurable_limsup hXm)
    (restrict_limsup_eq_top_mutuallySingular hXm hX)
    ((eq_withDensity_limsup_add_restrict hℱ hXm hX).trans (add_comm _ _))).symm

/-- $`\mu \ll \nu` exactly when the set where the {name}`limsup` of the density process is infinite
is {lean}`μ`-null. -/
private lemma absolutelyContinuous_iff_measure_limsup_eq_top [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ≪ ν ↔ μ {ω | limsup (fun n ↦ X n ω) atTop = ∞} = 0 := by
  rw [← Measure.singularPart_eq_zero, singularPart_eq_restrict_limsup_eq_top hℱ hXm hX,
    Measure.restrict_eq_zero]

/-- *Absolute continuity from a density process.* If the $`\mathcal{F} n` generate the σ-algebra and
$`X(n)` is a density of {lean}`μ` with respect to {lean}`ν` on $`\mathcal{F} n`, then $`\mu \ll \nu`
if and only if $`\limsup X n < \infty` {lean}`μ`-almost everywhere. -/
theorem absolutelyContinuous_iff_ae_limsup_lt_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ≪ ν ↔ ∀ᵐ ω ∂μ, limsup (fun n ↦ X n ω) atTop < ∞ := by
  rw [absolutelyContinuous_iff_measure_limsup_eq_top hℱ hXm hX, ae_iff]
  simp only [not_lt, top_le_iff]

/-- *Absolute continuity from a density process.* If the $`\mathcal{F} n` generate the σ-algebra and
$`X(n)` is a density of {lean}`μ` with respect to {lean}`ν` on $`\mathcal{F} n`, then $`\mu \ll \nu`
if and only if $`\int^- \limsup X n \, d\nu = \mu(\operatorname{univ})`. -/
theorem absolutelyContinuous_iff_lintegral_limsup_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ≪ ν ↔ ∫⁻ ω, limsup (fun n ↦ X n ω) atTop ∂ν = μ univ := by
  refine ⟨fun h ↦ (lintegral_congr_ae (limsup_ae_eq_rnDeriv hℱ hXm hX)).trans
    (Measure.lintegral_rnDeriv h), fun h ↦ ?_⟩
  have huniv := congrArg (· univ) (eq_withDensity_limsup_add_restrict hℱ hXm hX)
  simp only [add_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, h] at huniv
  rw [absolutelyContinuous_iff_measure_limsup_eq_top hℱ hXm hX]
  exact (ENNReal.add_right_inj (measure_ne_top μ univ)).1 (by rw [add_zero]; exact huniv.symm)

/-- *Singularity from a density process.* If the $`\mathcal{F} n` generate the σ-algebra and $`X(n)`
is a density of {lean}`μ` with respect to {lean}`ν` on $`\mathcal{F} n`, then {lean}`μ ⟂ₘ ν` if and
only if $`\limsup X n = \infty` {lean}`μ`-almost everywhere. -/
theorem mutuallySingular_iff_ae_limsup_eq_top [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ⟂ₘ ν ↔ ∀ᵐ ω ∂μ, limsup (fun n ↦ X n ω) atTop = ∞ := by
  have hS := measurableSet_limsup_eq_top hXm
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, hS.compl, ae_iff.1 h, by
    simpa using measure_limsup_eq_top hXm hX⟩⟩
  have hμ := eq_withDensity_limsup_add_restrict hℱ hXm hX
  rw [(withDensity_congr_ae (limsup_ae_eq_rnDeriv hℱ hXm hX)).trans
    ((Measure.withDensity_rnDeriv_eq_zero μ ν).2 h), zero_add] at hμ
  rw [hμ]
  exact ae_restrict_mem hS

/-- *Singularity from a density process.* If the $`\mathcal{F} n` generate the σ-algebra and $`X(n)`
is a density of {lean}`μ` with respect to {lean}`ν` on $`\mathcal{F} n`, then {lean}`μ ⟂ₘ ν` if and
only if $`\int^- \limsup X n \, d\nu = 0`. -/
theorem mutuallySingular_iff_lintegral_limsup_eq_zero [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hℱ : ⨆ n, ℱ n = mΩ) (hXm : ∀ n, Measurable[ℱ n] (X n))
    (hX : ∀ n s, MeasurableSet[ℱ n] s → μ s = ∫⁻ ω in s, X n ω ∂ν) :
    μ ⟂ₘ ν ↔ ∫⁻ ω, limsup (fun n ↦ X n ω) atTop ∂ν = 0 := by
  rw [lintegral_congr_ae (limsup_ae_eq_rnDeriv hℱ hXm hX),
    lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _), Measure.rnDeriv_eq_zero]

end TauCeti.MeasureTheory
