/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.ConfigLaw
public import TauCeti.Probability.PointProcess.Finite.Stability
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalisability for finite Gibbs point processes

{forward}`TauCeti.lintegral_poissonConfigLaw_lt_top_of_isRuelleStable` uses the product bound from
{name (full := TauCeti.Probability.IsRuelleStable)}`Probability.IsRuelleStable` and the tuple
expansion of {name (full := TauCeti.poissonConfigLaw)}`poissonConfigLaw` to establish finiteness of
the lower integral. The bound on each sector is
{forward}`TauCeti.lintegral_map_toConfig_le_of_product_bound`.

A function $`h \ge 0` on configurations whose integral $`Z` against the Poisson law of the window is
neither $`0` nor $`\infty` is the unnormalised density of the probability measure
$`\operatorname{configLaw}(\mu, W, h)`, with density $`h / Z`. A locally stable $`h` with
$`h \emptyset \ne 0` and integrable bound on a window of finite measure is of this kind.

The normalised law {name}`TauCeti.configLaw` and its normalisation theorem
{name}`TauCeti.isProbabilityMeasure_configLaw` are defined in
{module}`TauCeti.Probability.PointProcess.Finite.ConfigLaw`.

## Main statements

* {forward}`TauCeti.lintegral_poissonConfigLaw_lt_top_of_isRuelleStable`: a Ruelle stable function
  with integrable bound has finite integral.
* {forward}`TauCeti.lintegral_poissonConfigLaw_le_of_isLocallyStable_const`: for a constant bound
  $`\beta` and an intensity without atoms in $`W`,
  $`\int h \le h(\emptyset) e^{(\beta - 1) \mu(W)}`.
* {forward}`TauCeti.normalisable_of_isLocallyStable`: a locally stable $`h` with
  $`h \emptyset \ne 0` and integrable bound on a window of finite measure has
  $`0 < \int h < \infty`, and $`\operatorname{configLaw}(\mu, W, h)` is a probability measure.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 6.1 (after Definition 6.2).
* M. N. M. van Lieshout, _Theory of Spatial Statistics_, Chapman & Hall/CRC, 2019,
  Proposition 4.2, pp. 106–107.

The counterparts for real-valued densities, the source's finiteness lemma for the Poisson integral
of a Ruelle stable density, its bound on the Poisson integral of a locally stable density with
constant envelope and its normalisability lemma for locally stable densities, are proved in the
file MSSS/GibbsPointProcesses/Finite/Reference.lean of B. Braams,
[lean-MSSS](https://github.com/bjbraams/lean-MSSS).
-/

public section

open MeasureTheory
open scoped ENNReal NNReal TauCeti.FiniteConfiguration

namespace TauCeti

/-- A finite-set product bound on the window {lean}`W` bounds the lower integral on each tuple
sector. Clamping the envelope at $`1` accounts for repeated coordinates. -/
theorem lintegral_map_toConfig_le_of_product_bound {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {W : Set S} {φ : S → ℝ≥0}
    {h : Finset S → ℝ≥0} {a : ℝ≥0} (hW : NullMeasurableSet W μ)
    (ha : ∀ x : Finset S, (x : Set S) ⊆ W → h x ≤ a * ∏ y ∈ x, φ y) (n : ℕ) :
    ∫⁻ x, (h x : ℝ≥0∞) ∂(Measure.pi (fun _ : Fin n => μ.restrict W)).map toConfig ≤
      (a : ℝ≥0∞) * (∫⁻ y in W, (↑(max 1 (φ y)) : ℝ≥0∞) ∂μ) ^ n := by
  classical
  let ψ : S → ℝ≥0 := fun x => max 1 (φ x)
  have hae : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ.restrict W), ∀ i, x i ∈ W :=
    Measure.ae_pi_of_ae fun _ => ae_restrict_mem₀ hW
  calc
    _ ≤ ∫⁻ x : Fin n → S, (h (toConfig x) : ℝ≥0∞) ∂Measure.pi (fun _ => μ.restrict W) :=
      lintegral_map_le (fun x => (h x : ℝ≥0∞)) (measurable_toConfig n).aemeasurable
    _ ≤ ∫⁻ x : Fin n → S, (a : ℝ≥0∞) * ∏ i, (ψ (x i) : ℝ≥0∞)
          ∂Measure.pi (fun _ => μ.restrict W) := by
        refine lintegral_mono_ae (hae.mono fun x hx => ?_)
        have hxW : (toConfig x : Set S) ⊆ W := by
          rw [coe_toConfig, Set.range_subset_iff]
          exact hx
        have hp : ∏ y ∈ toConfig x, φ y ≤ ∏ i, ψ (x i) := by
          calc
            _ ≤ ∏ y ∈ toConfig x, ψ y := Finset.prod_le_prod fun _ _ => le_max_right _ _
            _ ≤ _ := by
              rw [toConfig_def]
              exact Finset.prod_image_le_of_one_le fun y _ => le_max_left _ _
        exact_mod_cast (ha _ hxW).trans (mul_le_mul_right hp a)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      by_cases hμ : μ W = ∞
      · cases n with
        | zero => simp
        | succ n =>
          have hψ : ∫⁻ y in W, (↑(max 1 (φ y)) : ℝ≥0∞) ∂μ = ∞ := by
            apply top_unique
            calc
              ∞ = ∫⁻ _ in W, (1 : ℝ≥0∞) ∂μ := by simp [hμ]
              _ ≤ _ := lintegral_mono fun y => by
                simpa only [ENNReal.coe_one] using ENNReal.coe_le_coe.2 (le_max_left 1 (φ y))
          rw [hψ]
          by_cases ha0 : a = 0 <;> simp [ha0]
      · have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hμ
        have hprod := TauCeti.lintegral_fintype_prod_le_prod
          (fun _ : Fin n => μ.restrict W) (fun _ => ψ)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          mul_le_mul_right hprod (a : ℝ≥0∞)

/-- A Ruelle-stable nonnegative density has finite lower integral against the Poisson configuration
law if its envelope has finite lower integral on the null-measurable window {lean}`W`.
See Møller and Waagepetersen, _Statistical Inference and Simulation for Spatial Point Processes_,
Section 6.1, after Definition 6.2. -/
theorem lintegral_poissonConfigLaw_lt_top_of_isRuelleStable {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {W : Set S} {φ : S → ℝ≥0} {h : Finset S → ℝ≥0}
    (hW : NullMeasurableSet W μ) (hφ : ∫⁻ x in W, (φ x : ℝ≥0∞) ∂μ < ∞)
    (hh : Probability.IsRuelleStable W φ h) :
    ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W < ∞ := by
  classical
  by_cases hμ : μ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hμ]
  obtain ⟨a, ha⟩ := Probability.isRuelleStable_def.mp hh
  let ψ : S → ℝ≥0 := fun x => max 1 (φ x)
  let b := ∫⁻ x in W, (ψ x : ℝ≥0∞) ∂μ
  have hb : b ≤ μ W + ∫⁻ x in W, (φ x : ℝ≥0∞) ∂μ := by
    calc
      _ ≤ ∫⁻ x in W, 1 + (φ x : ℝ≥0∞) ∂μ :=
        lintegral_mono fun x => by
          have hx : ψ x ≤ 1 + φ x := max_le (le_add_of_nonneg_right zero_le)
            (le_add_of_nonneg_left zero_le)
          simpa only [ENNReal.coe_add, ENNReal.coe_one] using ENNReal.coe_le_coe.2 hx
      _ = _ := by rw [lintegral_add_left measurable_const]; simp
  have hbfin : b < ∞ := hb.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hμ, hφ⟩)
  rw [lintegral_poissonConfigLaw_eq_tsum]
  let c : ℝ≥0∞ := (a * ENNReal.expNeg (μ W) : ℝ≥0)
  calc
    _ ≤ c * ∑' n : ℕ, b ^ n / n.factorial := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun n => ?_
      calc
        _ ≤ ((ENNReal.expNeg (μ W) : ℝ≥0∞) / n.factorial) * ((a : ℝ≥0∞) * b ^ n) :=
          mul_le_mul_right (lintegral_map_toConfig_le_of_product_bound hW ha n) _
        _ = _ := by
          simp only [c, ENNReal.coe_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ < ∞ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.tsum_pow_div_factorial_lt_top_iff.mpr hbfin)

/-- For a function {lean}`h` that is locally stable on the window {lean}`W` with a constant bound
{lean}`β`, and an intensity that gives every point of {lean}`W` measure zero,
$`\int h \le h(\emptyset) e^{(\beta - 1) \mu(W)}`. When {lean}`μ W ≠ ∞`, there is equality for
$`h x = \beta^n(x)`, by {name}`TauCeti.lintegral_pow_card_poissonConfigLaw`. See van Lieshout,
_Theory of Spatial Statistics_, Proposition 4.2. -/
theorem lintegral_poissonConfigLaw_le_of_isLocallyStable_const {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] [DecidableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : NullMeasurableSet W μ) {β : ℝ≥0}
    {h : Finset S → ℝ≥0} (hls : Probability.IsLocallyStable W (fun _ => β) h) :
    ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ≤
      h ∅ * ENNReal.ofReal (Real.exp (((β : ℝ) - 1) * (μ W).toReal)) := by
  by_cases hμ : μ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top μ hμ]
  rw [← lintegral_pow_card_poissonConfigLaw μ hμ β, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ((ae_subset_poissonConfigLaw μ hW).mono fun x hx => ?_)
  have hx' : h x ≤ h ∅ * β ^ x.card := by
    simpa only [Finset.prod_const] using hls.le_mul_prod hx
  exact_mod_cast hx'

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {W : Set S} {h : Finset S → ℝ≥0}

/-- A function {lean}`h` that is locally stable on a window {lean}`W` of finite measure, with
$`h \emptyset \ne 0` and a bound {lean}`φ` of finite integral over {lean}`W`, is normalisable:
$`0 < \int h < \infty` against the Poisson law, so {lean}`configLaw μ W h` is a probability measure.
See van Lieshout, _Theory of Spatial Statistics_, Proposition 4.2. -/
theorem normalisable_of_isLocallyStable [DecidableEq S] (hWm : NullMeasurableSet W μ)
    (hW : μ W ≠ ∞) {φ : S → ℝ≥0} (hφ : ∫⁻ u in W, (φ u : ℝ≥0∞) ∂μ ≠ ∞)
    (hls : Probability.IsLocallyStable W φ h) (h0 : h ∅ ≠ 0) :
    0 < ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W ∧
      ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W < ∞ ∧ IsProbabilityMeasure (configLaw μ W h) := by
  have hpos : 0 < ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W :=
    lintegral_poissonConfigLaw_pos hW (ENNReal.coe_ne_zero.mpr h0)
  have hfin : ∫⁻ x, (h x : ℝ≥0∞) ∂poissonConfigLaw μ W < ∞ :=
    lintegral_poissonConfigLaw_lt_top_of_isRuelleStable hWm hφ.lt_top hls.isRuelleStable
  exact ⟨hpos, hfin, isProbabilityMeasure_configLaw hpos.ne' hfin.ne⟩

end TauCeti
