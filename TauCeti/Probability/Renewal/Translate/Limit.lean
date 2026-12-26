/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Translate.Bounds
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.MeasureTheory.Group.Convolution.IntervalBound
import TauCeti.MeasureTheory.Measure.Vague
import TauCeti.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of translated renewal measures are harmonic

Let $`U = \sum_n F^{*n}` be the renewal measure of a probability measure $`F` on $`\mathbb{R}\ge0`
with $`F\{0\} < 1`, and regard it as a measure on the real line. Translating it by $`-t` gives the
measure $`U_t = U \circ (s \mapsto s - t)^{-1}`, the image of $`U` under $`s \mapsto s - t`
({name}`MeasureTheory.Measure.translatedRenewalMeasure`), which sees the renewals near time $`t`.
The renewal equation $`U = \delta_0 + F * U` translates to

```
Uₜ = δ_{-t} + F ∗ Uₜ
```

({name}`MeasureTheory.Measure.translatedRenewalMeasure_eq_dirac_add_conv`).

As $`t \to \infty` the point mass $`\delta_{-t}` escapes to $`-\infty`. This file shows that
consequently every vague limit $`\eta` of translates $`U_{t i}` with $`t i \to \infty` is
$`F`-harmonic, $`F * \eta = \eta`. Vague convergence is expressed directly by convergence of the
integrals of all continuous compactly supported test functions, and $`\eta` is assumed locally
finite. No assumption on the mean of $`F` or on its lattice structure is needed.

In Feller's proof of Blackwell's renewal theorem for nonlattice $`F`, this harmonicity, combined
with the theorem that a uniformly locally bounded $`F`-harmonic measure is a multiple of Lebesgue
measure, identifies every limit of the translates.

## Main results

* {forward}`MeasureTheory.Measure.measure_Icc_le_of_tendsto_integral`: a locally finite vague limit
  $`\eta` of translates $`U_{t i}` inherits the local renewal bound,
  $`\eta [a, b] \le U [0, b - a + 2]`, so its masses of intervals of a fixed length are bounded
  uniformly in their position.
* {forward}`MeasureTheory.Measure.map_coe_conv_eq_self_of_tendsto_integral`: a locally finite vague
  limit $`\eta` of translates $`U_{t i}` with $`t i \to \infty` satisfies $`F * \eta = \eta`.

## Implementation notes

Testing the translated renewal equation against $`f` gives
$`\int f \, dU_t = f(-t) + \int \psi \, dU_t` with $`\psi(z) = \int f(x + z) \, dF(x)`. The
difficulty is that $`f` is compactly supported but $`\psi` need not be, because $`F` may have
unbounded support. The local renewal bound $`U [t, t + h] \le U [0, h]`
({name}`MeasureTheory.Measure.translatedRenewalMeasure_Icc_add_le`) bounds the mass of the
translates, and of their limit, on intervals of a fixed length uniformly in their position.
Splitting $`F` into its parts on $`[0, M]` and on $`(M, \infty)` then shows that the second part
contributes at most a constant multiple of $`F (M, \infty)` to every integral, uniformly along the
translates, and the first part gives a compactly supported test function.

## References

* William Feller, _An Introduction to Probability Theory and Its Applications_, vol. II, 2nd
  edition, Wiley, 1971, Chapter XI.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal CompactlySupported

namespace MeasureTheory.Measure

variable {μ : Measure ℝ≥0}

/-- A locally finite vague limit of translates of the renewal measure inherits the local renewal
bound, up to enlarging the length of the interval by $`2`. -/
theorem measure_Icc_le_of_tendsto_integral [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.NeBot] {t : ι → ℝ} {η : Measure ℝ} [IsLocallyFiniteMeasure η]
    (hη : ∀ f : C_c(ℝ, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μ.translatedRenewalMeasure (t i)) l
      (𝓝 (∫ x, f x ∂η))) (a b : ℝ) :
    η (Icc a b) ≤ μ.renewalMeasure (Iic (b - a + 2).toNNReal) := by
  -- Transfer the bound on the open neighbourhood `(a - 1, b + 1)` of `[a, b]` to the limit.
  refine isCompact_Icc.measure_le_of_tendsto_integral (V := Ioo (a - 1) (b + 1)) isOpen_Ioo
    (Icc_subset_Ioo (by linarith) (by linarith)) (Eventually.of_forall fun i ↦ ?_) hη
  refine (measure_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ?_))).trans
    (μ.translatedRenewalMeasure_Icc_add_le (t i) (a - 1) (b - a + 2).toNNReal)
  linarith [Real.le_coe_toNNReal (b - a + 2)]

variable [IsProbabilityMeasure μ]

/-- *Limits of translated renewal measures are harmonic.* Let {lean}`μ` be a probability measure on
$`\mathbb{R}\ge0` with {lean}`μ {0} < 1` and renewal measure $`U`. If the translates of $`U` under
$`s \mapsto s - t(i)` converge vaguely to a locally finite measure {lean}`η` on the real line, in
the sense that the integrals of all continuous compactly supported functions converge, along
translations $`t i \to \infty`, then $`\mu * \eta = \eta`, with {lean}`μ` regarded as a measure on
the real line.

Neither a finite mean nor a nonlattice hypothesis is needed. Local finiteness of {lean}`η` cannot be
dropped: the integrals of compactly supported functions do not determine a measure that is
infinite on compact sets. -/
theorem map_coe_conv_eq_self_of_tendsto_integral (hμ : μ {0} < 1) {ι : Type*} {l : Filter ι}
    [l.NeBot] {t : ι → ℝ} (ht : Tendsto t l atTop) (η : Measure ℝ) [IsLocallyFiniteMeasure η]
    (hη : ∀ f : C_c(ℝ, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂μ.translatedRenewalMeasure (t i)) l
      (𝓝 (∫ x, f x ∂η))) :
    μ.map ((↑) : ℝ≥0 → ℝ) ∗ η = η := by
  -- Local finiteness of the translates makes test functions integrable against them.
  have hU (i : ι) : IsLocallyFiniteMeasure (μ.translatedRenewalMeasure (t i)) :=
    μ.isLocallyFiniteMeasure_translatedRenewalMeasure hμ _
  -- The convolution `μ ∗ η` is locally finite, since `η` has uniformly bounded interval masses.
  have : IsLocallyFiniteMeasure (μ.map ((↑) : ℝ≥0 → ℝ) ∗ η) :=
    isLocallyFiniteMeasure_conv_of_measure_Icc_le two_pos (fun c ↦ by
      have := measure_Icc_le_of_tendsto_integral hη c (c + 2)
      rwa [show c + 2 - c + 2 = (4 : ℝ) by ring] at this)
      (μ.renewalMeasure_Iic_lt_top hμ (4 : ℝ).toNNReal).ne
  refine ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  obtain ⟨C, a, b, hf⟩ := f.exists_enorm_le_indicator
  set B := μ.renewalMeasure (Iic (b - a + 2).toNNReal)
  have hB : B ≠ ∞ := (μ.renewalMeasure_Iic_lt_top hμ _).ne
  have hBη (c : ℝ) : η (Icc (c + a) (c + b)) ≤ B := by
    simpa [show c + b - (c + a) = b - a by ring] using
      measure_Icc_le_of_tendsto_integral hη (c + a) (c + b)
  have hBU (i : ι) (c : ℝ) :
      μ.translatedRenewalMeasure (t i) (Icc (c + a) (c + b)) ≤ B :=
    (measure_mono (Icc_subset_Icc_right (by linarith [Real.le_coe_toNNReal (b - a)]))).trans
      ((μ.translatedRenewalMeasure_Icc_add_le (t i) (c + a) (b - a).toNNReal).trans
        (measure_mono (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal (by linarith)))))
  -- By the translated renewal equation, `∫ f dUᵢ = f (-tᵢ) + ∫ ψ dUᵢ` for
  -- `ψ z = ∫ f (x + z) dμ(x)`, and `f (-tᵢ)` vanishes eventually.
  have hdecomp (i : ι) : ∫ x, f x ∂μ.translatedRenewalMeasure (t i) =
      f (-t i) + ∫ z, ∫ x, f (x + z) ∂μ ∂μ.translatedRenewalMeasure (t i) := by
    have hi : Integrable f (μ.translatedRenewalMeasure (t i)) := f.integrable
    rw [translatedRenewalMeasure_eq_dirac_add_conv] at hi
    conv_lhs => rw [translatedRenewalMeasure_eq_dirac_add_conv]
    rw [integral_add_measure (integrable_add_measure.1 hi).1 (integrable_add_measure.1 hi).2,
      integral_dirac, integral_map_coe_conv hf (hBU i) hB]
  have hlim : Tendsto (fun i ↦ f (-t i)) l (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop (-a))] with i hi
    have hnot : -t i ∉ Icc a b := fun h ↦ by linarith [h.1]
    exact (by simpa [hnot] using hf (-t i) : f (-t i) = 0).symm
  have h1 : Tendsto (fun i ↦ ∫ z, ∫ x, f (x + z) ∂μ
      ∂μ.translatedRenewalMeasure (t i)) l (𝓝 (∫ x, f x ∂η)) := by
    have := (hη f).sub hlim
    rw [sub_zero] at this
    refine this.congr fun i ↦ ?_
    rw [hdecomp]
    ring
  rw [integral_map_coe_conv hf hBη hB]
  exact tendsto_nhds_unique (tendsto_integral_integral_comp_add hη hf hBU hBη hB) h1

end MeasureTheory.Measure
