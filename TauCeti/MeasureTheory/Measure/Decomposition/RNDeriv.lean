/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Radon–Nikodym derivatives: real conversion, square roots and bounds

For a σ-finite measure $`\mu`, embedding the real-valued Radon–Nikodym derivative
$`\operatorname{toReal}(\operatorname{rnDeriv}(\mu, \nu)(\cdot))` back into $`\mathbb{R}\ge0\infty`
recovers $`\operatorname{rnDeriv}(\mu, \nu)` $`\nu`-almost everywhere
({forward}`MeasureTheory.Measure.ofReal_toReal_rnDeriv`), and when $`\mu \ll \nu` the real
derivative is positive $`\mu`-almost everywhere
({forward}`MeasureTheory.Measure.toReal_rnDeriv_pos`).

The square root $`\sqrt{d\mu/d\nu}` of the density of a finite measure $`\mu` is square-integrable
with respect to any reference measure $`\nu`
({forward}`MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`), since its square integrates to at
most the mass of $`\mu`. Square roots of densities are the objects compared in $`L^2(\nu)` by the
Hellinger distance. For $`\nu \ll \kappa`, multiplication by $`\sqrt{d\nu/d\kappa}` is an isometry
from $`L^2(\nu)` into $`L^2(\kappa)`
({forward}`MeasureTheory.Measure.eLpNorm_sqrt_toReal_rnDeriv_mul`), which is how square-root
densities are compared across reference measures.

For finite $`\mu` and $`\nu` and any reference measure $`\kappa`, the geometric mean
$`\sqrt{d\mu/d\kappa \cdot d\nu/d\kappa}` of the two densities is integrable, being dominated by
their arithmetic mean, and so is the squared difference
$`(\sqrt{d\mu/d\kappa} - \sqrt{d\nu/d\kappa})^2` of their square roots.

A measure dominated by a multiple of a σ-finite measure, $`\mu \le c \cdot \nu`, has density at most
$`c`: $`d\mu/d\nu \le c` holds $`\nu`-almost everywhere. For {forward_lean}`c = ENNReal.ofReal M`
this gives a measurable real density $`f` with $`0 \le f \le M` everywhere and $`\mu = f \nu`.

A measure $`\mu` is absolutely continuous with respect to $`\nu` exactly when the reverse density
$`d\nu/d\mu` is positive $`\mu`-almost everywhere.

For $`\mu \ll \nu` and a threshold $`C`, splitting a set at the level $`C` of $`d\mu/d\nu` bounds
its $`\mu`-mass by $`C` times its $`\nu`-mass plus the $`\mu`-mass of $`\{d\mu/d\nu > C\}`.

## Main results

* {forward}`MeasureTheory.Measure.ofReal_toReal_rnDeriv`:
  $`\operatorname{ofReal} \circ \operatorname{toReal}(\operatorname{rnDeriv}(\mu, \nu)(\cdot))`
  agrees $`\nu`-almost everywhere with $`\operatorname{rnDeriv}(\mu, \nu)` for σ-finite $`\mu`.
* {forward}`MeasureTheory.Measure.toReal_rnDeriv_pos`:
  $`0 < \operatorname{toReal}(\operatorname{rnDeriv}(\mu, \nu)(\cdot))` holds $`\mu`-almost
  everywhere when $`\mu \ll \nu`.
* {forward}`MeasureTheory.Measure.memLp_two_sqrt_toReal_rnDeriv`: $`\sqrt{d\mu/d\nu} \in L^2(\nu)`
  for finite $`\mu`.
* {forward}`MeasureTheory.Measure.eLpNorm_sqrt_toReal_rnDeriv_mul`:
  $`\|\sqrt{d\nu/d\kappa}\, f\|_{L^2(\kappa)} = \|f\|_{L^2(\nu)}` for $`\nu \ll \kappa`;
  {forward}`MeasureTheory.Measure.aestronglyMeasurable_sqrt_toReal_rnDeriv_mul_iff` is the
  corresponding statement for measurability.
* {forward}`MeasureTheory.Measure.integrable_sqrt_toReal_rnDeriv_mul`:
  $`\sqrt{d\mu/d\kappa \cdot d\nu/d\kappa}` is $`\kappa`-integrable for finite $`\mu` and $`\nu`.
* {forward}`MeasureTheory.Measure.integrable_sq_sqrt_toReal_rnDeriv_sub`:
  $`(\sqrt{d\mu/d\kappa} - \sqrt{d\nu/d\kappa})^2` is $`\kappa`-integrable for finite $`\mu` and
  $`\nu`.
* {forward}`MeasureTheory.Measure.rnDeriv_le_of_le_smul`: $`d\mu/d\nu \le c` almost everywhere if
  $`\mu \le c \cdot \nu`.
* {forward}`MeasureTheory.Measure.rnDeriv_le_rnDeriv_of_le`: $`d\mu_1/d\nu \le d\mu_2/d\nu` almost
  everywhere if $`\mu_1 \le \mu_2`.
* {forward}`MeasureTheory.Measure.rnDeriv_le_inv_of_smul_le`: $`d\mu/d\nu \le c^{-1}` almost
  everywhere if $`c \cdot \mu \le \nu`.
* {forward}`MeasureTheory.Measure.exists_eq_withDensity_of_le_smul`: $`\mu \le M \cdot \nu` is
  $`f \nu` for a measurable $`f` with values in $`[0, M]`.
* {forward}`MeasureTheory.Measure.absolutelyContinuous_iff_ae_rnDeriv_pos`: $`\mu \ll \nu` if and
  only if $`0 < d\nu/d\mu` holds $`\mu`-almost everywhere.
* {forward}`MeasureTheory.Measure.measure_le_mul_add_measure_lt_rnDeriv`,
  {forward}`MeasureTheory.Measure.measureReal_le_mul_add_measureReal_lt_rnDeriv`: for
  $`\mu \ll \nu`, $`\mu(A) \le C \nu(A) + \mu\{d\mu/d\nu > C\}`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

/-- For a σ-finite measure {lean}`μ`, embedding the real-valued Radon–Nikodym derivative
{lean}`fun x ↦ (μ.rnDeriv ν x).toReal` back into $`\mathbb{R}\ge0\infty` recovers
{lean}`μ.rnDeriv ν` {lean}`ν`-almost everywhere. -/
theorem ofReal_toReal_rnDeriv (μ ν : Measure α) [SigmaFinite μ] :
    (fun x ↦ ENNReal.ofReal (μ.rnDeriv ν x).toReal) =ᵐ[ν] μ.rnDeriv ν :=
  (μ.rnDeriv_lt_top ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx.ne

/-- For $`\mu \ll \nu` with {lean}`μ` σ-finite, the real Radon–Nikodym derivative
{lean}`fun x ↦ (μ.rnDeriv ν x).toReal` is positive {lean}`μ`-almost everywhere. -/
theorem toReal_rnDeriv_pos {μ ν : Measure α} [HaveLebesgueDecomposition μ ν] [SigmaFinite μ]
    (hμν : μ ≪ ν) : ∀ᵐ x ∂μ, 0 < (μ.rnDeriv ν x).toReal := by
  filter_upwards [rnDeriv_pos hμν, hμν.ae_le (rnDeriv_lt_top μ ν)] with x h0 htop
  exact ENNReal.toReal_pos h0.ne' htop.ne

/-- The square root of the real Radon–Nikodym derivative is measurable. -/
theorem measurable_sqrt_toReal_rnDeriv (μ ν : Measure α) :
    Measurable (fun x ↦ √(μ.rnDeriv ν x).toReal) :=
  (μ.measurable_rnDeriv ν).ennreal_toReal.sqrt

/-- The square root of the real Radon–Nikodym derivative is almost everywhere strongly
measurable with respect to the reference measure. -/
theorem aestronglyMeasurable_sqrt_toReal_rnDeriv (μ ν : Measure α) :
    AEStronglyMeasurable (fun x ↦ √(μ.rnDeriv ν x).toReal) ν :=
  (μ.measurable_sqrt_toReal_rnDeriv ν).aestronglyMeasurable

/-- The square root $`\sqrt{d\mu/d\nu}` of the density of a finite measure {lean}`μ` is
square-integrable, whatever the reference measure {lean}`ν`: its square integrates to at most the
mass of {lean}`μ`. -/
theorem memLp_two_sqrt_toReal_rnDeriv (μ ν : Measure α) [IsFiniteMeasure μ] :
    MemLp (fun x ↦ √(μ.rnDeriv ν x).toReal) 2 ν := by
  refine (memLp_two_iff_integrable_sq
    (μ.aestronglyMeasurable_sqrt_toReal_rnDeriv ν)).mpr ?_
  simpa only [Real.sq_sqrt ENNReal.toReal_nonneg] using integrable_toReal_rnDeriv

/-- The geometric mean $`\sqrt{d\mu/d\kappa \cdot d\nu/d\kappa}` of the densities of finite measures
{lean}`μ` and {lean}`ν` is integrable, whatever the reference measure {lean}`κ`. -/
theorem integrable_sqrt_toReal_rnDeriv_mul (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ √((μ.rnDeriv κ x).toReal * (ν.rnDeriv κ x).toReal)) κ := by
  have hpq : Integrable (fun x ↦ ((μ.rnDeriv κ x).toReal + (ν.rnDeriv κ x).toReal) / 2) κ :=
    (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).div_const 2
  refine hpq.mono ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((μ.measurable_rnDeriv κ).ennreal_toReal.mul
      (ν.measurable_rnDeriv κ).ennreal_toReal).sqrt.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact Real.sqrt_mul_le_half_add (by positivity)

/-- The squared difference $`(\sqrt{d\mu/d\kappa} - \sqrt{d\nu/d\kappa})^2` of the square roots of
the densities of finite measures {lean}`μ` and {lean}`ν` is integrable, whatever the reference
measure {lean}`κ`. -/
theorem integrable_sq_sqrt_toReal_rnDeriv_sub (μ ν κ : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun x ↦ (√(μ.rnDeriv κ x).toReal - √(ν.rnDeriv κ x).toReal) ^ 2) κ := by
  simp only [Real.sq_sqrt_sub_sqrt ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  exact (integrable_toReal_rnDeriv.add integrable_toReal_rnDeriv).sub
    ((integrable_sqrt_toReal_rnDeriv_mul μ ν κ).const_mul 2)

/-- If $`\mu \le c \cdot \nu` for a σ-finite {lean}`ν`, the Radon–Nikodym derivative $`d\mu/d\nu` is
at most {lean}`c` {lean}`ν`-almost everywhere. This generalises
{name}`MeasureTheory.Measure.rnDeriv_le_one_of_le` (the case $`c = 1`), whose proof it follows. -/
theorem rnDeriv_le_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ c := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s _ _ ↦ ?_
  rw [setLIntegral_const, ← smul_eq_mul, ← smul_apply]
  exact (setLIntegral_rnDeriv_le s).trans (h s)

/-- The Radon-Nikodym derivative is monotone in the measure: if $`\mu_1 \le \mu_2` for σ-finite
{lean}`μ₂` and {lean}`ν`, then $`d\mu_1/d\nu \le d\mu_2/d\nu` holds {lean}`ν`-almost everywhere. -/
theorem rnDeriv_le_rnDeriv_of_le {μ₁ μ₂ ν : Measure α} [SigmaFinite μ₂] [SigmaFinite ν]
    (h : μ₁ ≤ μ₂) : μ₁.rnDeriv ν ≤ᵐ[ν] μ₂.rnDeriv ν := by
  have := sigmaFinite_of_le μ₂ h
  -- Compare the densities with respect to `ξ = μ₂ + ν`, which dominates `μ₁`, `μ₂` and `ν`.
  have h₁ : μ₁ ≪ μ₂ + ν := (absolutelyContinuous_of_le h).add_right ν
  have h₂ : μ₂ ≪ μ₂ + ν := AbsolutelyContinuous.rfl.add_right ν
  have hν : ν ≪ μ₂ + ν := AbsolutelyContinuous.rfl.add_right' μ₂
  have hle : μ₁.rnDeriv (μ₂ + ν) ≤ᵐ[μ₂ + ν] μ₂.rnDeriv (μ₂ + ν) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ₁.measurable_rnDeriv _) fun s _ _ ↦ by
      rw [setLIntegral_rnDeriv h₁, setLIntegral_rnDeriv h₂]
      exact h s
  filter_upwards [rnDeriv_eq_div h₁ hν, rnDeriv_eq_div h₂ hν, hν.ae_le hle] with x hx₁ hx₂ hx
  rw [hx₁, hx₂]
  gcongr

/-- If a σ-finite measure {lean}`ν` dominates $`c \cdot \mu` for a finite nonnegative coefficient
{lean}`c`, then $`d\mu/d\nu` is bounded by the extended reciprocal of {lean}`c` almost everywhere
for {lean}`ν`. -/
theorem rnDeriv_le_inv_of_smul_le {μ ν : Measure α} [SigmaFinite ν] {c : ℝ≥0}
    (h : (c : ℝ≥0∞) • μ ≤ ν) : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ (c : ℝ≥0∞)⁻¹ := by
  by_cases hc : (c : ℝ≥0∞) = 0
  · rw [hc, ENNReal.inv_zero]
    exact ae_of_all _ fun _ ↦ le_top
  apply rnDeriv_le_of_le_smul
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc ENNReal.coe_ne_top, one_smul] using
    smul_le_smul_left (c : ℝ≥0∞)⁻¹ h

/-- A measure with $`\mu \le M \cdot \nu`, for a σ-finite {lean}`ν` and $`0 \le M`, is $`f \nu` for
a measurable density $`f` with $`0 \le f \le M` everywhere. -/
theorem exists_eq_withDensity_of_le_smul {μ ν : Measure α} [SigmaFinite ν] {M : ℝ} (hM : 0 ≤ M)
    (h : μ ≤ ENNReal.ofReal M • ν) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ M) ∧
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (f x) := by
  have : SigmaFinite μ := sigmaFinite_of_le (M.toNNReal • ν) h
  refine ⟨fun x ↦ min (μ.rnDeriv ν x).toReal M,
    (μ.measurable_rnDeriv ν).ennreal_toReal.min measurable_const,
    fun x ↦ le_min ENNReal.toReal_nonneg hM, fun x ↦ min_le_right _ _, ?_⟩
  conv_lhs => rw [← withDensity_rnDeriv_eq μ ν (absolutelyContinuous_of_le_smul h)]
  refine withDensity_congr_ae ?_
  filter_upwards [rnDeriv_le_of_le_smul h] with x hx
  rw [min_eq_left (ENNReal.toReal_le_of_le_ofReal hM hx),
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)]

/-- A measure {lean}`μ` is absolutely continuous with respect to {lean}`ν` exactly when the reverse
density $`d\nu/d\mu` is positive {lean}`μ`-almost everywhere. The forward direction is
{name}`MeasureTheory.Measure.rnDeriv_pos'`; the converse holds for arbitrary measures, since
$`\mu \ll \operatorname{withDensity}(\mu, d\nu/d\mu) \le \nu`. -/
theorem absolutelyContinuous_iff_ae_rnDeriv_pos {μ ν : Measure α} [HaveLebesgueDecomposition ν μ]
    [SigmaFinite μ] : μ ≪ ν ↔ ∀ᵐ x ∂μ, 0 < ν.rnDeriv μ x := by
  refine ⟨rnDeriv_pos', fun h ↦ ?_⟩
  refine (withDensity_absolutelyContinuous' (ν.measurable_rnDeriv μ).aemeasurable ?_).trans
    (withDensity_rnDeriv_le ν μ).absolutelyContinuous
  filter_upwards [h] with x hx using hx.ne'

/-- For $`\nu \ll \kappa`, a function {lean}`f` is {lean}`ν`-almost everywhere strongly measurable
exactly when $`\sqrt{d\nu/d\kappa}\, f` is {lean}`κ`-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_sqrt_toReal_rnDeriv_mul_iff {ν κ : Measure α} [SigmaFinite ν]
    [SigmaFinite κ] (hνκ : ν ≪ κ) {f : α → ℝ} :
    AEStronglyMeasurable (fun x ↦ √(ν.rnDeriv κ x).toReal * f x) κ ↔
      AEStronglyMeasurable f ν := by
  have hw := (ν.measurable_rnDeriv κ).ennreal_toReal.sqrt
  constructor
  · -- `ν`-almost everywhere the density is positive, so `f = (√(dν/dκ))⁻¹ (√(dν/dκ) f)`
    refine fun hf ↦ ((hw.inv.aestronglyMeasurable.mul hf).mono_ac hνκ).congr ?_
    filter_upwards [toReal_rnDeriv_pos hνκ] with x hx
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hx).ne' _
  · -- `ν = (dν/dκ) κ`, so `(dν/dκ) f` is `κ`-measurable, and `√(dν/dκ) f = (√(dν/dκ))⁻¹ (dν/dκ) f`
    intro hf
    have hν : ν = κ.withDensity fun x ↦ ((ν.rnDeriv κ x).toNNReal : ℝ≥0∞) := by
      conv_lhs => rw [← withDensity_rnDeriv_eq ν κ hνκ]
      refine withDensity_congr_ae ?_
      filter_upwards [ν.rnDeriv_lt_top κ] with x hx
      exact (ENNReal.coe_toNNReal hx.ne).symm
    rw [hν, aestronglyMeasurable_withDensity_iff (ν.measurable_rnDeriv κ).ennreal_toNNReal] at hf
    refine (hw.inv.aestronglyMeasurable.mul hf).congr (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.coe_toNNReal_eq_toReal, smul_eq_mul, Pi.mul_apply, Pi.inv_apply]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ν.rnDeriv κ x)) with h0 | hpos
    · simp [← h0]
    · have hs := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
      linear_combination -f x * Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := ν.rnDeriv κ x))

/-- *Change of reference measure in $`L^2`.* For $`\nu \ll \kappa`, multiplication by the
square-root density $`\sqrt{d\nu/d\kappa}` is an isometry from $`L^2(\nu)` into $`L^2(\kappa)`:
$`\|\sqrt{d\nu/d\kappa}\, f\|_{L^2(\kappa)} = \|f\|_{L^2(\nu)}` for every {lean}`f`, both sides
being $`\infty` when {lean}`f` is not {lean}`ν`-almost everywhere strongly measurable. -/
theorem eLpNorm_sqrt_toReal_rnDeriv_mul {ν κ : Measure α} [SigmaFinite ν] [SigmaFinite κ]
    (hνκ : ν ≪ κ) (f : α → ℝ) :
    eLpNorm (fun x ↦ √(ν.rnDeriv κ x).toReal * f x) 2 κ = eLpNorm f 2 ν := by
  by_cases hf : AEStronglyMeasurable f ν
  · have hf' := (aestronglyMeasurable_sqrt_toReal_rnDeriv_mul_iff hνκ).mpr hf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
    congr 1
    conv_rhs => rw [← withDensity_rnDeriv_eq ν κ hνκ]
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (ν.measurable_rnDeriv κ)
      (ν.rnDeriv_lt_top κ)]
    refine lintegral_congr_ae ?_
    filter_upwards [ofReal_toReal_rnDeriv ν κ] with x hx
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.mul_apply, eNorm_mul, mul_pow,
      ← eNorm_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      hx]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable
      (mt (aestronglyMeasurable_sqrt_toReal_rnDeriv_mul_iff hνκ).mp hf)]


/-- For $`\mu \ll \nu`, the {lean}`μ`-mass of a measurable set {lean}`A` is at most $`C \nu(A)` plus
the {lean}`μ`-mass of the set where $`d\mu/d\nu > C`. -/
theorem measure_le_mul_add_measure_lt_rnDeriv {μ ν : Measure α} [HaveLebesgueDecomposition μ ν]
    (hμν : μ ≪ ν) {A : Set α} (hA : MeasurableSet A) (C : ℝ≥0) :
    μ A ≤ C * ν A + μ {x | (C : ℝ≥0∞) < μ.rnDeriv ν x} := by
  set B := {x | (C : ℝ≥0∞) < μ.rnDeriv ν x}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_rnDeriv _ _)
  calc μ A ≤ μ (A \ B) + μ B :=
        (measure_mono (Set.subset_union_left.trans Set.sdiff_union_self.symm.subset)).trans
          (measure_union_le _ _)
    _ = (∫⁻ x in A \ B, μ.rnDeriv ν x ∂ν) + μ B := by
        rw [setLIntegral_rnDeriv' hμν (hA.diff hB)]
    _ ≤ (∫⁻ _ in A \ B, (C : ℝ≥0∞) ∂ν) + μ B := by
        gcongr 1
        exact setLIntegral_mono' (hA.diff hB) fun x hx ↦ not_lt.1 hx.2
    _ ≤ C * ν A + μ B := by
        rw [setLIntegral_const]
        gcongr
        exact Set.sdiff_subset

/-- For finite measures $`\mu \ll \nu`, the real {lean}`μ`-mass of a measurable set {lean}`A` is at
most $`C \nu(A)` plus the real {lean}`μ`-mass of the set where $`d\mu/d\nu > C`. -/
theorem measureReal_le_mul_add_measureReal_lt_rnDeriv {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≪ ν) {A : Set α} (hA : MeasurableSet A) (C : ℝ≥0) :
    μ.real A ≤ C * ν.real A + μ.real {x | (C : ℝ≥0∞) < μ.rnDeriv ν x} := by
  have h := ENNReal.toReal_mono (by finiteness) (measure_le_mul_add_measure_lt_rnDeriv hμν hA C)
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.coe_toReal] at h

end MeasureTheory.Measure
