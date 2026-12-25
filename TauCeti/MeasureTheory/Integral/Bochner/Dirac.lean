/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals against Dirac measures

A finite nonnegative combination $`\sum_{i \in s} c_i \delta_{x_i}` of Dirac measures integrates a
strongly measurable function to the weighted sum $`\sum_{i \in s} c_i f(x_i)` of its values at the
atoms. Mathlib's {name}`MeasureTheory.integral_sum_dirac` asks for measurable singletons (and a
finite-dimensional target) instead, which fails for the coarse σ-algebras of a filtration on a
finite probability space.

For a measure $`\mu`, a set $`s` and a point $`a`, the measure $`\mu|_s + \mu(s^c) \delta_a` keeps
$`\mu` on $`s` and moves the mass of $`\mu` outside $`s` to the point $`a`. It vanishes outside
every measurable set containing $`s` and $`a`, its integrals are
$`\int_s f \, d\mu + \mu(s^c) f(a)`, and for $`\|f\| \le C` they differ from the integrals against
$`\mu` by at most $`2 C \mu(s^c)`. Moving the tails of a measure on $`\mathbb{C}` to the origin in
this way gives a measure carried by a disc, which is how the compact moment lemma of
{module -checked}`TauCeti.MeasureTheory.Measure.NewtonMoments` is extended to measures with small
tails.

## Main results

* {forward}`MeasureTheory.StronglyMeasurable.integral_finsetSum_smul_dirac`:
  $`\int f \, d\left(\sum_{i \in s} c_i \delta_{x_i}\right) = \sum_{i \in s} c_i f(x_i)` for a
  strongly measurable $`f`.
* {forward}`TauCeti.restrict_add_smul_dirac_apply_compl_eq_zero`: $`\mu|_s + c \delta_a` vanishes
  outside every measurable set containing $`s` and $`a`.
* {forward}`TauCeti.measureReal_univ_restrict_add_smul_dirac`: $`\mu|_s + \mu(s^c) \delta_a` has the
  same total mass as $`\mu`.
* {forward}`TauCeti.integral_restrict_add_smul_dirac`:
  $`\int f \, d(\mu|_s + \mu(s^c) \delta_a) = \int_s f \, d\mu + \mu(s^c) f(a)`.
* {forward}`TauCeti.norm_integral_sub_integral_restrict_add_smul_dirac_le`: the integrals of $`f`
  against $`\mu` and against $`\mu|_s + \mu(s^c) \delta_a` differ by at most
  $`\left\|\int_{s^c} f \, d\mu\right\| + \mu(s^c) \|f(a)\|`.
* {forward}`TauCeti.norm_integral_sub_integral_restrict_add_smul_dirac_le_of_norm_le`: for
  $`\|f\| \le C`, they differ by at most $`2 C \mu(s^c)`.
* {forward}`TauCeti.integral_ofReal_smul_add_ofReal_smul_dirac`: integrals against the contamination
  $`(1 - \varepsilon) \mu + \varepsilon \delta_a` of $`\mu` at $`a`, $`0 \le \varepsilon \le 1`, are
  $`(1 - \varepsilon) \int f \, d\mu + \varepsilon f(a)`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} {a : α}

/-- The measure $`\mu|_s + c \delta_a` vanishes outside every measurable set {lean}`t` containing
{lean}`s` and {lean}`a`. -/
theorem restrict_add_smul_dirac_apply_compl_eq_zero (c : ℝ≥0) {t : Set α} (ht : MeasurableSet t)
    (hst : s ⊆ t) (ha : a ∈ t) : (μ.restrict s + c • Measure.dirac a) tᶜ = 0 := by
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ ht.compl, indicator_of_notMem (notMem_compl_iff.2 ha), smul_zero,
    add_zero, Measure.restrict_apply ht.compl]
  exact measure_mono_null (fun w hw => hw.1 (hst hw.2)) measure_empty

/-- Moving the mass of a finite measure {lean}`μ` outside a measurable set {lean}`s` to a point
preserves the total mass:
$`(\mu|_s + \mu(s^c) \delta_a)(\operatorname{univ}) = \mu(\operatorname{univ})`. -/
theorem measureReal_univ_restrict_add_smul_dirac [IsFiniteMeasure μ] (hs : MeasurableSet s) :
    (μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a).real univ = μ.real univ := by
  simp [measureReal_def, ENNReal.coe_toNNReal (measure_ne_top μ _), measure_add_measure_compl hs]

variable [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {f : α → E}

/-- Integrals against {lean}`μ` with its mass outside {lean}`s` moved to the point {lean}`a`:
$`\int f \, d(\mu|_s + \mu(s^c) \delta_a) = \int_s f \, d\mu + \mu(s^c) f(a)`. -/
theorem integral_restrict_add_smul_dirac (hf : IntegrableOn f s μ) :
    ∫ x, f x ∂(μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a) =
      ∫ x in s, f x ∂μ + μ.real sᶜ • f a := by
  rw [integral_add_measure hf ((integrable_dirac (by simp)).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, ENNReal.coe_toNNReal_eq_toReal,
    measureReal_def]

/-- Moving the mass of {lean}`μ` outside a measurable set {lean}`s` to the point {lean}`a` changes
the integral of {lean}`f` by at most $`\left\|\int_{s^c} f \, d\mu\right\| + \mu(s^c) \|f(a)\|`. -/
theorem norm_integral_sub_integral_restrict_add_smul_dirac_le (hs : MeasurableSet s)
    (hf : Integrable f μ) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂(μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a)‖ ≤
      ‖∫ x in sᶜ, f x ∂μ‖ + μ.real sᶜ * ‖f a‖ := by
  rw [integral_restrict_add_smul_dirac hf.integrableOn, ← integral_add_compl hs hf,
    add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]

/-- If $`\|f\| \le C`, moving the mass of a finite measure {lean}`μ` outside a measurable set
{lean}`s` to a point changes the integral of {lean}`f` by at most $`2 C \mu(s^c)`. -/
theorem norm_integral_sub_integral_restrict_add_smul_dirac_le_of_norm_le [IsFiniteMeasure μ]
    (hs : MeasurableSet s) {C : ℝ} (hf : Integrable f μ) (hfC : ∀ x, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂(μ.restrict s + (μ sᶜ).toNNReal • Measure.dirac a)‖ ≤
      2 * C * μ.real sᶜ := by
  refine (norm_integral_sub_integral_restrict_add_smul_dirac_le hs hf).trans ?_
  rw [two_mul, add_mul]
  exact add_le_add (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun x _ => hfC x)
    ((mul_le_mul_of_nonneg_left (hfC a) measureReal_nonneg).trans_eq (mul_comm _ _))

/-- Integrals against the contamination $`(1 - \varepsilon) \mu + \varepsilon \delta_a` of {lean}`μ`
at the point {lean}`a`, for $`0 \le \varepsilon \le 1`:
$`\int f \, d((1 - \varepsilon) \mu + \varepsilon \delta_a) = (1 - \varepsilon) \int f \, d\mu + \varepsilon f(a)`.
-/
theorem integral_ofReal_smul_add_ofReal_smul_dirac (hf : Integrable f μ) {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) :
    ∫ x, f x ∂(ENNReal.ofReal (1 - ε) • μ + ENNReal.ofReal ε • Measure.dirac a) =
      (1 - ε) • ∫ x, f x ∂μ + ε • f a := by
  rw [integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, hε₀, sub_nonneg.2 hε₁]

end TauCeti

/-- Integrals against a finite nonnegative combination of Dirac measures are the weighted sums of
the values at the atoms:
$`\int f \, d\left(\sum_{i \in s} c_i \delta_{x_i}\right) = \sum_{i \in s} c_i f(x_i)`. Unlike
Mathlib's {name}`MeasureTheory.integral_sum_dirac`, this needs no measurable singletons, only a
strongly measurable {lean}`f`. -/
theorem MeasureTheory.StronglyMeasurable.integral_finsetSum_smul_dirac {α E ι : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : α → E}
    (hf : StronglyMeasurable f) (s : Finset ι) (c : ι → ℝ≥0) (x : ι → α) :
    ∫ y, f y ∂(∑ i ∈ s, c i • Measure.dirac (x i)) = ∑ i ∈ s, (c i : ℝ) • f (x i) := by
  rw [integral_finsetSum_measure fun i _ ↦
    (integrable_dirac' hf eNorm_lt_top).smul_measure_nnreal]
  simp [integral_smul_nnreal_measure, integral_dirac' _ _ hf, NNReal.smul_def]
