/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import scripts.DocRoles

set_option doc.verso true

/-!
# Linearity of Lebesgue integrals of {name}`ENNReal.ofReal` finite sums

For almost everywhere measurable, almost everywhere nonnegative real functions $`f(i)`, the map
{name}`ENNReal.ofReal` commutes almost everywhere with finite sums and nonnegative scalar multiples,
so the Lebesgue integral
$`\int^{-} \operatorname{ofReal}\left(\sum_{i \in s} c(i) \cdot f(i, x)\right) \partial\mu` expands
linearly. When the summands have the form $`\operatorname{toReal}(g(i, x))` for almost everywhere
finite $`\mathbb{R}\ge0\infty`-valued functions $`g(i)`, this recovers
$`\sum_{i \in s} \operatorname{ofReal}(c(i)) \cdot \int^{-} g(i, x) \partial\mu`.

## Main statements

* {forward}`TauCeti.lintegral_ofReal_finsetSum`:
  $`\int^{-} \operatorname{ofReal}\left(\sum_{i \in s} f(i, x)\right) \partial\mu` equals
  $`\sum_{i \in s} \int^{-} \operatorname{ofReal}(f(i, x)) \partial\mu` for almost everywhere
  measurable, almost everywhere nonnegative $`f(i)`.
* {forward}`TauCeti.lintegral_ofReal_finsetSum_mul`: linear expansion of
  $`\int^{-} \operatorname{ofReal}\left(\sum_{i \in s} c(i) \cdot f(i, x)\right) \partial\mu` for
  nonnegative weights $`c(i)`.
* {forward}`TauCeti.lintegral_ofReal_finsetSum_mul_toReal`: linear expansion of
  $`\int^{-} \operatorname{ofReal}\left(\sum_{i \in s} c(i) \cdot \operatorname{toReal}(f(i, x))\right) \partial\mu`
  for almost everywhere finite
  $`f i : \alpha \to \mathbb{R}\ge0\infty`.
* {forward}`TauCeti.lintegral_mul_add_mul_finsetSum`: linear expansion of
  $`\int^{-} c_1 \cdot \left(f(x) + c_2 \cdot \sum_{i \in s} g(i, x)\right) \partial\mu` for
  arbitrary $`c_1, c_2 : \mathbb{R}\ge0\infty`.
-/

public section

namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Finset ι}

/-- The Lebesgue integral of {name}`ENNReal.ofReal` of a finite sum of almost everywhere measurable,
almost everywhere nonnegative real functions is the sum of their {name}`ENNReal.ofReal` Lebesgue
integrals. -/
theorem lintegral_ofReal_finsetSum {f : ι → α → ℝ} (hf_meas : ∀ i ∈ s, AEMeasurable (f i) μ)
    (hf_nonneg : ∀ i ∈ s, 0 ≤ᵐ[μ] f i) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, ENNReal.ofReal (f i x) ∂μ := by
  have hcongr : (fun x ↦ ENNReal.ofReal (∑ i ∈ s, f i x)) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, ENNReal.ofReal (f i x) := by
    filter_upwards [(ae_ball_iff s.countable_toSet).2 hf_nonneg] with x hx
    exact ENNReal.ofReal_sum_of_nonneg hx
  rw [lintegral_congr_ae hcongr,
    lintegral_finsetSum' s fun i hi ↦ (hf_meas i hi).ennreal_ofReal]

/-- The Lebesgue integral of {name}`ENNReal.ofReal` of a finite nonnegative linear combination of
almost everywhere measurable, almost everywhere nonnegative real functions expands linearly. -/
theorem lintegral_ofReal_finsetSum_mul {c : ι → ℝ} {f : ι → α → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    (hf_meas : ∀ i ∈ s, AEMeasurable (f i) μ) (hf_nonneg : ∀ i ∈ s, 0 ≤ᵐ[μ] f i) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * f i x) ∂μ =
      ∑ i ∈ s, ENNReal.ofReal (c i) * ∫⁻ x, ENNReal.ofReal (f i x) ∂μ := by
  rw [lintegral_ofReal_finsetSum (fun i hi ↦ (hf_meas i hi).const_mul (c i))
    (fun i hi ↦ (hf_nonneg i hi).mono fun _ hx ↦ mul_nonneg (hc i hi) hx)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp_rw [ENNReal.ofReal_mul (hc i hi)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The Lebesgue integral of {lean}`fun x => ENNReal.ofReal (∑ i ∈ s, c i * (f i x).toReal)` for
nonnegative weights $`c(i)` and almost everywhere measurable, almost everywhere finite
$`\mathbb{R}\ge0\infty`-valued functions $`f(i)` equals
{lean}`∑ i ∈ s, ENNReal.ofReal (c i) * ∫⁻ x, f i x ∂μ`. -/
theorem lintegral_ofReal_finsetSum_mul_toReal {c : ι → ℝ} {f : ι → α → ℝ≥0∞}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf_meas : ∀ i ∈ s, AEMeasurable (f i) μ)
    (hf_fin : ∀ i ∈ s, ∀ᵐ x ∂μ, f i x ≠ ∞) :
    ∫⁻ x, ENNReal.ofReal (∑ i ∈ s, c i * (f i x).toReal) ∂μ =
      ∑ i ∈ s, ENNReal.ofReal (c i) * ∫⁻ x, f i x ∂μ := by
  rw [lintegral_ofReal_finsetSum_mul hc (fun i hi ↦ (hf_meas i hi).ennreal_toReal)
    (fun _ _ ↦ .of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (ENNReal.ofReal (c i) * ·) ?_
  exact lintegral_congr_ae ((hf_fin i hi).mono fun _ hx ↦ ENNReal.ofReal_toReal hx)

/-- Linear expansion of {lean}`∫⁻ x, c₁ * (f x + c₂ * ∑ i ∈ s, g i x) ∂μ` for arbitrary
$`c_1, c_2 : \mathbb{R}\ge0\infty`, almost everywhere measurable {lean}`f`, and almost everywhere
measurable $`g(i)`. -/
theorem lintegral_mul_add_mul_finsetSum {c₁ c₂ : ℝ≥0∞}
    {f : α → ℝ≥0∞} {g : ι → α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : ∀ i ∈ s, AEMeasurable (g i) μ) :
    ∫⁻ x, c₁ * (f x + c₂ * ∑ i ∈ s, g i x) ∂μ =
      c₁ * ((∫⁻ x, f x ∂μ) + c₂ * ∑ i ∈ s, ∫⁻ x, g i x ∂μ) := by
  have hsum : AEMeasurable (fun x ↦ ∑ i ∈ s, g i x) μ := Finset.aemeasurable_fun_sum s hg
  have hadd : AEMeasurable (fun x ↦ f x + c₂ * ∑ i ∈ s, g i x) μ := hf.add (hsum.const_mul c₂)
  rw [lintegral_const_mul'' c₁ hadd, lintegral_add_left' hf,
    lintegral_const_mul'' c₂ hsum, lintegral_finsetSum' s hg]

end TauCeti
