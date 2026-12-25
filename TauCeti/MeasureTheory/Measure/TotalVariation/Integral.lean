/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Sub
import scripts.DocRoles

set_option doc.verso true

/-!
# Total variation controls integrals of bounded functions

For finite measures $`\mu` and $`\nu` and a function $`f` with $`\|f\| \le C` almost everywhere, the
integrals of $`f` differ by at most {forward_lean (ns := MeasureTheory)}`C * tvDist μ ν`:

```
‖∫ f dμ - ∫ f dν‖ ≤ C * tvDist μ ν.
```

With Mathlib's normalization {forward_lean (ns := MeasureTheory)}`tvDist` is the total mass of
$`|\mu - \nu|`, so the constant is $`C` and not $`2 C`. The proof splits the space along a Hahn
decomposition: on each side one measure dominates the other, and the integrals against the two
differ by the integral against their difference, whose mass is the excess of the larger one.

## Main results

* {forward}`MeasureTheory.norm_integral_sub_integral_le_of_le`: for finite measures $`\mu \le \nu`,
  the integrals of a function bounded by $`C` differ by at most $`C` times the mass of $`\nu` not
  carried by $`\mu`;
* {forward}`MeasureTheory.norm_integral_sub_integral_le_mul_tvDist`: the total variation bound
  above;
* {forward}`MeasureTheory.abs_integral_sub_integral_le_mul_tvDist_div_two`: for measures of the same
  finite mass and a real function with values in $`[a, b]`, the integrals differ by at most
  {forward_lean (ns := MeasureTheory)}`(b - a) * (tvDist μ ν / 2)`, the length of the interval times
  the total variation distance in the probabilists' normalization
  {forward_lean (ns := MeasureTheory)}`tvDist μ ν / 2`;
* {forward}`MeasureTheory.abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le`: on a
  finite space with measurable singletons, the same bound with $`b - a` replaced by any bound $`c`
  on the oscillation $`|g(x) - g(y)|`.

## References

* A. B. Tsybakov, _Introduction to Nonparametric Estimation_, Springer, 2009, Lemma 2.1.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, _Markov Chains and Mixing Times_,
  second edition, American Mathematical Society, 2017, §4.1.
-/

public section

open Set

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure α} {f : α → E} {C : ℝ}

/-- If $`\mu \le \nu` are finite measures, the integrals against them of a function bounded in norm
by {lean}`C` {lean}`ν`-almost everywhere differ by at most {lean}`C` times the mass
{lean}`ν univ - μ univ` of the difference. -/
theorem norm_integral_sub_integral_le_of_le [IsFiniteMeasure ν] (hμν : μ ≤ ν)
    (hf : AEStronglyMeasurable f ν) (hC : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂ν - ∫ x, f x ∂μ‖ ≤ C * (ν.real univ - μ.real univ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμν
  have hCD : ∀ᵐ x ∂(ν - μ), ‖f x‖ ≤ C := ae_mono Measure.sub_le hC
  have hμ : Integrable f μ := .of_bound (hf.mono_measure hμν) C (ae_mono hμν hC)
  have hD : Integrable f (ν - μ) := .of_bound (hf.mono_measure Measure.sub_le) C hCD
  calc ‖∫ x, f x ∂ν - ∫ x, f x ∂μ‖ = ‖∫ x, f x ∂(ν - μ)‖ := by
        conv_lhs => rw [← Measure.sub_add_cancel_of_le hμν, integral_add_measure hD hμ,
          add_sub_cancel_right]
    _ ≤ C * (ν - μ).real univ := norm_integral_le_of_norm_le_const hCD
    _ = C * (ν.real univ - μ.real univ) := by
        rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hμν,
          ENNReal.toReal_sub_of_le (hμν univ) (measure_ne_top ν univ), measureReal_def,
          measureReal_def]

/-- *Total variation controls integrals.* For finite measures {lean}`μ` and {lean}`ν` and a function
bounded in norm by {lean}`C` almost everywhere for both, the integrals differ by at most
{lean}`C * tvDist μ ν`. -/
theorem norm_integral_sub_integral_le_mul_tvDist [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hfμ : AEStronglyMeasurable f μ) (hfν : AEStronglyMeasurable f ν)
    (hCμ : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hCν : ∀ᵐ x ∂ν, ‖f x‖ ≤ C) :
    ‖∫ x, f x ∂μ - ∫ x, f x ∂ν‖ ≤ C * tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have h₁ := norm_integral_sub_integral_le_of_le hs.le_on hfν.restrict (ae_restrict_of_ae hCν)
  have h₂ := norm_integral_sub_integral_le_of_le hs.ge_on_compl hfμ.restrict
    (ae_restrict_of_ae hCμ)
  simp only [measureReal_restrict_apply_univ] at h₁ h₂
  rw [hs.tvDist_eq, ← integral_add_compl hs.measurableSet (.of_bound hfμ C hCμ),
    ← integral_add_compl hs.measurableSet (.of_bound hfν C hCν)]
  calc ‖∫ x in s, f x ∂μ + ∫ x in sᶜ, f x ∂μ - (∫ x in s, f x ∂ν + ∫ x in sᶜ, f x ∂ν)‖
      = ‖(∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν) - (∫ x in s, f x ∂ν - ∫ x in s, f x ∂μ)‖ := by
        congr 1; abel
    _ ≤ ‖∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂ν‖ + ‖∫ x in s, f x ∂ν - ∫ x in s, f x ∂μ‖ :=
        norm_sub_le _ _
    _ ≤ C * (μ.real sᶜ - ν.real sᶜ) + C * (ν.real s - μ.real s) := add_le_add h₂ h₁
    _ = C * (ν.real s - μ.real s + (μ.real sᶜ - ν.real sᶜ)) := by ring

/-- *Total variation controls integrals of functions with values in an interval.* For a finite
measure {lean}`μ` and a measure {lean}`ν` of the same total mass (e.g. two probability measures),
and a real function with values in $`[a, b]` almost everywhere for both, the integrals differ by at
most {lean}`(b - a) * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_integral_le_mul_tvDist_div_two [IsFiniteMeasure μ]
    (h : μ univ = ν univ) {g : α → ℝ} {a b : ℝ} (hgμ : AEStronglyMeasurable g μ)
    (hgν : AEStronglyMeasurable g ν) (habμ : ∀ᵐ x ∂μ, g x ∈ Icc a b)
    (habν : ∀ᵐ x ∂ν, g x ∈ Icc a b) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ (b - a) * (tvDist μ ν / 2) := by
  have : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ univ⟩
  -- Centred at the midpoint of `[a, b]`, the function is bounded by half the length.
  have hc (x : α) (hx : g x ∈ Icc a b) : ‖g x - (a + b) / 2‖ ≤ (b - a) / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hb := norm_integral_sub_integral_le_mul_tvDist (f := fun x => g x - (a + b) / 2)
    (hgμ.sub aestronglyMeasurable_const)
    (hgν.sub aestronglyMeasurable_const) (habμ.mono hc) (habν.mono hc)
  rw [integral_sub (.of_mem_Icc a b hgμ.aemeasurable habμ) (integrable_const _),
    integral_sub (.of_mem_Icc a b hgν.aemeasurable habν) (integrable_const _), integral_const,
    integral_const, measureReal_def, measureReal_def, h, sub_sub_sub_cancel_right,
    Real.norm_eq_abs] at hb
  calc |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ (b - a) / 2 * tvDist μ ν := hb
    _ = (b - a) * (tvDist μ ν / 2) := by ring

/-- *Total variation controls means of functions of bounded oscillation.* On a finite space with
measurable singletons, if $`|g x - g y| \le c` for all points, the integrals of {lean}`g` against a
finite measure {lean}`μ` and a measure {lean}`ν` of the same total mass (e.g. two probability
measures) differ by at most {lean}`c * (tvDist μ ν / 2)`. -/
theorem abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le [Finite α]
    [MeasurableSingletonClass α] [IsFiniteMeasure μ] (h : μ univ = ν univ) {g : α → ℝ} {c : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ c) : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ c * (tvDist μ ν / 2) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Subsingleton.elim μ 0, Subsingleton.elim ν 0]
  have := Fintype.ofFinite α
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  obtain ⟨x₁, -, hx₁⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  have hmem (y : α) : g y ∈ Icc (g x₀) (g x₁) :=
    ⟨hx₀ y (Finset.mem_univ y), hx₁ y (Finset.mem_univ y)⟩
  refine (abs_integral_sub_integral_le_mul_tvDist_div_two h
    Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
    (.of_forall hmem) (.of_forall hmem)).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hg x₁ x₀))
    (div_nonneg tvDist_nonneg zero_le_two)

end MeasureTheory
