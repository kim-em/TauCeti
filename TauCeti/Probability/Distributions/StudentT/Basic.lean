/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Cauchy
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Student's t distribution

Student's t law with $`\nu` degrees of freedom is the symmetric law on the line with density
proportional to $`(1 + x^2 / \nu)^{-(\nu + 1) / 2}`. This file defines it, proves that it is a
probability measure for $`0 < \nu`, identifies it as a {name}`MeasureTheory.HasPDF` law with that
density, records its reflection symmetry, and identifies the one degree of freedom member of the
family with the standard Cauchy law. Polynomial and exponential moment results live in
{module -checked}`TauCeti.Probability.Distributions.StudentT.Moments`.

*Boundary.* The number of degrees of freedom must be positive for the density to normalize, so both
{forward (full := TauCeti.Probability.studentTPDFReal)}`studentTPDFReal` and
{forward (full := TauCeti.Probability.studentTMeasure)}`studentTMeasure` are _defined_ to vanish for
$`\nu \le 0`
({forward (full := TauCeti.Probability.studentTMeasure_of_nonpos)}`studentTMeasure_of_nonpos`);
every formula describing the probability law carries $`0 < \nu` as a hypothesis.

## Main definitions

* {forward}`TauCeti.Probability.studentTPDFReal` — the real-valued density;
* {forward}`TauCeti.Probability.studentTPDF` — its $`\mathbb{R}\ge0\infty`-valued companion;
* {forward}`TauCeti.Probability.studentTMeasure` — the law;
* {forward}`TauCeti.Probability.studentTMeasure_def` — its {name}`MeasureTheory.Measure.withDensity`
  presentation.

## Main results

* {forward (full := TauCeti.Probability.isProbabilityMeasure_studentTMeasure)}`isProbabilityMeasure_studentTMeasure`
  — it is a probability measure when $`0 < \nu`;
* {forward (full := TauCeti.Probability.hasPDF_of_hasLaw_studentTMeasure)}`hasPDF_of_hasLaw_studentTMeasure`,
  {forward (full := TauCeti.Probability.pdf_eq_studentTPDF_of_hasLaw_studentTMeasure)}`pdf_eq_studentTPDF_of_hasLaw_studentTMeasure`
  and {forward (full := TauCeti.Probability.rnDeriv_studentTMeasure)}`rnDeriv_studentTMeasure` — the
  {name}`MeasureTheory.HasPDF` bridge, the density, and the Radon–Nikodym derivative;
* {forward (full := TauCeti.Probability.studentTMeasure_map_neg)}`studentTMeasure_map_neg` — the law
  is invariant under reflection in the origin;
* {forward}`ProbabilityTheory.HasLaw.neg_studentTMeasure` — the corresponding random-variable
  reflection;
* {forward (full := TauCeti.Probability.studentTMeasure_one)}`studentTMeasure_one` — one degree of
  freedom gives the standard Cauchy law {lean}`ProbabilityTheory.cauchyMeasure 0 1`;
* {forward (full := TauCeti.Probability.measurable_studentTMeasure)}`measurable_studentTMeasure` —
  the family is measurable in its parameter, so it can be used as a kernel.

## Implementation

The whole analytic content is the normalization. Scaling by $`\sqrt{\nu}` with
{name (scope := "Mathlib.MeasureTheory.Measure.Haar.NormedSpace")}`MeasureTheory.integral_comp_mul_left`
reduces the total mass of $`(1 + x^2 / \nu)^{-(\nu + 1) / 2}` to that of the Cauchy-type kernel
$`(1 + x^2)^{-(\nu + 1) / 2}`, which is {name}`TauCeti.integral_one_add_sq_rpow`: the value
$`\mathrm{B}(1 / 2, \nu / 2)` of Euler's second beta integral. Writing that value as a quotient of
Gamma values cancels the normalizing constant exactly. The moment modules reuse the same
normalization and symmetry facts.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, _Continuous Univariate Distributions_, vol. 2, 2nd ed.,
  Wiley (1995), ch. 28.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal Real

namespace TauCeti

namespace Probability

variable {ν x : ℝ}

/-! ### The density -/

/-- The density of Student's t law with {lean}`ν` degrees of freedom, as a real-valued function.

For $`\nu \le 0` there is no such law and the density is $`0`. -/
def studentTPDFReal (ν x : ℝ) : ℝ :=
  if 0 < ν then
    Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) *
      (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))
  else 0

/-- The density of Student's t law, as a function valued in $`\mathbb{R}\ge0\infty`. -/
def studentTPDF (ν x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (studentTPDFReal ν x)

/-- Outside the valid parameter range the density vanishes. -/
@[simp]
theorem studentTPDFReal_of_nonpos (hν : ν ≤ 0) (x : ℝ) : studentTPDFReal ν x = 0 := by
  rw [studentTPDFReal, ite_eq_right (not_lt.mpr hν)]

/-- For a positive number of degrees of freedom the density is the Student t formula. -/
@[simp]
theorem studentTPDFReal_of_pos (hν : 0 < ν) (x : ℝ) :
    studentTPDFReal ν x =
      Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) *
        (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2)) := by
  rw [studentTPDFReal, ite_eq_left hν]

/-- For a positive number of degrees of freedom the $`\mathbb{R}\ge0\infty`-valued density is the
Student t formula. -/
@[simp]
theorem studentTPDF_of_pos (hν : 0 < ν) (x : ℝ) :
    studentTPDF ν x = ENNReal.ofReal
      (Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) *
        (1 + x ^ 2 / ν) ^ (-((ν + 1) / 2))) := by
  rw [studentTPDF, studentTPDFReal_of_pos hν]

/-- Outside the valid parameter range the $`\mathbb{R}\ge0\infty`-valued density vanishes. -/
@[simp]
theorem studentTPDF_of_nonpos (hν : ν ≤ 0) (x : ℝ) : studentTPDF ν x = 0 := by
  rw [studentTPDF, studentTPDFReal_of_nonpos hν, ENNReal.ofReal_zero]

/-- The normalizing constant of Student's t law is positive. -/
theorem studentT_const_pos (hν : 0 < ν) :
    0 < Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)) :=
  div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.Gamma_pos_of_pos (by linarith)))

/-- For a positive number of degrees of freedom the density is strictly positive everywhere: the
Student t law has no vanishing tail. -/
theorem studentTPDFReal_pos (hν : 0 < ν) (x : ℝ) : 0 < studentTPDFReal ν x := by
  rw [studentTPDFReal_of_pos hν]
  exact mul_pos (studentT_const_pos hν) (Real.rpow_pos_of_pos (by positivity) _)

/-- The Student t density is nonnegative at every parameter, valid or not. -/
theorem studentTPDFReal_nonneg (ν x : ℝ) : 0 ≤ studentTPDFReal ν x := by
  rcases lt_or_ge 0 ν with hν | hν
  · exact (studentTPDFReal_pos hν x).le
  · rw [studentTPDFReal_of_nonpos hν]

/-- The $`\mathbb{R}\ge0\infty`-valued density is the nonnegative coercion of the real density. -/
theorem studentTPDF_eq_ofReal (ν x : ℝ) :
    studentTPDF ν x = ENNReal.ofReal (studentTPDFReal ν x) := by
  rw [studentTPDF]

/-- The two Student t densities agree under {name}`ENNReal.toReal`; the density is never infinite.
-/
@[simp]
theorem toReal_studentTPDF (ν x : ℝ) : (studentTPDF ν x).toReal = studentTPDFReal ν x :=
  ENNReal.toReal_ofReal (studentTPDFReal_nonneg ν x)

/-- The $`\mathbb{R}\ge0\infty`-valued Student t density is finite. -/
theorem studentTPDF_lt_top (ν x : ℝ) : studentTPDF ν x < ⊤ := by
  rw [studentTPDF]
  exact ENNReal.ofReal_lt_top

/-- The Student t density is even in the sample point. -/
@[simp]
theorem studentTPDFReal_neg (ν x : ℝ) : studentTPDFReal ν (-x) = studentTPDFReal ν x := by
  rw [studentTPDFReal, studentTPDFReal, neg_sq]

/-- The $`\mathbb{R}\ge0\infty`-valued Student t density is even in the sample point. -/
@[simp]
theorem studentTPDF_neg (ν x : ℝ) : studentTPDF ν (-x) = studentTPDF ν x := by
  rw [studentTPDF, studentTPDF, studentTPDFReal_neg]

/-- The real-valued Student t density is measurable. -/
@[fun_prop]
theorem measurable_studentTPDFReal (ν : ℝ) : Measurable (studentTPDFReal ν) := by
  unfold studentTPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The $`\mathbb{R}\ge0\infty`-valued Student t density is measurable. -/
@[fun_prop]
theorem measurable_studentTPDF (ν : ℝ) : Measurable (studentTPDF ν) :=
  (measurable_studentTPDFReal ν).ennreal_ofReal

/-! ### The measure and its total mass -/

/-- Student's t probability measure with {lean}`ν` degrees of freedom.

For $`\nu \le 0` this is the zero measure, not a probability measure; see
{forward}`studentTMeasure_of_nonpos`.

This is presented as Lebesgue measure with density {lean}`studentTPDF ν`; use
{forward}`studentTMeasure_def` when a proof needs the {name}`MeasureTheory.Measure.withDensity`
representation. -/
def studentTMeasure (ν : ℝ) : Measure ℝ :=
  volume.withDensity (studentTPDF ν)

/-- The defining {name}`MeasureTheory.Measure.withDensity` presentation of Student's t measure. -/
theorem studentTMeasure_def (ν : ℝ) : studentTMeasure ν = volume.withDensity (studentTPDF ν) :=
  (rfl)

/-- Outside the valid parameter range Student's t law is the zero measure. -/
@[simp]
theorem studentTMeasure_of_nonpos (hν : ν ≤ 0) : studentTMeasure ν = 0 := by
  have h : studentTPDF ν = 0 := by
    funext y
    rw [studentTPDF_of_nonpos hν]
    rfl
  rw [studentTMeasure_def, h, withDensity_zero]

/-- The Student t density is integrable on the whole line for every parameter. -/
theorem integrable_studentTPDFReal (ν : ℝ) : Integrable (studentTPDFReal ν) := by
  by_cases hν : 0 < ν
  · have hs : (1 : ℝ) / 2 < (ν + 1) / 2 := by linarith
    have h := (integrable_one_add_sq_div_rpow hν hs).const_mul
      (Real.Gamma ((ν + 1) / 2) / (√(ν * π) * Real.Gamma (ν / 2)))
    exact (integrable_congr (ae_of_all _ fun y => studentTPDFReal_of_pos hν y)).mpr h
  · have h : studentTPDFReal ν = fun _ => (0 : ℝ) :=
      funext fun y => studentTPDFReal_of_nonpos (not_lt.mp hν) y
    rw [h]
    exact integrable_zero ℝ ℝ volume

/-- The Student t density integrates to $`1`. -/
theorem integral_studentTPDFReal (hν : 0 < ν) : ∫ x, studentTPDFReal ν x = 1 := by
  have hs : (1 : ℝ) / 2 < (ν + 1) / 2 := by linarith
  have hG1 : Real.Gamma ((ν + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsub : (ν + 1) / 2 - 1 / 2 = ν / 2 := by ring
  have hsum : (1 : ℝ) / 2 + ν / 2 = (ν + 1) / 2 := by ring
  simp_rw [studentTPDFReal_of_pos hν]
  rw [integral_const_mul, integral_one_add_sq_div_rpow hν hs, hsub, ProbabilityTheory.beta,
    Real.Gamma_one_half_eq, hsum, Real.sqrt_mul hν.le]
  field_simp

/-- The $`\mathbb{R}\ge0\infty`-valued Student t density has total mass $`1`. -/
theorem lintegral_studentTPDF_eq_one (hν : 0 < ν) : ∫⁻ x, studentTPDF ν x = 1 := by
  simp_rw [studentTPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_studentTPDFReal ν)
      (ae_of_all _ fun y => studentTPDFReal_nonneg ν y),
    integral_studentTPDFReal hν, ENNReal.ofReal_one]

/-- *For a positive number of degrees of freedom Student's t law is a probability measure.* -/
theorem isProbabilityMeasure_studentTMeasure (hν : 0 < ν) :
    IsProbabilityMeasure (studentTMeasure ν) := by
  constructor
  rw [studentTMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_studentTPDF_eq_one hν]

/-! ### Absolute continuity -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-- A random variable with a Student t law has a density. -/
theorem hasPDF_of_hasLaw_studentTMeasure (hX : HasLaw X (studentTMeasure ν) P) :
    HasPDF X P volume :=
  hX.hasPDF (measurable_studentTPDF ν).aemeasurable

/-- The density of a Student t law is {name}`studentTPDF`. -/
theorem pdf_eq_studentTPDF_of_hasLaw_studentTMeasure (hX : HasLaw X (studentTMeasure ν) P) :
    pdf X P volume =ᵐ[volume] studentTPDF ν :=
  hX.pdf_eq (measurable_studentTPDF ν).aemeasurable

/-- The Radon–Nikodym derivative of a Student t law against Lebesgue measure is {name}`studentTPDF`.
-/
theorem rnDeriv_studentTMeasure (ν : ℝ) :
    (studentTMeasure ν).rnDeriv volume =ᵐ[volume] studentTPDF ν :=
  Measure.rnDeriv_withDensity volume (measurable_studentTPDF ν)

/-- Student's t measure is absolutely continuous with respect to Lebesgue measure. -/
theorem studentTMeasure_absolutelyContinuous (ν : ℝ) : studentTMeasure ν ≪ volume := by
  rw [studentTMeasure_def]
  exact withDensity_absolutelyContinuous volume (studentTPDF ν)

/-- A Student t law presented through its real-valued density. -/
theorem integrable_studentTMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} :
    Integrable f (studentTMeasure ν) ↔
      Integrable (fun x : ℝ => studentTPDFReal ν x • f x) := by
  rw [studentTMeasure_def, funext (studentTPDF_eq_ofReal ν)]
  exact MeasureTheory.integrable_withDensity_ofReal_iff (measurable_studentTPDFReal ν).aemeasurable
    (ae_of_all _ (studentTPDFReal_nonneg ν))

/-- An integral against a Student t law is the density-weighted Lebesgue integral. -/
theorem integral_studentTMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : ℝ) (f : ℝ → F) :
    ∫ x, f x ∂studentTMeasure ν = ∫ x, studentTPDFReal ν x • f x := by
  rw [studentTMeasure_def, funext (studentTPDF_eq_ofReal ν)]
  exact MeasureTheory.integral_withDensity_ofReal (measurable_studentTPDFReal ν).aemeasurable
    (ae_of_all _ (studentTPDFReal_nonneg ν)) f

/-- The real mass of a set under a Student t law is the integral of its real-valued density. -/
theorem measureReal_studentTMeasure (s : Set ℝ) :
    (studentTMeasure ν).real s = ∫ z in s, studentTPDFReal ν z := by
  rw [studentTMeasure_def, funext (studentTPDF_eq_ofReal ν), measureReal_def,
    withDensity_apply' _ s,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_studentTPDFReal ν).integrableOn
      (ae_of_all _ (studentTPDFReal_nonneg ν))]
  exact ENNReal.toReal_ofReal (integral_nonneg fun z => studentTPDFReal_nonneg ν z)

/-! ### Symmetry -/

/-- Student's t law is invariant under reflection in the origin: its density is even and Lebesgue
measure is reflection invariant. -/
theorem studentTMeasure_map_neg (ν : ℝ) :
    (studentTMeasure ν).map (fun x => -x) = studentTMeasure ν := by
  refine Measure.ext fun t ht => ?_
  have hpre : MeasurableSet ((fun x : ℝ => -x) ⁻¹' t) := ht.preimage measurable_neg
  rw [Measure.map_apply measurable_neg ht, studentTMeasure_def,
    withDensity_apply _ hpre, withDensity_apply _ ht]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (studentTPDF ν) t
  simpa only [studentTPDF_neg] using h

/-- Student's t law is invariant under negation, including its invalid zero-measure branch. -/
instance isNegInvariant_studentTMeasure (ν : ℝ) : (studentTMeasure ν).IsNegInvariant :=
  ⟨studentTMeasure_map_neg ν⟩

/-! ### One degree of freedom -/

/-- With one degree of freedom the Student t density is the standard Cauchy density. -/
theorem studentTPDFReal_one (x : ℝ) : studentTPDFReal 1 x = cauchyPDFReal 0 1 x := by
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [studentTPDFReal_of_pos one_pos, cauchyPDFReal, h1, Real.Gamma_one,
    Real.sqrt_mul zero_le_one, Real.sqrt_one, one_mul, Real.Gamma_one_half_eq,
    Real.rpow_neg_one, Real.mul_self_sqrt Real.pi_pos.le]
  push_cast
  rw [div_one, sub_zero, one_pow, add_comm (x ^ 2) 1]
  ring

/-- *Student's t law with one degree of freedom is the standard Cauchy law.* -/
theorem studentTMeasure_one : studentTMeasure 1 = cauchyMeasure 0 1 := by
  rw [studentTMeasure_def, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  congr 1
  funext x
  rw [studentTPDF, studentTPDFReal_one, cauchyPDF]

/-! ### Parameter measurability -/

/-- The Student t density is jointly measurable in the degrees of freedom and the sample point. -/
@[fun_prop]
theorem measurable_uncurry_studentTPDF :
    Measurable fun q : ℝ × ℝ => studentTPDF q.1 q.2 := by
  unfold studentTPDF studentTPDFReal
  exact (Measurable.ite (by measurability) (by fun_prop) measurable_const).ennreal_ofReal

/-- The Student t family is measurable in its degrees of freedom. -/
@[fun_prop]
theorem measurable_studentTMeasure : Measurable fun ν : ℝ => studentTMeasure ν :=
  measurable_withDensity (μ := volume) measurable_uncurry_studentTPDF

end Probability

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

/-- Negating a variable with a Student t law preserves its law. -/
theorem neg_studentTMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ν : ℝ} (hX : HasLaw X (studentTMeasure ν) P) :
    HasLaw (fun ω ↦ -X ω) (studentTMeasure ν) P :=
  (HasLaw.mk (by fun_prop) (studentTMeasure_map_neg ν)).fun_comp hX

end ProbabilityTheory.HasLaw
