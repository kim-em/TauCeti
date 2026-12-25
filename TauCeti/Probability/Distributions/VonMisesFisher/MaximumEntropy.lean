/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic
public import TauCeti.Probability.Distributions.VonMisesFisher.Moments
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximum entropy of the von Mises--Fisher law

Let $`\sigma` be the uniform probability on the unit sphere of a real inner product space $`E` of
dimension $`d \ge 2`. The mean resultant length
$`A_d(\kappa) = I_{d/2}(\kappa) / I_{d/2 - 1}(\kappa)` is the length of the mean of the von
Mises--Fisher law of concentration $`\kappa`. Among the probability laws $`P` on the sphere with
mean $`A_d(\kappa) \cdot m`, the von Mises--Fisher law of mean direction $`m` and concentration
$`\kappa \ge 0` has the least relative entropy with respect to $`\sigma`, and it is the only law
with this value.

The von Mises--Fisher law is the Gibbs measure, $`\sigma`
{name (full := MeasureTheory.Measure.tilted)}`tilted` by $`-f`, of the nonnegative potential
$`f(x) = \kappa (1 - \langle m, x \rangle)`. The energy $`\int f \, dP` depends only on the mean
of $`P`, so the change-of-reference identity
{name}`TauCeti.klDiv_tilted_neg_add_ofReal_neg_log` gives the Pythagorean identity
$`\operatorname{klDiv}(P, \sigma) = \operatorname{klDiv}(P, \mathrm{vMF}) + \operatorname{klDiv}(\mathrm{vMF}, \sigma)`.
Gibbs' inequality and its equality case
{name (full := InformationTheory.klDiv_eq_zero_iff)}`klDiv_eq_zero_iff` then give the result.

## Main statements

* {forward}`TauCeti.Probability.vonMisesFisherMeasure_eq_tilted`: the von Mises--Fisher law is the
  tilt of $`\sigma` by $`-\kappa (1 - \langle m, x \rangle)`.
* {forward}`TauCeti.Probability.klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add`: the
  Pythagorean identity
  $`\operatorname{klDiv}(P, \sigma) = \operatorname{klDiv}(P, \mathrm{vMF}) + \operatorname{klDiv}(\mathrm{vMF}, \sigma)`
  for $`P` with the mean of $`\mathrm{vMF}`.
* {forward}`TauCeti.Probability.klDiv_vonMisesFisherMeasure_le`: the maximum entropy property, with
  its equality case.

## References

* A. Banerjee, I. S. Dhillon, J. Ghosh and S. Sra, *Clustering on the unit hypersphere
  using von Mises–Fisher distributions*, J. Mach. Learn. Res. 6 (2005), 1345–1382, §2.1, §2.2 and
  Appendix A.1, https://www.jmlr.org/papers/volume6/banerjee05a/banerjee05a.pdf.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Metric Real Set
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For $`\kappa \ge 0`, the von Mises--Fisher law of direction {lean}`m` and concentration
{lean}`κ` is the tilt of the uniform sphere law by $`-\kappa (1 - \langle m, x \rangle)`. -/
theorem vonMisesFisherMeasure_eq_tilted (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    vonMisesFisherMeasure m κ =
      (uniformSphereMeasure E).tilted fun x ↦ -(κ * (1 - ⟪(m : E), (x : E)⟫)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact Subsingleton.elim _ _
  have hf := integrable_exp_inner_uniformSphereMeasure (κ • (m : E))
  have := isProbabilityMeasure_tilted hf
  rw [vonMisesFisherMeasure_of_nonneg m hκ, vonMisesFisherNaturalMeasure_def,
    ← tilted_const ((uniformSphereMeasure E).tilted fun x ↦ ⟪κ • (m : E), (x : E)⟫) (-κ),
    tilted_tilted hf]
  congr 1
  funext x
  simp only [Pi.add_apply, real_inner_smul_left]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For $`\kappa \ge 0` and a point {lean}`x` of the unit sphere,
{lean}`κ * (1 - ⟪(m : E), (x : E)⟫)` is nonnegative.
-/
private theorem mul_one_sub_inner_nonneg (m x : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ κ * (1 - ⟪(m : E), (x : E)⟫) :=
  mul_nonneg hκ (sub_nonneg.2 (real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere m)
    (norm_eq_of_mem_sphere x)))

/-- The energy $`\int \kappa (1 - \langle m, x \rangle) \, dQ` of a probability law {lean}`Q` on the
unit sphere, with the integrand cut at zero, is $`\kappa (1 - \langle m, \int x \, dQ \rangle)` cut
at zero. -/
private theorem lintegral_ofReal_mul_one_sub_inner (m : sphere (0 : E) 1) (κ : ℝ)
    (Q : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure Q] :
    ∫⁻ x, ENNReal.ofReal (κ * (1 - ⟪(m : E), (x : E)⟫)) ∂Q =
      ENNReal.ofReal (κ * (1 - ⟪(m : E), ∫ x, (x : E) ∂Q⟫)) := by
  have h1 (x : sphere (0 : E) 1) : ⟪(m : E), (x : E)⟫ ≤ 1 :=
    real_inner_le_one_of_norm_eq_one (norm_eq_of_mem_sphere m) (norm_eq_of_mem_sphere x)
  have hc : Continuous fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫ := by fun_prop
  have hi : Integrable (fun x : sphere (0 : E) 1 ↦ ⟪(m : E), (x : E)⟫) Q :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hx : Integrable (fun x : sphere (0 : E) 1 ↦ (x : E)) Q :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rcases le_or_gt 0 κ with hκ | hκ
  · have hfi : Integrable (fun x : sphere (0 : E) 1 ↦ κ * (1 - ⟪(m : E), (x : E)⟫)) Q :=
      ((integrable_const 1).sub hi).const_mul κ
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun x ↦ by
        simpa only [Pi.zero_apply] using mul_one_sub_inner_nonneg m x hκ),
      integral_const_mul, integral_sub (integrable_const 1) hi, integral_inner hx]
    simp
  · have hle : ⟪(m : E), ∫ x, (x : E) ∂Q⟫ ≤ 1 := by
      rw [← integral_inner hx]
      exact (integral_mono hi (integrable_const 1) h1).trans_eq (by simp)
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_iff.2 (Or.inr ⟨hκ.le, sub_nonneg.2 hle⟩))]
    refine (lintegral_congr fun x ↦ ENNReal.ofReal_of_nonpos ?_).trans lintegral_zero
    exact mul_nonpos_iff.2 (Or.inr ⟨hκ.le, sub_nonneg.2 (h1 x)⟩)

/-- The von Mises--Fisher law with natural parameter {lean}`η` has finite relative entropy with
respect to the uniform sphere law. -/
theorem klDiv_vonMisesFisherNaturalMeasure_ne_top (η : E) :
    klDiv (vonMisesFisherNaturalMeasure η) (uniformSphereMeasure E) ≠ ∞ := by
  have hc : Continuous fun x : sphere (0 : E) 1 ↦ ⟪η, (x : E)⟫ := by fun_prop
  rw [vonMisesFisherNaturalMeasure_def]
  exact klDiv_tilted_left_ne_top
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- *Pythagorean identity.* Let $`\kappa \ge 0` and let {lean}`P` be a probability law on the unit
sphere with the same mean as the von Mises--Fisher law $`\mathrm{vMF}` of direction {lean}`m` and
concentration {lean}`κ`. Then
$`\operatorname{klDiv}(P, \sigma) = \operatorname{klDiv}(P, \mathrm{vMF}) + \operatorname{klDiv}(\mathrm{vMF}, \sigma)`,
where $`\sigma` is the uniform sphere law. -/
theorem klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add (m : sphere (0 : E) 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = ∫ x, (x : E) ∂vonMisesFisherMeasure m κ) :
    klDiv P (uniformSphereMeasure E) =
      klDiv P (vonMisesFisherMeasure m κ) +
        klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) := by
  have : Nontrivial E := ⟨⟨m, 0, ne_zero_of_mem_sphere one_ne_zero m⟩⟩
  have := isProbabilityMeasure_vonMisesFisherMeasure m hκ
  have hf : AEMeasurable (fun x : sphere (0 : E) 1 ↦ κ * (1 - ⟪(m : E), (x : E)⟫))
      (uniformSphereMeasure E) := by fun_prop
  have hf0 : 0 ≤ᵐ[uniformSphereMeasure E]
      fun x : sphere (0 : E) 1 ↦ κ * (1 - ⟪(m : E), (x : E)⟫) :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa only [Pi.zero_apply] using mul_one_sub_inner_nonneg m x hκ
  have hPσ := klDiv_tilted_neg_add_ofReal_neg_log (μ := P) hf hf0
  have hVσ := klDiv_tilted_neg_add_ofReal_neg_log (μ := vonMisesFisherMeasure m κ) hf hf0
  rw [← vonMisesFisherMeasure_eq_tilted m hκ, lintegral_ofReal_mul_one_sub_inner m κ _,
    hP] at hPσ
  rw [← vonMisesFisherMeasure_eq_tilted m hκ, klDiv_self, zero_add,
    lintegral_ofReal_mul_one_sub_inner m κ _] at hVσ
  rw [hVσ, ← add_assoc, add_comm (klDiv P _), add_assoc] at hPσ
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hPσ).symm

/-- *Maximum entropy, inequality.* Let $`\kappa \ge 0` and let {lean}`P` be a probability law on the
unit sphere with the same mean as the von Mises--Fisher law of direction {lean}`m` and concentration
{lean}`κ`. Then this law has relative entropy with respect to the uniform sphere law at most that of
{lean}`P`. -/
theorem klDiv_vonMisesFisherMeasure_le_klDiv (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = ∫ x, (x : E) ∂vonMisesFisherMeasure m κ) :
    klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ≤
      klDiv P (uniformSphereMeasure E) := by
  rw [klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add m hκ P hP]
  exact le_add_self

/-- *Maximum entropy, equality case.* Let $`\kappa \ge 0` and let {lean}`P` be a probability law on
the unit sphere with the same mean as the von Mises--Fisher law of direction {lean}`m` and
concentration {lean}`κ`. Then {lean}`P` has the same relative entropy with respect to the uniform
sphere law as this law if and only if {lean}`P` is this law. -/
theorem klDiv_eq_klDiv_vonMisesFisherMeasure_iff (m : sphere (0 : E) 1) {κ : ℝ} (hκ : 0 ≤ κ)
    (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = ∫ x, (x : E) ∂vonMisesFisherMeasure m κ) :
    klDiv P (uniformSphereMeasure E) =
        klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ↔
      P = vonMisesFisherMeasure m κ := by
  have hne : klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ≠ ∞ := by
    rw [vonMisesFisherMeasure_of_nonneg m hκ]
    exact klDiv_vonMisesFisherNaturalMeasure_ne_top _
  rw [klDiv_uniformSphereMeasure_eq_klDiv_vonMisesFisherMeasure_add m hκ P hP,
    ← klDiv_eq_zero_iff]
  conv_lhs => rhs; rw [← zero_add (klDiv (vonMisesFisherMeasure m κ) _)]
  exact ENNReal.add_left_inj hne

/-- *Maximum entropy of the von Mises--Fisher law.* Let $`\kappa \ge 0` and let {lean}`P` be a
probability law on the unit sphere of a space of dimension $`d \ge 2` with mean
$`A_d(\kappa) \cdot m`. Then the von Mises--Fisher law of direction {lean}`m` and concentration
{lean}`κ` has relative entropy with respect to the uniform sphere law at most that of {lean}`P`,
with equality if and only if {lean}`P` is this law. -/
theorem klDiv_vonMisesFisherMeasure_le (hd : 2 ≤ Module.finrank ℝ E) (m : sphere (0 : E) 1)
    {κ : ℝ} (hκ : 0 ≤ κ) (P : Measure (sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (hP : ∫ x, (x : E) ∂P = vmfMeanResultantLength (Module.finrank ℝ E) κ • (m : E)) :
    klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ≤
        klDiv P (uniformSphereMeasure E) ∧
      (klDiv P (uniformSphereMeasure E) =
          klDiv (vonMisesFisherMeasure m κ) (uniformSphereMeasure E) ↔
        P = vonMisesFisherMeasure m κ) := by
  rw [← integral_coe_vonMisesFisherMeasure hd m hκ] at hP
  exact ⟨klDiv_vonMisesFisherMeasure_le_klDiv m hκ P hP,
    klDiv_eq_klDiv_vonMisesFisherMeasure_iff m hκ P hP⟩

/-- At zero concentration, a centred probability law on the sphere has zero relative entropy with
respect to the uniform law if and only if it is the uniform law. -/
example (hd : 2 ≤ Module.finrank ℝ E) (m : sphere (0 : E) 1) (P : Measure (sphere (0 : E) 1))
    [IsProbabilityMeasure P] (hP : ∫ x, (x : E) ∂P = 0) :
    klDiv P (uniformSphereMeasure E) = 0 ↔ P = uniformSphereMeasure E := by
  have h := (klDiv_vonMisesFisherMeasure_le hd m le_rfl P (by simp [hP])).2
  simpa [klDiv_self] using h

end TauCeti.Probability
