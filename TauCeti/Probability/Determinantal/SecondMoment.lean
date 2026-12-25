/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Determinantal.PointProcess
import TauCeti.Data.Nat.Factorial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Second moments of the counts of determinantal point processes

Let $`N` be a determinantal point process with kernel $`K` with respect to $`\mu`. Its two-point
correlation function is the kernel determinant $`K(x, x) K(y, y) - K(x, y) K(y, x)`, so the second
moments of its counts are integrals of this determinant. For an almost everywhere positive
semidefinite kernel the determinant is $`K(x, x) K(y, y) - \|K(x, y)\|^2` at almost every pair,
which gives the classical formulas for bounded windows $`B` and $`B'` with integrable diagonal:

* $`\operatorname{Var} N(B) = \int_B K(x, x)\, d\mu - \int_B \int_B \|K(x, y)\|^2\, d\mu\, d\mu`;
* $`\operatorname{Cov}(N(B), N(B')) = -\int_B \int_{B'} \|K(x, y)\|^2\, d\mu\, d\mu` when $`B` and
  $`B'` are disjoint.

So the counts of a determinantal process are sub-Poissonian,
$`\operatorname{Var} N(B) \le \mathbb{E} N(B)`, and the counts of disjoint windows are negatively
correlated. The mean count and the mixed moment $`\mathbb{E} N(B) N(B')` in $`\mathbb{R}\ge0\infty`
are in {module}`TauCeti.Probability.Determinantal.PointProcess`.

## Main results

* {forward}`TauCeti.IsDeterminantal.lintegral_count_sq`: $`\mathbb{E} N(B)^2` in
  $`\mathbb{R}\ge0\infty`.
* {forward}`TauCeti.IsDeterminantal.memLp_count_two`: counts of bounded windows with integrable
  diagonal are square integrable.
* {forward}`TauCeti.IsDeterminantal.variance_count`,
  {forward}`TauCeti.IsDeterminantal.covariance_count`: the variance and covariance formulas above.
* {forward}`TauCeti.IsDeterminantal.variance_count_le_integral_count`,
  {forward}`TauCeti.IsDeterminantal.covariance_count_nonpos`: sub-Poissonian variance and negative
  correlation.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_,
  Cambridge University Press (2010), §4.2.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS University Lecture Series 51 (2009), §4.2 and the proof of
  Lemma 4.4.1.
-/

public section

noncomputable section

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace S]

namespace IsDeterminantal

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S} {B B' : Set S}

/-- The second moment of a count splits into its mean and its second factorial moment. -/
private theorem lintegral_count_sq_eq_add (h : IsDeterminantal P N K μ) (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∫⁻ ω, ((N ω).count B : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ ω, ((N ω).count B : ℝ≥0∞) ∂P +
        ∫⁻ ω, (((N ω).count B).toNat.descFactorial 2 : ℝ≥0∞) ∂P := by
  have hsq (ω : Ω) : ((N ω).count B : ℝ≥0∞) ^ 2 =
      ((N ω).count B : ℝ≥0∞) + (((N ω).count B).toNat.descFactorial 2 : ℝ≥0∞) := by
    rw [← (N ω).natCast_toNat_count hBc, add_comm]
    exact_mod_cast Nat.sq_eq_descFactorial_two_add _
  simp_rw [hsq]
  exact lintegral_add_left ((Measurable.of_discrete (f := fun a : ℕ∞ ↦ (a : ℝ≥0∞))).comp
    ((PointMeasure.measurable_count hB).comp h.measurable)) _

/-- *The second moment of the count of a bounded window*:
$`\mathbb{E} N(B)^2 = \int_B K(x, x)\, d\mu + \int_B \int_B (K(x, x) K(y, y) - K(x, y) K(y, x))\, d\mu\, d\mu`,
in $`\mathbb{R}\ge0\infty`. -/
theorem lintegral_count_sq [SigmaFinite μ] (h : IsDeterminantal P N K μ) (hB : MeasurableSet B)
    (hBc : IsCompact (closure B)) :
    ∫⁻ ω, ((N ω).count B : ℝ≥0∞) ^ 2 ∂P =
      ∫⁻ x in B, ENNReal.ofReal (RCLike.re (K x x)) ∂μ +
        ∫⁻ x in B, ∫⁻ y in B,
          ENNReal.ofReal (RCLike.re (K x x * K y y - K x y * K y x)) ∂μ ∂μ := by
  rw [h.lintegral_count_sq_eq_add hB hBc, h.lintegral_count hB hBc,
    h.lintegral_descFactorial_count hB hBc 2,
    setLIntegral_ofReal_re_det_fin_two h.measurable_kernel]

/-- *Counts of bounded windows are square integrable* when the kernel is almost everywhere
positive semidefinite and its diagonal is integrable on the window: by Hadamard's inequality,
$`\mathbb{E} N(B)^2 \le \int_B K(x, x)\, d\mu + \left(\int_B K(x, x)\, d\mu\right)^2`. -/
theorem memLp_count_two [SigmaFinite μ] (h : IsDeterminantal P N K μ) (hK : IsAEPSDKernel K μ)
    (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) :
    MemLp (fun ω ↦ (((N ω).count B).toNat : ℝ)) 2 P := by
  have hm := (PointMeasure.measurable_comp_toNat_count hB fun n ↦ (n : ℝ)).comp h.measurable
  have ha := hBi.setLIntegral_lt_top.ne
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).2 ?_⟩
  simp_rw [Function.comp_apply, (N _).ofReal_toNat_count_pow hBc]
  rw [h.lintegral_count_sq_eq_add hB hBc, h.lintegral_count hB hBc]
  exact ENNReal.add_lt_top.2 ⟨ha.lt_top,
    (h.lintegral_descFactorial_count_le_pow hK hB hBc 2).trans_lt
      (ENNReal.pow_lt_top ha.lt_top)⟩

/-- *The mixed second moment of two disjoint counts*, in real form: for an almost everywhere
positive semidefinite kernel with integrable diagonal on the disjoint bounded windows {lean}`B` and
{lean}`B'`,
$`\mathbb{E} N(B) N(B') = \left(\int_B K(x, x)\, d\mu\right) \left(\int_{B'} K(y, y)\, d\mu\right) - \int_B \int_{B'} \|K(x, y)\|^2\, d\mu\, d\mu`.
-/
theorem integral_count_mul_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ)
    (hd : Disjoint B B') :
    ∫ ω, (((N ω).count B).toNat : ℝ) * ((N ω).count B').toNat ∂P =
      (∫ x in B, RCLike.re (K x x) ∂μ) * (∫ y in B', RCLike.re (K y y) ∂μ) -
        ∫ x in B, ∫ y in B', ‖K x y‖ ^ 2 ∂μ ∂μ := by
  rw [← hK.toReal_setLIntegral_two_point h.measurable_kernel hBi hB'i,
    ← h.lintegral_count_mul_count hB hBc hB' hB'c hd, integral_eq_lintegral_of_nonneg_ae
      (f := fun ω ↦ (((N ω).count B).toNat : ℝ) * ((N ω).count B').toNat)
      (ae_of_all _ fun _ ↦ by positivity)
      (((PointMeasure.measurable_comp_toNat_count hB fun n ↦ (n : ℝ)).comp h.measurable).mul
        ((PointMeasure.measurable_comp_toNat_count hB' fun n ↦ (n : ℝ)).comp
          h.measurable)).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [← Nat.cast_mul, ENNReal.ofReal_natCast, Nat.cast_mul, (N ω).natCast_toNat_count hBc,
    (N ω).natCast_toNat_count hB'c]

/-- *The covariance of the counts of two disjoint bounded windows*: for an almost
everywhere positive semidefinite kernel with integrable diagonal on the windows,
$`\operatorname{Cov}(N(B), N(B')) = -\int_B \int_{B'} \|K(x, y)\|^2\, d\mu\, d\mu`. -/
theorem covariance_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ)
    (hd : Disjoint B B') :
    cov[fun ω ↦ (((N ω).count B).toNat : ℝ), fun ω ↦ (((N ω).count B').toNat : ℝ); P] =
      -∫ x in B, ∫ y in B', ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have := h.isProbabilityMeasure
  rw [covariance_eq_sub (h.memLp_count_two hK hB hBc hBi) (h.memLp_count_two hK hB' hB'c hB'i)]
  simp only [Pi.mul_apply]
  rw [h.integral_count_mul_count hK hB hBc hBi hB' hB'c hB'i hd, h.integral_count hB hBc,
    h.integral_count hB' hB'c]
  ring

/-- *The counts of disjoint bounded windows are negatively correlated.* -/
theorem covariance_count_nonpos [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) (hB' : MeasurableSet B')
    (hB'c : IsCompact (closure B')) (hB'i : IntegrableOn (fun x ↦ RCLike.re (K x x)) B' μ)
    (hd : Disjoint B B') :
    cov[fun ω ↦ (((N ω).count B).toNat : ℝ), fun ω ↦ (((N ω).count B').toNat : ℝ); P] ≤ 0 := by
  rw [h.covariance_count hK hB hBc hBi hB' hB'c hB'i hd, neg_nonpos]
  exact integral_nonneg fun x ↦ integral_nonneg fun y ↦ by positivity

/-- *The variance of the count of a bounded window*: for an almost
everywhere positive semidefinite kernel with integrable diagonal on {lean}`B`,
$`\operatorname{Var} N(B) = \int_B K(x, x)\, d\mu - \int_B \int_B \|K(x, y)\|^2\, d\mu\, d\mu`. -/
theorem variance_count [SigmaFinite μ] (h : IsDeterminantal P N K μ) (hK : IsAEPSDKernel K μ)
    (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) :
    variance (fun ω ↦ (((N ω).count B).toNat : ℝ)) P =
      ∫ x in B, RCLike.re (K x x) ∂μ - ∫ x in B, ∫ y in B, ‖K x y‖ ^ 2 ∂μ ∂μ := by
  have := h.isProbabilityMeasure
  have hL := h.memLp_count_two hK hB hBc hBi
  have hd : Measurable fun x ↦ RCLike.re (K x x) := measurable_re_apply_self h.measurable_kernel
  have hfin := hL.integrable_sq.lintegral_lt_top
  simp_rw [(N _).ofReal_toNat_count_pow hBc, h.lintegral_count_sq hB hBc] at hfin
  have hsq : ∫ ω, (((N ω).count B).toNat : ℝ) ^ 2 ∂P =
      ∫ x in B, RCLike.re (K x x) ∂μ + ((∫ x in B, RCLike.re (K x x) ∂μ) *
        (∫ y in B, RCLike.re (K y y) ∂μ) - ∫ x in B, ∫ y in B, ‖K x y‖ ^ 2 ∂μ ∂μ) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      hL.integrable_sq.aestronglyMeasurable]
    simp_rw [(N _).ofReal_toNat_count_pow hBc]
    rw [h.lintegral_count_sq hB hBc,
      ENNReal.toReal_add (ENNReal.add_lt_top.1 hfin).1.ne (ENNReal.add_lt_top.1 hfin).2.ne,
      hK.toReal_setLIntegral_two_point h.measurable_kernel hBi hBi,
      ← integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h.ae_re_apply_self_nonneg)
        hd.aestronglyMeasurable]
  rw [variance_eq_sub hL]
  simp only [Pi.pow_apply]
  rw [hsq, h.integral_count hB hBc]
  ring

/-- *Determinantal counts are sub-Poissonian*: the variance of the count of a bounded window is
at most its mean. -/
theorem variance_count_le_integral_count [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (hB : MeasurableSet B) (hBc : IsCompact (closure B))
    (hBi : IntegrableOn (fun x ↦ RCLike.re (K x x)) B μ) :
    variance (fun ω ↦ (((N ω).count B).toNat : ℝ)) P ≤
      ∫ ω, (((N ω).count B).toNat : ℝ) ∂P := by
  rw [h.variance_count hK hB hBc hBi, h.integral_count hB hBc, sub_le_self_iff]
  exact integral_nonneg fun x ↦ integral_nonneg fun y ↦ by positivity

end IsDeterminantal

end TauCeti
