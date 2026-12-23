/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.Fourier.LpSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Parseval's formula for the Laplace transform

On a vertical line $`\operatorname{Re} s = x` the Laplace transform $`F` of $`f` is the Fourier
transform of $`t \mapsto e^{-xt} f(t)`. If this function is integrable and square integrable,
Plancherel's theorem gives

$`\int e^{-2xt} \|f(t)\|^2 \, dt = \int \|F(x + 2\pi i\xi)\|^2 \, d\xi`.

The formula holds for functions with values in a complex Hilbert space, and for the integral over
any set of times: $`(0, \infty)` gives the one-sided transform and $`\mathbb{R}` the two-sided one.

For the one-sided transform it is enough that $`e^{-2x_2 t} \|f(t)\|^2` is integrable on
$`(0, \infty)` for some $`x_2 < x`: by the Cauchy–Schwarz inequality the transform then converges
absolutely on $`\operatorname{Re} s > x_2`.

## Main results

* {forward}`TauCeti.integrableOn_cexp_neg_mul_smul_of_integrableOn_sq`: absolute convergence of the
  one-sided transform on $`\operatorname{Re} s > x_2`.
* {forward}`TauCeti.integrable_norm_sq_and_integral_eq_of_hasLaplace`: Parseval's formula on a line
  of absolute convergence, over any set of times.
* {forward}`TauCeti.integral_norm_sq_laplace`: the one-sided Parseval formula for $`x > x_2`.

## References

* G. Doetsch, _Introduction to the Theory and Application of the Laplace Transformation_, Springer
  (1974), Theorem 31.7, pp. 210–211 (the two-sided formula), and Theorem 31.8, p. 212 (the
  one-sided formula), in the variable $`y = 2\pi\xi`.
* Adapted from B. Braams, [lean-SFIT](https://github.com/bjbraams/lean-SFIT)
  ({url}`https://github.com/bjbraams/lean-SFIT`), file SFIT/Laplace/TwoSidedFourier.lean.
-/

public section

open Complex MeasureTheory Set
open scoped FourierTransform Real

namespace TauCeti

/-- $`\|e^{-st} v\|^2 = e^{-2 (\operatorname{Re} s) t} \|v\|^2`. -/
private theorem norm_cexp_neg_mul_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (s : ℂ) (t : ℝ) (v : E) :
    ‖cexp (-s * t) • v‖ ^ 2 = Real.exp (-2 * s.re * t) * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, norm_exp, ← Real.exp_natCast_mul]
  congr 2
  simp
  ring

/-- *Absolute convergence from a square-integrable weight.* If {lean}`f` is a.e. strongly measurable
on $`(0, \infty)` and $`e^{-2x_2 t} \|f(t)\|^2` is integrable there, then the Laplace integral of
{lean}`f` converges absolutely at every {lean}`s` with $`\operatorname{Re} s > x_2`. -/
theorem integrableOn_cexp_neg_mul_smul_of_integrableOn_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℝ → E} {x₂ : ℝ} {s : ℂ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * x₂ * t) * ‖f t‖ ^ 2) (Ioi 0))
    (hs : x₂ < s.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * t) • f t) (Ioi 0) := by
  have hf : MemLp (fun t : ℝ ↦ cexp (-(x₂ : ℂ) * t) • f t) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm
      ((Continuous.aestronglyMeasurable (by fun_prop)).smul hm)).mpr ?_
    simp only [Pi.smul_apply', norm_cexp_neg_mul_smul_sq, ofReal_re]
    exact h
  have hw : MemLp (fun t : ℝ ↦ cexp (-(s - x₂) * t)) 2 (volume.restrict (Ioi 0)) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_
    have hneg : -2 * (s - x₂).re < 0 := by
      rw [sub_re, ofReal_re]
      linarith
    refine (integrableOn_exp_mul_Ioi hneg 0).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simpa using (norm_cexp_neg_mul_smul_sq (s - x₂) t (1 : ℂ)).symm
  refine (memLp_one_iff_integrable.mp (hw.smul hf)).congr (.of_forall fun t ↦ ?_)
  rw [Pi.smul_apply', smul_smul, ← Complex.exp_add]
  congr 2
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {f : ℝ → E}

/-- *Parseval's formula on a line of absolute convergence.* Let the Laplace integral of {lean}`f`
over a set {lean}`A` of times converge absolutely on the line $`\operatorname{Re} s = x`, with value
$`F \xi` at $`x + 2\pi i\xi`, and let $`e^{-2xt} \|f(t)\|^2` be integrable on {lean}`A`. Then
$`\|F\|^2` is integrable and $`\int_A e^{-2xt} \|f(t)\|^2 \, dt = \int \|F(\xi)\|^2 \, d\xi`. The
set $`A = (0, \infty)` gives the one-sided transform and $`A = \mathbb{R}` the two-sided one. -/
theorem integrable_norm_sq_and_integral_eq_of_hasLaplace {A : Set ℝ} {x : ℝ} {F : ℝ → E}
    (hF : ∀ ξ : ℝ, HasLaplace f (x + 2 * π * ξ * I) (F ξ) (volume.restrict A))
    (h : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * x * t) * ‖f t‖ ^ 2) A) :
    Integrable (fun ξ : ℝ ↦ ‖F ξ‖ ^ 2) ∧
      ∫ t in A, Real.exp (-2 * x * t) * ‖f t‖ ^ 2 = ∫ ξ : ℝ, ‖F ξ‖ ^ 2 := by
  -- `A` may be replaced by a measurable set that restricts Lebesgue measure in the same way
  simp only [IntegrableOn, ← Measure.restrict_toMeasurable_of_sfinite A] at hF h ⊢
  have hA := measurableSet_toMeasurable volume A
  generalize toMeasurable volume A = A at hF h hA
  set g : ℝ → E := A.indicator fun t ↦ cexp (-(x : ℂ) * t) • f t
  have hg : Integrable g := (integrable_indicator_iff hA).mpr (by simpa using (hF 0).integrableOn)
  have hsq : (fun t ↦ ‖g t‖ ^ 2) =
      A.indicator fun t ↦ Real.exp (-2 * x * t) * ‖f t‖ ^ 2 := by
    ext t
    by_cases ht : t ∈ A
    · simp only [g, indicator_of_mem ht, norm_cexp_neg_mul_smul_sq, ofReal_re]
    · simp [g, indicator_of_notMem ht]
  have hg₂ : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable, hsq]
    exact (integrable_indicator_iff hA).mpr h
  have hfourier : 𝓕 g = F := by
    ext ξ
    rw [← (hF ξ).integral_eq, Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hA]
    congr 1 with t
    by_cases ht : t ∈ A
    · simp only [g, indicator_of_mem ht]
      rw [smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp only [g, indicator_of_notMem ht, smul_zero]
  have hF₂ := hg.memLp_fourier_two hg₂
  have hPlancherel := hg.integral_norm_fourier_sq_eq hg₂
  rw [hfourier] at hF₂ hPlancherel
  refine ⟨(memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).mp hF₂, ?_⟩
  rw [hPlancherel, hsq, integral_indicator hA]

/-- *The one-sided Parseval formula.* Let {lean}`f` be a.e. strongly measurable on $`(0, \infty)`,
with values in a complex Hilbert space, and let $`e^{-2x_2 t} \|f(t)\|^2` be integrable there. Then
for $`x > x_2` the Laplace transform of {lean}`f` converges absolutely on the line
$`\operatorname{Re} s = x`, its squared norm is integrable along the line, and
$`\int_0^\infty e^{-2xt} \|f(t)\|^2 \, dt = \int \|F(x + 2\pi i\xi)\|^2 \, d\xi`. -/
theorem integral_norm_sq_laplace {x₂ x : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * x₂ * t) * ‖f t‖ ^ 2) (Ioi 0)) (hx : x₂ < x) :
    ∃ F : ℝ → E, (∀ ξ : ℝ, HasLaplace f ((x : ℂ) + 2 * π * ξ * I) (F ξ)) ∧
      Integrable (fun ξ : ℝ ↦ ‖F ξ‖ ^ 2) ∧
      ∫ t in Ioi 0, Real.exp (-2 * x * t) * ‖f t‖ ^ 2 = ∫ ξ : ℝ, ‖F ξ‖ ^ 2 := by
  have hF (ξ : ℝ) : HasLaplace f ((x : ℂ) + 2 * π * ξ * I) _ :=
    (integrableOn_cexp_neg_mul_smul_of_integrableOn_sq hm h (by simpa using hx)).hasLaplace
  refine ⟨_, hF, integrable_norm_sq_and_integral_eq_of_hasLaplace hF ?_⟩
  refine h.mono' (((Continuous.aestronglyMeasurable (by fun_prop)).mul (hm.norm.pow 2))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)

end TauCeti
