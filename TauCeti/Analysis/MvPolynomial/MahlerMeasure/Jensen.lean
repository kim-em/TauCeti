/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.MahlerMeasure
import TauCeti.Analysis.Polynomial.MahlerMeasure
import TauCeti.Analysis.Polynomial.MahlerMeasure.Circle
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mahler measure in several variables as an integral of one-variable Mahler measures

Let $`\tau` be finite and let $`P \in \mathbb{C}[x_{\mathrm{none}}, x_i : i \in \tau]`, regarded
through {name}`MvPolynomial.optionEquivLeft` as a polynomial in $`x_{\mathrm{none}}` with
coefficients in $`\mathbb{C}[x_i : i \in \tau]`. By Fubini's theorem, the logarithmic Mahler measure
$`m(P)` is the integral over $`t \in [0,1]^{\tau}` of the one-variable logarithmic Mahler measure of
the slice of $`P` at $`x_i = e^{2\pi i t_i}`. By Jensen's formula, the slice has logarithmic Mahler
measure at least $`\log \lVert c(e^{2\pi i t}) \rVert`, where $`c` is the leading coefficient of
$`P` in $`x_{\mathrm{none}}`, at every $`t` where $`c` does not vanish, hence at almost every $`t`
when $`P \ne 0`. Therefore $`m(c) \le m(P)`.

## Main results

* {forward}`MvPolynomial.integrableOn_logMahlerMeasure_map_eval_torusPoint`: the logarithmic Mahler
  measure of the slice at $`e^{2\pi i t}` is an integrable function of $`t \in [0,1]^{\tau}`.
* {forward}`MvPolynomial.logMahlerMeasure_eq_integral_logMahlerMeasure`: its integral is $`m(P)`.
* {forward}`MvPolynomial.logMahlerMeasure_leadingCoeff_le`: $`m(c) \le m(P)` for the leading
  coefficient $`c` of $`P` in $`x_{\mathrm{none}}`.

## References

* F. Brunault, W. Zudilin, _Many Variations of Mahler Measures_, Cambridge University Press,
  2020, p. 31 (the iterated formula, for quasi-monic polynomials) and (8.5), p. 101 (the leading
  coefficient bound, for irreducible polynomials).
-/

public section

open MeasureTheory

namespace MvPolynomial

variable {τ : Type*} [Fintype τ]

/-- Adjoining the angle $`s` of $`x_{\mathrm{none}}` to the angles $`y` of the other variables
carries the product of the uniform measures on $`[0,1]^{\tau}` and $`[0,1]` to the uniform measure
on $`[0,1]^{\operatorname{Option}(\tau)}`. -/
private theorem measurePreserving_piOptionEquivProd_symm_restrict_Icc :
    MeasurePreserving (MeasurableEquiv.piOptionEquivProd fun _ : Option τ ↦ ℝ).symm
      ((volume.restrict (Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc 0 1)))
      (volume.restrict (Set.univ.pi fun _ : Option τ ↦ Set.Icc (0 : ℝ) 1)) :=
  measurePreserving_piOptionEquivProd_symm_restrict_pi (fun _ ↦ volume) fun _ ↦ Set.Icc 0 1

omit [Fintype τ] in
/-- Evaluating {lean}`P` at the torus point with angle {lean}`s` for $`x_{\mathrm{none}}` and angles
{lean}`y` for the other variables evaluates the slice of {lean}`P` at {lean}`y` at the circle point
of {lean}`s`. -/
private theorem eval_torusPoint_piOptionEquivProd_symm (P : MvPolynomial (Option τ) ℂ)
    (y : τ → ℝ) (s : ℝ) :
    eval (torusPoint ((MeasurableEquiv.piOptionEquivProd fun _ : Option τ ↦ ℝ).symm (y, s))) P =
      ((optionEquivLeft ℂ τ P).map (eval (torusPoint y))).eval
        (Complex.exp (2 * Real.pi * Complex.I * s)) := by
  rw [← optionEquivLeft_elim_eval, MeasurableEquiv.piOptionEquivProd_symm_apply]
  congr 2
  funext o
  cases o <;> simp only [torusPoint_apply, Option.elim]

/-- In the coordinates $`(y, s)`, with $`s` the angle of $`x_{\mathrm{none}}`, the integrand
$`\log \lVert P(e^{2\pi i t}) \rVert` is integrable. -/
private theorem integrable_log_norm_eval_slice (P : MvPolynomial (Option τ) ℂ) :
    Integrable (fun p : (τ → ℝ) × ℝ ↦ Real.log
        ‖((optionEquivLeft ℂ τ P).map (eval (torusPoint p.1))).eval
          (Complex.exp (2 * Real.pi * Complex.I * p.2))‖)
      ((volume.restrict (Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Icc 0 1))) := by
  have h := measurePreserving_piOptionEquivProd_symm_restrict_Icc.integrable_comp_of_integrable
    (integrableOn_log_norm_eval_torusPoint P)
  simpa only [Function.comp_def, ← eval_torusPoint_piOptionEquivProd_symm] using h

/-- The logarithmic Mahler measure of the slice of
$`P \in \mathbb{C}[x_{\mathrm{none}}, x_i : i \in \tau]` at $`x_i = e^{2\pi i t_i}` is an integrable
function of $`t \in [0,1]^{\tau}`. -/
theorem integrableOn_logMahlerMeasure_map_eval_torusPoint (P : MvPolynomial (Option τ) ℂ) :
    IntegrableOn (fun t : τ → ℝ ↦
        ((optionEquivLeft ℂ τ P).map (eval (torusPoint t))).logMahlerMeasure)
      (Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1) := by
  simpa only [IntegrableOn, Polynomial.integral_log_norm_eval_exp_two_pi_I_mul] using
    (integrable_log_norm_eval_slice P).integral_prod_left

/-- *Jensen's formula in one variable, integrated* (Brunault–Zudilin, p. 31, in the quasi-monic
case): $`m(P)`, for $`P \in \mathbb{C}[x_{\mathrm{none}}, x_i : i \in \tau]`, is the integral over
$`t \in [0,1]^{\tau}` of the one-variable logarithmic Mahler measure of the slice of {lean}`P` at
$`x_i = e^{2\pi i t_i}`, a polynomial in $`x_{\mathrm{none}}`. -/
theorem logMahlerMeasure_eq_integral_logMahlerMeasure (P : MvPolynomial (Option τ) ℂ) :
    logMahlerMeasure P = ∫ t in Set.univ.pi fun _ : τ ↦ Set.Icc (0 : ℝ) 1,
      ((optionEquivLeft ℂ τ P).map (eval (torusPoint t))).logMahlerMeasure := by
  rw [logMahlerMeasure_def,
    ← measurePreserving_piOptionEquivProd_symm_restrict_Icc.integral_comp' (g := fun t ↦
      Real.log ‖eval (torusPoint t) P‖)]
  simp only [← Polynomial.integral_log_norm_eval_exp_two_pi_I_mul]
  rw [← integral_prod _ (integrable_log_norm_eval_slice P)]
  simp only [← eval_torusPoint_piOptionEquivProd_symm, Prod.mk.eta]

/-- *The leading coefficient bound* (compare Brunault–Zudilin, (8.5), p. 101, for irreducible
{lean}`P`): the logarithmic Mahler measure of the leading coefficient of
$`P \in \mathbb{C}[x_{\mathrm{none}}, x_i : i \in \tau]` in $`x_{\mathrm{none}}` is at most $`m(P)`.
For $`P = 0` both sides are $`0`. -/
theorem logMahlerMeasure_leadingCoeff_le (P : MvPolynomial (Option τ) ℂ) :
    logMahlerMeasure (optionEquivLeft ℂ τ P).leadingCoeff ≤ logMahlerMeasure P := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hc : (optionEquivLeft ℂ τ P).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr
      ((map_ne_zero_iff _ (optionEquivLeft ℂ τ).injective).mpr hP)
  rw [logMahlerMeasure_eq_integral_logMahlerMeasure, logMahlerMeasure_def]
  refine integral_mono_ae (integrableOn_log_norm_eval_torusPoint _)
    (integrableOn_logMahlerMeasure_map_eval_torusPoint P) (ae_restrict_of_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_setOf_eval_torusPoint_eq_zero hc)]
    with t ht
  rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (eval (torusPoint t)) ht]
  exact Polynomial.log_norm_leadingCoeff_le_logMahlerMeasure _

end MvPolynomial
