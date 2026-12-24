/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity and the cosine integral of the parabolic cylinder functions

Weber's functions $`U(a, z)` and $`V(a, z)` are real for real $`a` and $`z`
({name}`TauCeti.parabolicCylinderU_ofReal_im` in
{module}`TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions`). For real
$`a \ge -\tfrac{1}{2}` and real $`x` the value $`U(a, x)` is positive: for $`a > -\tfrac{1}{2}` the
Laplace form DLMF 12.5.1 has a positive integrand, and $`U(-\tfrac{1}{2}, x) = e^{-x^2/4}`. At
$`a = -3/2` positivity fails, since $`U(-3/2, x) = x e^{-x^2/4}`.

For $`\operatorname{Re} a < \tfrac{1}{2}` and every complex $`z`, $`U` is also a cosine integral
(DLMF 12.5.4),

$`U(a, z) = \sqrt{2/\pi}\, e^{z^2/4} \int_0^\infty t^{-a-\frac{1}{2}} e^{-t^2/2} \cos\left(zt + \pi\left(\frac{a}{2} + \frac{1}{4}\right)\right) dt`.

Splitting the cosine into exponentials gives the Laplace integrals of $`U(-a, \pm i z)`, and the
connection formula DLMF 12.2.18 combines them to $`U(a, z)`.

## Main results

* {forward}`TauCeti.parabolicCylinderU_ofReal_pos`: $`U(a, x)` is real and positive for real
  $`a \ge -\tfrac{1}{2}` and real $`x`.
* {forward}`TauCeti.integrableOn_cpow_mul_cexp_mul_cos`: the integrand of DLMF 12.5.4 is integrable
  on $`(0, \infty)` for $`\operatorname{Re} a < \tfrac{1}{2}`.
* {forward}`TauCeti.parabolicCylinderU_eq_integral_cos`: the cosine integral DLMF 12.5.4.

## References

* _NIST Digital Library of Mathematical Functions_, [§12.5(i)](https://dlmf.nist.gov/12.5.i),
  equations 12.5.1 and 12.5.4.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.4, p. 328 (the cosine integral).
* N. N. Lebedev, _Special Functions and Their Applications_, Prentice-Hall, 1965, §10.5,
  equation (10.5.5), p. 290.

The proof of the cosine integral is adapted from the source's lemma on the cosine integral for $`U`
at infinity in [DLMF/ParabolicCylinder/Integrals/Representations.lean][DLMF-Representations]
of B. Braams, [bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`).

[DLMF-Representations]: https://github.com/bjbraams/lean-DLMF/blob/7c949a24f6b83e9d54829fe2276710ddce8eb2f7/DLMF/ParabolicCylinder/Integrals/Representations.lean
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-! ### Positivity -/

/-- *Positivity of $`U`*: for real $`a \ge -\tfrac{1}{2}` and real {lean}`x`, $`U(a, x)` is real and
positive. -/
theorem parabolicCylinderU_ofReal_pos {a : ℝ} (ha : -1 / 2 ≤ a) (x : ℝ) :
    (parabolicCylinderU a x).im = 0 ∧ 0 < (parabolicCylinderU a x).re := by
  refine ⟨parabolicCylinderU_ofReal_im a x, ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · have h : parabolicCylinderU ((-1 / 2 : ℝ) : ℂ) x = (Real.exp (-x ^ 2 / 4) : ℝ) := by
      push_cast
      exact parabolicCylinderU_neg_one_half x
    rw [h, ofReal_re]
    exact Real.exp_pos _
  have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t))
      (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi (by norm_num) (by linarith) x
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ hint]
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi 0) fun t (ht : 0 < t) =>
        ⟨(by positivity : t ^ (a - 1 / 2) * Real.exp _ ≠ 0), ht⟩)
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact (by positivity : 0 ≤ t ^ (a - 1 / 2) * Real.exp _)
  have hI : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((a : ℂ) - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - x * t) =
      ((∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    simp only [ofReal_mul, ofReal_cpow ht.le, ofReal_exp]
    push_cast
    ring_nf
  have h : parabolicCylinderU a x = ((Real.exp (-x ^ 2 / 4) / Real.Gamma (1 / 2 + a) *
      ∫ t in Ioi (0 : ℝ), t ^ (a - 1 / 2) * Real.exp (-(1 / 2) * t ^ 2 - x * t) : ℝ) : ℂ) := by
    rw [parabolicCylinderU_eq_integral (by simpa using ha), hI, ofReal_mul, ofReal_div,
      ← Complex.Gamma_ofReal]
    push_cast
    ring
  rw [h, ofReal_re]
  have hΓ := Real.Gamma_pos_of_pos (s := 1 / 2 + a) (by linarith)
  positivity

/-! ### The cosine integral -/

/-- The Gaussian cosine integrand as a combination of the Laplace integrands of $`U(-a, \mp i z)`.
-/
private theorem cpow_mul_cexp_mul_cos_eq (c z θ : ℂ) (t : ℝ) :
    (t : ℂ) ^ c * cexp (-(t : ℂ) ^ 2 / 2) * cos (z * t + θ) =
      cexp (θ * I) / 2 * ((t : ℂ) ^ c * cexp (-(t : ℂ) ^ 2 / 2 - -I * z * t)) +
        cexp (-θ * I) / 2 * ((t : ℂ) ^ c * cexp (-(t : ℂ) ^ 2 / 2 - I * z * t)) := by
  have h₁ : cexp (θ * I) * cexp (-(t : ℂ) ^ 2 / 2 - -I * z * t) =
      cexp (-(t : ℂ) ^ 2 / 2) * cexp ((z * t + θ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  have h₂ : cexp (-θ * I) * cexp (-(t : ℂ) ^ 2 / 2 - I * z * t) =
      cexp (-(t : ℂ) ^ 2 / 2) * cexp (-(z * t + θ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  rw [Complex.cos]
  linear_combination -(t : ℂ) ^ c / 2 * (h₁ + h₂)

private theorem integrableOn_laplace {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - z * t))
      (Ioi 0) := by
  have h := integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi (b := 1 / 2) (s := -a + 1 / 2)
    (by norm_num) (by simp; linarith) z
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  ring_nf

/-- The integrand of DLMF 12.5.4 is integrable on $`(0, \infty)` for
$`\operatorname{Re} a < \tfrac{1}{2}`, every complex {lean}`z` and every phase {lean}`θ`. -/
theorem integrableOn_cpow_mul_cexp_mul_cos {a : ℂ} (ha : a.re < 1 / 2) (z θ : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2) *
      cos (z * t + θ)) (Ioi 0) := by
  simp only [cpow_mul_cexp_mul_cos_eq]
  exact ((integrableOn_laplace ha _).const_mul _).add ((integrableOn_laplace ha _).const_mul _)

/-- The Laplace integral of $`U(-a, \varepsilon i z)` for a sign $`\varepsilon = \pm 1`. -/
private theorem integral_laplace {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) {w : ℂ}
    (hw : w ^ 2 = -z ^ 2) :
    cexp (z ^ 2 / 4) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2 - w * t) =
      Gamma (1 / 2 - a) * parabolicCylinderU (-a) w := by
  have hΓ : Gamma (1 / 2 - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  rw [parabolicCylinderU_eq_integral (by simp; linarith), hw, neg_neg, ← sub_eq_add_neg,
    ← mul_assoc, mul_div_cancel₀ _ hΓ]

/-- *The cosine integral for $`U`* (DLMF 12.5.4): for $`\operatorname{Re} a < \tfrac{1}{2}` and
every complex {lean}`z`,
$`U(a, z) = \sqrt{2/\pi}\, e^{z^2/4} \int_0^\infty t^{-a-\frac{1}{2}} e^{-t^2/2} \cos\left(zt + \pi\left(\frac{a}{2} + \frac{1}{4}\right)\right) dt`,
the integral being absolutely convergent ({name}`TauCeti.integrableOn_cpow_mul_cexp_mul_cos`). -/
theorem parabolicCylinderU_eq_integral_cos {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) :
    parabolicCylinderU a z = Real.sqrt (2 / π) * cexp (z ^ 2 / 4) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a - 1 / 2) * cexp (-(t : ℂ) ^ 2 / 2) *
        cos (z * t + (a / 2 + 1 / 4) * π) := by
  have h₁ := integral_laplace ha z (w := -I * z) (by rw [mul_pow, neg_sq, I_sq, neg_one_mul])
  have h₂ := integral_laplace ha z (w := I * z) (by rw [mul_pow, I_sq, neg_one_mul])
  have hconn := parabolicCylinderU_connection_rotations (a := a)
    (fun n hn => absurd (congrArg re hn) (by simp; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]))
    z 1 (Or.inl rfl)
  have hs : (Real.sqrt (2 / π) : ℂ) * Real.sqrt (2 * π) = 2 := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2 / π * (2 * π) = 2 ^ 2 by field_simp,
      Real.sqrt_sq zero_le_two, ofReal_ofNat]
  simp only [cpow_mul_cexp_mul_cos_eq]
  rw [integral_add ((integrableOn_laplace ha _).const_mul _)
    ((integrableOn_laplace ha _).const_mul _), integral_const_mul, integral_const_mul]
  rw [show (1 : ℂ) * I * z = I * z by ring, show -(1 : ℂ) * I * z = -I * z by ring] at hconn
  rw [show (a / 2 + 1 / 4) * π * I = 1 * I * π * (a / 2 + 1 / 4) by ring,
    show -((a / 2 + 1 / 4) * π) * I = -1 * I * π * (a / 2 + 1 / 4) by ring]
  linear_combination (Real.sqrt (2 / π) : ℂ) / 2 * hconn - parabolicCylinderU a z / 2 * hs -
    Real.sqrt (2 / π) / 2 * cexp (1 * I * π * (a / 2 + 1 / 4)) * h₁ -
    Real.sqrt (2 / π) / 2 * cexp (-1 * I * π * (a / 2 + 1 / 4)) * h₂

end TauCeti
