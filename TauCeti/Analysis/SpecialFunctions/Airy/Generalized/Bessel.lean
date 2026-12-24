/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Generalized Airy functions: Bessel forms

Let $`p = 1/(n + 2)` and $`\zeta = 2p z^{(n+2)/2}` (principal power). For
$`-2p\pi < \operatorname{ph} z \le 2p\pi` the half-argument powers are
$`(\zeta/2)^{\pm p} = p^{\pm p} z^{\pm1/2}`, and $`(\zeta/2)^2 = p^2 z^{n+2}` always, so that the
series of $`I_{\pm p}(\zeta)` and $`J_{\pm p}(\zeta)` are the two regularized $`{}_0F_1` series that
define the generalized Airy functions $`A_n` and $`B_n`, at $`z` and (for odd $`n`) at $`-z`.

## Main results

* {forward}`TauCeti.generalizedAiryA_eq_besselI`, {forward}`TauCeti.generalizedAiryB_eq_besselI`:
  $`A_n(z) = p z^{1/2} (I_{-p}(\zeta) - I_p(\zeta))` and
  $`B_n(z) = (pz)^{1/2} (I_{-p}(\zeta) + I_p(\zeta))` for $`z \ne 0` with
  $`-2p\pi < \operatorname{ph} z \le 2p\pi` (DLMF 9.13.4), and their cases
  {forward}`TauCeti.generalizedAiryA_ofReal_eq_besselI`,
  {forward}`TauCeti.generalizedAiryB_ofReal_eq_besselI` on the positive real axis, with the real
  modified Bessel function.
* {forward}`TauCeti.generalizedAiryA_neg_eq_besselJ`,
  {forward}`TauCeti.generalizedAiryB_neg_eq_besselJ`: for odd $`n`,
  $`A_n(-z) = p z^{1/2} (J_{-p}(\zeta) + J_p(\zeta))` and
  $`B_n(-z) = (pz)^{1/2} (J_{-p}(\zeta) - J_p(\zeta))` in the same sector (DLMF 9.13.6–9.13.7). At
  $`z = 0` the Bessel expressions vanish (Lean uses $`0^w = 0` for $`w \ne 0`), whereas $`A_n(0)`
  and $`B_n(0)` do not; hence the Bessel forms require $`z \ne 0`. The sector is sharp on the left:
  at $`\operatorname{ph} z = -2p\pi` the power $`z^{(n+2)/2}` has phase $`\pi` instead of $`-\pi`.

## References

* C. A. Swanson and V. B. Headley, _An extension of Airy's equation_, SIAM J. Appl. Math. 15
  (1967), 1400–1412.
* NIST Digital Library of Mathematical Functions, §9.13(i), {url}`https://dlmf.nist.gov/9.13`.
* B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF), file
  DLMF/Airy/Generalized/Properties.lean, {url}`https://github.com/bjbraams/lean-DLMF`:
  generalizedAiryA\_bessel, generalizedAiryB\_bessel, generalizedAiryA\_negative,
  generalizedAiryB\_negative, generalizedAiryA\_neg\_of\_even and generalizedAiryB\_neg\_of\_even
  there are the Bessel forms on the positive real axis and the reflections; the statements in a
  sector are written here.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- The coefficients of the two series in the Bessel form of $`A_n`. -/
private theorem generalizedAiryA_coefficients {p r : ℝ} (hp : 0 ≤ p) (hr : r * p = 1 / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : arg z * r ∈ Set.Ioc (-π) π) {F G ε : ℂ} :
    (p : ℂ) ^ (1 - (p : ℂ)) * F + ε * ((p : ℂ) ^ (1 + (p : ℂ)) * z * G) =
      p * z ^ (1 / 2 : ℂ) * (((p : ℂ) * z ^ (r : ℂ)) ^ (-(p : ℂ)) * F +
        ε * (((p : ℂ) * z ^ (r : ℂ)) ^ (p : ℂ) * G)) := by
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rintro rfl; norm_num at hr)
  have hr' : (r : ℂ) * (p : ℂ) = 1 / 2 := by
    rw [← ofReal_mul, hr]
    norm_num
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hzz : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    simpa only [one_div, sq] using cpow_ofNat_inv_pow z 2
  rw [ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (-(p : ℂ)),
    ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (p : ℂ), sub_eq_add_neg,
    cpow_add _ _ hp0, cpow_add _ _ hp0, cpow_one, mul_neg, hr', cpow_neg z (1 / 2)]
  generalize z ^ (1 / 2 : ℂ) = s at hs hzz
  linear_combination -((p : ℂ) * (p : ℂ) ^ (-(p : ℂ)) * F) * mul_inv_cancel₀ hs -
    ε * (p : ℂ) * (p : ℂ) ^ (p : ℂ) * G * hzz

/-- The coefficients of the two series in the Bessel form of $`B_n`. -/
private theorem generalizedAiryB_coefficients {p r : ℝ} (hp : 0 ≤ p) (hr : r * p = 1 / 2)
    {z : ℂ} (hz : z ≠ 0) (harg : arg z * r ∈ Set.Ioc (-π) π) {F G ε : ℂ} :
    (p : ℂ) ^ (1 / 2 : ℂ) * ((p : ℂ) ^ (-(p : ℂ)) * F + ε * ((p : ℂ) ^ (p : ℂ) * z * G)) =
      ((p : ℂ) * z) ^ (1 / 2 : ℂ) * (((p : ℂ) * z ^ (r : ℂ)) ^ (-(p : ℂ)) * F +
        ε * (((p : ℂ) * z ^ (r : ℂ)) ^ (p : ℂ) * G)) := by
  have hr' : (r : ℂ) * (p : ℂ) = 1 / 2 := by
    rw [← ofReal_mul, hr]
    norm_num
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hzz : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    simpa only [one_div, sq] using cpow_ofNat_inv_pow z 2
  rw [ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (-(p : ℂ)),
    ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (p : ℂ), ofReal_mul_cpow hp z,
    mul_neg, hr', cpow_neg z (1 / 2)]
  generalize z ^ (1 / 2 : ℂ) = s at hs hzz
  linear_combination -((p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (-(p : ℂ)) * F) * mul_inv_cancel₀ hs -
    ε * (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (p : ℂ) * G * hzz

/-- Half of $`\zeta = 2p z^{(n+2)/2}` in the form used by the coefficient lemmas. -/
private theorem generalizedAiryZeta_half (n : ℕ) (z : ℂ) :
    2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2) / 2 =
      (generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) := by
  push_cast
  ring

/-- $`(\zeta/2)^2 = p^2 z^{n+2}` for $`\zeta = 2p z^{(n+2)/2}` and every {lean}`z`. -/
private theorem generalizedAiryZeta_half_sq (n : ℕ) (z : ℂ) :
    ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ 2 =
      (generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2) := by
  rw [mul_pow, ← cpow_nat_mul]
  congr 1
  rw [← cpow_natCast]
  congr 1
  push_cast
  ring

/-- The sector $`-2p\pi < \operatorname{ph} z \le 2p\pi` in the form used by the coefficient lemmas.
-/
private theorem arg_mul_mem_Ioc_of_generalizedAirySector {n : ℕ} {z : ℂ}
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    arg z * (((n : ℝ) + 2) / 2) ∈ Set.Ioc (-π) π := by
  have hp := generalizedAiryOrder_mul n
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- $`p \cdot (n + 2)/2 = 1/2`. -/
private theorem generalizedAiryOrder_half_mul (n : ℕ) :
    ((n : ℝ) + 2) / 2 * generalizedAiryOrder n = 1 / 2 := by
  linear_combination generalizedAiryOrder_mul n / 2

/-- $`I_\nu(\zeta) = (\zeta/2)^\nu \mathbf{F}(\nu + 1; p^2 z^{n+2})` for $`\zeta = 2p z^{(n+2)/2}`.
-/
private theorem besselI_generalizedAiryZeta (n : ℕ) (ν z : ℂ) :
    besselI ν (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) =
      ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ ν *
        regularizedHGFun 0 {ν + 1} ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) := by
  rw [besselI_def, generalizedAiryZeta_half, generalizedAiryZeta_half_sq]

/-- $`J_\nu(\zeta) = (\zeta/2)^\nu \mathbf{F}(\nu + 1; -p^2 z^{n+2})` for $`\zeta = 2p z^{(n+2)/2}`.
-/
private theorem besselJ_generalizedAiryZeta (n : ℕ) (ν z : ℂ) :
    besselJ ν (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) =
      ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ ν *
        regularizedHGFun 0 {ν + 1} (-((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) := by
  simp only [besselJ_def]
  rw [generalizedAiryZeta_half, generalizedAiryZeta_half_sq]

/-- *DLMF 9.13.4*: $`A_n(z) = p z^{1/2} (I_{-p}(\zeta) - I_p(\zeta))` with
$`\zeta = 2p z^{(n+2)/2}`, for $`z \ne 0` with $`-2p\pi < \operatorname{ph} z \le 2p\pi`. -/
theorem generalizedAiryA_eq_besselI {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryA n z = generalizedAiryOrder n * z ^ (1 / 2 : ℂ) *
      (besselI (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) -
        besselI (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselI_generalizedAiryZeta, besselI_generalizedAiryZeta, generalizedAiryA_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryA_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := -1))

/-- *DLMF 9.13.4*: $`B_n(z) = (pz)^{1/2} (I_{-p}(\zeta) + I_p(\zeta))` with
$`\zeta = 2p z^{(n+2)/2}`, for $`z \ne 0` with $`-2p\pi < \operatorname{ph} z \le 2p\pi`. -/
theorem generalizedAiryB_eq_besselI {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryB n z = ((generalizedAiryOrder n : ℂ) * z) ^ (1 / 2 : ℂ) *
      (besselI (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) +
        besselI (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselI_generalizedAiryZeta, besselI_generalizedAiryZeta, generalizedAiryB_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryB_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := 1))

/-- *DLMF 9.13.6*: for odd {lean}`n`, $`A_n(-z) = p z^{1/2} (J_{-p}(\zeta) + J_p(\zeta))` with
$`\zeta = 2p z^{(n+2)/2}`, for $`z \ne 0` with $`-2p\pi < \operatorname{ph} z \le 2p\pi`. -/
theorem generalizedAiryA_neg_eq_besselJ {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryA n (-z) = generalizedAiryOrder n * z ^ (1 / 2 : ℂ) *
      (besselJ (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) +
        besselJ (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselJ_generalizedAiryZeta, besselJ_generalizedAiryZeta, generalizedAiryA_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1, (hn.add_even even_two).neg_pow,
    mul_neg]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryA_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := 1))

/-- *DLMF 9.13.7*: for odd {lean}`n`, $`B_n(-z) = (pz)^{1/2} (J_{-p}(\zeta) - J_p(\zeta))` with
$`\zeta = 2p z^{(n+2)/2}`, for $`z \ne 0` with $`-2p\pi < \operatorname{ph} z \le 2p\pi`. -/
theorem generalizedAiryB_neg_eq_besselJ {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryB n (-z) = ((generalizedAiryOrder n : ℂ) * z) ^ (1 / 2 : ℂ) *
      (besselJ (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) -
        besselJ (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselJ_generalizedAiryZeta, besselJ_generalizedAiryZeta, generalizedAiryB_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1, (hn.add_even even_two).neg_pow,
    mul_neg]
  simpa only [neg_one_mul, one_mul, sub_eq_add_neg, mul_neg, neg_mul, neg_neg] using
    (generalizedAiryB_coefficients (generalizedAiryOrder_pos n).le
      (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
      (ε := -1))

/-- For $`x \ge 0`, $`\zeta = 2p x^{(n+2)/2}` is real and the complex $`I_{\nu}(\zeta)` is the real
modified Bessel function. -/
private theorem ofReal_besselI_generalizedAiryZeta (n : ℕ) (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.besselI ν (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2)) : ℂ) =
      besselI ν (2 * (generalizedAiryOrder n : ℂ) * (x : ℂ) ^ (((n : ℂ) + 2) / 2)) := by
  rw [← besselI_ofReal _ (by have := generalizedAiryOrder_pos n; positivity)]
  simp only [ofReal_mul, ofReal_ofNat, ofReal_cpow hx, ofReal_div, ofReal_add,
    ofReal_natCast]

/-- For $`x \ge 0`, the bounds $`-2p\pi < \operatorname{ph} x \le 2p\pi` hold. -/
private theorem arg_ofReal_mem_generalizedAirySector (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    -(2 * generalizedAiryOrder n * π) < arg (x : ℂ) ∧
      arg (x : ℂ) ≤ 2 * generalizedAiryOrder n * π := by
  have := mul_pos (generalizedAiryOrder_pos n) Real.pi_pos
  rw [arg_ofReal_of_nonneg hx]
  constructor <;> linarith

/-- *DLMF 9.13.4* on the positive real axis: $`A_n(x) = p x^{1/2} (I_{-p}(\zeta) - I_p(\zeta))` with
$`\zeta = 2p x^{(n+2)/2}`, for $`x > 0`. -/
theorem generalizedAiryA_ofReal_eq_besselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedAiryA n x = ((generalizedAiryOrder n * √x *
      (Real.besselI (-generalizedAiryOrder n) (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))
        - Real.besselI (generalizedAiryOrder n)
          (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) := by
  push_cast [ofReal_besselI_generalizedAiryZeta _ _ hx.le, ofReal_sqrt_eq_cpow hx.le]
  exact generalizedAiryA_eq_besselI (ofReal_ne_zero.2 hx.ne')
    (arg_ofReal_mem_generalizedAirySector n hx.le).1
    (arg_ofReal_mem_generalizedAirySector n hx.le).2

/-- *DLMF 9.13.4* on the positive real axis: $`B_n(x) = (px)^{1/2} (I_{-p}(\zeta) + I_p(\zeta))`
with $`\zeta = 2p x^{(n+2)/2}`, for $`x > 0`. -/
theorem generalizedAiryB_ofReal_eq_besselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedAiryB n x = ((√(generalizedAiryOrder n * x) *
      (Real.besselI (-generalizedAiryOrder n) (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))
        + Real.besselI (generalizedAiryOrder n)
          (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) := by
  have hpx : 0 ≤ generalizedAiryOrder n * x := (mul_pos (generalizedAiryOrder_pos n) hx).le
  push_cast [ofReal_besselI_generalizedAiryZeta _ _ hx.le, ofReal_sqrt_eq_cpow hpx]
  exact generalizedAiryB_eq_besselI (ofReal_ne_zero.2 hx.ne')
    (arg_ofReal_mem_generalizedAirySector n hx.le).1
    (arg_ofReal_mem_generalizedAirySector n hx.le).2

end TauCeti
