/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HasPrimitives.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Complex.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fresnel integrals

This file defines the Fresnel integrals as entire functions, with the integral from $`0` to $`z`
taken along the straight segment (DLMF §7.2):

* $`\operatorname{fresnelC}(z) = \int_0^1 z \cos(\pi (sz)^2/2)\, ds` and
  $`\operatorname{fresnelS}(z) = \int_0^1 z \sin(\pi (sz)^2/2)\, ds` (DLMF 7.2.7–7.2.8);
* {forward}`TauCeti.fresnelTail`, $`\mathcal{F}(z) = (1 + i)/2 - (C(z) + i S(z))` ($`\mathcal{F}`,
  DLMF 7.5.2) and the auxiliary functions {forward}`TauCeti.fresnelAuxF`,
  {forward}`TauCeti.fresnelAuxG` (DLMF 7.2.10–7.2.11).

## Main results

* {forward}`TauCeti.hasDerivAt_fresnelC`, {forward}`TauCeti.hasDerivAt_fresnelS`,
  {forward}`TauCeti.deriv_fresnelC`, {forward}`TauCeti.deriv_fresnelS`: $`C' = \cos(\pi z^2/2)` and
  $`S' = \sin(\pi z^2/2)`, with value $`0` at $`0`; all the functions above are entire.
* {forward}`TauCeti.fresnelC_conj`, {forward}`TauCeti.fresnelS_conj`: the conjugation symmetries.
* Special values and symmetry identities: $`C` and $`S` are odd, $`\mathcal{F}(0) = (1 + i)/2`,
  $`\mathcal{F}(z) + \mathcal{F}(-z) = 1 + i`, and $`f(0) = g(0) = \tfrac{1}{2}`.

The reflection formulas DLMF 7.4.6–7.4.8, the conjugation and reality identities, and the
Fresnel interrelations DLMF 7.5.3–7.5.6 are also proved here. The squared-modulus identities
7.5.11–7.5.12 hold for every real argument. Relations with the error and Faddeeva functions
are in {module -checked}`TauCeti.Analysis.SpecialFunctions.Erf.Fresnel.Relations`.

* {forward}`TauCeti.sq_norm_fresnelTail_ofReal`,
  {forward}`TauCeti.sq_norm_fresnelTail_ofReal_eq_fresnelAux_neg`: the squared modulus of
  $`\mathcal{F}` on the real axis.

## Implementation notes

A segment integral $`z \int_0^1 f(sz)\, ds` of an entire function $`f` is a primitive of $`f`
({name}`Differentiable.hasDerivAt_integral_mul_comp_mul`). This gives the derivatives without
differentiating under the integral sign. Oddness and the conjugation symmetry come from
{name}`TauCeti.intervalIntegral.integral_mul_comp_mul_neg` and
{name}`TauCeti.intervalIntegral.integral_mul_comp_mul_conj`.

The definitions and proofs are adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), files
[DLMF/ErrorFunctions/Basic/Functions.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/ErrorFunctions/Basic/Functions.lean)
and
[DLMF/ErrorFunctions/Relations.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/ErrorFunctions/Relations.lean).

## References

* \[DLMF\] _NIST Digital Library of Mathematical Functions_, §7.2, {url}`https://dlmf.nist.gov/7.2`,
  §7.4, {url}`https://dlmf.nist.gov/7.4`, and §7.5, {url}`https://dlmf.nist.gov/7.5`.
-/

public section

noncomputable section

open Complex Set MeasureTheory

open scoped Real ComplexConjugate

namespace TauCeti

/-- The Fresnel integral $`C(z) = \int_0^1 z \cos(\pi (sz)^2/2)\, ds`, the integral
$`\int_0^z \cos(\pi t^2/2)\, dt` along the segment (DLMF 7.2.7). -/
def fresnelC (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, z * Complex.cos (π * ((s : ℂ) * z) ^ 2 / 2)

/-- The Fresnel integral $`S(z) = \int_0^1 z \sin(\pi (sz)^2/2)\, ds`, the integral
$`\int_0^z \sin(\pi t^2/2)\, dt` along the segment (DLMF 7.2.8). -/
def fresnelS (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, z * Complex.sin (π * ((s : ℂ) * z) ^ 2 / 2)

/-- $`\mathcal{F}(z) = (1 + i)/2 - (C(z) + i S(z))` (DLMF 7.5.2). -/
def fresnelTail (z : ℂ) : ℂ :=
  (1 + I) / 2 - (fresnelC z + I * fresnelS z)

/-- The auxiliary function
$`f(z) = (\tfrac{1}{2} - S(z)) \cos(\pi z^2/2) - (\tfrac{1}{2} - C(z)) \sin(\pi z^2/2)` (DLMF
7.2.10). -/
def fresnelAuxF (z : ℂ) : ℂ :=
  (1 / 2 - fresnelS z) * Complex.cos (π * z ^ 2 / 2) -
    (1 / 2 - fresnelC z) * Complex.sin (π * z ^ 2 / 2)

/-- The auxiliary function
$`g(z) = (\tfrac{1}{2} - C(z)) \cos(\pi z^2/2) + (\tfrac{1}{2} - S(z)) \sin(\pi z^2/2)` (DLMF
7.2.11). -/
def fresnelAuxG (z : ℂ) : ℂ :=
  (1 / 2 - fresnelC z) * Complex.cos (π * z ^ 2 / 2) +
    (1 / 2 - fresnelS z) * Complex.sin (π * z ^ 2 / 2)

theorem fresnelC_def (z : ℂ) :
    fresnelC z = ∫ s in (0 : ℝ)..1, z * Complex.cos (π * ((s : ℂ) * z) ^ 2 / 2) := (rfl)

theorem fresnelS_def (z : ℂ) :
    fresnelS z = ∫ s in (0 : ℝ)..1, z * Complex.sin (π * ((s : ℂ) * z) ^ 2 / 2) := (rfl)

theorem fresnelTail_def (z : ℂ) : fresnelTail z = (1 + I) / 2 - (fresnelC z + I * fresnelS z) :=
  (rfl)

theorem fresnelAuxF_def (z : ℂ) :
    fresnelAuxF z = (1 / 2 - fresnelS z) * Complex.cos (π * z ^ 2 / 2) -
      (1 / 2 - fresnelC z) * Complex.sin (π * z ^ 2 / 2) := (rfl)

theorem fresnelAuxG_def (z : ℂ) :
    fresnelAuxG z = (1 / 2 - fresnelC z) * Complex.cos (π * z ^ 2 / 2) +
      (1 / 2 - fresnelS z) * Complex.sin (π * z ^ 2 / 2) := (rfl)

/-- $`C'(z) = \cos(\pi z^2/2)`. -/
theorem hasDerivAt_fresnelC (z : ℂ) :
    HasDerivAt fresnelC (Complex.cos (π * z ^ 2 / 2)) z :=
  Differentiable.hasDerivAt_integral_mul_comp_mul (f := fun u : ℂ => Complex.cos (π * u ^ 2 / 2))
    (by fun_prop) z

/-- $`S'(z) = \sin(\pi z^2/2)`. -/
theorem hasDerivAt_fresnelS (z : ℂ) :
    HasDerivAt fresnelS (Complex.sin (π * z ^ 2 / 2)) z :=
  Differentiable.hasDerivAt_integral_mul_comp_mul (f := fun u : ℂ => Complex.sin (π * u ^ 2 / 2))
    (by fun_prop) z

/-- $`C` is entire. -/
@[fun_prop]
theorem differentiable_fresnelC : Differentiable ℂ fresnelC :=
  fun z => (hasDerivAt_fresnelC z).differentiableAt

/-- $`S` is entire. -/
@[fun_prop]
theorem differentiable_fresnelS : Differentiable ℂ fresnelS :=
  fun z => (hasDerivAt_fresnelS z).differentiableAt

/-- $`C' = \cos(\pi z^2/2)`, as a function. -/
@[simp]
theorem deriv_fresnelC : deriv fresnelC = fun z => Complex.cos (π * z ^ 2 / 2) :=
  funext fun z => (hasDerivAt_fresnelC z).deriv

/-- $`S' = \sin(\pi z^2/2)`, as a function. -/
@[simp]
theorem deriv_fresnelS : deriv fresnelS = fun z => Complex.sin (π * z ^ 2 / 2) :=
  funext fun z => (hasDerivAt_fresnelS z).deriv

/-- $`\mathcal{F}` is entire. -/
@[fun_prop]
theorem differentiable_fresnelTail : Differentiable ℂ fresnelTail := by
  rw [funext fresnelTail_def]
  fun_prop

/-- The auxiliary function $`f` is entire. -/
@[fun_prop]
theorem differentiable_fresnelAuxF : Differentiable ℂ fresnelAuxF := by
  rw [funext fresnelAuxF_def]
  fun_prop

/-- The auxiliary function $`g` is entire. -/
@[fun_prop]
theorem differentiable_fresnelAuxG : Differentiable ℂ fresnelAuxG := by
  rw [funext fresnelAuxG_def]
  fun_prop

@[simp]
theorem fresnelC_zero : fresnelC 0 = 0 := by simp [fresnelC_def]

@[simp]
theorem fresnelS_zero : fresnelS 0 = 0 := by simp [fresnelS_def]

/-- $`C` is odd. -/
@[simp]
theorem fresnelC_neg (z : ℂ) : fresnelC (-z) = -fresnelC z := by
  rw [fresnelC_def, fresnelC_def, TauCeti.intervalIntegral.integral_mul_comp_mul_neg
    (f := fun u : ℂ => Complex.cos (π * u ^ 2 / 2)) (by simp)]

/-- $`S` is odd. -/
@[simp]
theorem fresnelS_neg (z : ℂ) : fresnelS (-z) = -fresnelS z := by
  rw [fresnelS_def, fresnelS_def, TauCeti.intervalIntegral.integral_mul_comp_mul_neg
    (f := fun u : ℂ => Complex.sin (π * u ^ 2 / 2)) (by simp)]

/-- $`C(\operatorname{conj}(z)) = \operatorname{conj}(C(z))`. -/
theorem fresnelC_conj (z : ℂ) : fresnelC (conj z) = conj (fresnelC z) := by
  rw [fresnelC_def, fresnelC_def, TauCeti.intervalIntegral.integral_mul_comp_mul_conj
    (f := fun u : ℂ => Complex.cos (π * u ^ 2 / 2)) (fun u => by simp [← cos_conj, map_ofNat])]

/-- $`S(\operatorname{conj}(z)) = \operatorname{conj}(S(z))`. -/
theorem fresnelS_conj (z : ℂ) : fresnelS (conj z) = conj (fresnelS z) := by
  rw [fresnelS_def, fresnelS_def, TauCeti.intervalIntegral.integral_mul_comp_mul_conj
    (f := fun u : ℂ => Complex.sin (π * u ^ 2 / 2)) (fun u => by simp [← sin_conj, map_ofNat])]

/-- $`\mathcal{F}(0) = (1 + i)/2`. -/
@[simp]
theorem fresnelTail_zero : fresnelTail 0 = (1 + I) / 2 := by simp [fresnelTail_def]

/-- $`\mathcal{F}(z) + \mathcal{F}(-z) = 1 + i`. -/
theorem fresnelTail_add_fresnelTail_neg (z : ℂ) : fresnelTail z + fresnelTail (-z) = 1 + I := by
  rw [fresnelTail_def, fresnelTail_def, fresnelC_neg, fresnelS_neg]
  ring

/-- $`f(0) = \tfrac{1}{2}`. -/
@[simp]
theorem fresnelAuxF_zero : fresnelAuxF 0 = 1 / 2 := by simp [fresnelAuxF_def]

/-- $`g(0) = \tfrac{1}{2}`. -/
@[simp]
theorem fresnelAuxG_zero : fresnelAuxG 0 = 1 / 2 := by simp [fresnelAuxG_def]

/-- The Fresnel phase changes sign under multiplication by $`i`: $`\pi (iz)^2/2 = -\pi z^2/2`. -/
private theorem pi_mul_I_mul_sq_div_two (z : ℂ) : π * (I * z) ^ 2 / 2 = -(π * z ^ 2 / 2) := by
  linear_combination π * z ^ 2 / 2 * I_sq

/-- $`C(iz) = i\, C(z)` (DLMF 7.4.6). -/
@[simp]
theorem fresnelC_I_mul (z : ℂ) : fresnelC (I * z) = I * fresnelC z := by
  have h (s : ℝ) : I * z * Complex.cos (π * ((s : ℂ) * (I * z)) ^ 2 / 2) =
      I * (z * Complex.cos (π * ((s : ℂ) * z) ^ 2 / 2)) := by
    rw [mul_left_comm (s : ℂ) I z, pi_mul_I_mul_sq_div_two, Complex.cos_neg, mul_assoc]
  rw [fresnelC_def, fresnelC_def, funext h, intervalIntegral.integral_const_mul]

/-- $`S(iz) = -i S(z)` (DLMF 7.4.6). -/
@[simp]
theorem fresnelS_I_mul (z : ℂ) : fresnelS (I * z) = -I * fresnelS z := by
  have h (s : ℝ) : I * z * Complex.sin (π * ((s : ℂ) * (I * z)) ^ 2 / 2) =
      -I * (z * Complex.sin (π * ((s : ℂ) * z) ^ 2 / 2)) := by
    rw [mul_left_comm (s : ℂ) I z, pi_mul_I_mul_sq_div_two, Complex.sin_neg]
    ring
  rw [fresnelS_def, fresnelS_def, funext h, intervalIntegral.integral_const_mul]

/-- The Euler expansion of the common quadratic phase. -/
private theorem exp_neg_fresnel_phase (z : ℂ) :
    cexp (-(π * I * z ^ 2 / 2)) =
      Complex.cos (π * z ^ 2 / 2) - I * Complex.sin (π * z ^ 2 / 2) := by
  have harg : -((π : ℂ) * I * z ^ 2 / 2) = -(π * z ^ 2 / 2) * I := by ring
  rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- $`e^{\pi i/4 - \pi i z^2/2}/\sqrt{2} = ((1 + i)/2)(\cos(\pi z^2/2) - i \sin(\pi z^2/2))`. -/
private theorem exp_quarter_sub_div_sqrt_two (z : ℂ) :
    cexp (π * I / 4 - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) =
      (1 + I) / 2 * (Complex.cos (π * z ^ 2 / 2) - I * Complex.sin (π * z ^ 2 / 2)) := by
  rw [sub_eq_add_neg, Complex.exp_add, mul_div_right_comm,
    Complex.exp_pi_mul_I_div_four_div_sqrt_two, exp_neg_fresnel_phase]

/-- $`e^{-\pi i/4 - \pi i z^2/2}/\sqrt{2} = ((1 - i)/2)(\cos(\pi z^2/2) - i \sin(\pi z^2/2))`. -/
private theorem exp_neg_quarter_sub_div_sqrt_two (z : ℂ) :
    cexp (-(π * I / 4) - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) =
      (1 - I) / 2 * (Complex.cos (π * z ^ 2 / 2) - I * Complex.sin (π * z ^ 2 / 2)) := by
  rw [sub_eq_add_neg, Complex.exp_add, mul_div_right_comm,
    Complex.exp_neg_pi_mul_I_div_four_div_sqrt_two, exp_neg_fresnel_phase]

/-- $`f(iz) = e^{\pi i/4 - \pi i z^2/2}/\sqrt{2} - i f(z)` (DLMF 7.4.7). -/
@[simp]
theorem fresnelAuxF_I_mul (z : ℂ) :
    fresnelAuxF (I * z) =
      cexp (π * I / 4 - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) - I * fresnelAuxF z := by
  have h := exp_quarter_sub_div_sqrt_two z
  rw [fresnelAuxF_def, fresnelAuxF_def, fresnelC_I_mul, fresnelS_I_mul,
    pi_mul_I_mul_sq_div_two, Complex.cos_neg, Complex.sin_neg, h]
  linear_combination Complex.sin (π * z ^ 2 / 2) / 2 * I_sq

/-- $`g(iz) = e^{-\pi i/4 - \pi i z^2/2}/\sqrt{2} + i g(z)` (DLMF 7.4.7). -/
@[simp]
theorem fresnelAuxG_I_mul (z : ℂ) :
    fresnelAuxG (I * z) =
      cexp (-(π * I / 4) - π * I * z ^ 2 / 2) / (Real.sqrt 2 : ℂ) + I * fresnelAuxG z := by
  have h := exp_neg_quarter_sub_div_sqrt_two z
  rw [fresnelAuxG_def, fresnelAuxG_def, fresnelC_I_mul, fresnelS_I_mul,
    pi_mul_I_mul_sq_div_two, Complex.cos_neg, Complex.sin_neg, h]
  linear_combination -Complex.sin (π * z ^ 2 / 2) / 2 * I_sq

/-- $`f(-z) = \sqrt{2} \cos(\pi/4 + \pi z^2/2) - f(z)` (DLMF 7.4.8). -/
@[simp]
theorem fresnelAuxF_neg (z : ℂ) :
    fresnelAuxF (-z) =
      (Real.sqrt 2 : ℂ) * Complex.cos (π / 4 + π * z ^ 2 / 2) - fresnelAuxF z := by
  rw [fresnelAuxF_def, fresnelAuxF_def, fresnelC_neg, fresnelS_neg, neg_sq, Complex.cos_add,
    Complex.cos_pi_div_four, Complex.sin_pi_div_four]
  linear_combination
    -(Complex.cos (π * z ^ 2 / 2) - Complex.sin (π * z ^ 2 / 2)) / 2 * sq_ofReal_sqrt_two

/-- $`g(-z) = \sqrt{2} \sin(\pi/4 + \pi z^2/2) - g(z)` (DLMF 7.4.8). -/
@[simp]
theorem fresnelAuxG_neg (z : ℂ) :
    fresnelAuxG (-z) =
      (Real.sqrt 2 : ℂ) * Complex.sin (π / 4 + π * z ^ 2 / 2) - fresnelAuxG z := by
  rw [fresnelAuxG_def, fresnelAuxG_def, fresnelC_neg, fresnelS_neg, neg_sq, Complex.sin_add,
    Complex.cos_pi_div_four, Complex.sin_pi_div_four]
  linear_combination
    -(Complex.cos (π * z ^ 2 / 2) + Complex.sin (π * z ^ 2 / 2)) / 2 * sq_ofReal_sqrt_two

/-- $`f(\operatorname{conj}(z)) = \operatorname{conj}(f(z))`. -/
theorem fresnelAuxF_conj (z : ℂ) : fresnelAuxF (conj z) = conj (fresnelAuxF z) := by
  simp [fresnelAuxF_def, fresnelC_conj, fresnelS_conj, ← cos_conj, ← sin_conj, map_ofNat]

/-- $`g(\operatorname{conj}(z)) = \operatorname{conj}(g(z))`. -/
theorem fresnelAuxG_conj (z : ℂ) : fresnelAuxG (conj z) = conj (fresnelAuxG z) := by
  simp [fresnelAuxG_def, fresnelC_conj, fresnelS_conj, ← cos_conj, ← sin_conj, map_ofNat]

/-- $`C` is real on the real axis. -/
@[simp]
theorem fresnelC_ofReal_im (x : ℝ) : (fresnelC x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelC_conj, conj_ofReal])

/-- $`S` is real on the real axis. -/
@[simp]
theorem fresnelS_ofReal_im (x : ℝ) : (fresnelS x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelS_conj, conj_ofReal])

/-- $`f` is real on the real axis. -/
@[simp]
theorem fresnelAuxF_ofReal_im (x : ℝ) : (fresnelAuxF x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelAuxF_conj, conj_ofReal])

/-- $`g` is real on the real axis. -/
@[simp]
theorem fresnelAuxG_ofReal_im (x : ℝ) : (fresnelAuxG x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← fresnelAuxG_conj, conj_ofReal])

/-- $`C(z) = \tfrac{1}{2} + f(z) \sin(\pi z^2/2) - g(z) \cos(\pi z^2/2)` (DLMF 7.5.3). -/
theorem fresnelC_eq_fresnelAux (z : ℂ) :
    fresnelC z = 1 / 2 + fresnelAuxF z * Complex.sin (π * z ^ 2 / 2) -
      fresnelAuxG z * Complex.cos (π * z ^ 2 / 2) := by
  rw [fresnelAuxF_def, fresnelAuxG_def]
  linear_combination -(fresnelC z - 1 / 2) * Complex.sin_sq_add_cos_sq (π * z ^ 2 / 2)

/-- $`S(z) = \tfrac{1}{2} - f(z) \cos(\pi z^2/2) - g(z) \sin(\pi z^2/2)` (DLMF 7.5.4). -/
theorem fresnelS_eq_fresnelAux (z : ℂ) :
    fresnelS z = 1 / 2 - fresnelAuxF z * Complex.cos (π * z ^ 2 / 2) -
      fresnelAuxG z * Complex.sin (π * z ^ 2 / 2) := by
  rw [fresnelAuxF_def, fresnelAuxG_def]
  linear_combination -(fresnelS z - 1 / 2) * Complex.sin_sq_add_cos_sq (π * z ^ 2 / 2)

/-- $`e^{-\pi i z^2/2} \mathcal{F}(z) = g(z) + i f(z)` (DLMF 7.5.5). -/
theorem exp_mul_fresnelTail (z : ℂ) :
    cexp (-(π * I * z ^ 2 / 2)) * fresnelTail z = fresnelAuxG z + I * fresnelAuxF z := by
  rw [fresnelTail_def, exp_neg_fresnel_phase, fresnelAuxF_def, fresnelAuxG_def]
  linear_combination -(1 / 2 - fresnelS z) * Complex.sin (π * z ^ 2 / 2) * I_sq

/-- $`e^{\pi i z^2/2} (g(z) + i f(z)) = (1 + i)/2 - (C(z) + i S(z))` (DLMF 7.5.6, upper signs). -/
theorem exp_mul_fresnelAuxG_add_I_mul_fresnelAuxF (z : ℂ) :
    cexp (π * I * z ^ 2 / 2) * (fresnelAuxG z + I * fresnelAuxF z) =
      (1 + I) / 2 - (fresnelC z + I * fresnelS z) := by
  rw [← exp_mul_fresnelTail, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, one_mul, fresnelTail_def]

/-- $`e^{-\pi i z^2/2} (g(z) - i f(z)) = (1 - i)/2 - (C(z) - i S(z))` (DLMF 7.5.6, lower signs). -/
theorem exp_mul_fresnelAuxG_sub_I_mul_fresnelAuxF (z : ℂ) :
    cexp (-(π * I * z ^ 2 / 2)) * (fresnelAuxG z - I * fresnelAuxF z) =
      (1 - I) / 2 - (fresnelC z - I * fresnelS z) := by
  have h := congrArg conj (exp_mul_fresnelAuxG_add_I_mul_fresnelAuxF (conj z))
  simpa [← Complex.exp_conj, ← fresnelAuxF_conj, ← fresnelAuxG_conj,
    ← fresnelC_conj, ← fresnelS_conj, map_ofNat, neg_div, sub_eq_add_neg] using h

/-! ### The modulus of $`\mathcal{F}` on the real axis -/

/-- $`|\mathcal{F}(x)|^2 = f(x)^2 + g(x)^2` for real {lean}`x` (DLMF 7.5.11). -/
theorem sq_norm_fresnelTail_ofReal (x : ℝ) :
    ‖fresnelTail x‖ ^ 2 = (fresnelAuxF x).re ^ 2 + (fresnelAuxG x).re ^ 2 := by
  have h := congrArg (‖·‖) (exp_mul_fresnelTail x)
  have harg : -((π : ℂ) * I * (x : ℂ) ^ 2 / 2) = ((-(π * x ^ 2 / 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [norm_mul, harg, norm_exp_ofReal_mul_I, one_mul] at h
  rw [h, Complex.sq_norm, normSq_apply]
  simp only [add_re, mul_re, I_re, I_im, zero_mul, one_mul, sub_zero,
    add_im, mul_im, zero_add, fresnelAuxF_ofReal_im, fresnelAuxG_ofReal_im]
  ring

/-- $`|\mathcal{F}(x)|^2 = 2 + f(-x)^2 + g(-x)^2 - 2\sqrt{2} \cos(\pi/4 + \pi x^2/2) f(-x)`
$`{} - 2\sqrt{2} \cos(\pi/4 - \pi x^2/2) g(-x)` for real {lean}`x` (DLMF 7.5.12). -/
theorem sq_norm_fresnelTail_ofReal_eq_fresnelAux_neg (x : ℝ) :
    ‖fresnelTail x‖ ^ 2 = 2 + (fresnelAuxF (-x)).re ^ 2 + (fresnelAuxG (-x)).re ^ 2 -
      2 * Real.sqrt 2 * Real.cos (π / 4 + π * x ^ 2 / 2) * (fresnelAuxF (-x)).re -
      2 * Real.sqrt 2 * Real.cos (π / 4 - π * x ^ 2 / 2) * (fresnelAuxG (-x)).re := by
  have hF : (fresnelAuxF x).re =
      Real.sqrt 2 * Real.cos (π / 4 + π * x ^ 2 / 2) - (fresnelAuxF (-x)).re := by
    have h := congrArg re (fresnelAuxF_neg x)
    have hcos : Complex.cos (π / 4 + π * (x : ℂ) ^ 2 / 2) =
        (Real.cos (π / 4 + π * x ^ 2 / 2) : ℂ) := by
      simp only [ofReal_cos, ofReal_add, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
    rw [hcos, ← ofReal_mul, sub_re, ofReal_re] at h
    linarith
  have hG : (fresnelAuxG x).re =
      Real.sqrt 2 * Real.sin (π / 4 + π * x ^ 2 / 2) - (fresnelAuxG (-x)).re := by
    have h := congrArg re (fresnelAuxG_neg x)
    have hsin : Complex.sin (π / 4 + π * (x : ℂ) ^ 2 / 2) =
        (Real.sin (π / 4 + π * x ^ 2 / 2) : ℂ) := by
      simp only [ofReal_sin, ofReal_add, ofReal_div, ofReal_mul, ofReal_pow, ofReal_ofNat]
    rw [hsin, ← ofReal_mul, sub_re, ofReal_re] at h
    linarith
  have hs : Real.sin (π / 4 + π * x ^ 2 / 2) = Real.cos (π / 4 - π * x ^ 2 / 2) := by
    rw [Real.sin_add, Real.cos_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have ht := Real.sin_sq_add_cos_sq (π / 4 + π * x ^ 2 / 2)
  have htwo : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [sq_norm_fresnelTail_ofReal, hF, hG, ← hs]
  linear_combination 2 * ht + (Real.sin (π / 4 + π * x ^ 2 / 2) ^ 2 +
    Real.cos (π / 4 + π * x ^ 2 / 2) ^ 2) * htwo

end TauCeti
