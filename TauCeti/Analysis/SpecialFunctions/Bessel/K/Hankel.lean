/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.Bessel.K.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import scripts.DocRoles

set_option doc.verso true

/-!
# $`K_{\nu}` through the Hankel functions

The modified Bessel function of the second kind is a Hankel function of the rotated argument
(DLMF 10.27.8):

$`K_{\nu}(z) = \tfrac{1}{2}\pi i e^{\nu\pi i/2} H^{(1)}_{\nu}(iz)` for $`-\pi < \arg z \le \pi/2`,
$`K_{\nu}(z) = -\tfrac{1}{2}\pi i e^{-\nu\pi i/2} H^{(2)}_{\nu}(-iz)` for
$`-\pi/2 < \arg z \le \pi`,

with $`z \ne 0`. Off the integers both follow from
$`K_{\nu} = \tfrac{1}{2}\pi (I_{-\nu} - I_{\nu})/\sin \nu\pi`, the definition of $`Y_{\nu}` and the
rotation $`I_{\nu}(z) = e^{\mp\nu\pi i/2} J_{\nu}(\pm iz)` (DLMF 10.27.6,
{name}`Complex.besselI_eq_exp_mul_besselJ_I_mul` and
{name}`Complex.besselI_eq_exp_mul_besselJ_neg_I_mul`); the algebra reduces to
$`e^{\nu\pi i} = \cos \nu\pi + i \sin \nu\pi`. At the integers both sides are entire functions of
$`\nu` ({name}`Complex.differentiable_besselK_left`, {name}`Complex.differentiable_hankelH1_left`,
{name}`Complex.differentiable_hankelH2_left`) which agree on the dense complement of the integers.

As consequences, for $`z \ne 0` (DLMF 10.27.9–10.27.11):

$`\pi i J_{\nu}(z) = e^{-\nu\pi i/2} K_{\nu}(-iz) - e^{\nu\pi i/2} K_{\nu}(iz)`,
$`-\pi Y_{\nu}(z) = e^{-\nu\pi i/2} K_{\nu}(-iz) + e^{\nu\pi i/2} K_{\nu}(iz)`,

for $`-\pi/2 < \arg z \le \pi/2`, and

$`Y_{\nu}(\pm iz) = e^{\pm(\nu+1)\pi i/2} I_{\nu}(z) - (2/\pi) e^{\mp\nu\pi i/2} K_{\nu}(z)`

for $`\arg z \le \pi/2` (upper signs) and $`-\pi/2 < \arg z` (lower signs). In each case the ranges
are those for which $`\pm iz` has principal argument $`\arg z \pm \pi/2`.

## Main results

* {forward}`Complex.besselK_eq_hankelH1`, {forward}`Complex.besselK_eq_hankelH2`: DLMF 10.27.8;
* {forward}`Complex.hankelH1_eq_besselK`, {forward}`Complex.hankelH2_eq_besselK`: the same solved
  for the Hankel functions;
* {forward}`Complex.pi_mul_I_mul_besselJ_eq_besselK`,
  {forward}`Complex.neg_pi_mul_besselY_eq_besselK`: DLMF 10.27.9 and 10.27.10;
* {forward}`Complex.besselY_I_mul`, {forward}`Complex.besselY_neg_I_mul`: DLMF 10.27.11.

## References

* _NIST Digital Library of Mathematical Functions_, 10.27, {url}`https://dlmf.nist.gov/10.27`.
* G. N. Watson, _A Treatise on the Theory of Bessel Functions_, 2nd ed., Cambridge University
  Press, 1944, §3.7, (8).
-/

public section

open scoped Real

namespace Complex

/-- DLMF 10.27.8 with $`H^{(1)}`: $`K_{\nu}(z) = \tfrac{1}{2}\pi i e^{\nu\pi i/2} H^{(1)}_{\nu}(iz)`
for $`z \ne 0` with {lean}`arg z ≤ π/2`, so that $`iz` has principal argument {lean}`arg z + π/2`.
-/
theorem besselK_eq_hankelH1 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    besselK ν z = π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z) := by
  have hIz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have hg := (differentiable_hankelH1_left hIz).continuous
  refine congrFun (eq_of_forall_ne_intCast (f := fun ν => besselK ν z)
    (g := fun ν => π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z))
    (differentiable_besselK_left z).continuous (by fun_prop) (fun μ hμ => ?_)) ν
  have hμ' : μ ∈ integerComplement :=
    mem_integerComplement_iff.2 fun ⟨n, hn⟩ => hμ n hn.symm
  have hs : sin (μ * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hμ'
  have hJ := besselI_eq_exp_mul_besselJ_I_mul μ h
  have hJ' := besselI_eq_exp_mul_besselJ_I_mul (-μ) h
  set E := cexp (μ * π * I / 2)
  set e := cexp (-(μ * π * I / 2))
  have hE : e * E = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hE' : cexp (-(-μ * π * I / 2)) = E := by congr 1; ring
  have hE2 : E * E = cos (μ * π) + sin (μ * π) * I := by
    rw [← exp_add, ← exp_mul_I]; congr 1; ring
  have hE2' : e * e = cos (μ * π) - sin (μ * π) * I := by
    rw [← exp_add, cos_sub_sin_I]; congr 1; ring
  have hD : E * (cos (μ * π) - I * sin (μ * π)) = e := by
    linear_combination (-E) * hE2' + e * hE
  have hsinv : sin (μ * π) * (sin (μ * π))⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [hE'] at hJ'
  rw [besselK_eq_div_sin hμ, hankelH1_def, besselY_eq_div_sin hμ', hJ, hJ', div_eq_mul_inv,
    div_eq_mul_inv _ (sin (μ * π))]
  linear_combination (π / 2 * besselJ μ (I * z) * (sin (μ * π))⁻¹) * hD +
    (-(π / 2) * E * besselJ μ (I * z) * cos (μ * π) * (sin (μ * π))⁻¹ +
      π / 2 * E * besselJ (-μ) (I * z) * (sin (μ * π))⁻¹) * I_sq +
    (π / 2 * besselJ μ (I * z) * I * E) * hsinv

/-- DLMF 10.27.8 with $`H^{(2)}`:
$`K_{\nu}(z) = -\tfrac{1}{2}\pi i e^{-\nu\pi i/2} H^{(2)}_{\nu}(-iz)` for $`z \ne 0` with
$`-\pi/2 < \arg z`, so that $`-iz` has principal argument $`\arg z - \pi/2`. -/
theorem besselK_eq_hankelH2 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) :
    besselK ν z = -(π * I / 2) * cexp (-(ν * π * I / 2)) * hankelH2 ν (-I * z) := by
  have hIz : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz
  have hg := (differentiable_hankelH2_left hIz).continuous
  refine congrFun (eq_of_forall_ne_intCast (f := fun ν => besselK ν z)
    (g := fun ν => -(π * I / 2) * cexp (-(ν * π * I / 2)) * hankelH2 ν (-I * z))
    (differentiable_besselK_left z).continuous (by fun_prop) (fun μ hμ => ?_)) ν
  have hμ' : μ ∈ integerComplement :=
    mem_integerComplement_iff.2 fun ⟨n, hn⟩ => hμ n hn.symm
  have hs : sin (μ * π) ≠ 0 := by
    rw [mul_comm]
    exact sin_pi_mul_ne_zero hμ'
  have hJ := besselI_eq_exp_mul_besselJ_neg_I_mul μ h
  have hJ' := besselI_eq_exp_mul_besselJ_neg_I_mul (-μ) h
  set E := cexp (μ * π * I / 2)
  set e := cexp (-(μ * π * I / 2))
  have hE : e * E = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hE' : cexp (-μ * π * I / 2) = e := by congr 1; ring
  have hE2 : E * E = cos (μ * π) + sin (μ * π) * I := by
    rw [← exp_add, ← exp_mul_I]; congr 1; ring
  have hD : e * (cos (μ * π) + I * sin (μ * π)) = E := by
    linear_combination (-e) * hE2 + E * hE
  have hsinv : sin (μ * π) * (sin (μ * π))⁻¹ = 1 := mul_inv_cancel₀ hs
  rw [hE'] at hJ'
  rw [besselK_eq_div_sin hμ, hankelH2_def, besselY_eq_div_sin hμ', hJ, hJ', div_eq_mul_inv,
    div_eq_mul_inv _ (sin (μ * π))]
  linear_combination (π / 2 * besselJ μ (-I * z) * (sin (μ * π))⁻¹) * hD +
    (-(π / 2) * e * besselJ μ (-I * z) * cos (μ * π) * (sin (μ * π))⁻¹ +
      π / 2 * e * besselJ (-μ) (-I * z) * (sin (μ * π))⁻¹) * I_sq -
    (π / 2 * besselJ μ (-I * z) * I * e) * hsinv

/-- DLMF 10.27.11 with the upper signs:
$`Y_{\nu}(iz) = e^{(\nu+1)\pi i/2} I_{\nu}(z) - (2/\pi) e^{-\nu\pi i/2} K_{\nu}(z)` for $`z \ne 0`
with {lean}`arg z ≤ π/2`. -/
theorem besselY_I_mul (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    besselY ν (I * z) = cexp ((ν + 1) * π * I / 2) * besselI ν z -
      2 / π * cexp (-(ν * π * I / 2)) * besselK ν z := by
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hπ : (2 / π : ℂ) * π = 2 := div_mul_cancel₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [besselK_eq_hankelH1 ν hz h, hankelH1_def, besselI_eq_exp_mul_besselJ_I_mul ν h,
    show (ν + 1) * π * I / 2 = π / 2 * I + ν * π * I / 2 by ring, exp_add,
    exp_pi_div_two_mul_I]
  linear_combination (I / 2 * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) *
      (besselJ ν (I * z) + I * besselY ν (I * z))) * hπ +
    (besselY ν (I * z) * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2)) * I_sq -
    besselY ν (I * z) * hE

/-- DLMF 10.27.11 with the lower signs:
$`Y_{\nu}(-iz) = e^{-(\nu+1)\pi i/2} I_{\nu}(z) - (2/\pi) e^{\nu\pi i/2} K_{\nu}(z)` for $`z \ne 0`
with $`-\pi/2 < \arg z`. -/
theorem besselY_neg_I_mul (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) :
    besselY ν (-I * z) = cexp (-((ν + 1) * π * I / 2)) * besselI ν z -
      2 / π * cexp (ν * π * I / 2) * besselK ν z := by
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hπ : (2 / π : ℂ) * π = 2 := div_mul_cancel₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  have h1 : cexp (-((ν + 1) * π * I / 2)) = -I * cexp (-(ν * π * I / 2)) := by
    rw [show -((ν + 1) * π * I / 2) = -(π / 2 * I) + -(ν * π * I / 2) by ring, exp_add, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
  rw [besselK_eq_hankelH2 ν hz h, hankelH2_def, besselI_eq_exp_mul_besselJ_neg_I_mul ν h, h1]
  linear_combination (-(I / 2) * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) *
      (besselJ ν (-I * z) - I * besselY ν (-I * z))) * hπ +
    (besselY ν (-I * z) * cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2)) * I_sq -
    besselY ν (-I * z) * hE

/-- DLMF 10.27.8 solved for $`H^{(1)}`:
$`H^{(1)}_{\nu}(z) = (2/(\pi i)) e^{-\nu\pi i/2} K_{\nu}(-iz)` for $`z \ne 0` with
$`-\pi/2 < \arg z`, so that $`-iz` has principal argument $`\arg z - \pi/2`. -/
theorem hankelH1_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) :
    hankelH1 ν z = 2 / (π * I) * cexp (-(ν * π * I / 2)) * besselK ν (-I * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : I * (-I * z) = z := by rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [besselK_eq_hankelH1 ν (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz)
    (by rw [arg_neg_I_mul hz h]; linarith [arg_le_pi z]), hI, exp_neg]
  field_simp

/-- DLMF 10.27.8 solved for $`H^{(2)}`:
$`H^{(2)}_{\nu}(z) = -(2/(\pi i)) e^{\nu\pi i/2} K_{\nu}(iz)` for $`z \ne 0` with
{lean}`arg z ≤ π/2`, so that $`iz` has principal argument {lean}`arg z + π/2`. -/
theorem hankelH2_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    hankelH2 ν z = -(2 / (π * I)) * cexp (ν * π * I / 2) * besselK ν (I * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : -I * (I * z) = z := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [besselK_eq_hankelH2 ν (mul_ne_zero I_ne_zero hz)
    (by rw [arg_I_mul hz h]; linarith [neg_pi_lt_arg z]), hI, exp_neg]
  field_simp

/-- DLMF 10.27.9: $`\pi i J_{\nu}(z) = e^{-\nu\pi i/2} K_{\nu}(-iz) - e^{\nu\pi i/2} K_{\nu}(iz)`
for $`z \ne 0` with $`-\pi/2 < \arg z \le \pi/2`. -/
theorem pi_mul_I_mul_besselJ_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    π * I * besselJ ν z = cexp (-(ν * π * I / 2)) * besselK ν (-I * z) -
      cexp (ν * π * I / 2) * besselK ν (I * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hJ := hankelH1_add_hankelH2 ν z
  rw [hankelH1_eq_besselK ν hz h₁, hankelH2_eq_besselK ν hz h₂] at hJ
  field_simp at hJ ⊢
  linear_combination -hJ

/-- DLMF 10.27.10: $`-\pi Y_{\nu}(z) = e^{-\nu\pi i/2} K_{\nu}(-iz) + e^{\nu\pi i/2} K_{\nu}(iz)`
for $`z \ne 0` with $`-\pi/2 < \arg z \le \pi/2`. -/
theorem neg_pi_mul_besselY_eq_besselK (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z)
    (h₂ : arg z ≤ π / 2) :
    -π * besselY ν z = cexp (-(ν * π * I / 2)) * besselK ν (-I * z) +
      cexp (ν * π * I / 2) * besselK ν (I * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hY := hankelH1_sub_hankelH2 ν z
  rw [hankelH1_eq_besselK ν hz h₁, hankelH2_eq_besselK ν hz h₂] at hY
  field_simp at hY ⊢
  linear_combination -hY - π * besselY ν z * I_sq

end Complex
