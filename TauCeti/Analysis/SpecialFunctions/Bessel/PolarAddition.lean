/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.RepresentationTheory.T3.Bessel
import scripts.DocRoles

set_option doc.verso true

/-!
# The addition theorem in polar form and the multiplication formula for $`J_n`

For real $`r_1, r_2, \varphi_2` write $`r e^{i\varphi} = r_1 + r_2 e^{i\varphi_2}`. For complex $`R`
and integers $`m, n` the Bessel functions of integer order satisfy the *addition theorem in polar
form* (Vilenkin–Klimyk, Vol. 1, §4.1.4 (2))

$`e^{i(n-m)\varphi} J_{n-m}(R r) = \sum_k J_{k-m}(R r_1) J_{n-k}(R r_2) e^{i(n-k)\varphi_2}`.

It is the identity $`D(g_1 g_2) = D(g_1) D(g_2)` of the matrix elements of the motion group of the
plane at the translations $`g_1` by $`r_1` and $`g_2` by $`r_2 e^{i\varphi_2}`, and it is Graf's
addition theorem (DLMF 10.23.7) at integer order,
{name}`Complex.hasSum_besselJ_intCast_mul_besselJ_mul_exp`, with $`R r_2`, $`\varphi_2` replaced by
$`-R r_2`, $`-\varphi_2` and the summation index $`k` by $`k - n`; at $`\varphi_2 = 0` it is
Neumann's addition theorem (DLMF 10.23.2). Its special cases (Vilenkin–Klimyk, §4.1.4 (3)–(6))
include $`\sum_k (-1)^k e^{ik\varphi_2} J_k(R r_1) J_k(R r_2) = J_0(R r)`,
$`\sum_k (-1)^k J_{n-k}(x) J_k(y) = J_n(x - y)` and $`\sum_k J_{n+k}(x) J_k(x) = \delta_{n_0}`.

Reading the addition theorem as a Fourier series in $`\varphi_2` and taking Fourier coefficients
gives the *multiplication formula* (Vilenkin–Klimyk, §4.1.4 (7)): with
$`w = r_1 + r_2 e^{i\varphi_2}`,

$`\int_0^{2\pi} (w / |w|)^n e^{-im\varphi_2} J_n(R |w|) \, d\varphi_2 = 2\pi J_{n-m}(R r_1) J_m(R r_2)`,

and substituting $`r = |w|` on the two half circles gives its *radial form*
(Vilenkin–Klimyk, §4.1.4 (8)–(9), where the printed (8) has an exponential that must be the
cosine): for $`r_1, r_2 > 0`,

$`J_{n-m}(r_1) J_m(r_2) = (2/\pi) \int_{|r_1-r_2|}^{r_1+r_2} \cos(n\varphi - m\varphi_2) r J_n(r) \Delta^{-1/2} \, dr`,

with $`\Delta = 4r_1^2r_2^2 - (r^2 - r_1^2 - r_2^2)^2`,
$`\varphi_2 = \operatorname{arccos}((r^2 - r_1^2 - r_2^2)/(2r_1r_2))` and
$`\varphi = \arg(r_1 + r_2 e^{i\varphi_2})`.

## Main results

* {forward}`Complex.hasSum_besselJ_polar_addition`: the addition theorem in polar form.
* {forward}`Complex.hasSum_neg_one_zpow_mul_exp_mul_besselJ_mul_besselJ`,
  {forward}`Complex.hasSum_neg_one_zpow_mul_besselJ_mul_besselJ_sub`,
  {forward}`Complex.hasSum_besselJ_add_mul_besselJ`: the special cases.
* {forward}`Complex.hasSum_besselJ_sub_mul_besselJ_mul_exp`: the Fourier series in $`\varphi_2`.
* {forward}`Complex.integral_besselJ_circleMean`: the multiplication formula.
* {forward}`Complex.besselJ_mul_besselJ_eq_integral`: its radial form.

The proofs are adapted from the file SFVK/MotionGroups/Addition.lean of B. Braams' lean-SFVK
({url}`https://github.com/bjbraams/lean-SFVK`, Apache-2.0).

## References

* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §4.1.4, pp. 168–170.
* W. Miller, Jr., _Lie Theory and Special Functions_, Academic Press, 1968, (3.32).
* NIST _Digital Library of Mathematical Functions_, §10.23, {url}`https://dlmf.nist.gov/10.23`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real ComplexConjugate

namespace Complex

/-- *Addition theorem in polar form* (Vilenkin–Klimyk Vol. 1 §4.1.4 (2)): if
$`r e^{i\varphi} = r_1 + r_2 e^{i\varphi_2}` with $`r, \varphi, r_1, r_2, \varphi_2` real, then for
complex {lean}`R` and integers $`m, n`,
$`e^{i(n-m)\varphi} J_{n-m}(R r) = \sum_k J_{k-m}(R r_1) J_{n-k}(R r_2) e^{i(n-k)\varphi_2}`. This
is Graf's addition theorem {name}`Complex.hasSum_besselJ_intCast_mul_besselJ_mul_exp` (DLMF 10.23.7)
of order $`n - m` at $`u = R r_1`, $`s = -R r_2`, $`\alpha = -\varphi_2`, $`w = R r`,
$`\chi = \varphi`, with the summation index $`k` replaced by $`k - n`. At $`\varphi_2 = 0` it is
Neumann's addition theorem. -/
theorem hasSum_besselJ_polar_addition (R : ℂ) (m n : ℤ) {r₁ r₂ φ₂ r φ : ℝ}
    (h : (r : ℂ) * exp (φ * I) = r₁ + r₂ * exp (φ₂ * I)) :
    HasSum (fun k : ℤ => besselJ (k - m : ℤ) (R * r₁) * besselJ (n - k : ℤ) (R * r₂) *
        exp ((n - k : ℤ) * φ₂ * I))
      (exp ((n - m : ℤ) * φ * I) * besselJ (n - m : ℤ) (R * r)) := by
  have hc : r * Real.cos φ = r₁ + r₂ * Real.cos φ₂ := by
    simpa [exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_re] using congrArg re h
  have hs : r * Real.sin φ = r₂ * Real.sin φ₂ := by
    simpa [exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_im] using congrArg im h
  have hc' : R * r₁ - -(R * r₂) * cos (-(φ₂ : ℂ)) = R * r * cos (φ : ℂ) := by
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) hc
    push_cast at hcast
    rw [cos_neg]
    linear_combination -R * hcast
  have hs' : -(R * r₂) * sin (-(φ₂ : ℂ)) = R * r * sin (φ : ℂ) := by
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) hs
    push_cast at hcast
    rw [sin_neg]
    linear_combination -R * hcast
  have hsum := (Equiv.subRight n : ℤ ≃ ℤ).hasSum_iff.mpr
    (hasSum_besselJ_intCast_mul_besselJ_mul_exp hc' hs' (n - m))
  convert hsum using 1
  · funext k
    have horder : n - m + (k - n) = k - m := by omega
    have hneg : k - n = -(n - k) := by omega
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [horder, hneg]
    simp only [Int.cast_neg, besselJ_neg_comm, neg_neg]
    congr 2
    push_cast
    ring
  · rw [mul_comm]

/-- Special case of the addition theorem in polar form (Vilenkin–Klimyk Vol. 1 §4.1.4 (3)): if
$`r e^{i\varphi} = r_1 + r_2 e^{i\varphi_2}` with $`r, \varphi, r_1, r_2, \varphi_2` real, then for
complex {lean}`R`, $`\sum_k (-1)^k e^{ik\varphi_2} J_k(R r_1) J_k(R r_2) = J_0(R r)`. -/
theorem hasSum_neg_one_zpow_mul_exp_mul_besselJ_mul_besselJ (R : ℂ) {r₁ r₂ φ₂ r φ : ℝ}
    (h : (r : ℂ) * exp (φ * I) = r₁ + r₂ * exp (φ₂ * I)) :
    HasSum (fun k : ℤ => (-1) ^ k * exp (k * φ₂ * I) * besselJ k (R * r₁) * besselJ k (R * r₂))
      (besselJ 0 (R * r)) := by
  have hsum := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_besselJ_polar_addition R 0 0 h)
  simp only [sub_zero, zero_sub, sub_self, Int.cast_zero, zero_mul, exp_zero, one_mul] at hsum
  refine hsum.congr_fun fun k => ?_
  have hpow : (-1 : ℂ) ^ (-k) = (-1) ^ k := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  simp only [Function.comp_apply, Equiv.neg_apply, neg_neg, Int.cast_neg, besselJ_neg_int, hpow]
  have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow]
  linear_combination (-(-1) ^ k * exp (k * φ₂ * I) * besselJ k (R * r₁) * besselJ k (R * r₂)) *
    hsq

/-- Special case of the addition theorem (Vilenkin–Klimyk Vol. 1 §4.1.4 (5)): for complex {lean}`x`,
{lean}`y` and integer {lean}`n`, $`\sum_k (-1)^k J_{n-k}(x) J_k(y) = J_n(x - y)`. -/
theorem hasSum_neg_one_zpow_mul_besselJ_mul_besselJ_sub (x y : ℂ) (n : ℤ) :
    HasSum (fun k : ℤ => (-1) ^ k * besselJ (n - k : ℤ) x * besselJ k y)
      (besselJ n (x - y)) := by
  rw [sub_eq_add_neg]
  refine (hasSum_besselJ_intCast_add x (-y) n).congr_fun fun k => ?_
  rw [besselJ_int_neg]
  ring

/-- Special case of the addition theorem (Vilenkin–Klimyk Vol. 1 §4.1.4 (6)): for complex {lean}`x`
and integer {lean}`n`, $`\sum_k J_{n+k}(x) J_k(x)` is $`1` for $`n = 0` and $`0` otherwise. -/
theorem hasSum_besselJ_add_mul_besselJ (x : ℂ) (n : ℤ) :
    HasSum (fun k : ℤ => besselJ (n + k : ℤ) x * besselJ k x) (if n = 0 then 1 else 0) := by
  have hsum := (Equiv.neg ℤ).hasSum_iff.mpr (hasSum_neg_one_zpow_mul_besselJ_mul_besselJ_sub x x n)
  simp only [sub_self, besselJ_zero, Int.cast_eq_zero] at hsum
  refine hsum.congr_fun fun k => ?_
  have hpow : (-1 : ℂ) ^ (-k) * (-1) ^ k = 1 := by
    rw [← zpow_add₀ (neg_ne_zero.2 one_ne_zero), neg_add_cancel, zpow_zero]
  simp only [Function.comp_apply, Equiv.neg_apply, sub_neg_eq_add, Int.cast_neg, besselJ_neg_int]
  linear_combination (-(besselJ (n + k : ℤ) x * besselJ k x)) * hpow

/-- For complex {lean}`w`, {lean}`R` and integer {lean}`n`,
$`(w / |w|)^n J_n(R |w|) = e^{i n \arg w} J_n(R |w|)`. At $`w = 0` both sides are $`1` for $`n = 0`
and $`0` otherwise. -/
theorem div_norm_zpow_mul_besselJ (w R : ℂ) (n : ℤ) :
    (w / ‖w‖) ^ n * besselJ n (R * ‖w‖) = exp (n * w.arg * I) * besselJ n (R * ‖w‖) := by
  rcases eq_or_ne w 0 with rfl | hw
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [besselJ_zero, Int.cast_ne_zero.mpr hn]
  · rw [← exp_arg_mul_I hw, ← exp_intCast_mul, mul_assoc]

/-- The addition theorem in polar form as a Fourier series (Vilenkin–Klimyk Vol. 1 §4.1.4 (1)):
for real $`r_1, r_2, t`, complex {lean}`R` and integer {lean}`n`, with $`w = r_1 + r_2 e^{it}`,
$`(w / |w|)^n J_n(R |w|) = \sum_j J_{n-j}(R r_1) J_j(R r_2) e^{ijt}`. At $`w = 0` the left side is
$`J_n(0)` for $`n = 0` and the junk value $`0 = J_n(0)` otherwise. -/
theorem hasSum_besselJ_sub_mul_besselJ_mul_exp (R : ℂ) (n : ℤ) (r₁ r₂ t : ℝ) :
    HasSum (fun j : ℤ => besselJ (n - j : ℤ) (R * r₁) * besselJ j (R * r₂) * exp (j * t * I))
      (((r₁ + r₂ * exp (t * I)) / ‖(r₁ : ℂ) + r₂ * exp (t * I)‖) ^ n *
        besselJ n (R * ‖(r₁ : ℂ) + r₂ * exp (t * I)‖)) := by
  set w : ℂ := r₁ + r₂ * exp (t * I)
  have hw : ((‖w‖ : ℝ) : ℂ) * exp (w.arg * I) = r₁ + r₂ * exp (t * I) :=
    norm_mul_exp_arg_mul_I w
  have hsum := (Equiv.subLeft n).hasSum_iff.mpr (hasSum_besselJ_polar_addition R 0 n hw)
  rw [div_norm_zpow_mul_besselJ]
  convert hsum using 1
  · funext j
    simp only [Function.comp_apply, Equiv.subLeft_apply, sub_zero, sub_sub_cancel]
  · simp

/-- *Multiplication formula* (Vilenkin–Klimyk Vol. 1 §4.1.4 (7)): for real $`r_1, r_2`, complex
{lean}`R` and integers $`m, n`, the mean over the circle $`w = r_1 + r_2 e^{i\varphi_2}` of
$`(w / |w|)^n e^{-im\varphi_2} J_n(R |w|)` is $`J_{n-m}(R r_1) J_m(R r_2)`:
$`\int_0^{2\pi} (w / |w|)^n e^{-im\varphi_2} J_n(R |w|) \, d\varphi_2 = 2\pi J_{n-m}(R r_1) J_m(R r_2)`.
Where $`w = 0` the factor $`(w / |w|)^n` is $`1` for $`n = 0` and the junk value $`0` otherwise; the
formula holds with these values, also for $`r_1 = r_2 = 0`. -/
theorem integral_besselJ_circleMean (R : ℂ) (m n : ℤ) (r₁ r₂ : ℝ) :
    ∫ φ₂ in (0 : ℝ)..2 * π,
        (let w : ℂ := r₁ + r₂ * exp (φ₂ * I)
         (w / ‖w‖) ^ n * exp (-(m * φ₂ * I)) * besselJ n (R * ‖w‖)) =
      2 * π * besselJ (n - m : ℤ) (R * r₁) * besselJ m (R * r₂) := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let c (j : ℤ) : ℂ := besselJ (n - j : ℤ) (R * r₁) * besselJ j (R * r₂)
  let F (t : ℝ) : ℂ := ((r₁ + r₂ * exp (t * I)) / ‖(r₁ : ℂ) + r₂ * exp (t * I)‖) ^ n *
    besselJ n (R * ‖(r₁ : ℂ) + r₂ * exp (t * I)‖)
  -- `F` is `fun w ↦ (w / ‖w‖) ^ n * Jₙ(R ‖w‖)` composed with `circleMap r₁ r₂`, by unfolding
  have hF : Function.Periodic F (2 * π) :=
    (periodic_circleMap r₁ r₂).comp fun w : ℂ => (w / ‖w‖) ^ n * besselJ n (R * ‖w‖)
  have hsum (ψ : AddCircle (2 * π)) :
      HasSum (fun j => AddCircle.fourier j ψ • c j) (hF.lift ψ) := by
    induction ψ using QuotientAddGroup.induction_on with | H t => ?_
    simp only [Function.Periodic.lift_coe, AddCircle.fourier_coe_two_pi, smul_eq_mul]
    exact (hasSum_besselJ_sub_mul_besselJ_mul_exp R n r₁ r₂ t).congr_fun fun j => by ring
  have hcoeff := congrFun (AddCircle.fourierCoeff_eq_of_hasSum hsum) m
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ m 0, zero_add] at hcoeff
  simp only [Function.Periodic.lift_coe, AddCircle.fourier_coe_two_pi, smul_eq_mul] at hcoeff
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hc : besselJ (n - m : ℤ) (R * r₁) * besselJ m (R * r₂) = c m := rfl
  rw [mul_assoc, hc, ← hcoeff, Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_one_div_cancel hpi, one_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [F, neg_mul]
  ring

/-- The circle-mean integrand $`(w / |w|)^n J_n(R |w|)`, $`w = r_1 + r_2 e^{it}`, is continuous in
$`t`, as the sum of its absolutely convergent Fourier series. -/
private theorem continuous_circle_besselJ (R : ℂ) (n : ℤ) (r₁ r₂ : ℝ) :
    Continuous fun t : ℝ => ((r₁ + r₂ * exp (t * I)) / ‖(r₁ : ℂ) + r₂ * exp (t * I)‖) ^ n *
      besselJ n (R * ‖(r₁ : ℂ) + r₂ * exp (t * I)‖) := by
  have hsum := hasSum_besselJ_sub_mul_besselJ_mul_exp R n r₁ r₂
  have hnorm : Summable fun j : ℤ => ‖besselJ (n - j : ℤ) (R * r₁) * besselJ j (R * r₂)‖ :=
    summable_norm_iff.2 (by simpa using (hsum 0).summable)
  simp only [← fun t => (hsum t).tsum_eq]
  refine continuous_tsum (fun j => by fun_prop) hnorm fun j t => ?_
  simp [norm_exp]

/-- The circle-mean integrand $`F(t) = (w / |w|)^n e^{-imt} J_n(R |w|)`, $`w = r_1 + r_2 e^{it}`,
satisfies $`F(t) + F(-t) = 2 \cos(n \arg w - m t) J_n(R |w|)`, since $`w(-t)` is the conjugate of
$`w(t)`. -/
private theorem circleMean_integrand_add_neg (R : ℂ) (m n : ℤ) (r₁ r₂ t : ℝ) :
    ((r₁ + r₂ * exp (t * I)) / ‖(r₁ : ℂ) + r₂ * exp (t * I)‖) ^ n * exp (-(m * t * I)) *
          besselJ n (R * ‖(r₁ : ℂ) + r₂ * exp (t * I)‖) +
        ((r₁ + r₂ * exp ((-t : ℝ) * I)) / ‖(r₁ : ℂ) + r₂ * exp ((-t : ℝ) * I)‖) ^ n *
          exp (-(m * (-t : ℝ) * I)) * besselJ n (R * ‖(r₁ : ℂ) + r₂ * exp ((-t : ℝ) * I)‖) =
      2 * ((Real.cos (n * (r₁ + r₂ * exp (t * I)).arg - m * t) : ℂ) *
        besselJ n (R * ‖(r₁ : ℂ) + r₂ * exp (t * I)‖)) := by
  set w : ℂ := r₁ + r₂ * exp (t * I)
  have hconj : (r₁ : ℂ) + r₂ * exp ((-t : ℝ) * I) = conj w := by
    simp only [w, map_add, map_mul, conj_ofReal, ← exp_conj, conj_I, ofReal_neg, neg_mul,
      mul_neg]
  have hcos (x : ℝ) : (Real.cos x : ℂ) = (exp (x * I) + exp (-(x * I))) / 2 := by
    rw [ofReal_cos, cos, neg_mul]
  have harg : exp (n * (conj w).arg * I) = exp (-(n * w.arg * I)) := by
    rw [arg_conj]
    split_ifs with hπ
    · rw [hπ, mul_assoc, ← mul_neg, exp_intCast_mul, exp_intCast_mul, exp_pi_mul_I,
        exp_neg_pi_mul_I]
    · rw [ofReal_neg]
      ring_nf
  have h₁ := div_norm_zpow_mul_besselJ w R n
  have h₂ : (conj w / ‖w‖) ^ n * besselJ n (R * ‖w‖) =
      exp (-(n * w.arg * I)) * besselJ n (R * ‖w‖) := by
    rw [← harg, ← norm_conj w]
    exact div_norm_zpow_mul_besselJ (conj w) R n
  have e₁ : exp (((n * w.arg - m * t : ℝ) : ℂ) * I) =
      exp (n * w.arg * I) * exp (-(m * t * I)) := by
    rw [← exp_add]
    push_cast
    ring_nf
  have e₂ : exp (-(((n * w.arg - m * t : ℝ) : ℂ) * I)) =
      exp (-(n * w.arg * I)) * exp (-(m * ((-t : ℝ) : ℂ) * I)) := by
    rw [← exp_add]
    push_cast
    ring_nf
  rw [hconj, norm_conj, hcos, e₁, e₂]
  linear_combination exp (-(m * t * I)) * h₁ + exp (-(m * ((-t : ℝ) : ℂ) * I)) * h₂

/-- Folding the circle mean about the real axis: for real $`r_1, r_2`, with
$`w(t) = r_1 + r_2 e^{it}`, the circle mean of $`(w / |w|)^n e^{-imt} J_n(R |w|)` is twice the
integral over $`(0, \pi)` of $`\cos(n \arg w - m t) J_n(R |w|)`. -/
private theorem integral_circleMean_eq_two_mul (R : ℂ) (m n : ℤ) (r₁ r₂ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π,
        (let w : ℂ := r₁ + r₂ * exp (t * I)
         (w / ‖w‖) ^ n * exp (-(m * t * I)) * besselJ n (R * ‖w‖)) =
      2 * ∫ t in Ioo (0 : ℝ) π,
        (Real.cos (n * (r₁ + r₂ * exp (t * I)).arg - m * t) : ℂ) *
          besselJ n (R * ‖(r₁ : ℂ) + r₂ * exp (t * I)‖) := by
  set w : ℝ → ℂ := fun t => r₁ + r₂ * exp (t * I)
  set F : ℝ → ℂ := fun t => (w t / ‖w t‖) ^ n * exp (-(m * t * I)) * besselJ n (R * ‖w t‖)
  set G : ℝ → ℂ := fun t => (F t + F (-t)) / 2
  -- `w` is `circleMap r₁ r₂` by unfolding
  have hwper : Function.Periodic w (2 * π) := periodic_circleMap r₁ r₂
  have hFper : Function.Periodic F (2 * π) := fun t => by
    simp only [F, hwper t, ofReal_add, mul_add, add_mul, neg_add, exp_add, ofReal_mul,
      ofReal_ofNat, ← mul_assoc]
    rw [show -(m * 2 * π * I) = (-m : ℤ) * (2 * π * I) by push_cast; ring, exp_intCast_mul,
      exp_two_pi_mul_I, one_zpow, mul_one]
  have hF : Continuous F := by
    have hc := continuous_circle_besselJ R n r₁ r₂
    have he : Continuous fun t : ℝ => exp (-(m * t * I)) := by fun_prop
    refine (hc.mul he).congr fun t => ?_
    simp only [F, w, Pi.mul_apply]
    ring
  have hFneg : Continuous fun t => F (-t) := hF.comp continuous_neg
  have hGper : Function.Periodic G (2 * π) := fun t => by
    simp only [G, hFper t, neg_add', hFper.sub_eq]
  have hFG : ∫ t in (0 : ℝ)..2 * π, F t = ∫ t in (0 : ℝ)..2 * π, G t := by
    simp only [G, intervalIntegral.integral_div, intervalIntegral.integral_add
      (hF.intervalIntegrable _ _) (hFneg.intervalIntegrable _ _), hFper.intervalIntegral_comp_neg]
    ring
  have hGeven : ∀ᵐ t, G (-t) = G t := ae_of_all _ fun t => by
    simp only [G, neg_neg]
    rw [add_comm]
  have hpair (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) π) :
      G t = (Real.cos (n * (w t).arg - m * t) : ℂ) * besselJ n (R * ‖w t‖) := by
    simp only [G, F, w, circleMean_integrand_add_neg]
    ring
  rw [hFG, hGper.intervalIntegral_eq_two_smul_of_even hGeven, mul_div_cancel_left₀ _ two_ne_zero,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hpair, real_smul, ofReal_ofNat]

/-- On the closed upper half circle $`t \in [0, \pi]`, with $`r = |r_1 + r_2 e^{it}|` and
$`r_1 r_2 > 0`, the angle $`\operatorname{arccos}((r^2 - r_1^2 - r_2^2)/(2 r_1 r_2))` is {lean}`t`
and $`\sqrt{4r_1^2r_2^2 - (r^2 - r_1^2 - r_2^2)^2} = 2 r_1 r_2 \sin t`. -/
private theorem arccos_and_sqrt_of_mem_Icc {r₁ r₂ t : ℝ} (h : 0 < r₁ * r₂)
    (ht : t ∈ Icc (0 : ℝ) π) :
    Real.arccos ((‖(r₁ : ℂ) + r₂ * exp (t * I)‖ ^ 2 - r₁ ^ 2 - r₂ ^ 2) / (2 * r₁ * r₂)) = t ∧
      Real.sqrt (4 * r₁ ^ 2 * r₂ ^ 2 - (‖(r₁ : ℂ) + r₂ * exp (t * I)‖ ^ 2 - r₁ ^ 2 - r₂ ^ 2) ^ 2) =
        2 * r₁ * r₂ * Real.sin t := by
  have hh : ‖(r₁ : ℂ) + r₂ * exp (t * I)‖ ^ 2 - r₁ ^ 2 - r₂ ^ 2 = 2 * r₁ * r₂ * Real.cos t := by
    rw [sq_norm_ofReal_add_mul_exp]
    ring
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  refine ⟨?_, ?_⟩
  · rw [hh, mul_assoc 2, mul_assoc, mul_div_mul_left _ _ two_ne_zero,
      mul_div_cancel_left₀ _ h.ne', Real.arccos_cos ht.1 ht.2]
  · rw [hh, show 4 * r₁ ^ 2 * r₂ ^ 2 - (2 * r₁ * r₂ * Real.cos t) ^ 2 =
        (2 * r₁ * r₂ * Real.sin t) ^ 2 by
      nlinarith [congrArg (fun x : ℝ => 4 * r₁ ^ 2 * r₂ ^ 2 * x) (Real.sin_sq_add_cos_sq t)]]
    exact Real.sqrt_sq (by rw [mul_assoc 2, mul_assoc]; positivity)

/-- The substitution $`r = |w|`, $`w = r_1 + r_2 e^{it}`, on the upper half circle
$`t \in (0, \pi)`, for $`r_1, r_2 > 0`: the integral over $`(0, \pi)` of
$`\cos(n \arg w - m t) J_n(|w|)` is twice the radial integral of
$`\cos(n\varphi - m\varphi_2) r J_n(r) \Delta^{-1/2}` over $`(|r_1 - r_2|, r_1 + r_2)`. -/
private theorem integral_Ioo_cos_mul_besselJ_eq (m n : ℤ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) :
    ∫ t in Ioo (0 : ℝ) π,
        (Real.cos (n * (r₁ + r₂ * exp (t * I)).arg - m * t) : ℂ) *
          besselJ n ‖(r₁ : ℂ) + r₂ * exp (t * I)‖ =
      2 * ∫ r in Ioo |r₁ - r₂| (r₁ + r₂),
        (let φ₂ := Real.arccos ((r ^ 2 - r₁ ^ 2 - r₂ ^ 2) / (2 * r₁ * r₂))
         let φ := arg (r₁ + r₂ * exp (φ₂ * I))
         (Real.cos (n * φ - m * φ₂) * r /
            Real.sqrt (4 * r₁ ^ 2 * r₂ ^ 2 - (r ^ 2 - r₁ ^ 2 - r₂ ^ 2) ^ 2) : ℝ) *
           besselJ n r) := by
  set w : ℝ → ℂ := fun t => r₁ + r₂ * exp (t * I)
  set radius : ℝ → ℝ := fun t => ‖w t‖
  set H : ℝ → ℂ := fun r =>
    let φ₂ := Real.arccos ((r ^ 2 - r₁ ^ 2 - r₂ ^ 2) / (2 * r₁ * r₂))
    let φ := arg (r₁ + r₂ * exp (φ₂ * I))
    (Real.cos (n * φ - m * φ₂) * r /
      Real.sqrt (4 * r₁ ^ 2 * r₂ ^ 2 - (r ^ 2 - r₁ ^ 2 - r₂ ^ 2) ^ 2) : ℝ) * besselJ n r
  set speed : ℝ → ℝ := fun t => -(r₁ * r₂ * Real.sin t) / radius t
  have hw (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : w t ≠ 0 := fun h => by
    have him := congrArg im h
    simp only [w, add_im, ofReal_im, mul_im, ofReal_re, exp_ofReal_mul_I_im, exp_ofReal_mul_I_re,
      zero_mul, zero_add, add_zero, zero_im] at him
    exact (mul_pos h₂ (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)).ne' him
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : HasDerivAt radius (speed t) t :=
    hasDerivAt_norm_ofReal_add_mul_exp (hw t ht)
  have hsign (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : speed t ≤ 0 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (norm_nonneg _)
  have hcont : ContinuousOn radius (Icc 0 π) := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hchange := integral_Icc_deriv_smul_of_deriv_nonpos (g := H) hcont hderiv hsign
    Real.pi_pos.le
  have hzero : radius 0 = r₁ + r₂ := by
    simp [radius, w, ← ofReal_add, norm_real, abs_of_pos (add_pos h₁ h₂)]
  have hπ : radius π = |r₁ - r₂| := by
    simp only [radius, w, exp_pi_mul_I, mul_neg_one, ← sub_eq_add_neg, ← ofReal_sub, norm_real,
      Real.norm_eq_abs]
  rw [hzero, hπ, integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo] at hchange
  have hcos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) π) : speed t • H (radius t) =
      -(1 / 2 : ℂ) * ((Real.cos (n * (w t).arg - m * t) : ℂ) * besselJ n (radius t)) := by
    obtain ⟨ha, hb⟩ := arccos_and_sqrt_of_mem_Icc (mul_pos h₁ h₂) (Ioo_subset_Icc_self ht)
    have hrad : ((‖(r₁ : ℂ) + r₂ * exp (t * I)‖ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (norm_pos_iff.mpr (hw t ht)).ne'
    have hsC : sin (t : ℂ) ≠ 0 := by
      rw [← ofReal_sin]
      exact ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    simp only [H, speed, radius, w, ha, hb, real_smul]
    push_cast
    field_simp [ofReal_ne_zero.mpr h₁.ne', ofReal_ne_zero.mpr h₂.ne', hsC, hrad]
  rw [setIntegral_congr_fun measurableSet_Ioo hcos, integral_const_mul] at hchange
  linear_combination (-2 : ℂ) * hchange

/-- *Radial form of the multiplication formula* (Vilenkin–Klimyk Vol. 1 §4.1.4 (8)–(9), with the
cosine where the printed (8) has the exponential): for $`r_1, r_2 > 0` and integers $`m, n`,
$`J_{n-m}(r_1) J_m(r_2) = (2/\pi) \int_{|r_1-r_2|}^{r_1+r_2} \cos(n\varphi - m\varphi_2) r J_n(r) / \sqrt{\Delta} \, dr`,
where $`\Delta = 4r_1^2r_2^2 - (r^2 - r_1^2 - r_2^2)^2` is sixteen times the squared area of the
triangle with sides $`r_1, r_2, r`,
$`\varphi_2 = \operatorname{arccos}((r^2 - r_1^2 - r_2^2)/(2r_1r_2))` is the angle opposite to $`r`
turned to the outside, and $`\varphi = \arg(r_1 + r_2 e^{i\varphi_2})`. The case $`r_1 = r_2` is
included; there the lower limit is $`0`. -/
theorem besselJ_mul_besselJ_eq_integral (m n : ℤ) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) :
    besselJ (n - m : ℤ) r₁ * besselJ m r₂ =
      2 / π * ∫ r in |r₁ - r₂|..r₁ + r₂,
        (let φ₂ := Real.arccos ((r ^ 2 - r₁ ^ 2 - r₂ ^ 2) / (2 * r₁ * r₂))
         let φ := arg (r₁ + r₂ * exp (φ₂ * I))
         (Real.cos (n * φ - m * φ₂) * r /
            Real.sqrt (4 * r₁ ^ 2 * r₂ ^ 2 - (r ^ 2 - r₁ ^ 2 - r₂ ^ 2) ^ 2) : ℝ) *
           besselJ n r) := by
  have hmean := integral_besselJ_circleMean 1 m n r₁ r₂
  rw [integral_circleMean_eq_two_mul 1 m n r₁ r₂] at hmean
  simp only [one_mul] at hmean
  rw [integral_Ioo_cos_mul_besselJ_eq m n h₁ h₂] at hmean
  rw [intervalIntegral.integral_of_le (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩),
    integral_Ioc_eq_integral_Ioo]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hpi]
  dsimp only at hmean ⊢
  linear_combination -hmean / 2

end Complex
