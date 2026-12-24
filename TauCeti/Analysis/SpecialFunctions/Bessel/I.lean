/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import scripts.DocRoles

set_option doc.verso true

/-!
# The modified Bessel function of the first kind

This file defines the modified Bessel function of the first kind of real order $`\nu` at a real
argument $`x`. For $`x > 0`, it satisfies
$`I_{\nu}(x) = (x / 2)^{\nu} \, {}_0F_1(; \nu + 1; x^2 / 4) = \sum_j (x / 2)^{2 j + \nu} / (j! \, \Gamma(j + \nu + 1))`,
and develops its basic real-variable theory, including the circle-integral representation of the
integer orders.

The definition follows the shape of Mathlib's
{name (scope := "Mathlib.Analysis.SpecialFunctions.Bessel")}`Complex.besselJ`:
{forward_lean}`Real.besselI ν x` is the real part of
$`(x / 2)^{\nu} \cdot {}_0F_1(; \nu + 1; (x / 2)^2)`, computed with the complex power and Mathlib's
regularized hypergeometric function {name}`Complex.regularizedHGFun`. The regularization (dividing
by $`\Gamma(j + \nu + 1)` rather than by a Pochhammer symbol) makes the series meaningful for every
real $`\nu`. For $`x > 0`, or for an integer order, the complex power is real and
{forward_lean}`Real.besselI ν x` is the classical value. At $`x = 0`, the definition is totalized to
$`1` for $`\nu = 0` and $`0` otherwise; these values agree with the classical continuous extension
for nonnegative or integer orders. For $`x < 0` and non-integer $`\nu` the value is the real part of
the principal branch, matching the totalization of {name}`Real.rpow`.

The modified Bessel functions appear in the densities of the noncentral chi-squared, von Mises and
von Mises–Fisher laws.

## Main declarations

* {forward}`Real.besselI` — the modified Bessel function of the first kind $`I_{\nu}(x)`.
* {forward}`Real.besselI_eq_rpow_mul` —
  $`I_{\nu}(x) = (x / 2)^{\nu} \cdot {}_0F_1(; \nu + 1; (x / 2)^2)` with the real power.
* {forward}`Real.hasSum_besselI` — the series
  $`\sum_j (x / 2)^{2 j + \nu} / (j! \, \Gamma(j + \nu + 1))`, at every real $`x`.
* {forward}`Real.hasSum_besselI_natCast` — the series $`\sum_j (x / 2)^{2 j + n} / (j! \, (j + n)!)`
  of a natural order $`n`, at every real $`x`.
* {forward}`Real.besselI_pos` — $`I_{\nu}(x) > 0` for $`\nu > -1` and $`x > 0`.
* {forward}`Real.one_le_besselI_zero_left` — $`I_0(x) \ge 1` for every real $`x`.
* {forward}`Real.besselI_zero_left_pos` — $`I_0(x) > 0` for every real $`x`.
* {forward}`Real.besselI_zero` — $`I_0(0) = 1` and $`I_{\nu}(0) = 0` for $`\nu \ne 0`.
* {forward}`Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero` —
  $`(x / 2)^{-\nu} I_{\nu}(x) \to 1 / \Gamma(\nu + 1)` as $`x \to 0^+`.
* {forward}`Real.continuousAt_besselI`, {forward}`Real.continuous_besselI_natCast`,
  {forward}`Real.measurable_besselI` — joint continuity away from $`x = 0` (and at $`x = 0` for
  $`\nu > 0`), continuity in $`x` for natural orders, and joint measurability.
* {forward}`Real.hasDerivAt_besselI` — $`I_{\nu}'(x) = I_{\nu+1}(x) + (\nu / x) I_{\nu}(x)`.
* {forward}`Real.hasDerivAt_rpow_neg_mul_besselI` — the derivative of $`(x / 2)^{-\nu} I_{\nu}(x)`.
* {forward}`Real.besselI_sub_besselI` — the recurrence
  $`I_{\nu-1}(x) - I_{\nu+1}(x) = (2 \nu / x) I_{\nu}(x)`.
* {forward}`Real.hasDerivAt_deriv_besselI` — for $`x \ne 0`,
  $`I_{\nu}''(x) = (1 + \nu^2 / x^2) I_{\nu}(x) - I_{\nu}'(x) / x`.
* {forward}`Real.besselI_ode` — $`x^2 I_{\nu}''(x) + x I_{\nu}'(x) - (x^2 + \nu^2) I_{\nu}(x) = 0`
  (DLMF §10.25.1) for all real $`\nu` and $`x`, with totalized values at $`x = 0`.
* {forward}`Real.integral_exp_mul_cos_mul_cos` — the circle integral
  $`\int_{-\pi}^{\pi} e^{\kappa \cos \theta} \cos(n \theta) \, d\theta = 2\pi I_n(\kappa)` for
  natural $`n` and real $`\kappa`.
* {forward}`Real.integral_exp_mul_cos_mul_cexp` — its complex form
  $`\int_{-\pi}^{\pi} e^{\kappa \cos \theta} e^{i n \theta} \, d\theta = 2\pi I_{|n|}(\kappa)` for
  integer $`n`, so the Fourier coefficients of $`\theta \mapsto e^{\kappa \cos \theta}` are the
  values $`I_{|n|}(\kappa)`.

## References

* _NIST Digital Library of Mathematical Functions_, §10.25 (definition and power series),
  §10.29 (recurrence relations and derivatives) and §10.32 (integral representations).
* [mathlib4#43070](https://github.com/leanprover-community/mathlib4/pull/43070), whose proposed
  {name (scope := "TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI")}`Complex.besselI` formula
  this real-part definition follows.
-/

public section

noncomputable section

open Filter
open scoped Nat Topology Real

namespace Real

/-- The modified Bessel function of the first kind $`I_{\nu}(x)` of real order {lean}`ν` at a real
argument {lean}`x`: the real part of $`(x / 2)^{\nu} \cdot {}_0F_1(; \nu + 1; (x / 2)^2)`, with the
complex power and the regularized hypergeometric function $`{}_0F_1`. -/
@[pp_nodot]
def besselI (ν x : ℝ) : ℝ :=
  (((x : ℂ) / 2) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (((x : ℂ) / 2) ^ 2)).re

/-- Unfolds {name}`Real.besselI` to the real part of the complex formula defining it. -/
theorem besselI_def (ν x : ℝ) :
    besselI ν x =
      (((x : ℂ) / 2) ^ (ν : ℂ) * Complex.regularizedHGFun 0 {(ν : ℂ) + 1} (((x : ℂ) / 2) ^ 2)).re :=
  (rfl)

/-- $`I_{\nu}(x) = (x / 2)^{\nu} \cdot {}_0F_1(; \nu + 1; (x / 2)^2)`, with the real power
{name}`Real.rpow` and the (real) value of $`{}_0F_1` at a real argument. -/
theorem besselI_eq_rpow_mul (ν x : ℝ) :
    besselI ν x =
      (x / 2) ^ ν * (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re := by
  have hF := Complex.regularizedHGFun_zero_singleton_ofReal_im (ν + 1) ((x / 2) ^ 2)
  rw [besselI_def, rpow_def]
  push_cast at hF ⊢
  rw [Complex.mul_re, hF, mul_zero, sub_zero]

/-- For $`x > 0`, the regularized hypergeometric value $`{}_0F_1(; a; x^2 / 4)` is
$`(x / 2)^{1 - a} \cdot I_{a-1}(x)`. -/
theorem regularizedHGFun_zero_singleton_ofReal_re_eq_rpow_mul_besselI (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (Complex.regularizedHGFun 0 {(a : ℂ)} (x ^ 2 / 4 : ℝ)).re =
      (x / 2) ^ (1 - a) * besselI (a - 1) x := by
  have hx2 : 0 < x / 2 := by positivity
  have harg : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
  rw [besselI_eq_rpow_mul, sub_add_cancel, ← mul_assoc, ← rpow_add hx2]
  simp [harg]

/-- $`I_{\nu}(0)` is $`1` for $`\nu = 0` and $`0` otherwise. -/
@[simp]
theorem besselI_zero (ν : ℝ) : besselI ν 0 = if ν = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, besselI_eq_rpow_mul]
  · simp [besselI_eq_rpow_mul, zero_rpow h]

/-- $`I_{\nu}(x)` is the sum of its power series
$`\sum_j (x / 2)^{2 j + \nu} / (j! \, \Gamma(j + \nu + 1))`. For $`x > 0` this is the classical
series. The identity also holds at every real {lean}`x` for the totalization of {name}`besselI` and
of {name}`Real.rpow` fixed in the module docstring. -/
theorem hasSum_besselI (ν x : ℝ) :
    HasSum (fun j : ℕ => (x / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1))) (besselI ν x) := by
  have h := Complex.hasSum_re
    (Complex.hasSum_cpow_mul_regularizedHGFun_zero_singleton 1 ν ((x : ℂ) / 2))
  rw [one_mul, ← besselI_def] at h
  convert h using 2 with j
  have hb : (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) := by push_cast; ring
  have he : 2 * (j : ℂ) + ν = ((2 * j + ν : ℝ) : ℂ) := by push_cast; ring
  have hd : (j ! : ℂ) * Complex.Gamma (j + ν + 1) = ((j ! * Gamma (j + ν + 1) : ℝ) : ℂ) := by
    push_cast [← Complex.Gamma_ofReal]
    ring
  rw [one_pow, one_mul, hb, he, hd, Complex.div_ofReal_re, ← rpow_def]

/-- For a natural order {lean}`n`, $`I_n(x)` is the sum of its power series
$`\sum_j (x / 2)^{2 j + n} / (j! \, (j + n)!)` at every real {lean}`x`, including $`x \le 0`. -/
theorem hasSum_besselI_natCast (n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => (x / 2) ^ (2 * j + n) / (j ! * (j + n)!)) (besselI n x) := by
  simpa only [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, ← Nat.cast_add, rpow_natCast,
    Gamma_nat_eq_factorial] using hasSum_besselI (n : ℝ) x

/-- $`I_{\nu}(x)` is positive for $`\nu > -1` and $`x > 0`. -/
theorem besselI_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) : 0 < besselI ν x := by
  have hterm (j : ℕ) : 0 < (x / 2) ^ (2 * j + ν) / (j ! * Gamma (j + ν + 1)) := by
    have hj : 0 < (j : ℝ) + ν + 1 := by linarith [j.cast_nonneg (α := ℝ)]
    have := Gamma_pos_of_pos hj
    positivity
  exact hasSum_lt (f := 0) (i := 0) (fun j => (hterm j).le) (hterm 0) hasSum_zero
    (hasSum_besselI ν x)

/-- $`I_0(x) \ge 1` at every real {lean}`x`: the power series of $`I_0` has nonnegative terms and
leading term $`1`. In particular $`I_0` never vanishes. -/
theorem one_le_besselI_zero_left (x : ℝ) : 1 ≤ besselI 0 x := by
  have h := hasSum_besselI_natCast 0 x
  simp only [Nat.cast_zero, add_zero, pow_mul] at h
  simpa using le_hasSum h 0 fun j _ => by positivity

/-- $`I_0(x) > 0` at every real {lean}`x`. -/
theorem besselI_zero_left_pos (x : ℝ) : 0 < besselI 0 x :=
  zero_lt_one.trans_le (one_le_besselI_zero_left x)

private theorem continuous_regularizedHGFun_besselI :
    Continuous fun p : ℝ × ℝ =>
      (Complex.regularizedHGFun 0 {((p.1 + 1 : ℝ) : ℂ)} ((p.2 / 2) ^ 2 : ℝ)).re :=
  Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
    (f := fun p : ℝ × ℝ => (p.1 + 1, (p.2 / 2) ^ 2)) (by fun_prop)

/-- Near $`0` from the right, $`I_{\nu}(x)` behaves like $`(x / 2)^{\nu} / \Gamma(\nu + 1)`:
$`(x / 2)^{-\nu} I_{\nu}(x) \to 1 / \Gamma(\nu + 1)` as $`x \to 0^+`. The limit is $`0` when
$`\nu + 1` is a nonpositive integer, where $`1 / \Gamma` vanishes. -/
theorem tendsto_rpow_neg_mul_besselI_nhdsGT_zero (ν : ℝ) :
    Tendsto (fun x => (x / 2) ^ (-ν) * besselI ν x) (𝓝[>] 0) (𝓝 (Gamma (ν + 1))⁻¹) := by
  have hcont : Tendsto (fun x : ℝ =>
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re) (𝓝[>] 0)
      (𝓝 (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((0 / 2) ^ 2 : ℝ)).re) :=
    (continuous_regularizedHGFun_besselI.comp
      (f := fun x : ℝ => (ν, x)) (by fun_prop)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((0 / 2) ^ 2 : ℝ)).re =
      (Gamma (ν + 1))⁻¹ := by
    have hzero : ((0 / 2) ^ 2 : ℝ) = 0 := by norm_num
    rw [hzero, Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
  rw [h0] at hcont
  refine hcont.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) => ?_)
  have hx2 : 0 < x / 2 := by positivity
  dsimp only
  rw [besselI_eq_rpow_mul, ← mul_assoc, ← rpow_add hx2, neg_add_cancel, rpow_zero, one_mul]

/-- $`I_{\nu}(x)` is jointly continuous in the order {lean}`ν` and the argument {lean}`x` at every
point with $`x \ne 0`, and also at $`x = 0` when $`\nu > 0`. -/
theorem continuousAt_besselI {ν x : ℝ} (h : x ≠ 0 ∨ 0 < ν) :
    ContinuousAt (fun p : ℝ × ℝ => besselI p.1 p.2) (ν, x) := by
  simp_rw [besselI_eq_rpow_mul]
  have hpow : ContinuousAt (fun p : ℝ × ℝ => (p.2 / 2) ^ p.1) (ν, x) :=
    (continuous_snd.div_const 2).continuousAt.rpow continuous_fst.continuousAt (by simpa using h)
  exact hpow.mul continuous_regularizedHGFun_besselI.continuousAt

/-- For a natural order {lean}`n`, $`I_n` is continuous on all of $`\mathbb{R}`. -/
theorem continuous_besselI_natCast (n : ℕ) : Continuous (besselI n) := by
  have h : besselI n = fun x => (x / 2) ^ n *
      (Complex.regularizedHGFun 0 {((n + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re :=
    funext fun x => by rw [besselI_eq_rpow_mul, rpow_natCast]
  rw [h]
  exact (by fun_prop : Continuous fun x : ℝ => (x / 2) ^ n).mul
    (continuous_regularizedHGFun_besselI.comp (f := fun x : ℝ => ((n : ℝ), x)) (by fun_prop))

/-- $`I_{\nu}(x)` is jointly measurable in the order $`\nu` and the argument $`x`. -/
@[fun_prop]
theorem measurable_besselI : Measurable fun p : ℝ × ℝ => besselI p.1 p.2 := by
  simp_rw [besselI_eq_rpow_mul]
  exact ((measurable_snd.div_const 2).pow measurable_fst).mul
    continuous_regularizedHGFun_besselI.measurable

/-- The derivative $`I_{\nu}'(x) = I_{\nu+1}(x) + (\nu / x) I_{\nu}(x)` for $`x \ne 0`. -/
theorem hasDerivAt_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselI ν) (besselI (ν + 1) x + ν / x * besselI ν x) x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hpow := ((hasDerivAt_id' x).div_const 2).rpow_const (p := ν) (Or.inl hx2)
  have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
    ((x / 2) ^ 2)).comp x (((hasDerivAt_id' x).div_const 2).pow 2)
  refine ((hpow.mul hF).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Function.comp_apply, Pi.pow_apply, besselI_eq_rpow_mul]
  rw [besselI_eq_rpow_mul, besselI_eq_rpow_mul, rpow_sub_one hx2, rpow_add_one hx2]
  simp only [Function.comp_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

/-- The derivative of the normalized Bessel function $`(x / 2)^{-\nu} I_{\nu}(x)` at a
nonzero argument is $`(x / 2)^{-\nu} I_{\nu+1}(x)`. -/
theorem hasDerivAt_rpow_neg_mul_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x / 2) ^ (-ν) * besselI ν x)
      ((x / 2) ^ (-ν) * besselI (ν + 1) x) x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  convert (((hasDerivAt_id' x).div_const 2).rpow_const
    (p := -ν) (Or.inl hx2)).mul (hasDerivAt_besselI ν hx) using 1
  rw [rpow_sub_one hx2]
  field_simp
  ring

/-- The recurrence $`I_{\nu-1}(x) - I_{\nu+1}(x) = (2 \nu / x) I_{\nu}(x)` for $`x \ne 0`. -/
theorem besselI_sub_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    besselI (ν - 1) x - besselI (ν + 1) x = 2 * ν / x * besselI ν x := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  have hsub : ((ν - 1 + 1 : ℝ) : ℂ) = ν := by
    push_cast
    ring
  have hadd_two : ((ν + 1 + 1 : ℝ) : ℂ) = ν + 2 := by
    push_cast
    ring
  have hadd_one : ((ν + 1 : ℝ) : ℂ) = ν + 1 := by
    push_cast
    ring
  have h := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (ν : ℂ) (((x / 2) ^ 2 : ℝ) : ℂ))
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  rw [besselI_eq_rpow_mul, besselI_eq_rpow_mul, besselI_eq_rpow_mul,
    hsub, hadd_two, hadd_one, h, rpow_sub_one hx2, rpow_add_one hx2]
  field_simp
  ring

/-- For $`x \ne 0`, the second derivative of the modified Bessel function is
$`I_{\nu}''(x) = (1 + \nu^2 / x^2) I_{\nu}(x) - I_{\nu}'(x) / x` (DLMF §10.25.1).
At zero this formula can fail with totalized division: for $`\nu = 0` it gives $`1`
instead of $`I_0''(0) = 1/2`. -/
theorem hasDerivAt_deriv_besselI (ν : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (besselI ν))
      ((1 + ν ^ 2 / x ^ 2) * besselI ν x - deriv (besselI ν) x / x) x := by
  have hdiv : HasDerivAt (fun y : ℝ ↦ ν / y) (-ν / x ^ 2) x := by
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const x ν).fun_div (hasDerivAt_id x) hx
  have hsecond : HasDerivAt (deriv (besselI ν))
      ((besselI (ν + 1 + 1) x + (ν + 1) / x * besselI (ν + 1) x) +
        (-ν / x ^ 2 * besselI ν x + ν / x * (besselI (ν + 1) x + ν / x * besselI ν x))) x := by
    refine ((hasDerivAt_besselI (ν + 1) hx).add
      (hdiv.mul (hasDerivAt_besselI ν hx))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (hasDerivAt_besselI ν hy).deriv
  have hrec : besselI ν x - besselI (ν + 1 + 1) x = 2 * (ν + 1) / x * besselI (ν + 1) x := by
    simpa only [add_sub_cancel_right] using besselI_sub_besselI (ν + 1) hx
  have hshift : besselI (ν + 1 + 1) x = besselI ν x - 2 * (ν + 1) / x * besselI (ν + 1) x := by
    rw [← hrec, sub_sub_cancel]
  convert hsecond using 1
  rw [(hasDerivAt_besselI ν hx).deriv, hshift]
  field

/-- The modified Bessel function $`I_{\nu}` satisfies the equation
$`x^2 I_{\nu}'' + x I_{\nu}' - (x^2 + \nu^2) I_{\nu} = 0` away from $`x = 0` (DLMF §10.25.1). The
identity also holds at $`x = 0` with the totalized values of {name}`besselI` and {name}`deriv`. -/
theorem besselI_ode (ν x : ℝ) :
    x ^ 2 * deriv (deriv (besselI ν)) x + x * deriv (besselI ν) x -
      (x ^ 2 + ν ^ 2) * besselI ν x = 0 := by
  obtain rfl | hx := eq_or_ne x 0
  · by_cases hν : ν = 0 <;> simp [besselI_zero, hν]
  rw [(hasDerivAt_deriv_besselI ν hx).deriv]
  field

/-! ### The circle integral of the integer orders -/

section CircleIntegral

open Complex (I)

/-- *The circle integral of $`I_n`, complex form.* For an integer {lean}`n` and real {lean}`κ`,
$`\int_{-\pi}^{\pi} e^{\kappa \cos \theta} e^{i n \theta} \, d\theta = 2\pi I_{|n|}(\kappa)`: the
{lean}`n`-th Fourier coefficient of $`\theta \mapsto e^{\kappa \cos \theta}` on $`[-\pi, \pi]` is
$`I_{|n|}(\kappa)`. -/
theorem integral_exp_mul_cos_mul_cexp (κ : ℝ) (n : ℤ) :
    ∫ θ in -π..π, (exp (κ * cos θ) : ℂ) * Complex.exp (n * θ * I) =
      2 * π * besselI n.natAbs κ := by
  have h := Complex.hasSum_pow_div_factorial_integral_exp_mul_cos_mul_cexp (κ : ℂ) n
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_exp] at h
  refine h.unique ?_
  convert (Complex.hasSum_ofReal.mpr (hasSum_besselI_natCast n.natAbs κ)).mul_left (2 * (π : ℂ))
    using 2 with l
  push_cast
  ring

/-- *The circle integral of $`I_n`.* For a natural order {lean}`n` and real {lean}`κ`,
$`\int_{-\pi}^{\pi} e^{\kappa \cos \theta} \cos(n \theta) \, d\theta = 2\pi I_n(\kappa)`, that is,
$`I_n(\kappa) = (2\pi)^{-1} \int_{-\pi}^{\pi} e^{\kappa \cos \theta} \cos(n \theta) \, d\theta`. -/
theorem integral_exp_mul_cos_mul_cos (κ : ℝ) (n : ℕ) :
    ∫ θ in -π..π, exp (κ * cos θ) * cos (n * θ) = 2 * π * besselI n κ := by
  have h := congrArg Complex.re (integral_exp_mul_cos_mul_cexp κ n)
  simp only [Int.cast_natCast, Int.natAbs_natCast] at h
  rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re
    ((by fun_prop : Continuous fun θ : ℝ =>
      (exp (κ * cos θ) : ℂ) * Complex.exp (n * θ * I)).intervalIntegrable _ _)] at h
  refine (intervalIntegral.integral_congr fun θ _ => ?_).trans (h.trans ?_)
  · rw [RCLike.re_to_complex, Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · simp [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]

end CircleIntegral

end Real
