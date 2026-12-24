/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Basic
import TauCeti.Analysis.ODE.Wronskian
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian
import scripts.DocRoles

set_option doc.verso true

/-!
# The real solutions $`W(a, \pm x)` of the oscillatory Weber equation

For real $`a`, the oscillatory Weber equation $`w'' + (x^2/4 - a) w = 0` (DLMF 12.2.3) has the
standard real solution $`W(a, x)` of DLMF §12.14, with the initial values

$`W(a, 0) = 2^{-3/4} \left|\Gamma(\tfrac14 + ia/2) / \Gamma(\tfrac34 + ia/2)\right|^{1/2}`,
$`W'(a, 0) = -2^{-1/4} \left|\Gamma(\tfrac34 + ia/2) / \Gamma(\tfrac14 + ia/2)\right|^{1/2}`

(DLMF 12.14.1–12.14.2). It is defined from the even and odd solutions $`u_1`, $`u_2` of Weber's
equation ({name}`TauCeti.parabolicCylinderEven`, {name}`TauCeti.parabolicCylinderOdd`) at the
parameter $`-ia`, rotated by $`e^{i\pi/4}`:

$`W(a, x) = \operatorname{Re}\left(W(a, 0)\, u_1(-ia, e^{i\pi/4} x) + W'(a, 0)\, e^{-i\pi/4} u_2(-ia, e^{i\pi/4} x)\right)`.

The complex expression inside the real part is real for real $`x`, so taking the real part loses
nothing. This file proves that, the equation, the initial values and the Wronskian
$`\mathcal{W}\{W(a, x), W(a, -x)\} = 1` (DLMF 12.14.3), for every real $`a` and $`x`.

## Main definitions

* {forward}`Real.parabolicCylinderWZero`, {forward}`Real.parabolicCylinderWDerivZero`: the initial
  values $`W(a, 0)` and $`W'(a, 0)` (DLMF 12.14.1–12.14.2).
* {forward}`Real.parabolicCylinderW`: the real solution $`W(a, x)`.

## Main results

* {forward}`Real.ofReal_parabolicCylinderW`: the complex expression defining $`W(a, x)` is real, and
  equals $`W(a, x)`.
* {forward}`Real.contDiff_parabolicCylinderW`: $`W(a, \cdot)` is $`C^n` on $`\mathbb{R}` for every
  $`n`, including analytic.
* {forward}`Real.hasDerivAt_deriv_parabolicCylinderW`,
  {forward}`Real.deriv_deriv_parabolicCylinderW`: the equation $`W'' = (a - x^2/4) W` (DLMF 12.2.3).
* {forward}`Real.parabolicCylinderW_zero_right`,
  {forward}`Real.deriv_parabolicCylinderW_zero_right`: the initial values DLMF 12.14.1–12.14.2.
* {forward}`Real.parabolicCylinderWZero_pos`, {forward}`Real.parabolicCylinderWDerivZero_neg`,
  {forward}`Real.parabolicCylinderWZero_mul_parabolicCylinderWDerivZero`: $`W(a, 0) > 0`,
  $`W'(a, 0) < 0` and $`W(a, 0)\, W'(a, 0) = -\tfrac12`.
* {forward}`Real.parabolicCylinderW_mul_deriv_neg_sub`: the Wronskian
  $`\mathcal{W}\{W(a, x), W(a, -x)\} = 1` (DLMF 12.14.3).

## References

* _NIST Digital Library of Mathematical Functions_, [§12.2](https://dlmf.nist.gov/12.2) and
  [§12.14](https://dlmf.nist.gov/12.14).

The definitions and proofs are adapted from B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`), file DLMF/ParabolicCylinder/Weber/Solutions.lean
(its definition of $`W(a, 0)`, its definition of $`W'(a, 0)`, its definition of $`W(a, x)`, its
initial-value lemma, its lemma for the equation, its conjugation-symmetry lemma, its lemma on the
product $`W(a, 0)\, W'(a, 0)`, its Wronskian lemma).
-/

public section

noncomputable section

open Complex

open scoped Real ComplexConjugate

namespace Real

open TauCeti

/-- The initial value
$`W(a, 0) = 2^{-3/4} \left|\Gamma(\tfrac14 + ia/2) / \Gamma(\tfrac34 + ia/2)\right|^{1/2}` of the
real solution $`W(a, x)` (DLMF 12.14.1). -/
def parabolicCylinderWZero (a : ℝ) : ℝ :=
  2 ^ (-3 / 4 : ℝ) *
    Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖

/-- The defining formula of $`W(a, 0)`. -/
theorem parabolicCylinderWZero_def (a : ℝ) : parabolicCylinderWZero a =
    2 ^ (-3 / 4 : ℝ) *
      Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖ :=
  (rfl)

/-- The initial derivative
$`W'(a, 0) = -2^{-1/4} \left|\Gamma(\tfrac34 + ia/2) / \Gamma(\tfrac14 + ia/2)\right|^{1/2}` of the
real solution $`W(a, x)` (DLMF 12.14.2). -/
def parabolicCylinderWDerivZero (a : ℝ) : ℝ :=
  -(2 ^ (-1 / 4 : ℝ)) *
    Real.sqrt ‖Complex.Gamma (3 / 4 + I * a / 2) / Complex.Gamma (1 / 4 + I * a / 2)‖

/-- The defining formula of $`W'(a, 0)`. -/
theorem parabolicCylinderWDerivZero_def (a : ℝ) : parabolicCylinderWDerivZero a =
    -(2 ^ (-1 / 4 : ℝ)) *
      Real.sqrt ‖Complex.Gamma (3 / 4 + I * a / 2) / Complex.Gamma (1 / 4 + I * a / 2)‖ :=
  (rfl)

/-- The real solution $`W(a, x)` of the oscillatory Weber equation $`w'' + (x^2/4 - a) w = 0` (DLMF
12.2.3) with the initial values $`W(a, 0)` and $`W'(a, 0)` of DLMF 12.14.1–12.14.2: the real part of
$`W(a, 0)\, u_1(-ia, e^{i\pi/4} x) + W'(a, 0)\, e^{-i\pi/4} u_2(-ia, e^{i\pi/4} x)`. That expression
is real ({forward}`Real.ofReal_parabolicCylinderW`). -/
def parabolicCylinderW (a x : ℝ) : ℝ :=
  (parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) +
    parabolicCylinderWDerivZero a *
      (Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x))).re

/-- The defining formula of $`W(a, x)`. -/
theorem parabolicCylinderW_def (a x : ℝ) : parabolicCylinderW a x =
    (parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) +
      parabolicCylinderWDerivZero a *
        (Complex.exp (-(π * I / 4)) *
          parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x))).re :=
  (rfl)

/-- The entire function whose real part on the real line is $`W(a, x)`. -/
private def weberW (a : ℝ) (z : ℂ) : ℂ :=
  parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * z) +
    parabolicCylinderWDerivZero a *
      (Complex.exp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * z))

/-- $`W(a, x)` is the real part of {lean}`weberW a` at $`x`. -/
private theorem parabolicCylinderW_eq_re (a : ℝ) :
    parabolicCylinderW a = fun x : ℝ => (weberW a x).re :=
  funext fun x => by rw [parabolicCylinderW_def, weberW]

/-- {lean}`weberW a` is a combination of $`u_1(-ia, \cdot)` and $`u_2(-ia, \cdot)`, rotated by
$`e^{i\pi/4}`. -/
private theorem weberW_eq_comp (a : ℝ) :
    weberW a = fun u => (fun w => (parabolicCylinderWZero a : ℂ) *
      parabolicCylinderEven (-(I * a)) w + parabolicCylinderWDerivZero a *
        Complex.exp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) w)
          (Complex.exp (π * I / 4) * u) :=
  funext fun u => by simp only [weberW, mul_assoc]

/-- {lean}`weberW a` is entire. -/
private theorem differentiable_weberW (a : ℝ) : Differentiable ℂ (weberW a) := by
  have h₁ := differentiable_parabolicCylinderEven (-(I * a))
  have h₂ := differentiable_parabolicCylinderOdd (-(I * a))
  unfold weberW
  fun_prop

/-- {lean}`weberW a` solves the oscillatory Weber equation in the complex plane. -/
private theorem deriv_deriv_weberW (a : ℝ) (z : ℂ) :
    deriv^[2] (weberW a) z = (a - z ^ 2 / 4) * weberW a z := by
  rw [weberW_eq_comp]
  exact weber_ode_comp_exp_pi_mul_I_div_four
    (deriv_deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd _ _ _) z

/-- {lean}`weberW a 0` $`= W(a, 0)`. -/
private theorem weberW_zero (a : ℝ) : weberW a 0 = parabolicCylinderWZero a := by
  simp [weberW]

/-- The derivative of {lean}`weberW a` at $`0` is $`W'(a, 0)`. -/
private theorem deriv_weberW_zero (a : ℝ) :
    deriv (weberW a) 0 = parabolicCylinderWDerivZero a := by
  -- `e^{iπ/4} e^{−iπ/4} = 1`
  have h : Complex.exp (π * I / 4) * Complex.exp (-(π * I / 4)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  set g : ℂ → ℂ := fun w => (parabolicCylinderWZero a : ℂ) *
    parabolicCylinderEven (-(I * a)) w + parabolicCylinderWDerivZero a *
      Complex.exp (-(π * I / 4)) * parabolicCylinderOdd (-(I * a)) w with hg
  have hw : weberW a = fun u => g (Complex.exp (π * I / 4) * u) := weberW_eq_comp a
  rw [hw, deriv_comp_mul_left, hg,
    deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  simp only [mul_zero, deriv_parabolicCylinderEven_zero_right,
    deriv_parabolicCylinderOdd_zero_right, smul_eq_mul, zero_add, mul_one]
  linear_combination (parabolicCylinderWDerivZero a : ℂ) * h

/-- The complex expression defining $`W(a, x)` is real for real {lean}`x`: it equals $`W(a, x)`. -/
theorem ofReal_parabolicCylinderW (a x : ℝ) : (parabolicCylinderW a x : ℂ) =
    parabolicCylinderWZero a * parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) +
      parabolicCylinderWDerivZero a *
        (Complex.exp (-(π * I / 4)) *
          parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x)) := by
  -- `conj (e^{±iπ/4}) = e^{∓iπ/4}`, `e^{iπ/4} = i e^{−iπ/4}` and `conj (−ia) = ia`
  have hc : conj (Complex.exp (π * I / 4)) = Complex.exp (-(π * I / 4)) := by
    rw [← exp_conj, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat, mul_neg, neg_div]
  have hc' : conj (Complex.exp (-(π * I / 4))) = Complex.exp (π * I / 4) := by rw [← hc, conj_conj]
  have hr : Complex.exp (π * I / 4) = I * Complex.exp (-(π * I / 4)) := by
    calc Complex.exp (π * I / 4) = Complex.exp (π / 2 * I) * Complex.exp (-(π * I / 4)) := by
          rw [← Complex.exp_add]
          congr 1
          ring
      _ = I * Complex.exp (-(π * I / 4)) := by rw [exp_pi_div_two_mul_I]
  have hb : conj (-(I * (a : ℂ))) = I * a := by
    rw [map_neg, map_mul, conj_I, conj_ofReal, neg_mul, neg_neg]
  have hE : conj (parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x)) =
      parabolicCylinderEven (-(I * a)) (Complex.exp (π * I / 4) * x) := by
    rw [← parabolicCylinderEven_conj, map_mul, hc, conj_ofReal, hb, hr, mul_assoc,
      parabolicCylinderEven_neg_I_mul]
  have hO : conj (Complex.exp (-(π * I / 4)) *
      parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x)) =
      Complex.exp (-(π * I / 4)) *
        parabolicCylinderOdd (-(I * a)) (Complex.exp (π * I / 4) * x) := by
    rw [map_mul, hc', ← parabolicCylinderOdd_conj, map_mul, hc, conj_ofReal, hb, hr,
      mul_assoc I _ (x : ℂ), parabolicCylinderOdd_neg_I_mul]
    ring
  have key : conj (weberW a x) = weberW a x := by
    rw [weberW, map_add, map_mul, map_mul, conj_ofReal, conj_ofReal, hE, hO]
  have h := conj_eq_iff_re.mp key
  rw [weberW] at h
  rw [parabolicCylinderW_def, h]

/-- $`W(a, \cdot)` is $`C^n` on $`\mathbb{R}` for every {lean}`n`; with $`n = \omega` it is
analytic. -/
theorem contDiff_parabolicCylinderW (a : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (parabolicCylinderW a) := by
  rw [parabolicCylinderW_eq_re]
  exact (differentiable_weberW a).contDiff.real_of_complex

/-- The derivative of $`W(a, \cdot)` is the real part of the derivative of {lean}`weberW a`. -/
private theorem deriv_parabolicCylinderW_eq_re (a : ℝ) :
    deriv (parabolicCylinderW a) = fun x : ℝ => (deriv (weberW a) x).re := by
  rw [parabolicCylinderW_eq_re]
  exact funext fun x => ((differentiable_weberW a) x).hasDerivAt.real_of_complex.deriv

/-- *The oscillatory Weber equation* (DLMF 12.2.3) in {name}`HasDerivAt` form: the derivative of
$`W(a, \cdot)` has derivative $`(a - x^2/4) W(a, x)` at every real {lean}`x`. -/
theorem hasDerivAt_deriv_parabolicCylinderW (a x : ℝ) :
    HasDerivAt (deriv (parabolicCylinderW a)) ((a - x ^ 2 / 4) * parabolicCylinderW a x) x := by
  rw [deriv_parabolicCylinderW_eq_re]
  refine ((differentiable_weberW a).deriv x).hasDerivAt.real_of_complex.congr_deriv ?_
  have h := deriv_deriv_weberW a x
  rw [Function.iterate_succ_apply', Function.iterate_one] at h
  -- Express the ODE coefficient as a real cast before taking the real part of its product.
  have hcoeff : (a : ℂ) - (x : ℂ) ^ 2 / 4 = ((a - x ^ 2 / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, parabolicCylinderW_eq_re, hcoeff, re_ofReal_mul]

/-- *The oscillatory Weber equation* (DLMF 12.2.3): $`W''(a, x) = (a - x^2/4) W(a, x)`, that is,
$`w'' + (x^2/4 - a) w = 0`, for all real {lean}`a` and {lean}`x`. -/
theorem deriv_deriv_parabolicCylinderW (a x : ℝ) :
    deriv^[2] (parabolicCylinderW a) x = (a - x ^ 2 / 4) * parabolicCylinderW a x := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  exact (hasDerivAt_deriv_parabolicCylinderW a x).deriv

/-- The initial value DLMF 12.14.1: $`W(a, 0) = \operatorname{parabolicCylinderWZero}(a)`. -/
@[simp]
theorem parabolicCylinderW_zero_right (a : ℝ) :
    parabolicCylinderW a 0 = parabolicCylinderWZero a := by
  simp only [parabolicCylinderW_eq_re, ofReal_zero, weberW_zero, ofReal_re]

/-- The initial derivative DLMF 12.14.2:
$`W'(a, 0) = \operatorname{parabolicCylinderWDerivZero}(a)`. -/
@[simp]
theorem deriv_parabolicCylinderW_zero_right (a : ℝ) :
    deriv (parabolicCylinderW a) 0 = parabolicCylinderWDerivZero a := by
  simp only [deriv_parabolicCylinderW_eq_re, ofReal_zero, deriv_weberW_zero, ofReal_re]

/-- The Gamma quotient in $`W(a, 0)` is nonzero. -/
private theorem norm_Gamma_div_pos (a : ℝ) :
    0 < ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖ :=
  norm_pos_iff.mpr (div_ne_zero (Gamma_ne_zero_of_re_pos (by simp))
    (Gamma_ne_zero_of_re_pos (by simp)))

/-- $`W(a, 0) > 0`. -/
theorem parabolicCylinderWZero_pos (a : ℝ) : 0 < parabolicCylinderWZero a := by
  rw [parabolicCylinderWZero_def]
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (norm_Gamma_div_pos a))

/-- $`W'(a, 0) < 0`. -/
theorem parabolicCylinderWDerivZero_neg (a : ℝ) : parabolicCylinderWDerivZero a < 0 := by
  rw [parabolicCylinderWDerivZero_def, ← inv_div (Complex.Gamma (1 / 4 + I * a / 2)), norm_inv,
    neg_mul, neg_neg_iff_pos]
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (inv_pos.mpr (norm_Gamma_div_pos a)))

/-- $`W(a, 0)\, W'(a, 0) = -\tfrac12`: the Gamma quotients in DLMF 12.14.1–12.14.2 cancel. -/
theorem parabolicCylinderWZero_mul_parabolicCylinderWDerivZero (a : ℝ) :
    parabolicCylinderWZero a * parabolicCylinderWDerivZero a = -1 / 2 := by
  have hpos := norm_Gamma_div_pos a
  rw [parabolicCylinderWZero_def, parabolicCylinderWDerivZero_def,
    ← inv_div (Complex.Gamma (1 / 4 + I * a / 2)), norm_inv]
  -- `√r √r⁻¹ = 1` and `2^{−3/4} 2^{−1/4} = ½`
  have hs : Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖ *
      Real.sqrt ‖Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)‖⁻¹ = 1 := by
    rw [← Real.sqrt_mul hpos.le, mul_inv_cancel₀ hpos.ne', Real.sqrt_one]
  have h2 : (2 : ℝ) ^ (-3 / 4 : ℝ) * 2 ^ (-1 / 4 : ℝ) = 1 / 2 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  linear_combination (-(2 : ℝ) ^ (-3 / 4 : ℝ) * 2 ^ (-1 / 4 : ℝ)) * hs - h2

/-- *The Wronskian* DLMF 12.14.3: $`\mathcal{W}\{W(a, x), W(a, -x)\} = 1`, that is,
$`W(a, x) (d/dx) W(a, -x) - W'(a, x) W(a, -x) = 1` for all real {lean}`a` and {lean}`x`. -/
theorem parabolicCylinderW_mul_deriv_neg_sub (a x : ℝ) :
    parabolicCylinderW a x * deriv (fun t => parabolicCylinderW a (-t)) x -
      deriv (parabolicCylinderW a) x * parabolicCylinderW a (-x) = 1 := by
  have hψ (t : ℝ) : HasDerivAt (parabolicCylinderW a) (deriv (parabolicCylinderW a) t) t :=
    ((contDiff_parabolicCylinderW a (n := 1)).differentiable one_ne_zero t).hasDerivAt
  have hφ (t : ℝ) : HasDerivAt (fun t => parabolicCylinderW a (-t))
      (-deriv (parabolicCylinderW a) (-t)) t :=
    ((hψ (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have hφ' (t : ℝ) : HasDerivAt (fun t => -deriv (parabolicCylinderW a) (-t))
      ((a - t ^ 2 / 4) * parabolicCylinderW a (-t)) t :=
    ((hasDerivAt_deriv_parabolicCylinderW a (-t)).comp t (hasDerivAt_neg t)).neg.congr_deriv
      (by ring)
  have h := wronskian_eq_of_hasDerivAt isOpen_univ isPreconnected_univ (fun t _ => hφ t)
    (fun t _ => hφ' t) (fun t _ => hψ t) (fun t _ => hasDerivAt_deriv_parabolicCylinderW a t)
    (Set.mem_univ x) (Set.mem_univ 0)
  rw [neg_zero, parabolicCylinderW_zero_right, deriv_parabolicCylinderW_zero_right] at h
  rw [(hφ x).deriv]
  linear_combination h - 2 * parabolicCylinderWZero_mul_parabolicCylinderWDerivZero a

end Real
