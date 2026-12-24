/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import scripts.DocRoles

set_option doc.verso true

/-!
# Tricomi's entire incomplete Gamma function

Tricomi's function $`\gamma^*(a, z) = e^{-z} \mathbf{M}(1, a + 1, z)` (DLMF 8.5.2), where
$`\mathbf{M}(1, b, z) = \sum z^n / \Gamma(b + n)` is Mathlib's regularized Kummer function
{forward_lean}`Complex.regularizedHGFun {1} {b}`, is the normalization of the lower incomplete Gamma
function that is entire in both the parameter $`a` and the argument $`z`: classically
$`\gamma(a, z) = \Gamma(a) z^a \gamma^*(a, z)`, and $`\gamma^*` absorbs both the branch of $`z^a`
and the poles of $`\Gamma`. It is the base from which the complex incomplete Gamma functions, the
exponential integrals and the error function ($`\operatorname{erf}(z) = z(\gamma)\cdot(1/2, z^2)`)
are built.

## Main definitions

* {forward_lean}`Complex.tricomiIncompleteGamma a z` — Tricomi's function $`\gamma\cdot(a, z)`.

## Main results

* {forward}`Complex.hasSum_tricomiIncompleteGamma` — the series
  $`\gamma^*(a, z) = e^{-z} \sum z^k / \Gamma(a + k + 1)` (DLMF 8.7.1), for all $`a` and $`z`;
* {forward}`Complex.tricomiIncompleteGamma_eq_regularizedHGFun` — the Kummer representation
  $`\gamma\cdot(a, z) = \mathbf{M}(a, a + 1, -z)` (DLMF 8.5.2), for all $`a` and $`z`;
* {forward}`Complex.hasSum_re_tricomiIncompleteGamma_ofReal` — the real form of the first series.
* {forward}`Complex.hasSum_tricomiIncompleteGamma_series_lt_of_mem_Ioo` — strict parameter
  comparison of the real series in powers of $`-x` within each band between consecutive Gamma poles.
* {forward}`Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast` — the series
  $`\gamma^*(a, z) = \Gamma(a)^{-1} \sum (-z)^k / (k! (a + k))` (DLMF 8.7.1), for
  $`a \notin -\mathbb{N}`, and its real form
  {forward}`Complex.hasSum_Gamma_mul_re_tricomiIncompleteGamma_ofReal`;
* {forward}`Complex.ofReal_tricomiIncompleteGamma_ofReal_re`,
  {forward}`Complex.tricomiIncompleteGamma_ofReal_im` — $`\gamma\cdot(a, x)` is real for real $`a`
  and $`x`;
* {forward}`Complex.tricomiIncompleteGamma_eq_integral` — the integral
  $`\gamma^*(a, z) = \Gamma(a)^{-1} \int_0^1 t^{a-1} e^{-zt} \, dt` (DLMF 8.2.7), for
  $`0 < \operatorname{Re} a`;
* {forward}`Complex.tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one` — the recurrence
  $`\gamma\cdot(a, z) = z(\gamma)\cdot(a + 1, z) + e^{-z} / \Gamma(a + 1)` in the parameter (DLMF
  §8.8);
* {forward}`Complex.tricomiIncompleteGamma_zero_right`,
  {forward (full := Complex.tricomiIncompleteGamma_neg_natCast)}`tricomiIncompleteGamma_neg_natCast`,
  {forward (full := Complex.tricomiIncompleteGamma_zero_left)}`tricomiIncompleteGamma_zero_left`,
  {forward (full := Complex.tricomiIncompleteGamma_one_left)}`tricomiIncompleteGamma_one_left` — the
  special values $`\gamma\cdot(a, 0) = 1 / \Gamma(a + 1)` (DLMF 8.4.2), $`\gamma\cdot(-n, z) = z^n`
  (DLMF 8.4.12), $`\gamma\cdot(0, z) = 1` and $`\gamma\cdot(1, z) = (1 - e^{-z}) / z` for
  $`z \ne 0`;
* {forward}`Complex.hasDerivAt_tricomiIncompleteGamma` —
  $`\partial\gamma\cdot(a, z)/\partial z = -a(\gamma)\cdot(a + 1, z)`, so that
  $`\gamma\cdot(a, \cdot)` is entire
  ({forward (full := Complex.differentiable_tricomiIncompleteGamma)}`differentiable_tricomiIncompleteGamma`);
* {forward}`Complex.iteratedDeriv_tricomiIncompleteGamma` — the $`n`th derivative
  $`\partial^n \gamma^*(a, z)/\partial z^n = (-1)^n (a)_n \gamma^*(a + n, z)`;
* {forward}`Complex.hasSum_tricomiIncompleteGamma_add` — the addition theorem, the Taylor expansion
  $`\gamma^*(a, z + h) = \sum_k (-1)^k (a)_k \gamma^*(a + k, z) h^k / k!`, for every $`a`, $`z` and
  $`h`;
* {forward}`Complex.hasSum_tricomiIncompleteGamma_mul` — the multiplication theorem for $`\gamma^*`,
  $`\gamma^*(a, tz) = \sum_k (a)_k \gamma^*(a + k, z) z^k (1 - t)^k / k!`, for every $`a`, $`z` and
  $`t` (DLMF 8.15.1 in terms of $`\gamma^*`, with DLMF's $`\lambda` written $`t`);
* {forward}`Complex.differentiable_tricomiIncompleteGamma_left` — $`\gamma\cdot(\cdot, z)` is
  entire;
* {forward}`Complex.tricomiIncompleteGamma_ode` — the differential equation
  $`z w'' + (a + 1 + z) w' + a w = 0` (DLMF 8.2.14).

## Implementation

Mathlib's convention $`\Gamma(-n) = 0` makes $`1 / \Gamma` entire, so the series 8.7.1 in its first
form holds for every $`a` with no case split.

## References

* _NIST Digital Library of Mathematical Functions_, [§8.2](https://dlmf.nist.gov/8.2),
  [§8.4](https://dlmf.nist.gov/8.4), [§8.5](https://dlmf.nist.gov/8.5),
  [§8.7](https://dlmf.nist.gov/8.7), [§8.8](https://dlmf.nist.gov/8.8) and
  [§8.15](https://dlmf.nist.gov/8.15).
* F. G. Tricomi, _Sulla funzione gamma incompleta_, Ann. Mat. Pura Appl. (4) 31 (1950).
-/

public section

noncomputable section

open Complex Filter Finset Set
open scoped Nat Topology Interval

namespace Complex

/-- Tricomi's entire incomplete Gamma function $`\gamma^*(a, z) = e^{-z} \mathbf{M}(1, a + 1, z)`
(DLMF 8.5.2), written through Mathlib's regularized Kummer function
$`\mathbf{M}(1, b, z) = \sum z^n / \Gamma(b + n)`. It is entire in each of {lean}`a` and {lean}`z`;
for $`a \notin -\mathbb{N}` and {lean}`z` off the cut, the lower incomplete Gamma function is
$`\gamma(a, z) = \Gamma(a) z^a \gamma^*(a, z)`. -/
def tricomiIncompleteGamma (a z : ℂ) : ℂ :=
  cexp (-z) * regularizedHGFun {1} {a + 1} z

/-- Unfolding {name}`tricomiIncompleteGamma` to Mathlib's regularized Kummer function. -/
theorem tricomiIncompleteGamma_def (a z : ℂ) :
    tricomiIncompleteGamma a z = cexp (-z) * regularizedHGFun {1} {a + 1} z := (rfl)

/-- The power series of Tricomi's function (DLMF 8.7.1):
$`\gamma^*(a, z) = e^{-z} \sum z^k / \Gamma(a + k + 1)`, for all {lean}`a` and {lean}`z`. -/
theorem hasSum_tricomiIncompleteGamma (a z : ℂ) :
    HasSum (fun k : ℕ => cexp (-z) * z ^ k / Gamma (a + k + 1)) (tricomiIncompleteGamma a z) := by
  rw [tricomiIncompleteGamma_def]
  refine ((hasSum_regularizedHGFun (a := {1}) (b := {a + 1}) (by simp) z).mul_left
    (cexp (-z))).congr_fun fun k => ?_
  rw [regularizedHGFunCoeff_one_singleton, add_right_comm, div_eq_mul_inv]
  ring

/-- Tricomi's function is real for real {lean}`a` and {lean}`x`: the terms
$`e^{-x} x^k / \Gamma(a + k + 1)` of its series (DLMF 8.7.1) are real. -/
@[simp]
theorem ofReal_tricomiIncompleteGamma_ofReal_re (a x : ℝ) :
    ((tricomiIncompleteGamma a x).re : ℂ) = tricomiIncompleteGamma a x := by
  have h : HasSum (fun k : ℕ => ((Real.exp (-x) * x ^ k / Real.Gamma (a + k + 1) : ℝ) : ℂ))
      (tricomiIncompleteGamma a x) := by
    refine (hasSum_tricomiIncompleteGamma a x).congr_fun fun k => ?_
    simp [← Gamma_ofReal]
  rw [← (hasSum_ofReal.mpr (summable_ofReal.mp h.summable).hasSum).unique h, ofReal_re]

/-- The real form of the series DLMF 8.7.1: $`\gamma^*(a, x) = \sum e^{-x} x^k / \Gamma(a + k + 1)`.
-/
theorem hasSum_re_tricomiIncompleteGamma_ofReal (a x : ℝ) :
    HasSum (fun k : ℕ => Real.exp (-x) * x ^ k / Real.Gamma (a + k + 1))
      (tricomiIncompleteGamma a x).re := by
  have h : HasSum (fun k : ℕ => ((Real.exp (-x) * x ^ k / Real.Gamma (a + k + 1) : ℝ) : ℂ))
      (tricomiIncompleteGamma a x) := by
    refine (hasSum_tricomiIncompleteGamma a x).congr_fun fun k => ?_
    simp [← Gamma_ofReal]
  simpa only [ofReal_re] using hasSum_re h

/-- Tricomi's function has vanishing imaginary part for real {lean}`a` and {lean}`x`. -/
@[simp]
theorem tricomiIncompleteGamma_ofReal_im (a x : ℝ) : (tricomiIncompleteGamma a x).im = 0 := by
  rw [← ofReal_tricomiIncompleteGamma_ofReal_re, ofReal_im]

/-- The recurrence of Tricomi's function in its parameter (DLMF §8.8):
$`\gamma\cdot(a, z) = z(\gamma)\cdot(a + 1, z) + e^{-z} / \Gamma(a + 1)`. -/
theorem tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one (a z : ℂ) :
    tricomiIncompleteGamma a z =
      z * tricomiIncompleteGamma (a + 1) z + cexp (-z) / Gamma (a + 1) := by
  rw [tricomiIncompleteGamma_def, tricomiIncompleteGamma_def,
    regularizedHGFun_one_singleton_eq_inv_Gamma_add_mul (a + 1) z, div_eq_mul_inv]
  ring

/-- The value of Tricomi's function at $`z = 0` (DLMF 8.4.2):
$`\gamma\cdot(a, 0) = 1 / \Gamma(a + 1)`. This is $`0` at $`a \in \{-1, -2, \ldots\}`. -/
@[simp]
theorem tricomiIncompleteGamma_zero_right (a : ℂ) :
    tricomiIncompleteGamma a 0 = (Gamma (a + 1))⁻¹ := by
  simp [tricomiIncompleteGamma_def]

/-- At $`a = 0`, Tricomi's function is identically $`1`. -/
@[simp]
theorem tricomiIncompleteGamma_zero_left (z : ℂ) : tricomiIncompleteGamma 0 z = 1 := by
  have hexp : HasSum (fun k : ℕ => z ^ k / k !) (cexp z) :=
    Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp z
  refine (hasSum_tricomiIncompleteGamma 0 z).unique ?_
  have h := hexp.mul_left (cexp (-z))
  rw [← Complex.exp_add, neg_add_cancel, exp_zero] at h
  refine h.congr_fun fun k => ?_
  rw [zero_add, Gamma_nat_eq_factorial, mul_div_assoc]

/-- At a nonpositive integer parameter, Tricomi's function is a monomial (DLMF 8.4.12):
$`\gamma\cdot(-n, z) = z^n`. -/
@[simp]
theorem tricomiIncompleteGamma_neg_natCast (n : ℕ) (z : ℂ) :
    tricomiIncompleteGamma (-n) z = z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one]
    have h : -((n + 1 : ℕ) : ℂ) + 1 = -n := by push_cast; ring
    rw [h, ih, Gamma_neg_nat_eq_zero, div_zero, add_zero, pow_succ']

/-- At $`a = 1`, Tricomi's function is $`\gamma\cdot(1, z) = (1 - e^{-z}) / z` for $`z \ne 0`; at
$`z = 0` it is $`\gamma\cdot(1, 0) = 1` by {name}`tricomiIncompleteGamma_zero_right`. -/
theorem tricomiIncompleteGamma_one_left {z : ℂ} (hz : z ≠ 0) :
    tricomiIncompleteGamma 1 z = (1 - cexp (-z)) / z := by
  have h := tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one 0 z
  rw [tricomiIncompleteGamma_zero_left, zero_add, Gamma_one, div_one] at h
  rw [eq_div_iff hz]
  linear_combination -h

/-! ### Differentiability in the argument -/

/-- The derivative of Tricomi's function in its argument:
$`\partial\gamma\cdot(a, z)/\partial z = -a(\gamma)\cdot(a + 1, z)`. -/
theorem hasDerivAt_tricomiIncompleteGamma (a z : ℂ) :
    HasDerivAt (tricomiIncompleteGamma a) (-a * tricomiIncompleteGamma (a + 1) z) z := by
  have hd := hasDerivAt_regularizedHGFun_singleton 1 (a + 1) z
  have hrel := regularizedHGFun_singleton_eq_sub_mul_add_mul 1 (a + 1) z
  convert ((hasDerivAt_neg z).cexp).mul hd using 1
  · exact funext (tricomiIncompleteGamma_def a)
  · rw [tricomiIncompleteGamma_def]
    linear_combination cexp (-z) * hrel

/-- The derivative of Tricomi's function in its argument, as a function:
$`\partial\gamma\cdot(a, \cdot)/\partial z = -a(\gamma)\cdot(a + 1, \cdot)`. -/
@[simp]
theorem deriv_tricomiIncompleteGamma (a : ℂ) :
    deriv (tricomiIncompleteGamma a) = fun z => -a * tricomiIncompleteGamma (a + 1) z :=
  funext fun z => (hasDerivAt_tricomiIncompleteGamma a z).deriv

/-- Tricomi's function is entire in its argument. -/
theorem differentiable_tricomiIncompleteGamma (a : ℂ) :
    Differentiable ℂ (tricomiIncompleteGamma a) :=
  fun z => (hasDerivAt_tricomiIncompleteGamma a z).differentiableAt

/-- The {lean}`n`th derivative of Tricomi's function in its argument:
$`\partial^n \gamma^*(a, z)/\partial z^n = (-1)^n (a)_n \gamma^*(a + n, z)`. -/
@[simp]
theorem iteratedDeriv_tricomiIncompleteGamma (n : ℕ) (a : ℂ) :
    iteratedDeriv n (tricomiIncompleteGamma a) =
      fun z => (-1) ^ n * (ascPochhammer ℂ n).eval a * tricomiIncompleteGamma (a + n) z := by
  have hF (k : ℕ) (z : ℂ) : HasDerivAt
      (fun w => (-1) ^ k * (ascPochhammer ℂ k).eval a * tricomiIncompleteGamma (a + k) w)
      ((-1) ^ (k + 1) * (ascPochhammer ℂ (k + 1)).eval a *
        tricomiIncompleteGamma (a + (k + 1 : ℕ)) z) z := by
    convert (hasDerivAt_tricomiIncompleteGamma (a + k) z).const_mul
      ((-1) ^ k * (ascPochhammer ℂ k).eval a) using 1
    rw [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc]
    ring
  simpa using TauCeti.iteratedDeriv_eq_of_derivative_tower
    (F := fun k w => (-1) ^ k * (ascPochhammer ℂ k).eval a * tricomiIncompleteGamma (a + k) w)
    hF n

/-- *The addition theorem* for Tricomi's function, its Taylor expansion about {lean}`z`:
$`\gamma^*(a, z + h) = \sum_k (-1)^k (a)_k \gamma^*(a + k, z) h^k / k!` for every {lean}`a`,
{lean}`z` and {lean}`h`. -/
theorem hasSum_tricomiIncompleteGamma_add (a z h : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * (ascPochhammer ℂ k).eval a *
        tricomiIncompleteGamma (a + k) z * h ^ k / k !)
      (tricomiIncompleteGamma a (z + h)) := by
  have ht := hasSum_taylorSeries_of_entire (differentiable_tricomiIncompleteGamma a) z (z + h)
  refine ht.congr_fun fun k => ?_
  simp only [iteratedDeriv_tricomiIncompleteGamma, add_sub_cancel_left, smul_eq_mul]
  ring

/-- *The multiplication theorem* for Tricomi's function (DLMF 8.15.1 in terms of $`\gamma^*`):
$`\gamma^*(a, tz) = \sum_k (a)_k \gamma^*(a + k, z) z^k (1 - t)^k / k!` for every {lean}`a`,
{lean}`z` and {lean}`t`. -/
theorem hasSum_tricomiIncompleteGamma_mul (a z t : ℂ) :
    HasSum (fun k : ℕ => (ascPochhammer ℂ k).eval a * tricomiIncompleteGamma (a + k) z *
        z ^ k * (1 - t) ^ k / k !)
      (tricomiIncompleteGamma a (t * z)) := by
  -- The Taylor expansion about `z` with increment `(t - 1) z` evaluates `γ*(a, ·)` at `t z`.
  have hzt : z + (t - 1) * z = t * z := by ring
  have h := hasSum_tricomiIncompleteGamma_add a z ((t - 1) * z)
  rw [hzt] at h
  refine h.congr_fun fun k => ?_
  -- The sign `(−1)ᵏ` of the addition theorem combines with `((t - 1) z)ᵏ` to `(z (1 − t))ᵏ`.
  have hk : (-1 : ℂ) ^ k * ((t - 1) * z) ^ k = z ^ k * (1 - t) ^ k := by
    rw [← mul_pow, ← mul_pow]
    ring
  linear_combination (-((ascPochhammer ℂ k).eval a * tricomiIncompleteGamma (a + k) z / k !)) * hk

/-- The differential equation of Tricomi's function (DLMF 8.2.14):
$`z w'' + (a + 1 + z) w' + a w = 0` for $`w = \gamma\cdot(a, \cdot)`. -/
theorem tricomiIncompleteGamma_ode (a z : ℂ) :
    z * deriv (deriv (tricomiIncompleteGamma a)) z +
      (a + 1 + z) * deriv (tricomiIncompleteGamma a) z + a * tricomiIncompleteGamma a z = 0 := by
  have h2 : deriv (deriv (tricomiIncompleteGamma a)) z =
      -a * (-(a + 1) * tricomiIncompleteGamma (a + 1 + 1) z) := by
    rw [deriv_tricomiIncompleteGamma]
    exact ((hasDerivAt_tricomiIncompleteGamma (a + 1) z).const_mul (-a)).deriv
  have h₀ := tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one a z
  have h₁ := tricomiIncompleteGamma_eq_mul_tricomiIncompleteGamma_add_one (a + 1) z
  have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a + 1)
  rw [h2, deriv_tricomiIncompleteGamma]
  simp only [div_eq_mul_inv] at h₀ h₁
  linear_combination a * h₀ - a * (a + 1) * h₁ + a * cexp (-z) * hΓ

/-! ### Entirety in the parameter -/

/-- Tricomi's function is entire in its parameter, since the regularized Kummer function
$`\mathbf{M}(1, a + 1, z)` is entire in $`a` ({name}`Differentiable.regularizedHGFun_singleton`). -/
theorem differentiable_tricomiIncompleteGamma_left (z : ℂ) :
    Differentiable ℂ fun a => tricomiIncompleteGamma a z := by
  simp only [tricomiIncompleteGamma_def]
  fun_prop

/-! ### The series in powers of $`-z` and the integral -/

/- By Kummer's transformation, `γ*(a, z) = e^{−z} 𝐌(1, a + 1, z) = 𝐌(a, a + 1, −z)`, whose series
is the second form of 8.7.1; the integral 8.2.7 is Kummer's integral for `𝐌(1, a + 1, z)`. -/

/-- *Kummer representation* of Tricomi's function (DLMF 8.5.2):
$`\gamma\cdot(a, z) = \mathbf{M}(a, a + 1, -z)` for all {lean}`a` and {lean}`z`. The other form of
8.5.2, $`\gamma^*(a, z) = e^{-z} \mathbf{M}(1, a + 1, z)`, is {name}`tricomiIncompleteGamma_def`.

Adapted from the source's lemma on the regularized pair of the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/IncompleteGamma/SpecialValues.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/IncompleteGamma/SpecialValues.lean).
-/
theorem tricomiIncompleteGamma_eq_regularizedHGFun (a z : ℂ) :
    tricomiIncompleteGamma a z = regularizedHGFun {a} {a + 1} (-z) := by
  rw [regularizedHGFun_singleton_eq_exp_mul, add_sub_cancel_left, neg_neg,
    tricomiIncompleteGamma_def]

/-- The power series of Tricomi's function in $`-z` (DLMF 8.7.1): for $`a \notin -\mathbb{N}`,
$`\gamma^*(a, z) = \Gamma(a)^{-1} \sum (-z)^k / (k! (a + k))`. -/
theorem hasSum_tricomiIncompleteGamma_of_ne_neg_natCast {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n)
    (z : ℂ) :
    HasSum (fun k : ℕ => (Gamma a)⁻¹ * ((-z) ^ k / (k ! * (a + k))))
      (tricomiIncompleteGamma a z) := by
  rw [tricomiIncompleteGamma_eq_regularizedHGFun]
  refine (hasSum_regularizedHGFun (a := {a}) (b := {a + 1}) (by simp) (-z)).congr_fun fun k => ?_
  have hak : a + k ≠ 0 := fun h => ha k (by linear_combination h)
  have hΓk : Gamma (a + k) ≠ 0 :=
    Gamma_ne_zero fun n h => ha (n + k) (by push_cast; linear_combination h)
  -- `(a)ₖ / Γ(a + k + 1) = 1 / (Γ(a) (a + k))`, by `Γ(a + k + 1) = (a + k) Γ(a + k)`.
  rw [regularizedHGFunCoeff_singleton, add_right_comm, Gamma_add_one _ hak,
    inv_Gamma_eq_ascPochhammer_eval_mul_inv_Gamma_add_natCast a k]
  field_simp

/-- The real form of the series DLMF 8.7.1 in powers of $`-x`: for real $`a \notin -\mathbb{N}` and
real {lean}`x`, $`\sum (-x)^k / (k! (a + k)) = \Gamma(a) \gamma^*(a, x)`, where $`\gamma\cdot(a, x)`
is real ({name}`ofReal_tricomiIncompleteGamma_ofReal_re`). -/
theorem hasSum_Gamma_mul_re_tricomiIncompleteGamma_ofReal {a : ℝ} (ha : ∀ n : ℕ, a ≠ -n)
    (x : ℝ) : HasSum (fun k : ℕ => (-x) ^ k / (k ! * (a + k)))
      (Real.Gamma a * (tricomiIncompleteGamma a x).re) := by
  have ha' : ∀ n : ℕ, (a : ℂ) ≠ -n := fun n h => ha n (by exact_mod_cast h)
  have hΓ : Gamma a ≠ 0 := Gamma_ne_zero ha'
  have h : HasSum (fun k : ℕ => (((-x) ^ k / (k ! * (a + k)) : ℝ) : ℂ))
      (Gamma a * tricomiIncompleteGamma a x) := by
    convert (hasSum_tricomiIncompleteGamma_of_ne_neg_natCast ha' x).mul_left (Gamma a) using 1
    ext k
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hΓ, one_mul]
  rw [← ofReal_tricomiIncompleteGamma_ofReal_re, Gamma_ofReal, ← ofReal_mul] at h
  exact hasSum_ofReal.mp h

/-- For $`x < 0`, the real sum $`\sum (-x)^k / (k! (a + k))` is strictly decreasing in {lean}`a` on
each interval $`-(k + 1) < a < -k`: every term is a positive multiple of $`1 / (a + j)`, and
$`a + j` keeps its sign there. -/
theorem hasSum_tricomiIncompleteGamma_series_lt_of_mem_Ioo {x : ℝ} (hx : x < 0) {k : ℕ} {a b : ℝ}
    (ha : a ∈ Ioo (-(k + 1 : ℝ)) (-k)) (hb : b ∈ Ioo (-(k + 1 : ℝ)) (-k)) (hab : a < b)
    {sa sb : ℝ} (hsa : HasSum (fun j : ℕ => (-x) ^ j / (j ! * (a + j))) sa)
    (hsb : HasSum (fun j : ℕ => (-x) ^ j / (j ! * (b + j))) sb) : sb < sa := by
  have hlt : ∀ j : ℕ, (-x) ^ j / (j ! * (b + j)) < (-x) ^ j / (j ! * (a + j)) := fun j => by
    have hp : 0 < (a + j) * (b + j) := by
      rcases le_or_gt j k with hj | hj
      · have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
        exact mul_pos_of_neg_of_neg (by linarith [ha.2]) (by linarith [hb.2])
      · have hj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj
        exact mul_pos (by linarith [ha.1]) (by linarith [hb.1])
    have hpow : 0 < (-x) ^ j := pow_pos (by linarith) j
    rw [← sub_neg, show (-x) ^ j / (j ! * (b + j)) - (-x) ^ j / (j ! * (a + j)) =
        (-x) ^ j / j ! * ((a - b) / ((a + j) * (b + j))) by
      field_simp [left_ne_zero_of_mul hp.ne', right_ne_zero_of_mul hp.ne']
      ring]
    exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos (by linarith) hp)
  exact hasSum_lt (fun j => (hlt j).le) (hlt 0) hsb hsa

/-- Tricomi's integral (DLMF 8.2.7): for $`0 < \operatorname{Re} a`,
$`\gamma^*(a, z) = \Gamma(a)^{-1} \int_0^1 t^{a-1} e^{-zt} \, dt`. It is Kummer's integral for
$`\mathbf{M}(1, a + 1, z)` after the substitution $`t \mapsto 1 - t`. -/
theorem tricomiIncompleteGamma_eq_integral {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    tricomiIncompleteGamma a z =
      (Gamma a)⁻¹ * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * cexp (-(z * t)) := by
  have h1 : (1 : ℂ).re < (a + 1).re := by simpa using ha
  rw [tricomiIncompleteGamma_def, regularizedHGFun_singleton_eq_exp_mul_integral (by simp) h1]
  simp only [add_sub_cancel_right, sub_self, cpow_zero, mul_one, Gamma_one, one_mul]
  rw [Complex.exp_neg]
  field_simp

end Complex
