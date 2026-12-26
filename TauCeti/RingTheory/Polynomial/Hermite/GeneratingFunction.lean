/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import Mathlib.RingTheory.Polynomial.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential generating function of the probabilists' Hermite polynomials

Mathlib defines {name}`Polynomial.hermite` by the one-step recursion
{forward_lean (ns := Polynomial)}`hermite (n + 1) = X * hermite n - derivative (hermite n)` and
develops its coefficient and derivative API. This file proves the classical exponential generating
function

  $`\sum_{n} H_n(x) \cdot t^n / n! = \exp(x \cdot t - t^2 / 2)`,

which packages the whole family at once and is the standard tool for orthogonality and
completeness arguments for the Hermite functions.

## Main statements

* {forward}`Polynomial.hasSum_hermite_generating_function`: for complex $`x` and $`t`, the series
  $`\sum H_n(x) \cdot t^n / n!` converges to $`\exp (x \cdot t - t^2 / 2)` ({name}`HasSum` form).
* {forward}`TauCeti.summable_norm_aeval_hermite_mul_pow_div_factorial`: absolute summability of the
  Hermite exponential generating series for all $`x t : \mathbb{C}`.
* {forward}`Polynomial.hasSum_hermite_generating_function_real`,
  {forward}`Polynomial.hermite_generating_function`: the real {name}`HasSum` and {name}`tsum` forms,
  obtained by casting $`\mathbb{R} \to \mathbb{C}`.

## Proof outline

Fix $`x : \mathbb{C}` and work with the entire function $`f z = \exp (x\cdot z - z^2/2)` on
$`\mathbb{C}`. An induction on $`n`, using only the chain rule and the defining recursion of
{forward_lean (ns := Polynomial)}`hermite`, evaluates its iterated derivatives in closed form,

  $`\operatorname{iteratedDeriv}(n, f, z) = \operatorname{aeval}(x - z, \operatorname{hermite}(n)) \cdot f(z)`,

so $`\operatorname{iteratedDeriv}(n, f, 0) = H_n(x)`. Since $`f` is entire,
{name}`Complex.hasSum_taylorSeries_of_entire` says $`f` equals its Taylor series about $`0` at every
point, which is the generating function identity at an arbitrary complex $`t`.

## References

* [Mathlib PR #42724](https://github.com/leanprover-community/mathlib4/pull/42724) (Kim Morrison),
  an upstream adaptation of this file and of
  {module -checked}`TauCeti.RingTheory.Polynomial.Hermite.Derivative`; the
  {name}`Polynomial`-namespace names here (after
  {name (scope := "Mathlib.NumberTheory.BernoulliPolynomials")}`Polynomial.bernoulli_generating_function`)
  follow it.
-/

public section

namespace TauCeti

open Polynomial Complex
open scoped Nat

/-- Derivative of the entire function $`z \mapsto \exp (x\cdot z - z^2/2)`: its value at {lean}`z`
times $`x - z`. -/
private theorem hasDerivAt_cexp_quadratic (x z : ℂ) :
    HasDerivAt (fun w : ℂ => cexp (x * w - w ^ 2 / 2)) (cexp (x * z - z ^ 2 / 2) * (x - z)) z :=
  (((hasDerivAt_id' z).const_mul x).sub ((hasDerivAt_pow 2 z).div_const 2)).cexp.congr_deriv
    (by norm_num)

/-- Closed form for the iterated derivatives of $`z \mapsto \exp (x\cdot z - z^2/2)`: the
{lean}`n`-th derivative at {lean}`z` is $`H_n(x - z)` times the function value. -/
private theorem iteratedDeriv_cexp_quadratic (x : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ => cexp (x * w - w ^ 2 / 2)) z
      = aeval (x - z) (hermite n) * cexp (x * z - z ^ 2 / 2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hP := ((hermite n).hasDerivAt_aeval (x - z)).comp z ((hasDerivAt_id' z).const_sub x)
    rw [iteratedDeriv_succ, funext ih]
    refine (hP.mul (hasDerivAt_cexp_quadratic x z)).deriv.trans ?_
    simp only [Function.comp_apply, hermite_succ, map_sub, map_mul, aeval_X]
    ring

/-- *Exponential generating function of the probabilists' Hermite polynomials, summable form.*
For all complex {lean}`x` and {lean}`t`, the family $`H_n(x) \cdot t^n / n!` is summable with sum
$`\exp (x \cdot t - t^2 / 2)`, where {forward_lean}`Hₙ = Polynomial.hermite n`. -/
theorem _root_.Polynomial.hasSum_hermite_generating_function (x t : ℂ) :
    HasSum (fun n : ℕ => aeval x (hermite n) * t ^ n / n !) (cexp (x * t - t ^ 2 / 2)) := by
  have hf : Differentiable ℂ fun z : ℂ => cexp (x * z - z ^ 2 / 2) := by fun_prop
  convert hasSum_taylorSeries_of_entire hf 0 t using 2 with n
  simp [iteratedDeriv_cexp_quadratic]
  ring

/-- The Hermite exponential generating series is absolutely summable for all $`x t : \mathbb{C}`. -/
theorem summable_norm_aeval_hermite_mul_pow_div_factorial (x t : ℂ) :
    Summable fun n : ℕ => ‖aeval x (hermite n) * t ^ n / n.factorial‖ :=
  (Polynomial.hasSum_hermite_generating_function x t).summable.norm

/-- *Exponential generating function of the probabilists' Hermite polynomials, real summable form.*
For all real {lean}`x` and {lean}`t`, the family $`H_n(x) \cdot t^n / n!` is summable with sum
$`\exp (x \cdot t - t^2 / 2)`, where {forward_lean}`Hₙ = Polynomial.hermite n`. This is the real
specialization of {name}`hasSum_hermite_generating_function`. -/
theorem _root_.Polynomial.hasSum_hermite_generating_function_real (x t : ℝ) :
    HasSum (fun n : ℕ => aeval x (hermite n) * t ^ n / n !) (Real.exp (x * t - t ^ 2 / 2)) := by
  refine Complex.hasSum_ofReal.mp ?_
  convert hasSum_hermite_generating_function x t using 1
  · ext n
    push_cast
    congr 2
    exact (aeval_algebraMap_apply ℂ x (hermite n)).symm
  · simp

/-- *Exponential generating function of the probabilists' Hermite polynomials.* For all real
{lean}`x` and {lean}`t`, $`\sum_{n} H_n(x) \cdot t^n / n! = \exp(x \cdot t - t^2 / 2)`, where
{forward_lean}`Hₙ = Polynomial.hermite n`. This is the real specialization of
{name}`hasSum_hermite_generating_function`. -/
theorem _root_.Polynomial.hermite_generating_function (x t : ℝ) :
    ∑' n : ℕ, aeval x (hermite n) * t ^ n / n ! = Real.exp (x * t - t ^ 2 / 2) :=
  (Polynomial.hasSum_hermite_generating_function_real x t).tsum_eq

end TauCeti
