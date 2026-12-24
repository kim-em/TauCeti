/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The lowering relation of the entire regularized hypergeometric series

When there are at most as many upper as lower parameters, the regularized hypergeometric series
$`\mathbf{F}(\mathbf{a}; \mathbf{b}; z) = \operatorname{regularizedHGFun}(a, b, z)`, with
{name}`Complex.regularizedHGFun` is entire, and a first-order relation lowers each of its lower
parameters:

```
(z d/dz + u − 1) 𝐅(𝐚; u, 𝐛′; z) = 𝐅(𝐚; u − 1, 𝐛′; z)                (u a lower parameter)
```

This is the regularized form of the contiguous relation
$`(z d/dz + b - 1) F = (b - 1) F(b - 1)` for $`{}_pF_q` (DLMF §16.3(i)); it comes from
$`(u - 1 + n) / \Gamma(u + n) = 1 / \Gamma(u - 1 + n)`, read as Mathlib's
{name}`Complex.mul_regularizedHGFunCoeff_of_mem_right`, and needs no pole-avoidance hypothesis.

Together with the shift
{name (scope := "TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift")}`Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`
of {module -checked}`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift`, it gives
the second-order equations of the particular solutions of inhomogeneous Bessel equations built from
$`\mathbf{F}(1; b_1, b_2; -z^2/4)`, such as the Struve and Lommel functions.

## Main results

* {forward}`Complex.sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right`: the lowering relation
  for a lower parameter.
* {forward}`Complex.hasSum_mul_deriv_regularizedHGFun`: inside the disk of convergence,
  $`z \mathbf{F}'(\mathbf{a}; \mathbf{b}; z)` is the series $`\sum_n n c_n z^n`.
* {forward}`Complex.iteratedDeriv_regularizedHGFun_of_card_le`,
  {forward}`Complex.hasSum_regularizedHGFun_add`: for
  $`\operatorname{card}(\mathbf{a}) \le \operatorname{card}(\mathbf{b})`, the $`n`-th derivative of
  $`\mathbf{F}(\mathbf{a}; \mathbf{b}; z)` is
  $`\prod (a_i)_n \mathbf{F}(\mathbf{a} + n; \mathbf{b} + n; z)`, which gives the Taylor expansion
  at any centre; {forward}`Complex.iteratedDeriv_regularizedHGFun_zero` is the case without upper
  parameters.
* {forward}`Complex.hasSum_regularizedHGFun_zero_singleton_add`,
  {forward}`Complex.hasSum_neg_pow_mul_regularizedHGFun_zero_singleton`: the Taylor expansion of
  $`{}_0F_1`, $`\mathbf{F}(; b; x + y) = \sum_j y^j / j! \, \mathbf{F}(; b + j; x)`, and its value
  $`1 / \Gamma(b)` at $`y = -x`.

## References

* _NIST Digital Library of Mathematical Functions_, §16.3, {url}`https://dlmf.nist.gov/16.3`.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- Inside the disk of convergence of Mathlib's series {lean}`regularizedHGFun a b`, {lean}`z` times
its derivative is the sum of the series $`\sum_n n c_n z^n`, where $`c_n` are its coefficients. -/
theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries a b).radius) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) := by
  exact HasFPowerSeriesOnBall.hasSum_mul_deriv_ofScalars
    ((regularizedHGFunSeries a b).hasFPowerSeriesOnBall (bot_le.trans_lt hz)) hz

/-- The lowering relation for a lower parameter {lean}`u` of the entire regularized hypergeometric
series:
$`(u - 1) \mathbf{F}(\mathbf{a}; \mathbf{b}; z) + z \mathbf{F}'(\mathbf{a}; \mathbf{b}; z) = \mathbf{F}(\mathbf{a}; \mathbf{b} \text{ with } u \text{ replaced by } u - 1; z)`,
for all parameters and every {lean}`z`, when there are at most as many upper as lower parameters. -/
theorem sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {u : ℂ} (hu : u ∈ b) (z : ℂ) :
    (u - 1) * regularizedHGFun a b z + z * deriv (regularizedHGFun a b) z =
      regularizedHGFun a ((u - 1) ::ₘ b.erase u) z := by
  have hcard : a.card ≤ ((u - 1) ::ₘ b.erase u).card := by
    rwa [Multiset.card_cons, ← Multiset.card_cons u, Multiset.cons_erase hu]
  refine (((hasSum_regularizedHGFun h z).mul_left (u - 1)).add
    (hasSum_mul_deriv_regularizedHGFun (by simp [radius_regularizedHGFunSeries_eq_top h]))).unique
    ((hasSum_regularizedHGFun hcard z).congr_fun fun n => ?_)
  rw [← mul_regularizedHGFunCoeff_of_mem_right a n hu]
  ring

/-- The iterated derivatives of the entire series: for multisets $`\mathbf{a}`, $`\mathbf{b}` of
complex parameters with $`\operatorname{card}(\mathbf{a}) \le \operatorname{card}(\mathbf{b})`, the
{lean}`n`-th derivative of $`\mathbf{F}(\mathbf{a}; \mathbf{b}; z)` is
$`\prod_i (a_i)_n \mathbf{F}(\mathbf{a} + n; \mathbf{b} + n; z)`, with every parameter raised by
{lean}`n` and $`(a)_n` the rising factorial. -/
theorem iteratedDeriv_regularizedHGFun_of_card_le {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (n : ℕ) :
    iteratedDeriv n (regularizedHGFun a b) = fun z =>
      (a.map fun u => (ascPochhammer ℂ n).eval u).prod *
        regularizedHGFun (a.map (· + (n : ℂ))) (b.map (· + (n : ℂ))) z := by
  induction n with
  | zero => funext z; simp
  | succ n ih =>
    funext z
    have hcard : (a.map (· + (n : ℂ))).card ≤ (b.map (· + (n : ℂ))).card := by simpa using h
    rw [iteratedDeriv_succ, ih, ((hasDerivAt_regularizedHGFun
      (by simp [radius_regularizedHGFunSeries_eq_top hcard])).const_mul _).deriv]
    simp only [Multiset.map_map, Function.comp_def, Nat.cast_succ, add_assoc,
      ascPochhammer_succ_eval, Multiset.prod_map_mul, mul_assoc]

/-- The iterated derivatives of $`{}_0F_q`: for every multiset $`\mathbf{b}` of complex lower
parameters, the {lean}`n`-th derivative of $`\mathbf{F}(; \mathbf{b}; z)` is
$`\mathbf{F}(; \mathbf{b} + n; z)`, with every lower parameter raised by {lean}`n`. -/
theorem iteratedDeriv_regularizedHGFun_zero (b : Multiset ℂ) (n : ℕ) :
    iteratedDeriv n (regularizedHGFun 0 b) = regularizedHGFun 0 (b.map (· + (n : ℂ))) := by
  simp [iteratedDeriv_regularizedHGFun_of_card_le (a := 0) (b := b) (by simp)]

/-- *Taylor expansion of the entire series*: for multisets $`\mathbf{a}`, $`\mathbf{b}` of complex
parameters with $`\operatorname{card}(\mathbf{a}) \le \operatorname{card}(\mathbf{b})` and all
complex {lean}`x`, {lean}`y`,
$`\mathbf{F}(\mathbf{a}; \mathbf{b}; x + y) = \sum_n y^n / n! \prod_i (a_i)_n \mathbf{F}(\mathbf{a} + n; \mathbf{b} + n; x)`.
-/
theorem hasSum_regularizedHGFun_add {a b : Multiset ℂ} (h : a.card ≤ b.card) (x y : ℂ) :
    HasSum (fun n : ℕ => y ^ n / n ! * ((a.map fun u => (ascPochhammer ℂ n).eval u).prod *
        regularizedHGFun (a.map (· + (n : ℂ))) (b.map (· + (n : ℂ))) x))
      (regularizedHGFun a b (x + y)) := by
  refine (hasSum_taylorSeries_of_entire (differentiable_regularizedHGFun_of_card_le h) x
    (x + y)).congr_fun fun n => ?_
  rw [iteratedDeriv_regularizedHGFun_of_card_le h, add_sub_cancel_left, smul_eq_mul, smul_eq_mul]
  ring

/-- *Taylor expansion of $`{}_0F_1`*: for every complex {lean}`b`, {lean}`x`, {lean}`y`, with
$`\mathbf{F}(c; w) = {}_0F_1(; c; w) / \Gamma(c)`,
$`\mathbf{F}(b; x + y) = \sum_j y^j / j! \, \mathbf{F}(b + j; x)`. -/
theorem hasSum_regularizedHGFun_zero_singleton_add (b x y : ℂ) :
    HasSum (fun j : ℕ => y ^ j / j ! * regularizedHGFun 0 {b + j} x)
      (regularizedHGFun 0 {b} (x + y)) := by
  simpa using hasSum_regularizedHGFun_add (a := 0) (b := {b}) (by simp) x y

/-- For every complex {lean}`b` and {lean}`x`, with
$`\mathbf{F}(c; w) = {}_0F_1(; c; w) / \Gamma(c)`,
$`\sum_j (-x)^j / j! \, \mathbf{F}(b + j; x) = 1 / \Gamma(b)`, where $`1 / \Gamma(b)` is $`0` at the
poles of $`\Gamma`. -/
theorem hasSum_neg_pow_mul_regularizedHGFun_zero_singleton (b x : ℂ) :
    HasSum (fun j : ℕ => (-x) ^ j / j ! * regularizedHGFun 0 {b + j} x) (Gamma b)⁻¹ := by
  simpa using hasSum_regularizedHGFun_zero_singleton_add b x (-x)

end Complex
