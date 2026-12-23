/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Heat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Heat
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Heat polynomials on the line

The *heat polynomials* are the polynomial solutions

$`v_n(t, x) = \sum_{k \le n/2} n! / (k! (n - 2k)!) x^{n-2k} t^k`

of the heat equation $`\partial_t v = \partial_x^2 v` on $`\mathbb{R}^2`, so $`v_0 = 1`, $`v_1 = x`,
$`v_2 = x^2 + 2t` and $`v_3 = x^3 + 6xt`. As in the rest of the heat-kernel files, functions take
the time first.

They are the heat flow of the monomials: for $`t \ge 0`, the Cauchy heat potential of
$`y \mapsto y^n` is $`v_n(t, \cdot)`, so $`v_n(t, x)` is the $`n`th moment of the Gaussian law with
mean $`x` and variance $`2t`. Their exponential generating function is $`\exp(xz + tz^2)`, the
solution of the heat equation with initial value $`\exp(xz)`. At the negative time $`t = -1/2` they
are the probabilists' Hermite polynomials $`\operatorname{He}_n`, and more generally
$`v_n(t, x) = s^n \operatorname{He}_n(x / s)` whenever $`s^2 = -2t` and $`s \ne 0`. The kernel
$`\exp(xz + tz^2)` of the generating function is the one in Widder's representation
$`u(t, x) = \int \exp(xz + tz^2) \, d\alpha(z)` of the nonnegative solutions defined for all
negative times.

## Main declarations

* {forward}`TauCeti.heatPolynomial`: the heat polynomial $`v_n(t, x)`.
* {forward}`TauCeti.hasDerivAt_heatPolynomial_succ_space`: $`\partial_x v_{n+1} = (n + 1) v_n`.
* {forward}`TauCeti.hasDerivAt_heatPolynomial_add_two_time`:
  $`\partial_t v_{n+2} = (n + 2)(n + 1) v_n`.
* {forward}`TauCeti.hasDerivAt_heatPolynomial`: every heat polynomial solves the heat equation on
  $`\mathbb{R}^2`.
* {forward}`TauCeti.heatCauchyPotential_pow`: for $`t \ge 0` the heat flow of $`y \mapsto y^n` is
  $`v_n`.
* {forward}`TauCeti.heatPolynomial_eq_pow_mul_aeval_hermite`,
  {forward}`TauCeti.heatPolynomial_neg_one_div_two`: the heat polynomials are rescaled Hermite
  polynomials.
* {forward}`TauCeti.heatPolynomial_eq_eval_hermiteHeat`: $`v_n(t, x) = H_n(x; -2t)`, so the heat
  polynomials are the variance-parameter Hermite polynomials {name}`TauCeti.hermiteHeat` with time
  rescaled by $`-2`; this transfers results between the two families.
* {forward}`TauCeti.hasSum_heatPolynomial_generating_function`:
  $`\sum_n v_n(t, x) z^n / n! = \exp(xz + tz^2)`.

## References

* P. C. Rosenbloom and D. V. Widder, *Expansions in terms of heat polynomials and associated
  functions*, Trans. Amer. Math. Soc. 92 (1959), 220–266.
* D. V. Widder, _The heat equation_, Academic Press, 1975.
* F. Güngör, *Equivalence and symmetries for linear parabolic equations and applications
  revisited*, arXiv:1501.01481, Section 4.2.
-/

public section

noncomputable section

namespace TauCeti

open Finset Polynomial Real MeasureTheory ProbabilityTheory
open scoped Nat NNReal

/-- The *heat polynomial* $`v_n(t, x) = \sum_{k \le n/2} n! / (k! (n - 2k)!) x^{n-2k} t^k`, a
polynomial solution of the heat equation $`\partial_t v = \partial_x^2 v` on $`\mathbb{R}^2`
({forward}`TauCeti.hasDerivAt_heatPolynomial`). For instance $`v_2(t, x) = x^2 + 2t`. -/
def heatPolynomial (n : ℕ) (t x : ℝ) : ℝ :=
  ∑ k ∈ range (n / 2 + 1), (n ! : ℝ) / (k ! * (n - 2 * k)!) * x ^ (n - 2 * k) * t ^ k

/-- The defining formula of the heat polynomials. -/
theorem heatPolynomial_def (n : ℕ) (t x : ℝ) :
    heatPolynomial n t x =
      ∑ k ∈ range (n / 2 + 1), (n ! : ℝ) / (k ! * (n - 2 * k)!) * x ^ (n - 2 * k) * t ^ k :=
  (rfl)

/-- The heat polynomial of degree zero is $`1`. -/
@[simp]
theorem heatPolynomial_zero (t x : ℝ) : heatPolynomial 0 t x = 1 := by
  simp [heatPolynomial_def]

/-- The heat polynomial of degree one is {lean}`x`. -/
@[simp]
theorem heatPolynomial_one (t x : ℝ) : heatPolynomial 1 t x = x := by
  simp [heatPolynomial_def]

/-- The heat polynomials as the moments of a Gaussian law: $`v_n(t, x)` is
$`\sum_{k \le n/2} C(n, 2k) (2k - 1)!! (2t)^k x^{n-2k}`, which is the expansion of $`E (x + W)^n`
for $`W` with law $`N(0, 2t)` when $`t \ge 0`. -/
theorem heatPolynomial_eq_sum_choose (n : ℕ) (t x : ℝ) :
    heatPolynomial n t x =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) * (2 * k - 1)‼ : ℝ) * (2 * t) ^ k * x ^ (n - 2 * k) := by
  rw [heatPolynomial_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : 2 * k ≤ n := by simp only [mem_range] at hk; omega
  rw [Nat.cast_choose ℝ hk, Nat.factorial_two_mul_eq_mul_doubleFactorial]
  push_cast
  field_simp
  ring

/-! ## Hermite polynomials -/

/-- *The heat polynomials are rescaled Hermite polynomials.* If $`s^2 = -2t` and $`s \ne 0`, then
$`v_n(t, x) = s^n \operatorname{He}_n(x / s)`, where $`\operatorname{He}_n` =
{lean}`Polynomial.hermite n` is the probabilists' Hermite polynomial. For $`t > 0` the number
{lean}`s` is imaginary. -/
theorem heatPolynomial_eq_pow_mul_aeval_hermite {t : ℝ} {s : ℂ} (hs : s ^ 2 = -2 * t)
    (hs0 : s ≠ 0) (n : ℕ) (x : ℝ) :
    (heatPolynomial n t x : ℂ) = s ^ n * aeval (x / s : ℂ) (hermite n) := by
  rw [aeval_eq_sum_range, natDegree_hermite, mul_sum]
  have hterm : ∀ m ∈ range (n + 1), s ^ n * ((hermite n).coeff m • ((x : ℂ) / s) ^ m) =
      (hermite n).coeff m * (x : ℂ) ^ m * s ^ (n - m) := fun m hm ↦ by
    rw [pow_sub₀ s hs0 (by simpa [Nat.lt_succ_iff] using hm), zsmul_eq_mul, div_pow]
    field_simp
  rw [sum_congr rfl hterm, ← sum_range_reflect, sum_range_succ_eq_sum_two_mul fun k hk ↦ ?_,
    heatPolynomial_eq_sum_choose]
  · push_cast
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : 2 * k ≤ n := by simp only [mem_range] at hk; omega
    have hc := coeff_hermite_explicit k (n - 2 * k)
    rw [show 2 * k + (n - 2 * k) = n by omega, Nat.choose_symm hk] at hc
    rw [show n - (n - 2 * k) = 2 * k by omega, hc,
      pow_mul, hs]
    have hsign : ((-1 : ℂ) ^ k) * (-2 * t) ^ k = (2 * t) ^ k := by
      rw [← mul_pow]
      ring_nf
    push_cast
    linear_combination
      (-((n.choose (2 * k) : ℂ) * (2 * k - 1 : ℕ)‼ * (x : ℂ) ^ (n - 2 * k))) * hsign
  · rw [coeff_hermite_of_odd_add ⟨n - k - 1, by omega⟩]
    simp

/-- *Heat polynomials at time $`-1/2` are the Hermite polynomials:*
$`v_n(-1/2, x) = \operatorname{He}_n(x)`, where $`\operatorname{He}_n` =
{lean}`Polynomial.hermite n` is the probabilists' Hermite polynomial. -/
theorem heatPolynomial_neg_one_div_two (n : ℕ) (x : ℝ) :
    heatPolynomial n (-1 / 2) x = aeval x (hermite n) := by
  have h := heatPolynomial_eq_pow_mul_aeval_hermite (t := -1 / 2) (s := 1) (by norm_num)
    one_ne_zero n x
  rw [one_pow, one_mul, div_one, ← Complex.coe_algebraMap, aeval_algebraMap_apply,
    Complex.coe_algebraMap] at h
  exact_mod_cast h

/-- A nonzero complex square root of $`-2t` for $`t \ne 0`, the rescaling factor relating the heat
polynomials to the Hermite polynomials. -/
private theorem exists_sq_eq_neg_two_mul_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ∃ s : ℂ, s ^ 2 = -2 * t ∧ s ≠ 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-2 * t : ℂ) two_pos
  refine ⟨s, hs, ?_⟩
  rintro rfl
  simp_all

/-- *The heat polynomials are the variance-parameter Hermite polynomials* with time rescaled by
$`-2`: $`v_n(t, x) = H_n(x; -2t)`, where $`H_n(\cdot; \tau)` =
{lean}`fun τ : ℝ => TauCeti.hermiteHeat n τ` at $`\tau`. So $`v_n` solves the forward heat equation
$`\partial_t v = \partial_x^2 v` while $`H_n` solves the backward one
$`\partial_\tau H + (1/2) \partial_x^2 H = 0`. -/
theorem heatPolynomial_eq_eval_hermiteHeat (n : ℕ) (t x : ℝ) :
    heatPolynomial n t x = (hermiteHeat n (-2 * t)).eval x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [heatPolynomial_def, sum_range_succ']
    simp [Nat.factorial_ne_zero]
  obtain ⟨s, hs, hs0⟩ := exists_sq_eq_neg_two_mul_ne_zero ht
  apply Complex.ofReal_injective
  rw [heatPolynomial_eq_pow_mul_aeval_hermite hs hs0, ← eval_hermiteHeat_sq_mul, hs,
    mul_div_cancel₀ _ hs0]
  have h := eval₂_hom Complex.ofRealHom x (p := hermiteHeat n (-2 * t))
  rw [← eval_map, map_hermiteHeat] at h
  simpa using h

/-- At time zero the heat polynomial $`v_n` is the monomial $`x^n`. -/
@[simp]
theorem heatPolynomial_apply_zero (n : ℕ) (x : ℝ) : heatPolynomial n 0 x = x ^ n := by
  simp [heatPolynomial_eq_eval_hermiteHeat]

/-! ## The heat equation -/

/-- {name}`heatPolynomial_eq_eval_hermiteHeat` as an identity of functions of the space variable. -/
private theorem heatPolynomial_eq_hermiteHeat_space (n : ℕ) (t : ℝ) :
    heatPolynomial n t = fun y ↦ (hermiteHeat n (-2 * t)).eval y :=
  funext (heatPolynomial_eq_eval_hermiteHeat n t)

/-- {name}`heatPolynomial_eq_eval_hermiteHeat` as an identity of functions of the time variable. -/
private theorem heatPolynomial_eq_hermiteHeat_time (n : ℕ) (x : ℝ) :
    (fun s ↦ heatPolynomial n s x) = (fun u ↦ (hermiteHeat n u).eval x) ∘ (-2 * ·) :=
  funext fun s ↦ heatPolynomial_eq_eval_hermiteHeat n s x

/-- *The spatial derivative.* $`\partial_x v_{n+1} = (n + 1) v_n`: the heat polynomials form an
Appell sequence in {lean}`x`. -/
theorem hasDerivAt_heatPolynomial_succ_space (n : ℕ) (t x : ℝ) :
    HasDerivAt (heatPolynomial (n + 1) t) ((n + 1) * heatPolynomial n t x) x := by
  rw [heatPolynomial_eq_hermiteHeat_space, heatPolynomial_eq_eval_hermiteHeat]
  simpa using hasDerivAt_hermiteHeat_space (n + 1) (-2 * t) x

/-- *The time derivative.* $`\partial_t v_{n+2} = (n + 2)(n + 1) v_n`. -/
theorem hasDerivAt_heatPolynomial_add_two_time (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ heatPolynomial (n + 2) s x)
      ((n + 2) * (n + 1) * heatPolynomial n t x) t := by
  rw [heatPolynomial_eq_hermiteHeat_time, heatPolynomial_eq_eval_hermiteHeat]
  convert (hasDerivAt_hermiteHeat_time (n + 2) (-2 * t) x).comp t
    ((hasDerivAt_id t).const_mul (-2)) using 1
  push_cast [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel]
  ring

/-- *The second spatial derivative.* $`\partial_x^2 v_{n+2} = (n + 2)(n + 1) v_n`. -/
theorem iteratedDeriv_two_heatPolynomial_add_two (n : ℕ) (t x : ℝ) :
    iteratedDeriv 2 (heatPolynomial (n + 2) t) x = (n + 2) * (n + 1) * heatPolynomial n t x := by
  rw [heatPolynomial_eq_hermiteHeat_space, iteratedDeriv_succ, iteratedDeriv_one,
    deriv_deriv_hermiteHeat_space, heatPolynomial_eq_eval_hermiteHeat]
  push_cast [Nat.descFactorial_succ, Nat.descFactorial_zero]
  ring

/-- *The heat polynomials solve the heat equation* on $`\mathbb{R}^2`: at every $`(t, x)`, the
function $`s \mapsto v_n(s, x)` is differentiable at {lean}`t` with derivative
$`\partial_x^2 v_n(t, x)`. -/
theorem hasDerivAt_heatPolynomial (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ heatPolynomial n s x) (iteratedDeriv 2 (heatPolynomial n t) x) t := by
  rw [heatPolynomial_eq_hermiteHeat_time, heatPolynomial_eq_hermiteHeat_space, iteratedDeriv_succ,
    iteratedDeriv_one, deriv_deriv_hermiteHeat_space]
  convert (hasDerivAt_hermiteHeat_time n (-2 * t) x).comp t
    ((hasDerivAt_id t).const_mul (-2)) using 1
  ring

/-- The heat polynomials are smooth functions of $`(t, x)`. -/
theorem contDiff_heatPolynomial (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (Function.uncurry (heatPolynomial n)) := by
  have h : Function.uncurry (heatPolynomial n) =
      (fun p : ℝ × ℝ ↦ (hermiteHeat n p.1).eval p.2) ∘ fun p ↦ (-2 * p.1, p.2) :=
    funext fun p ↦ heatPolynomial_eq_eval_hermiteHeat n p.1 p.2
  rw [h]
  exact (contDiff_hermiteHeat n m).comp (by fun_prop)

/-! ## The heat flow of the monomials -/

/-- *The heat flow of the monomials.* For $`t \ge 0` the Cauchy heat potential of $`y \mapsto y^n`
is the heat polynomial $`v_n(t, \cdot)`; equivalently $`\int K_t(x - y) y^n \, dy = v_n(t, x)` for
$`t > 0`.
-/
theorem heatCauchyPotential_pow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatCauchyPotential (fun y : ℝ ↦ y ^ n) t x = heatPolynomial n t x := by
  have hexp : ∀ y : ℝ, (x - √t * y) ^ n =
      ∑ j ∈ range (n + 1), (-√t) ^ j * x ^ (n - j) * n.choose j * y ^ j := fun y ↦ by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [heatCauchyPotential_eq_integral_gaussianReal, hexp]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_pow_gaussianReal 0 2 j).const_mul _]
  simp_rw [integral_const_mul]
  rw [sum_range_succ_eq_sum_two_mul fun k _ ↦ ?_, heatPolynomial_eq_sum_choose]
  · refine sum_congr rfl fun k _ ↦ ?_
    have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 2 k
    simp only [sub_zero, NNReal.coe_ofNat] at hm
    rw [hm, pow_mul, neg_sq, sq_sqrt ht, mul_pow]
    ring
  · have hm := TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal 0 2 k
    simp only [sub_zero] at hm
    rw [hm, mul_zero]

/-! ## The generating function -/

/-- *The generating function of the heat polynomials.* For all real {lean}`t`, {lean}`x`, {lean}`z`,
$`\sum_n v_n(t, x) z^n / n! = \exp(xz + tz^2)`. -/
theorem hasSum_heatPolynomial_generating_function (t x z : ℝ) :
    HasSum (fun n ↦ heatPolynomial n t x * z ^ n / n !) (rexp (x * z + t * z ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [heatPolynomial_apply_zero, ← mul_pow, zero_mul, add_zero, exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x * z)
  obtain ⟨s, hs, hs0⟩ := exists_sq_eq_neg_two_mul_ne_zero ht
  rw [← Complex.hasSum_ofReal]
  convert hasSum_hermite_generating_function ((x : ℂ) / s) (s * z) using 1
  · funext n
    push_cast
    rw [heatPolynomial_eq_pow_mul_aeval_hermite hs hs0, mul_pow]
    ring
  · push_cast
    congr 1
    rw [mul_pow, hs]
    field_simp
    ring

end TauCeti
