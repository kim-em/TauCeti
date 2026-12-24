/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.Topology.Algebra.InfiniteSum.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularized Gauss hypergeometric function $`{}_2F_1`

This file develops the unit-disk calculus, terminating-polynomial recurrences, parameter-shift
relations, first-order contiguous-derivative relations, differential equation, and joint
analyticity of the regularized Gauss hypergeometric function
{forward_lean}`Complex.regularizedGaussHGFun a b c z`
$`= \sum_{n} \frac{(a)_n (b)_n z^n}{n! \, \Gamma(c + n)}`.

On the open unit disk $`\|z\| < 1`, {forward_lean}`Complex.regularizedGaussHGFun a b c` evaluates to
{forward_lean (ns := Complex)}`(Gamma c)⁻¹` at $`z = 0`, is analytic in $`z`, has derivative
{forward_lean (ns := Complex)}`a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z`, satisfies
the classical first-order parameter-shift and derivative-contiguous relations and Gauss's
hypergeometric equation, and is jointly analytic in $`(a, b, c, z)`. Because $`1 / \Gamma` vanishes
at the poles of $`\Gamma`, none of these statements needs a pole-avoidance hypothesis on the lower
parameter.

## Main results

* {forward}`Complex.regularizedGaussHGFun_eq_regularizedHGFun` — $`\mathbf{F}(a, b; c; \cdot)` is
  {forward_lean}`Complex.regularizedHGFun {a, b} {c}`.
* {forward}`Complex.hasSum_regularizedGaussHGFun`,
  {forward}`Complex.summable_norm_regularizedGaussHGFun` — the power series of
  {forward_lean (ns := Complex)}`regularizedGaussHGFun a b c` converges to it (and absolutely) on
  the open unit disk $`\|z\| < 1`.
* {forward}`Complex.Gamma_mul_regularizedGaussHGFun` —
  $`\Gamma(c) \mathbf{F}(a, b; c; z) = {}_2F_1(a, b; c; z)` off the poles of $`\Gamma`.
* {forward}`Complex.regularizedGaussHGFun_zero`, {forward}`Complex.regularizedGaussHGFun_zero_left`,
  {forward}`Complex.regularizedGaussHGFun_zero_right`,
  {forward}`Complex.coeff_regularizedGaussHGFunSeries_zero` — origin and zero-parameter values
  {forward_lean (ns := Complex)}`(Gamma c)⁻¹`.
* {forward}`Complex.hasSum_regularizedGaussHGFun_neg_natCast`,
  {forward}`Complex.regularizedGaussHGFun_neg_natCast_eq_sum`,
  {forward}`Complex.regularizedGaussHGFun_neg_natCast`,
  {forward}`Complex.regularizedGaussHGFun_neg_natCast_succ_eq_sub`,
  {forward}`Complex.regularizedGaussHGFun_neg_natCast_succ_eq_add` — all-argument {name}`HasSum`,
  finite-sum formulas (regularized form of DLMF 15.2.4), and parameter-lowering recurrences for
  {forward_lean (ns := Complex)}`regularizedGaussHGFun (-n) b c z`.
* {forward}`Complex.hasFPowerSeriesOnBall_regularizedGaussHGFun`,
  {forward}`Complex.analyticAt_regularizedGaussHGFun`,
  {forward}`Complex.analyticOnNhd_regularizedGaussHGFun` — power-series representation and
  analyticity of {forward_lean (ns := Complex)}`regularizedGaussHGFun` on the open unit disk.
* {forward}`Complex.deriv_regularizedGaussHGFun`,
  {forward}`Complex.hasDerivAt_regularizedGaussHGFun` — the derivative
  {forward_lean (ns := Complex)}`a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z` on
  $`\|z\| < 1` (DLMF 15.5.1).
* {forward}`Complex.regularizedGaussHGFun_eq_sub_mul_add_mul`,
  {forward}`Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul`,
  {forward}`Complex.mul_deriv_regularizedGaussHGFun_add_mul_eq`,
  {forward}`Complex.mul_deriv_regularizedGaussHGFun_add_mul_eq_mul`,
  {forward}`Complex.mul_one_sub_mul_deriv_regularizedGaussHGFun` — parameter-shift and first-order
  contiguous-derivative identities on $`\|z\| < 1` (DLMF §15.5).
* {forward}`Complex.regularizedGaussHGFun_eq_mul_one_sub_mul_add_mul` — the three-term relation
  $`\mathbf{F}(a, b; c; z) = c (1 - z) \mathbf{F}(a + 1, b + 1; c + 1; z) + (c - a)(c - b) z \mathbf{F}(a + 1, b + 1; c + 2; z)`
  on $`\|z\| < 1`.
* {forward}`Complex.regularizedGaussHGFun_ode` — Gauss's hypergeometric equation
  $`z (1 - z) w'' + (c - (a + b + 1) z) w' - a b w = 0` for $`w = \mathbf{F}(a, b; c; \cdot)` on
  $`\|z\| < 1`.
* {forward}`Complex.choose_mul_coeff_regularizedGaussHGFunSeries` — the coefficient shift
  $`C(m + i, m) \mathbf{F}_{m+i} = (a)_m (b)_m / m! \cdot \mathbf{F}(a + m, b + m; c + m)_i`.
* {forward}`Complex.norm_regularizedGaussHGFun_le_tsum` — the majorant bound
  $`\|\mathbf{F}(a, b; c; w)\| \le \sum \|\mathbf{F}_j\| y^j` for $`\|w\| \le y < 1`.
* {forward}`Complex.hasSum_choose_mul_coeff_regularizedGaussHGFunSeries`,
  {forward}`Complex.hasSum_norm_choose_mul_coeff_regularizedGaussHGFunSeries` — the absolutely
  convergent binomial double series of $`\mathbf{F}(a, b; c; u + z)` in powers of $`u` and $`z` for
  $`\|u\| + \|z\| < 1`.
* {forward}`Complex.add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one` — the recurrence
  $`(n + 1)(c + n) \mathbf{F}_{n+1} = (a + n)(b + n) \mathbf{F}_n` for all parameters.
* {forward}`Complex.coeff_regularizedGaussHGFunSeries_eq_sub_mul_add_mul` — the shift of DLMF
  15.5.15 for the coefficients of the series, which holds for every $`z`; the Gauss case of
  {name}`Complex.regularizedHGFunCoeff_shift_bottom`.
* {forward}`Complex.analyticAt_uncurry_regularizedGaussHGFun`,
  {forward}`AnalyticAt.regularizedGaussHGFun`, {forward}`DifferentiableAt.regularizedGaussHGFun`,
  {forward}`DifferentiableWithinAt.regularizedGaussHGFun`,
  {forward}`DifferentiableOn.regularizedGaussHGFun`, {forward}`Differentiable.regularizedGaussHGFun`
  — joint analyticity of
  {forward_lean (ns := Complex)}`fun ((a, b, c, z) : ℂ × ℂ × ℂ × ℂ) => regularizedGaussHGFun a b c z`
  on $`\|z\| < 1` and composition with analytic or holomorphic maps on complex normed spaces.
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology ENNReal

namespace Complex

/-- The regularized Gauss function is the generalized regularized hypergeometric function with
upper parameters {lean}`({a, b} : Multiset ℂ)` and lower parameter {lean}`({c} : Multiset ℂ)`. -/
theorem regularizedGaussHGFun_eq_regularizedHGFun (a b c : ℂ) :
    regularizedGaussHGFun a b c = regularizedHGFun {a, b} {c} := by
  ext z
  rw [regularizedGaussHGFun, regularizedGaussHGFunSeries, regularizedHGFun]

open scoped ComplexConjugate in
/-- Conjugating the parameters and argument conjugates the regularized Gauss series. -/
theorem regularizedGaussHGFun_conj (a b c z : ℂ) :
    regularizedGaussHGFun (conj a) (conj b) (conj c) (conj z) =
      conj (regularizedGaussHGFun a b c z) := by
  rw [regularizedGaussHGFun_eq_regularizedHGFun, regularizedGaussHGFun_eq_regularizedHGFun]
  simpa using regularizedHGFun_map_conj {a, b} {c} z

private theorem regularizedHGFunCoeff_pair_singleton (a b c : ℂ) (k : ℕ) :
    regularizedHGFunCoeff {a, b} {c} k = (regularizedGaussHGFunSeries a b c).coeff k := by
  rw [regularizedGaussHGFunSeries, regularizedHGFunSeries_coeff]

/-- On the open unit disk $`\|z\| < 1`, the regularized Gauss hypergeometric power series converges
to {lean}`regularizedGaussHGFun a b c z`. -/
theorem hasSum_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      (regularizedGaussHGFun a b c z) := by
  rw [regularizedGaussHGFun_eq_regularizedHGFun, regularizedGaussHGFunSeries]
  simpa only [regularizedHGFunSeries_coeff] using
    hasSum_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- On the open unit disk $`\|z\| < 1`, the regularized Gauss hypergeometric power series converges
absolutely. -/
theorem summable_norm_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => ‖(regularizedGaussHGFunSeries a b c).coeff n * z ^ n‖ := by
  rw [regularizedGaussHGFunSeries]
  simpa only [regularizedHGFunSeries_coeff] using
    summable_norm_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- The regularized Gaussian hypergeometric function is represented on the open unit ball by
{lean}`regularizedGaussHGFunSeries a b c`, for all complex parameters {lean}`a`, {lean}`b`,
{lean}`c`. -/
theorem hasFPowerSeriesOnBall_regularizedGaussHGFun (a b c : ℂ) :
    HasFPowerSeriesOnBall (regularizedGaussHGFun a b c)
      (regularizedGaussHGFunSeries a b c) 0 1 :=
  ((regularizedGaussHGFunSeries a b c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (radius_regularizedGaussHGFunSeries_ge_one a b c))).mono
    zero_lt_one (radius_regularizedGaussHGFunSeries_ge_one a b c)

/-- For any complex parameters {lean}`a`, {lean}`b`, {lean}`c`, {lean}`regularizedGaussHGFun a b c`
is analytic at every point of the open unit disk. -/
theorem analyticAt_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (regularizedGaussHGFun a b c) z := by
  rw [regularizedGaussHGFun_eq_regularizedHGFun]
  exact analyticAt_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
    (by rw [Multiset.card_pair, Multiset.card_singleton]) hz

/-- For any complex parameters {lean}`a`, {lean}`b`, {lean}`c`, {lean}`regularizedGaussHGFun a b c`
is analytic on the open unit disk. -/
theorem analyticOnNhd_regularizedGaussHGFun (a b c : ℂ) :
    AnalyticOnNhd ℂ (regularizedGaussHGFun a b c) (Metric.ball 0 1) := fun _ hz =>
  analyticAt_regularizedGaussHGFun a b c (by simpa using hz)

/-- The defining {name}`tsum` expansion of {lean}`regularizedGaussHGFun a b c z` in powers of
{lean}`z`. -/
theorem regularizedGaussHGFun_eq_tsum_coeff_mul_pow (a b c z : ℂ) :
    regularizedGaussHGFun a b c z =
      ∑' n : ℕ, (regularizedGaussHGFunSeries a b c).coeff n * z ^ n := by
  simp [regularizedGaussHGFun, FormalMultilinearSeries.sum, mul_comm]

/-- The regularized Gauss function is the sum of the series with generalized hypergeometric
coefficients for upper parameters {lean}`({a, b} : Multiset ℂ)` and lower parameter
{lean}`({c} : Multiset ℂ)`, for every {lean}`z`. -/
theorem regularizedGaussHGFun_eq_tsum_regularizedHGFunCoeff (a b c z : ℂ) :
    regularizedGaussHGFun a b c z =
      ∑' n : ℕ, regularizedHGFunCoeff {a, b} {c} n * z ^ n := by
  simpa only [regularizedHGFunCoeff_pair_singleton] using
    regularizedGaussHGFun_eq_tsum_coeff_mul_pow a b c z

/-- At $`z = 0`, the regularized Gaussian hypergeometric function evaluates to {lean}`(Gamma c)⁻¹`
for all complex parameters {lean}`a`, {lean}`b`, {lean}`c`. -/
@[simp]
theorem regularizedGaussHGFun_zero (a b c : ℂ) :
    regularizedGaussHGFun a b c 0 = (Gamma c)⁻¹ := by
  rw [regularizedGaussHGFun_eq_regularizedHGFun, regularizedHGFun_zero]
  simp [regularizedHGFunCoeff]

/-- Off the poles of $`\Gamma`, the regularized and the ordinary Gauss hypergeometric functions
differ by the factor $`\Gamma(c)`: $`\Gamma(c) \mathbf{F}(a, b; c; z) = {}_2F_1(a, b; c; z)`. This
is Mathlib's {name}`Complex.ordinaryHypergeometric_div_Gamma_eq` with the division cleared. -/
theorem Gamma_mul_regularizedGaussHGFun {a b c z : ℂ} (hc : ∀ j : ℕ, c ≠ -j) :
    Gamma c * regularizedGaussHGFun a b c z = ₂F₁ a b c z := by
  rw [← ordinaryHypergeometric_div_Gamma_eq hc, mul_div_cancel₀ _ (Gamma_ne_zero hc)]

/-- On the open unit disk, the power series of {lean}`regularizedGaussHGFun a b c` is summable. -/
theorem summable_coeff_regularizedGaussHGFunSeries_mul_pow (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n := by
  simpa only [← regularizedHGFunCoeff_pair_singleton] using
    (summable_norm_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c})
      (by rw [Multiset.card_pair, Multiset.card_singleton]) hz).of_norm

/-- When the first upper parameter is a nonpositive integer $`-n`, the regularized Gauss
hypergeometric series terminates after $`n + 1` terms. -/
theorem regularizedGaussHGFun_neg_natCast_eq_sum (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-n) b c z =
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer ℂ k).eval (-(n : ℂ)) * (ascPochhammer ℂ k).eval b /
          (k ! * Gamma (c + k)) * z ^ k := by
  rw [regularizedGaussHGFun_eq_regularizedHGFun]
  simpa only [regularizedHGFunCoeff_pair_singleton, coeff_regularizedGaussHGFunSeries] using
    regularizedHGFun_eq_sum_range_of_neg_natCast_mem (a := {-(n : ℂ), b}) (b := {c}) (by simp) z

/-- Binomial-coefficient form of the terminating regularized Gauss hypergeometric polynomial
(regularized form of DLMF 15.2.4). -/
theorem regularizedGaussHGFun_neg_natCast (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-n) b c z =
      ∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * n.choose k * (ascPochhammer ℂ k).eval b / Gamma (c + k) * z ^ k := by
  rw [regularizedGaussHGFun_neg_natCast_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [TauCeti.ascPochhammer_eval_neg_natCast]
  field_simp

/-- With first upper parameter $`0`, {lean}`regularizedGaussHGFun 0 b c z` reduces to
{lean}`(Gamma c)⁻¹` at every complex argument {lean}`z`. -/
@[simp]
theorem regularizedGaussHGFun_zero_left (b c z : ℂ) :
    regularizedGaussHGFun 0 b c z = (Gamma c)⁻¹ := by
  rw [regularizedGaussHGFun_eq_regularizedHGFun, regularizedHGFun_of_zero_mem (by simp)]
  simp

/-- With second upper parameter $`0`, {lean}`regularizedGaussHGFun a 0 c z` reduces to
{lean}`(Gamma c)⁻¹` at every complex argument {lean}`z`. -/
@[simp]
theorem regularizedGaussHGFun_zero_right (a c z : ℂ) :
    regularizedGaussHGFun a 0 c z = (Gamma c)⁻¹ := by
  rw [funext_iff.mp (regularizedGaussHGFun_symm a 0 c) z, regularizedGaussHGFun_zero_left]

/-- When the first upper parameter is a nonpositive integer $`-n`, the regularized Gauss
hypergeometric series converges to {lean}`regularizedGaussHGFun (-n) b c z` at every complex
{lean}`z`. -/
theorem hasSum_regularizedGaussHGFun_neg_natCast (b c z : ℂ) (n : ℕ) :
    HasSum (fun k : ℕ => (regularizedGaussHGFunSeries (-n) b c).coeff k * z ^ k)
      (regularizedGaussHGFun (-n) b c z) := by
  rw [regularizedGaussHGFun_eq_regularizedHGFun, regularizedGaussHGFunSeries]
  simpa only [regularizedHGFunSeries_coeff] using
    hasSum_regularizedHGFun_of_neg_natCast_mem (a := {-(n : ℂ), b}) (b := {c}) (n := n)
      (by simp) z

/-- The zeroth coefficient of {lean}`regularizedGaussHGFunSeries a b c` is {lean}`(Gamma c)⁻¹`. -/
@[simp]
theorem coeff_regularizedGaussHGFunSeries_zero (a b c : ℂ) :
    (regularizedGaussHGFunSeries a b c).coeff 0 = (Gamma c)⁻¹ := by
  simp [coeff_regularizedGaussHGFunSeries]

/-- The coefficients $`\mathbf{F}_n` of the regularized Gauss series satisfy, for all complex
parameters, the pole-safe recurrence
$`(n + 1)(c + n) \mathbf{F}_{n+1} = (a + n)(b + n) \mathbf{F}_n`: the Gauss case of
{name}`Complex.add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one`. -/
theorem add_one_mul_mul_coeff_regularizedGaussHGFunSeries_add_one (a b c : ℂ) (n : ℕ) :
    (n + 1) * (c + n) * (regularizedGaussHGFunSeries a b c).coeff (n + 1) =
      (a + n) * (b + n) * (regularizedGaussHGFunSeries a b c).coeff n := by
  simpa only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton] using
    add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one {a, b} {c} n

/-- The coefficients of the regularized Gauss series satisfy the contiguous shift in {lean}`c` and
{lean}`a` of DLMF 15.5.15, for all complex parameters: the {lean}`n`-th coefficient of
$`\mathbf{F}(a, b; c; \cdot)` is $`c - a` times that of $`\mathbf{F}(a, b; c + 1; \cdot)` plus
{lean}`a` times that of $`\mathbf{F}(a + 1, b; c + 1; \cdot)`. -/
theorem coeff_regularizedGaussHGFunSeries_eq_sub_mul_add_mul (a b c : ℂ) (n : ℕ) :
    (regularizedGaussHGFunSeries a b c).coeff n =
      (c - a) * (regularizedGaussHGFunSeries a b (c + 1)).coeff n +
        a * (regularizedGaussHGFunSeries (a + 1) b (c + 1)).coeff n := by
  simpa only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons,
    Multiset.cons_zero] using regularizedHGFunCoeff_shift_bottom a c {b} 0 n

/-- The Gauss case of {name}`Complex.hasSum_regularizedHGFunCoeff_shift_bottom`, shifting {lean}`c`
and {lean}`a`. -/
private theorem hasSum_coeff_regularizedGaussHGFunSeries_shift_bottom {a b c z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => (regularizedGaussHGFunSeries a b (c + 1)).coeff n * z ^ n) s₁)
    (h₂ : HasSum (fun n => (regularizedGaussHGFunSeries (a + 1) b (c + 1)).coeff n * z ^ n) s₂) :
    HasSum (fun n => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n)
      ((c - a) * s₁ + a * s₂) := by
  simp only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons] at h₁ h₂ ⊢
  exact hasSum_regularizedHGFunCoeff_shift_bottom (b := 0) h₁ h₂

/-- The Gauss case of {name}`Complex.hasSum_regularizedHGFunCoeff_shift_top`, shifting {lean}`b`. -/
private theorem hasSum_coeff_regularizedGaussHGFunSeries_shift_top {a b c z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => (regularizedGaussHGFunSeries a (b + 1) c).coeff n * z ^ n) s₁)
    (h₂ : HasSum (fun n =>
      (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n * z ^ n) s₂) :
    HasSum (fun n => (regularizedGaussHGFunSeries a b c).coeff n * z ^ n) (s₁ - a * z * s₂) := by
  rw [regularizedGaussHGFunSeries_symm] at h₁ h₂ ⊢
  simp only [← regularizedHGFunCoeff_pair_singleton, Multiset.insert_eq_cons] at h₁ h₂ ⊢
  simpa only [Multiset.prod_singleton, Multiset.cons_zero, mul_comm z a] using
    hasSum_regularizedHGFunCoeff_shift_top (a := {a}) (b := 0) h₁ h₂

/-- Recurrence relating {lean}`regularizedGaussHGFun (-(n + 1 : ℕ)) b c z` to lower-parameter values
at $`c + 1`, valid at all complex parameters including nonpositive integer values of {lean}`c`. -/
theorem regularizedGaussHGFun_neg_natCast_succ_eq_sub (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) b c z =
      (c + n + 1) * regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) b (c + 1) z -
        (n + 1) * regularizedGaussHGFun (-n) b (c + 1) z := by
  have hshift : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
  have hs₂ := hasSum_regularizedGaussHGFun_neg_natCast b (c + 1) z n
  rw [← hshift] at hs₂
  have h := (hasSum_regularizedGaussHGFun_neg_natCast b c z (n + 1)).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_bottom
      (hasSum_regularizedGaussHGFun_neg_natCast b (c + 1) z (n + 1)) hs₂
  rw [hshift] at h
  push_cast at h ⊢
  linear_combination h

/-- Recurrence relating {lean}`regularizedGaussHGFun (-(n + 1 : ℕ)) b c z` to shifted-parameter
values at $`b + 1`, valid at all complex parameters including nonpositive integer values of
{lean}`c`. -/
theorem regularizedGaussHGFun_neg_natCast_succ_eq_add (b c z : ℂ) (n : ℕ) :
    regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) b c z =
      regularizedGaussHGFun (-((n + 1 : ℕ) : ℂ)) (b + 1) c z +
        (n + 1) * z * regularizedGaussHGFun (-n) (b + 1) (c + 1) z := by
  have hshift : -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) := by push_cast; ring
  have hs₂ := hasSum_regularizedGaussHGFun_neg_natCast (b + 1) (c + 1) z n
  rw [← hshift] at hs₂
  have h := (hasSum_regularizedGaussHGFun_neg_natCast b c z (n + 1)).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_top
      (hasSum_regularizedGaussHGFun_neg_natCast (b + 1) c z (n + 1)) hs₂
  rw [hshift] at h
  push_cast at h ⊢
  linear_combination h

/-- The coefficients $`C(m + i, m) \mathbf{F}_{m+i}` of {lean}`regularizedGaussHGFunSeries a b c`
are $`(a)_m (b)_m / m!` times the coefficients of
{lean}`regularizedGaussHGFunSeries (a + m) (b + m) (c + m)`, so that the {lean}`m`-th Taylor
coefficient of $`\mathbf{F}(a, b; c; \cdot)` at a point is a multiple of
$`\mathbf{F}(a + m, b + m; c + m; \cdot)` there. -/
theorem choose_mul_coeff_regularizedGaussHGFunSeries (a b c : ℂ) (m i : ℕ) :
    ((m + i).choose m : ℂ) * (regularizedGaussHGFunSeries a b c).coeff (m + i) =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b / m ! *
        (regularizedGaussHGFunSeries (a + m) (b + m) (c + m)).coeff i := by
  simp only [coeff_regularizedGaussHGFunSeries]
  rw [TauCeti.ascPochhammer_add_eval a m i, TauCeti.ascPochhammer_add_eval b m i,
    show c + ((m + i : ℕ) : ℂ) = c + m + i by push_cast; ring, Nat.cast_add_choose]
  field_simp [Nat.factorial_ne_zero]

/-- For $`\|w\| \le y < 1`, $`\|\mathbf{F}(a, b; c; w)\|` is at most the majorant series
$`\sum \|\mathbf{F}_j\| y^j` of the coefficients of {lean}`regularizedGaussHGFunSeries a b c`. -/
theorem norm_regularizedGaussHGFun_le_tsum (a b c : ℂ) {w : ℂ} {y : ℝ} (hw : ‖w‖ ≤ y)
    (hy : y < 1) :
    ‖regularizedGaussHGFun a b c w‖ ≤
      ∑' j, ‖(regularizedGaussHGFunSeries a b c).coeff j‖ * y ^ j := by
  have hy₀ : 0 ≤ y := (norm_nonneg w).trans hw
  have hs := (summable_coeff_regularizedGaussHGFunSeries_mul_pow a b c
    (z := (y : ℂ)) (by rwa [norm_real, Real.norm_of_nonneg hy₀])).norm
  simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hy₀] at hs
  have hle (j : ℕ) : ‖(regularizedGaussHGFunSeries a b c).coeff j * w ^ j‖ ≤
      ‖(regularizedGaussHGFunSeries a b c).coeff j‖ * y ^ j := by
    rw [norm_mul, norm_pow]; gcongr
  have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [regularizedGaussHGFun_eq_tsum_coeff_mul_pow]
  exact (norm_tsum_le_tsum_norm hs').trans (Summable.tsum_le_tsum hle hs' hs)

open Finset in
/-- For $`\|u\| + \|z\| < 1`, the norms of the terms $`C(i + j, i) \mathbf{F}_{i+j} u^i z^j` of the
binomial double series of $`\mathbf{F}(a, b; c; u + z)` sum to the majorant series
$`\sum \|\mathbf{F}_n\| (\|u\| + \|z\|)^n`. -/
theorem hasSum_norm_choose_mul_coeff_regularizedGaussHGFunSeries (a b c : ℂ) {u z : ℂ}
    (h : ‖u‖ + ‖z‖ < 1) :
    HasSum (fun q : ℕ × ℕ => ‖((q.1 + q.2).choose q.1 : ℂ) *
        (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2)‖)
      (∑' n, ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * (‖u‖ + ‖z‖) ^ n) := by
  set g : ℕ × ℕ → ℝ := fun q => ‖((q.1 + q.2).choose q.1 : ℂ) *
    (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2)‖
  have hfib (n : ℕ) : ∑ q ∈ antidiagonal n, g q =
      ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * (‖u‖ + ‖z‖) ^ n := by
    rw [(Commute.all _ _).add_pow', mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    simp only [g, norm_mul, norm_pow, Complex.norm_natCast, hq, nsmul_eq_mul]
    ring
  have h₀ : 0 ≤ ‖u‖ + ‖z‖ := by positivity
  have hy : Summable fun n =>
      ‖(regularizedGaussHGFunSeries a b c).coeff n‖ * (‖u‖ + ‖z‖) ^ n := by
    have := (summable_coeff_regularizedGaussHGFunSeries_mul_pow a b c
      (z := ((‖u‖ + ‖z‖ : ℝ) : ℂ)) (by rwa [norm_real, Real.norm_of_nonneg h₀])).norm
    simpa only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg h₀] using this
  have hgs : Summable g := by
    rw [← HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff]
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2
      ⟨fun n => Summable.of_finite, hy.congr fun n => ?_⟩
    rw [tsum_fintype]
    exact ((sum_coe_sort (antidiagonal n) g).trans (hfib n)).symm
  have hgrp := hgs.hasSum.sum_antidiagonal
  rw [show (fun n => ∑ q ∈ antidiagonal n, g q) = _ from funext hfib] at hgrp
  have hg := hgs.hasSum
  rwa [← hgrp.tsum_eq] at hg

open Finset in
/-- For $`\|u\| + \|z\| < 1`, $`\mathbf{F}(a, b; c; u + z)` is the sum of the binomial double series
$`\sum C(i + j, i) \mathbf{F}_{i+j} u^i z^j` in powers of {lean}`u` and {lean}`z`. -/
theorem hasSum_choose_mul_coeff_regularizedGaussHGFunSeries (a b c : ℂ) {u z : ℂ}
    (h : ‖u‖ + ‖z‖ < 1) :
    HasSum (fun q : ℕ × ℕ => ((q.1 + q.2).choose q.1 : ℂ) *
        (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2))
      (regularizedGaussHGFun a b c (u + z)) := by
  set f : ℕ × ℕ → ℂ := fun q => ((q.1 + q.2).choose q.1 : ℂ) *
    (regularizedGaussHGFunSeries a b c).coeff (q.1 + q.2) * (u ^ q.1 * z ^ q.2)
  have hs : Summable f :=
    (hasSum_norm_choose_mul_coeff_regularizedGaussHGFunSeries a b c h).summable.of_norm
  have hgrp := hs.hasSum.sum_antidiagonal
  have hfib (n : ℕ) : ∑ q ∈ antidiagonal n, f q =
      (regularizedGaussHGFunSeries a b c).coeff n * (u + z) ^ n := by
    rw [(Commute.all _ _).add_pow', mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    simp only [f, hq, nsmul_eq_mul]
    ring
  rw [show (fun n => ∑ q ∈ antidiagonal n, f q) = _ from funext hfib] at hgrp
  have hF := hs.hasSum
  rwa [← (hasSum_regularizedGaussHGFun a b c ((norm_add_le _ _).trans_lt h)).unique hgrp] at hF

private theorem succ_mul_coeff_regularizedGaussHGFunSeries_succ (a b c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * (regularizedGaussHGFunSeries a b c).coeff (n + 1) =
      a * b * (regularizedGaussHGFunSeries (a + 1) (b + 1) (c + 1)).coeff n := by
  have ha := (ascPochhammer_succ_eval n a).trans (ascPochhammer_eval_succ n a).symm
  have hb := (ascPochhammer_succ_eval n b).trans (ascPochhammer_eval_succ n b).symm
  have hn : (n : ℂ) + 1 ≠ 0 := mod_cast Nat.succ_ne_zero n
  have hc : c + ((n : ℂ) + 1) = c + 1 + n := by ring
  rw [coeff_regularizedGaussHGFunSeries, coeff_regularizedGaussHGFunSeries, ha, hb,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hc]
  field_simp

/-- On the open unit disk, the derivative of {lean}`regularizedGaussHGFun a b c` is
$`a \cdot b \cdot \operatorname{regularizedGaussHGFun}(a + 1, b + 1, c + 1)` (DLMF 15.5.1 in
regularized form). -/
theorem deriv_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    deriv (regularizedGaussHGFun a b c) z =
      a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z := by
  have hz' : ‖z‖ₑ < 1 := by rwa [← ofReal_norm, ENNReal.ofReal_lt_one]
  have hp : HasFPowerSeriesOnBall (regularizedGaussHGFun a b c)
      (FormalMultilinearSeries.ofScalars ℂ (regularizedGaussHGFunSeries a b c).coeff) 0 1 := by
    simpa using hasFPowerSeriesOnBall_regularizedGaussHGFun a b c
  have hd := hp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz' 1
  rw [iteratedDeriv_one] at hd
  have hsum : Summable fun k : ℕ =>
      (k.descFactorial 1 : ℂ) * (regularizedGaussHGFunSeries a b c).coeff k * z ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_coeff_regularizedGaussHGFunSeries_mul_pow (a + 1) (b + 1) (c + 1) hz).mul_left
      (a * b)).congr fun n => ?_
    simp only [Nat.descFactorial_one, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one,
      succ_mul_coeff_regularizedGaussHGFunSeries_succ, mul_assoc]
  rw [hd, hsum.tsum_eq_zero_add]
  simp only [Nat.descFactorial_one, Nat.cast_zero, zero_mul, zero_add, add_tsub_cancel_right,
    Nat.cast_add, Nat.cast_one, succ_mul_coeff_regularizedGaussHGFunSeries_succ, mul_assoc,
    regularizedGaussHGFun_eq_tsum_coeff_mul_pow, ← tsum_mul_left]

/-- {name}`HasDerivAt` form of {name}`Complex.deriv_regularizedGaussHGFun` on the open unit disk. -/
theorem hasDerivAt_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (regularizedGaussHGFun a b c)
      (a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z) z := by
  rw [← deriv_regularizedGaussHGFun a b c hz]
  exact (analyticAt_regularizedGaussHGFun a b c hz).differentiableAt.hasDerivAt

/-- Regularized Gauss contiguous shift in {lean}`c` and {lean}`a` on the open unit disk (DLMF
15.5.15):
$`\mathbf{F}(a, b; c; z) = (c - a) \mathbf{F}(a, b; c + 1; z) + a \mathbf{F}(a + 1, b; c + 1; z)`.
-/
theorem regularizedGaussHGFun_eq_sub_mul_add_mul (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      (c - a) * regularizedGaussHGFun a b (c + 1) z +
        a * regularizedGaussHGFun (a + 1) b (c + 1) z :=
  (hasSum_regularizedGaussHGFun a b c hz).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_bottom
      (hasSum_regularizedGaussHGFun a b (c + 1) hz)
      (hasSum_regularizedGaussHGFun (a + 1) b (c + 1) hz)

/-- Regularized Gauss contiguous shift in {lean}`b` on the open unit disk (DLMF 15.5.16\_5):
$`\mathbf{F}(a, b; c; z) = \mathbf{F}(a, b + 1; c; z) - a z \mathbf{F}(a + 1, b + 1; c + 1; z)`. -/
theorem regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      regularizedGaussHGFun a (b + 1) c z -
        a * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z :=
  (hasSum_regularizedGaussHGFun a b c hz).unique <|
    hasSum_coeff_regularizedGaussHGFunSeries_shift_top (hasSum_regularizedGaussHGFun a (b + 1) c hz)
      (hasSum_regularizedGaussHGFun (a + 1) (b + 1) (c + 1) hz)

/-- Regularized differential-contiguous relation lowering {lean}`c` on the open unit disk (DLMF
15.5.4):
$`z \operatorname{deriv}(\mathbf{F}(a, b; c + 1))(z) + c \mathbf{F}(a, b; c + 1; z) = \mathbf{F}(a, b; c; z)`.
-/
theorem mul_deriv_regularizedGaussHGFun_add_mul_eq (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (regularizedGaussHGFun a b (c + 1)) z + c * regularizedGaussHGFun a b (c + 1) z =
      regularizedGaussHGFun a b c z := by
  have h₁ := regularizedGaussHGFun_eq_sub_mul_add_mul a b c hz
  have h₂ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul b a (c + 1) hz
  rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b (a + 1),
    regularizedGaussHGFun_symm (b + 1) (a + 1)] at h₂
  rw [deriv_regularizedGaussHGFun a b (c + 1) hz]
  linear_combination -h₁ + a * h₂

/-- Regularized differential-contiguous relation raising {lean}`b` on the open unit disk (DLMF
15.5.3):
$`z \operatorname{deriv}(\mathbf{F}(a, b; c))(z) + b \mathbf{F}(a, b; c; z) = b \mathbf{F}(a, b + 1; c; z)`.
-/
theorem mul_deriv_regularizedGaussHGFun_add_mul_eq_mul (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (regularizedGaussHGFun a b c) z + b * regularizedGaussHGFun a b c z =
      b * regularizedGaussHGFun a (b + 1) c z := by
  rw [deriv_regularizedGaussHGFun a b c hz]
  linear_combination b * regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz

/-- Regularized differential-contiguous relation lowering {lean}`b` on the open unit disk (DLMF
15.5.19): $`z (1 - z) \operatorname{deriv}(\mathbf{F}(a, b; c))(z)` equals
$`(c - b) \mathbf{F}(a, b - 1; c; z) - (c - b - a z) \mathbf{F}(a, b; c; z)`. -/
theorem mul_one_sub_mul_deriv_regularizedGaussHGFun (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv (regularizedGaussHGFun a b c) z =
      (c - b) * regularizedGaussHGFun a (b - 1) c z -
        (c - b - a * z) * regularizedGaussHGFun a b c z := by
  have h₁ := regularizedGaussHGFun_eq_sub_mul_add_mul b (a + 1) c hz
  rw [regularizedGaussHGFun_symm b (a + 1), regularizedGaussHGFun_symm b (a + 1),
    regularizedGaussHGFun_symm (b + 1) (a + 1)] at h₁
  have h₂ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul b a c hz
  rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b (a + 1),
    regularizedGaussHGFun_symm (b + 1) (a + 1)] at h₂
  have h₃ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a (b - 1) c hz
  rw [sub_add_cancel] at h₃
  rw [deriv_regularizedGaussHGFun a b c hz]
  linear_combination -a * z * h₁ - a * z * h₂ - (c - b) * h₃

/-- The regularized Gaussian hypergeometric function is jointly analytic in $`(a, b, c, z)` at every
point where $`\|z\| < 1`. -/
theorem analyticAt_uncurry_regularizedGaussHGFun {p : ℂ × ℂ × ℂ × ℂ} (hp : ‖p.2.2.2‖ < 1) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ × ℂ =>
      regularizedGaussHGFun q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  -- The `p = 2`, `q = 1` case of the joint holomorphy of the generalized series.
  refine (AnalyticAt.regularizedHGFun_map_univ (f := fun q : ℂ × ℂ × ℂ × ℂ => ![q.1, q.2.1])
    (g := fun q => ![q.2.2.1]) le_rfl
    (.pi (Fin.forall_fin_two.2 ⟨analyticAt_fst, analyticAt_fst.comp analyticAt_snd⟩))
    (.pi (Fin.forall_fin_one.2 (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))))
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)) fun _ => hp).congr
    (Eventually.of_forall fun q => by
      simp [regularizedGaussHGFun_eq_regularizedHGFun, ← Multiset.cons_coe])

/-- {name}`Complex.regularizedGaussHGFun` composed with four analytic functions is analytic wherever
the fourth function takes values in the open unit disk. -/
theorem _root_.AnalyticAt.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : AnalyticAt ℂ fa x) (hb : AnalyticAt ℂ fb x)
    (hc : AnalyticAt ℂ fc x) (hz : AnalyticAt ℂ fz x) (hz_lt : ‖fz x‖ < 1) :
    AnalyticAt ℂ (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticAt_uncurry_regularizedGaussHGFun hz_lt).comp (ha.prod (hb.prod (hc.prod hz)))

/-- {name}`Complex.regularizedGaussHGFun` composed with four complex-differentiable functions at
{lean}`x` is complex-differentiable at {lean}`x` when {lean}`‖fz x‖ < 1`. -/
theorem _root_.DifferentiableAt.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {x : E}
    (ha : DifferentiableAt ℂ fa x) (hb : DifferentiableAt ℂ fb x)
    (hc : DifferentiableAt ℂ fc x) (hz : DifferentiableAt ℂ fz x) (hz_lt : ‖fz x‖ < 1) :
    DifferentiableAt ℂ (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) x :=
  (analyticAt_uncurry_regularizedGaussHGFun hz_lt).differentiableAt.comp x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- {name}`Complex.regularizedGaussHGFun` composed with four functions complex-differentiable within
{lean}`s` at {lean}`x` is complex-differentiable within {lean}`s` at {lean}`x` when
{lean}`‖fz x‖ < 1`. -/
theorem _root_.DifferentiableWithinAt.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E} {x : E}
    (ha : DifferentiableWithinAt ℂ fa s x) (hb : DifferentiableWithinAt ℂ fb s x)
    (hc : DifferentiableWithinAt ℂ fc s x) (hz : DifferentiableWithinAt ℂ fz s x)
    (hz_lt : ‖fz x‖ < 1) :
    DifferentiableWithinAt ℂ
      (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) s x :=
  (analyticAt_uncurry_regularizedGaussHGFun hz_lt).differentiableAt.comp_differentiableWithinAt x
    (ha.prodMk (hb.prodMk (hc.prodMk hz)))

/-- {name}`Complex.regularizedGaussHGFun` composed with four functions complex-differentiable on
{lean}`s` is complex-differentiable on {lean}`s` when {lean}`‖fz x‖ < 1` on {lean}`s`. -/
theorem _root_.DifferentiableOn.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ} {s : Set E}
    (ha : DifferentiableOn ℂ fa s) (hb : DifferentiableOn ℂ fb s)
    (hc : DifferentiableOn ℂ fc s) (hz : DifferentiableOn ℂ fz s)
    (hz_lt : ∀ x ∈ s, ‖fz x‖ < 1) :
    DifferentiableOn ℂ (fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w)) s :=
  fun x hx => (ha x hx).regularizedGaussHGFun (hb x hx) (hc x hx) (hz x hx) (hz_lt x hx)

/-- {name}`Complex.regularizedGaussHGFun` composed with four complex-differentiable functions is
complex-differentiable everywhere when {lean}`‖fz x‖ < 1` everywhere. -/
theorem _root_.Differentiable.regularizedGaussHGFun {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {fa fb fc fz : E → ℂ}
    (ha : Differentiable ℂ fa) (hb : Differentiable ℂ fb)
    (hc : Differentiable ℂ fc) (hz : Differentiable ℂ fz) (hz_lt : ∀ x, ‖fz x‖ < 1) :
    Differentiable ℂ fun w => Complex.regularizedGaussHGFun (fa w) (fb w) (fc w) (fz w) :=
  fun x => (ha x).regularizedGaussHGFun (hb x) (hc x) (hz x) (hz_lt x)

/-- Regularized three-term contiguous relation raising {lean}`a`, {lean}`b` and {lean}`c` on the
open unit disk:
$`\mathbf{F}(a, b; c; z) = c (1 - z) \mathbf{F}(a + 1, b + 1; c + 1; z) + (c - a)(c - b) z \mathbf{F}(a + 1, b + 1; c + 2; z)`,
for all complex {lean}`a`, {lean}`b`, {lean}`c`. -/
theorem regularizedGaussHGFun_eq_mul_one_sub_mul_add_mul (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z =
      c * (1 - z) * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z +
        (c - a) * (c - b) * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) z := by
  -- Multiplied by `a`, the relation is a combination of the shifts in `a`, `b` and `c`.
  have hmul (a : ℂ) : a * regularizedGaussHGFun a b c z =
      a * (c * (1 - z) * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z +
        (c - a) * (c - b) * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) z) := by
    have h₂ := regularizedGaussHGFun_eq_sub_mul_add_mul b a c hz
    rw [regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm b a,
      regularizedGaussHGFun_symm (b + 1) a] at h₂
    have h₅ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz
    have h₇ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b (c + 1) hz
    rw [show c + 1 + 1 = c + 2 by ring] at h₇
    have h₉ := regularizedGaussHGFun_eq_sub_mul_add_mul a (b + 1) c hz
    linear_combination -(c - a) * h₂ - (c - a) * (c - b) * h₇ + c * h₅ + c * h₉
  -- Both sides are continuous in `a`, so the relation extends from `a ≠ 0` to `a = 0`.
  have hd (k : ℂ) : Differentiable ℂ fun a => regularizedGaussHGFun (a + 1) (b + 1) (c + k) z :=
    Differentiable.regularizedGaussHGFun (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      fun _ => hz
  have hL : Continuous fun a => regularizedGaussHGFun a b c z :=
    (Differentiable.regularizedGaussHGFun differentiable_id (differentiable_const _)
      (differentiable_const _) (differentiable_const _) fun _ => hz).continuous
  have hR : Continuous fun a => c * (1 - z) * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) z +
      (c - a) * (c - b) * z * regularizedGaussHGFun (a + 1) (b + 1) (c + 2) z :=
    (continuous_const.mul (hd 1).continuous).add
      ((((continuous_const.sub continuous_id).mul continuous_const).mul continuous_const).mul
        (hd 2).continuous)
  have hext := hL.ext_on (dense_compl_singleton 0) hR fun a' ha' =>
    mul_left_cancel₀ (Set.mem_compl_singleton_iff.mp ha') (hmul a')
  exact congrFun hext a

/-- *Gauss's hypergeometric equation* (DLMF 15.10.1): on the open unit disk,
$`w = \mathbf{F}(a, b; c; \cdot)` satisfies
$`z (1 - z) w''(z) + (c - (a + b + 1) z) w'(z) - a b w(z) = 0`, for all complex {lean}`a`,
{lean}`b`, {lean}`c`. -/
theorem regularizedGaussHGFun_ode (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (1 - z) * deriv^[2] (regularizedGaussHGFun a b c) z +
      (c - (a + b + 1) * z) * deriv (regularizedGaussHGFun a b c) z -
      a * b * regularizedGaussHGFun a b c z = 0 := by
  have hev : deriv (regularizedGaussHGFun a b c) =ᶠ[𝓝 z]
      fun w => a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    exact deriv_regularizedGaussHGFun a b c (mem_ball_zero_iff.1 hw)
  have h2 : deriv^[2] (regularizedGaussHGFun a b c) z =
      a * b * deriv (regularizedGaussHGFun (a + 1) (b + 1) (c + 1)) z := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hev.deriv_eq, deriv_const_mul]
    exact (analyticAt_regularizedGaussHGFun _ _ _ hz).differentiableAt
  -- With `z 𝐅'(a + 1, b + 1; c + 1) = 𝐅(a + 1, b + 1; c) - c 𝐅(a + 1, b + 1; c + 1)`, the equation
  -- is a combination of the contiguous relations shifting `b` and `c`.
  have h₁ := mul_deriv_regularizedGaussHGFun_add_mul_eq (a + 1) (b + 1) c hz
  have h₂ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b c hz
  have h₃ := regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul (b + 1) a c hz
  have h₄ := regularizedGaussHGFun_eq_sub_mul_add_mul (b + 1) (a + 1) c hz
  rw [regularizedGaussHGFun_symm (b + 1) a, regularizedGaussHGFun_symm (b + 1) (a + 1),
    regularizedGaussHGFun_symm (b + 1 + 1) (a + 1)] at h₃
  rw [regularizedGaussHGFun_symm (b + 1) (a + 1), regularizedGaussHGFun_symm (b + 1) (a + 1),
    regularizedGaussHGFun_symm (b + 1 + 1) (a + 1)] at h₄
  rw [h2, deriv_regularizedGaussHGFun a b c hz]
  linear_combination a * b * (1 - z) * h₁ - a * b * h₂ - a * b * h₃ - a * b * z * h₄


end Complex
