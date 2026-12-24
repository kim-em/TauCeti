/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Generating functions of the matrix elements $`\mathfrak{P}^{\tau}_{mn}(\operatorname{cosh}(t))`
and the degree

For fixed $`\tau \in \mathbb{C}` and real $`n`, $`t`, the functions
$`\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))`, $`k \in \mathbb{Z}`, are the Fourier
coefficients of $`\theta \mapsto A_t(-\theta)^{\tau+n} A_t(\theta)^{\tau-n}`, where
$`A_t(\theta) = \operatorname{cosh}(t/2) + \operatorname{sinh}(t/2) e^{i\theta}`
({name}`TauCeti.SU11.fourierCoeffOn_boostFactor_cpow_mul`). That function is smooth and
$`2\pi`-periodic, so its Fourier series converges absolutely to it. This file draws the consequences
for the matrix elements: their generating function, the sums of a row, and the behaviour under a
change of the degree $`\tau`.

## Main declarations

* {forward}`TauCeti.SU11.hasSum_boostMatrixElement_fourier`: the generating function
  $`\sum_k \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) e^{-ik\theta} = A_t(\theta)^{\tau+n} A_t(-\theta)^{\tau-n}`.
* {forward}`TauCeti.SU11.hasSum_boostMatrixElement_row` and
  {forward}`TauCeti.SU11.hasSum_boostMatrixElement_row_alternating`: the row sums
  $`\sum_k \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) = e^{\tau t}` and
  $`\sum_k (-1)^k \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) = e^{-\tau t}`.
* {forward}`TauCeti.SU11.summable_boostMatrixElement_row`: each row
  $`k \mapsto \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))` is summable.
* {forward}`TauCeti.SU11.hasSum_boostMatrixElement_zero_mul_exp`: in the first column,
  $`\sum_k \mathfrak{P}^{\tau}_{k0}(\operatorname{cosh}(t)) e^{ik\theta} = (\operatorname{cosh}(t) + \operatorname{sinh}(t) \cos(\theta))^{\tau}`
  for every real $`\theta`.
* {forward}`TauCeti.SU11.hasSum_I_zpow_mul_boostMatrixElement` and
  {forward}`TauCeti.SU11.hasSum_neg_I_zpow_mul_boostMatrixElement`: its cases $`\theta = \pm\pi/2`,
  $`\sum_k i^k \mathfrak{P}^{\tau}_{k0}(\operatorname{cosh}(t)) = \sum_k (-i)^k \mathfrak{P}^{\tau}_{k0}(\operatorname{cosh}(t)) = \operatorname{cosh}^{\tau}(t)`.
* {forward}`TauCeti.SU11.hasSum_boostMatrixElement_degree`: the convolution in the degree,
  $`\mathfrak{P}^{\tau_1+\tau_2}_{n_1+n_2+j, n_1+n_2} = \Sigma_k \mathfrak{P}^{\tau_1}_{n_1+k, n_1} \mathfrak{P}^{\tau_2}_{n_2+j-k, n_2}`.
* {forward}`TauCeti.SU11.boostMatrixElement_degree_shift`: the shift of the degree by $`1/2`,
  $`\mathfrak{P}^{\tau+1/2}_{m, n+1/2} = \operatorname{cosh}(t/2) \mathfrak{P}^{\tau}_{m-1/2, n} + \operatorname{sinh}(t/2) \mathfrak{P}^{\tau}_{m+1/2, n}`
  for $`m \in n + 1/2 + \mathbb{Z}`.

## Implementation notes

On the unit circle the generating function is
$`w \mapsto (c + s w^{-1})^{\tau+n} (c + s w)^{\tau-n}` with $`c = \operatorname{cosh}(t/2)`,
$`s = \operatorname{sinh}(t/2)`, which is
$`\theta \mapsto A_t(-\theta)^{\tau+n} A_t(\theta)^{\tau-n}` at $`w = e^{i\theta}`. Its Fourier
coefficients are summable because it is $`C^2` in $`\theta`
({name}`TauCeti.summable_fourierCoeffOn_circleMap_of_contDiff`), so its Fourier series converges at
every point ({name}`TauCeti.hasSum_fourierCoeffOn_circleMap_mul_zpow`); evaluating at
$`w = e^{-i\theta}` gives the generating function, and the row sums are the cases $`\theta = 0`,
$`\theta = \pi`, where $`A_t(0) = e^{t/2}` and $`A_t(\pi) = e^{-t/2}`. The bases have positive real
part, so the powers of the same base add, and the generating function of degree $`\tau_1 + \tau_2`
is the product of those of degrees $`\tau_1` and $`\tau_2`; the convolution is the formula for the
Fourier coefficients of a product ({name}`MeasureTheory.MemLp.hasSum_fourierCoeff_mul`). The shift
of the degree is read off from the integral directly: raising the degree and the second index by
$`1/2` multiplies the integrand by
$`A_t(\theta) = \operatorname{cosh}(t/2) + \operatorname{sinh}(t/2) e^{i\theta}`.

The same targets are formalized, under the same names, in lean-SFVK
({url}`https://github.com/bjbraams/lean-SFVK`, file SFVK/SU11/MatrixElements.lean); the proofs here
were written independently.

## References

* N. Ja. Vilenkin, A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §6.7.1 (6)–(13).
* J. Dieudonné, _Special Functions and Linear Representations of Lie Groups_, CBMS Regional
  Conference Series in Mathematics 42, AMS, 1980, §14 (171)–(172).
-/

public section

noncomputable section

open Complex MeasureTheory intervalIntegral
open scoped Real

namespace TauCeti.SU11

local instance generatingFunctionTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### The generating function on the unit circle -/

/-- The function $`w \mapsto (c + s w^{-1})^{\tau+n} (c + s w)^{\tau-n}`,
$`c = \operatorname{cosh}(t/2)`, $`s = \operatorname{sinh}(t/2)`, whose Fourier coefficients on the
unit circle are $`\mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))`. -/
private def generator (τ : ℂ) (n t : ℝ) (w : ℂ) : ℂ :=
  ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * w⁻¹) ^ (τ + n) *
    ((Real.cosh (t / 2) : ℂ) + Real.sinh (t / 2) * w) ^ (τ - n)

private theorem generator_circleMap (τ : ℂ) (n t θ : ℝ) :
    generator τ n t (circleMap 0 1 θ) =
      boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n) := by
  simp only [generator, circleMap_zero, ofReal_one, one_mul, boostFactor_def, ofReal_neg, neg_mul,
    exp_neg]

private theorem contDiff_generator_circleMap (τ : ℂ) (n t : ℝ) :
    ContDiff ℝ 2 fun θ => generator τ n t (circleMap 0 1 θ) := by
  simpa only [generator_circleMap] using contDiff_boostFactor_cpow_mul τ n t

private theorem fourierCoeffOn_generator_circleMap (τ : ℂ) (n t : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ => generator τ n t (circleMap 0 1 θ)) k =
      boostMatrixElement τ (n + k) n t := by
  simp only [generator_circleMap, fourierCoeffOn_boostFactor_cpow_mul]

/-- *Generating function.*
$`\sum_k \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) e^{-ik\theta} = A_t(\theta)^{\tau+n} A_t(-\theta)^{\tau-n}`,
the series converging for every real {lean}`n`, {lean}`t` and {lean}`θ`. -/
theorem hasSum_boostMatrixElement_fourier (τ : ℂ) (n t θ : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ (n + k) n t * exp (-(((k * θ : ℝ) : ℂ) * I)))
      (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n)) := by
  have hw : exp (-(θ * I)) ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have h := hasSum_fourierCoeffOn_circleMap_mul_zpow (contDiff_generator_circleMap τ n t).continuous
    (summable_fourierCoeffOn_circleMap_of_contDiff (contDiff_generator_circleMap τ n t)) hw
  simp only [fourierCoeffOn_generator_circleMap] at h
  convert h using 1
  · ext k
    rw [← exp_intCast_mul]
    push_cast
    ring_nf
  · simp only [generator, boostFactor_def, ← exp_neg, neg_neg, ofReal_neg, neg_mul]

/-! ### Row sums -/

/-- *Row sum.* $`\sum_k \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) = e^{\tau t}`, the case
$`\theta = 0` of the generating function. -/
theorem hasSum_boostMatrixElement_row (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ (n + k) n t) (exp (τ * t)) := by
  have h := hasSum_boostMatrixElement_fourier τ n t 0
  simp only [mul_zero, ofReal_zero, zero_mul, neg_zero, exp_zero, mul_one,
    boostFactor_zero_right] at h
  rw [← cpow_add _ _ (exp_ne_zero _),
    exp_cpow (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])] at h
  convert h using 2
  ring

/-- *Summability of a row.* For fixed {lean}`τ`, {lean}`n`, {lean}`t`, the matrix elements
$`k \mapsto \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t))` form a summable family. -/
theorem summable_boostMatrixElement_row (τ : ℂ) (n t : ℝ) :
    Summable fun k : ℤ => boostMatrixElement τ (n + k) n t :=
  (hasSum_boostMatrixElement_row τ n t).summable

/-- *Alternating row sum.*
$`\sum_k (-1)^k \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) = e^{-\tau t}`, the case
$`\theta = \pi` of the generating function. -/
theorem hasSum_boostMatrixElement_row_alternating (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => (-1 : ℂ) ^ k * boostMatrixElement τ (n + k) n t)
      (exp (-(τ * t))) := by
  have h := hasSum_boostMatrixElement_fourier τ n t π
  rw [← periodic_boostFactor t (-π), show -π + 2 * π = π by ring, boostFactor_pi,
    ← cpow_add _ _ (exp_ne_zero _),
    exp_cpow (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])] at h
  convert h using 1
  · ext k
    rw [mul_comm, show -(((k * π : ℝ) : ℂ) * I) = ((-k : ℤ) : ℂ) * (π * I) by push_cast; ring,
      exp_intCast_mul, exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  · congr 1
    ring

/-- *First column.* At second index zero the generating function is a principal power of
$`\operatorname{cosh}(t) + \operatorname{sinh}(t) \cos(\theta)`:
$`\sum_k \mathfrak{P}^{\tau}_{k0}(\operatorname{cosh}(t)) e^{ik\theta} = (\operatorname{cosh}(t) + \operatorname{sinh}(t) \cos(\theta))^{\tau}`
for every real {lean}`θ`. -/
theorem hasSum_boostMatrixElement_zero_mul_exp (τ : ℂ) (t θ : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ k 0 t * exp (k * θ * I))
      (((Real.cosh t + Real.sinh t * Real.cos θ : ℝ) : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_fourier τ 0 t (-θ)
  simp only [zero_add, ofReal_zero, add_zero, sub_zero, neg_neg] at h
  rw [mul_comm (boostFactor t (-θ) ^ τ), boostFactor_cpow_mul_boostFactor_neg_cpow] at h
  refine h.congr_fun fun k => ?_
  push_cast
  ring_nf

/-- *First column at $`\theta = \pi/2`.*
$`\sum_k i^k \mathfrak{P}^{\tau}_{k0}(\operatorname{cosh}(t)) = \operatorname{cosh}^{\tau}(t)`, the
case $`\theta = \pi/2` of {name}`hasSum_boostMatrixElement_zero_mul_exp`. -/
theorem hasSum_I_zpow_mul_boostMatrixElement (τ : ℂ) (t : ℝ) :
    HasSum (fun k : ℤ => I ^ k * boostMatrixElement τ k 0 t) (((Real.cosh t : ℝ) : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_zero_mul_exp τ t (π / 2)
  simp only [Real.cos_pi_div_two, mul_zero, add_zero] at h
  refine h.congr_fun fun k => ?_
  rw [mul_comm, show (k : ℂ) * ((π / 2 : ℝ) : ℂ) * I = k * (π / 2 * I) by push_cast; ring,
    exp_intCast_mul, exp_pi_div_two_mul_I]

/-- *First column at $`\theta = -\pi/2`.*
$`\sum_k (-i)^k \mathfrak{P}^{\tau}_{k0}(\operatorname{cosh}(t)) = \operatorname{cosh}^{\tau}(t)`,
the case $`\theta = -\pi/2` of {name}`hasSum_boostMatrixElement_zero_mul_exp`. -/
theorem hasSum_neg_I_zpow_mul_boostMatrixElement (τ : ℂ) (t : ℝ) :
    HasSum (fun k : ℤ => (-I) ^ k * boostMatrixElement τ k 0 t) (((Real.cosh t : ℝ) : ℂ) ^ τ) := by
  have h := hasSum_boostMatrixElement_zero_mul_exp τ t (-(π / 2))
  simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, add_zero] at h
  refine h.congr_fun fun k => ?_
  rw [mul_comm, show (k : ℂ) * ((-(π / 2) : ℝ) : ℂ) * I = k * (-π / 2 * I) by push_cast; ring,
    exp_intCast_mul, exp_neg_pi_div_two_mul_I]

/-! ### The degree -/

/-- The generating functions multiply: the bases have positive real part, so their powers add. -/
private theorem generator_mul_generator_circleMap (τ₁ τ₂ : ℂ) (n₁ n₂ t θ : ℝ) :
    generator τ₁ n₁ t (circleMap 0 1 θ) * generator τ₂ n₂ t (circleMap 0 1 θ) =
      generator (τ₁ + τ₂) (n₁ + n₂) t (circleMap 0 1 θ) := by
  simp only [generator_circleMap]
  rw [show τ₁ + τ₂ + ((n₁ + n₂ : ℝ) : ℂ) = (τ₁ + n₁) + (τ₂ + n₂) by push_cast; ring,
    show τ₁ + τ₂ - ((n₁ + n₂ : ℝ) : ℂ) = (τ₁ - n₁) + (τ₂ - n₂) by push_cast; ring,
    cpow_add (τ₁ + n₁) (τ₂ + n₂) (boostFactor_ne_zero t (-θ)),
    cpow_add (τ₁ - n₁) (τ₂ - n₂) (boostFactor_ne_zero t θ)]
  ring

/-- *Convolution in the degree.*
$`\mathfrak{P}^{\tau_1+\tau_2}_{n_1+n_2+j, n_1+n_2}(\operatorname{cosh}(t)) = \sum_k \mathfrak{P}^{\tau_1}_{n_1+k, n_1}(\operatorname{cosh}(t)) \mathfrak{P}^{\tau_2}_{n_2+j-k, n_2}(\operatorname{cosh}(t))`
for real {lean}`n₁`, {lean}`n₂`, {lean}`t` and $`j \in \mathbb{Z}`. -/
theorem hasSum_boostMatrixElement_degree (τ₁ τ₂ : ℂ) (n₁ n₂ : ℝ) (j : ℤ) (t : ℝ) :
    HasSum (fun k : ℤ => boostMatrixElement τ₁ (n₁ + k) n₁ t *
        boostMatrixElement τ₂ (n₂ + (j - k : ℤ)) n₂ t)
      (boostMatrixElement (τ₁ + τ₂) (n₁ + n₂ + j) (n₁ + n₂) t) := by
  -- The generating functions as functions on the circle `ℝ / 2πℤ`.
  set F : ℂ → ℝ → AddCircle (2 * π) → ℂ := fun τ n x => generator τ n t (AddCircle.toCircle x)
  have hcoeff (τ : ℂ) (n : ℝ) (k : ℤ) :
      AddCircle.fourierCoeff (F τ n) k = boostMatrixElement τ (n + k) n t := by
    rw [fourierCoeff_comp_toCircle, fourierCoeffOn_generator_circleMap]
  have hL2 (τ : ℂ) (n : ℝ) : MemLp (F τ n) 2 AddCircle.haarAddCircle :=
    ContinuousMap.memLp AddCircle.haarAddCircle ℂ
      ⟨F τ n, continuous_comp_toCircle (contDiff_generator_circleMap τ n t).continuous⟩
  have hmul : F τ₁ n₁ * F τ₂ n₂ = F (τ₁ + τ₂) (n₁ + n₂) := by
    ext x
    induction x using QuotientAddGroup.induction_on with | H θ => ?_
    simp only [F, Pi.mul_apply, coe_toCircle_coe_eq_circleMap, generator_mul_generator_circleMap]
  have h := (hL2 τ₁ n₁).hasSum_fourierCoeff_mul (hL2 τ₂ n₂) j
  simpa only [hmul, hcoeff] using h

/-- *Shift of the degree by $`1/2`.* For real {lean}`n`, {lean}`t` and $`k \in \mathbb{Z}`,
$`\mathfrak{P}^{\tau+1/2}_{n+1/2+k, n+1/2}(\operatorname{cosh}(t))` equals
$`\operatorname{cosh}(t/2) \mathfrak{P}^{\tau}_{n+k,n}(\operatorname{cosh}(t)) + \operatorname{sinh}(t/2) \mathfrak{P}^{\tau}_{n+1+k,n}(\operatorname{cosh}(t))`.
-/
theorem boostMatrixElement_degree_shift (τ : ℂ) (n : ℝ) (k : ℤ) (t : ℝ) :
    boostMatrixElement (τ + 1 / 2) (n + 1 / 2 + k) (n + 1 / 2) t =
      Real.cosh (t / 2) * boostMatrixElement τ (n + k) n t +
        Real.sinh (t / 2) * boostMatrixElement τ (n + 1 + k) n t := by
  have hint (m : ℝ) : IntervalIntegrable (fun θ : ℝ =>
      boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) * exp (((m - n : ℝ) : ℂ) * θ * I))
      volume 0 (2 * π) :=
    (((contDiff_boostFactor_cpow t _ (k := 0)).continuous.mul
      ((contDiff_boostFactor_cpow t _ (k := 0)).continuous.comp continuous_neg)).mul
        (by fun_prop)).intervalIntegrable _ _
  -- Raising `τ` and `n` by `1/2` multiplies the integrand by
  -- `A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`.
  have hpt (θ : ℝ) :
      boostFactor t θ ^ (τ + 1 / 2 + ((n + 1 / 2 : ℝ) : ℂ)) *
          boostFactor t (-θ) ^ (τ + 1 / 2 - ((n + 1 / 2 : ℝ) : ℂ)) *
          exp (((n + 1 / 2 + k - (n + 1 / 2) : ℝ) : ℂ) * θ * I) =
        Real.cosh (t / 2) * (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) *
            exp (((n + k - n : ℝ) : ℂ) * θ * I)) +
          Real.sinh (t / 2) * (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) *
            exp (((n + 1 + k - n : ℝ) : ℂ) * θ * I)) := by
    rw [show τ + 1 / 2 + ((n + 1 / 2 : ℝ) : ℂ) = τ + n + 1 by push_cast; ring,
      show τ + 1 / 2 - ((n + 1 / 2 : ℝ) : ℂ) = τ - n by push_cast; ring,
      show ((n + 1 / 2 + k - (n + 1 / 2) : ℝ) : ℂ) = ((n + k - n : ℝ) : ℂ) by congr 1; ring,
      show ((n + 1 + k - n : ℝ) : ℂ) * θ * I = ((n + k - n : ℝ) : ℂ) * θ * I + θ * I by
        push_cast; ring,
      exp_add, cpow_add _ _ (boostFactor_ne_zero t θ), cpow_one]
    linear_combination (boostFactor t θ ^ (τ + n) * boostFactor t (-θ) ^ (τ - n) *
      exp (((n + k - n : ℝ) : ℂ) * θ * I)) * boostFactor_def t θ
  rw [boostMatrixElement_def, integral_congr fun θ _ => hpt θ,
    intervalIntegral.integral_add ((hint _).const_mul _) ((hint _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    boostMatrixElement_def, boostMatrixElement_def]
  ring

end TauCeti.SU11
