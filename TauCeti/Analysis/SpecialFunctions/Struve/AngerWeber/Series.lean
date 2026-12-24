/-
Copyright (c) 2026 Bastiaan J Braams and Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, Tau Ceti
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Sin.PowMoments
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series of the Anger and Weber functions, and the Anger function at integer orders

With the entire series
$`S_1(\nu, z) = \mathbf{F}_{12}(1 + \nu/2, 1 - \nu/2; -z^2/4) = \sum_k (-1)^k (z/2)^{2k} / (\Gamma(k + 1 + \nu/2) \Gamma(k + 1 - \nu/2))`
and
$`S_2(\nu, z) = (z/2) \mathbf{F}_{12}(3/2 + \nu/2, 3/2 - \nu/2; -z^2/4) = \sum_k (-1)^k (z/2)^{2k+1} / (\Gamma(k + 3/2 + \nu/2) \Gamma(k + 3/2 - \nu/2))`
(DLMF 11.10.10–11.10.11), where $`\mathbf{F}_{12}(b_1, b_2; x)` is the regularized hypergeometric
function {forward_lean}`Complex.regularizedHGFun {1} {b₁, b₂} x`, the Anger and Weber functions are

$`\mathbf{J}_\nu(z) = \cos(\pi\nu/2) S_1(\nu, z) + \sin(\pi\nu/2) S_2(\nu, z)`,
$`\mathbf{E}_\nu(z) = \sin(\pi\nu/2) S_1(\nu, z) - \cos(\pi\nu/2) S_2(\nu, z)`

for all complex $`\nu` and $`z` (DLMF 11.10.8–11.10.9). At an integer order $`n` the Anger function
is the Bessel function: $`\mathbf{J}_n(z) = J_n(z)` (DLMF 11.10.29).

## Main results

* {forward}`Complex.angerJ_eq_regularizedHGFun`, {forward}`Complex.weberE_eq_regularizedHGFun`: the
  series DLMF 11.10.8–11.10.11.
* {forward}`Complex.hasSum_weberE`: the combined power series at every complex order and argument.
* {forward}`Complex.hasDerivAt_weberE_order_zero`: the order derivative at zero (DLMF 11.10.28).
* {forward}`Complex.angerJ_intCast`: $`\mathbf{J}_n(z) = J_n(z)` for $`n \in \mathbb{Z}` (DLMF
  11.10.29), with the forms {forward}`Complex.angerJ_natCast`, {forward}`Complex.angerJ_ofNat`,
  {forward}`Complex.angerJ_zero_left` and {forward}`Complex.angerJ_one_left` for natural, numeral,
  zero and unit orders.

## Implementation notes

The series come from expanding $`\cos(z \sin \theta)` and $`\sin(z \sin \theta)` in powers of
$`\sin \theta` and integrating termwise against $`\cos \nu\theta` and $`\sin \nu\theta`, with the
sine-power moments of
{module}`TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Sin.PowMoments` and the series
{name}`Complex.hasSum_regularizedHGFun_one_pair`. The integer order follows from Bessel's integral
$`\int_0^{2\pi} e^{i(n\theta - z \sin \theta)} \, d\theta = 2\pi J_n(z)`
({name}`Complex.integral_exp_mul_sub_mul_sin_mul_I`) and the full-period integral DLMF 11.10.3.

The series are adapted from the source's Anger series theorem, the source's Weber series theorem,
{forward}`Complex.integral_mul_cos_mul_sin` and {forward}`Complex.integral_mul_sin_mul_sin` in the
file DLMF/Struve/AngerWeber/IntegralAndSeries.lean of B. Braams' lean-DLMF (Apache-2.0). The
combined Weber series interleaves these series. The order-zero derivative follows the source's
statement of that derivative in the companion file DLMF/Struve/AngerWeber/LommelConnections.lean;
its proof here differentiates {name}`Complex.weberE_neg`.

## References

* NIST _Digital Library of Mathematical Functions_, §11.10, {url}`https://dlmf.nist.gov/11.10`.
* G. N. Watson, _A Treatise on the Theory of Bessel Functions_, 2nd ed., Cambridge University
  Press, 1944, §10.1.
-/

public section

noncomputable section

open MeasureTheory
open scoped Nat Real

namespace Complex

/-- $`\int_0^\pi g(\theta) \cos(z \sin \theta) \, d\theta` equals
$`\pi T \mathbf{F}_{12}(1 + \nu/2, 1 - \nu/2; -z^2/4)`
when the even sine-power moments of {lean}`g` are {lean}`T` times those of $`\cos \nu\theta` without
the factor $`\cos(\pi\nu/2)`. -/
private theorem integral_mul_cos_mul_sin {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    {ν T : ℂ}
    (hmom : ∀ k : ℕ, ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ (2 * k) * g θ =
      π * (2 * k)! / 2 ^ (2 * k) * T *
        ((Gamma (1 + ((2 * k : ℕ) + ν) / 2))⁻¹ * (Gamma (1 + ((2 * k : ℕ) - ν) / 2))⁻¹))
    (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, g θ * cos (z * Real.sin θ) =
      π * T * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) := by
  have hS := hg.hasSum_integral_pow_mul Real.continuous_sin.continuousOn
    (c := fun k => (-1) ^ k * z ^ (2 * k) / ((2 * k)! : ℂ)) (fun k => 2 * k)
    fun θ _ => (hasSum_cos (z * Real.sin θ)).congr_fun fun k => by ring
  simp_rw [hmom] at hS
  refine hS.unique (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left (π * T)).congr_fun
    fun k => ?_)
  have hf : (((2 * k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- The Gamma arguments of the moments, in the form `k + b` of the hypergeometric series.
  have e₁ : 1 + (((2 * k : ℕ) : ℂ) + ν) / 2 = k + (1 + ν / 2) := by push_cast; ring
  have e₂ : 1 + (((2 * k : ℕ) : ℂ) - ν) / 2 = k + (1 - ν / 2) := by push_cast; ring
  rw [e₁, e₂, div_pow]
  field_simp

/-- $`\int_0^\pi g(\theta) \sin(z \sin \theta) \, d\theta` equals
$`\pi T (z/2) \mathbf{F}_{12}(3/2 + \nu/2, 3/2 - \nu/2; -z^2/4)`
when the odd sine-power moments of {lean}`g` are {lean}`T` times those of $`\cos \nu\theta` without
the factor $`\cos(\pi\nu/2)`. -/
private theorem integral_mul_sin_mul_sin {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 π)
    {ν T : ℂ}
    (hmom : ∀ k : ℕ, ∫ θ in (0 : ℝ)..π, (Real.sin θ : ℂ) ^ (2 * k + 1) * g θ =
      π * (2 * k + 1)! / 2 ^ (2 * k + 1) * T *
        ((Gamma (1 + ((2 * k + 1 : ℕ) + ν) / 2))⁻¹ * (Gamma (1 + ((2 * k + 1 : ℕ) - ν) / 2))⁻¹))
    (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, g θ * sin (z * Real.sin θ) =
      π * T * (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have hS := hg.hasSum_integral_pow_mul Real.continuous_sin.continuousOn
    (c := fun k => (-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) (fun k => 2 * k + 1)
    fun θ _ => (hasSum_sin (z * Real.sin θ)).congr_fun fun k => by ring
  simp_rw [hmom] at hS
  refine hS.unique (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left (z / 2)).mul_left
    (π * T) |>.congr_fun fun k => ?_)
  have hf : (((2 * k + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- The Gamma arguments of the moments, in the form `k + b` of the hypergeometric series.
  have e₁ : 1 + (((2 * k + 1 : ℕ) : ℂ) + ν) / 2 = k + (3 / 2 + ν / 2) := by push_cast; ring
  have e₂ : 1 + (((2 * k + 1 : ℕ) : ℂ) - ν) / 2 = k + (3 / 2 - ν / 2) := by push_cast; ring
  rw [e₁, e₂, div_pow]
  field_simp
  ring

/-- The power series of the Anger function (DLMF 11.10.8, 11.10.10–11.10.11): for all complex
{lean}`ν` and {lean}`z`,
$`\mathbf{J}_\nu(z) = \cos(\pi\nu/2) S_1(\nu, z) + \sin(\pi\nu/2) S_2(\nu, z)` with
$`S_1(\nu, z) = \mathbf{F}_{12}(1 + \nu/2, 1 - \nu/2; -z^2/4)` and
$`S_2(\nu, z) = (z/2) \mathbf{F}_{12}(3/2 + \nu/2, 3/2 - \nu/2; -z^2/4)`.
-/
theorem angerJ_eq_regularizedHGFun (ν z : ℂ) :
    angerJ ν z = cos (π * ν / 2) * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) +
      sin (π * ν / 2) *
        (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have h₁ := integral_mul_cos_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k => integral_sin_pow_mul_cos_mul ν (2 * k)) z
  have h₂ := integral_mul_sin_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k => integral_sin_pow_mul_sin_mul ν (2 * k + 1)) z
  have hsplit : ∫ θ in (0 : ℝ)..π, cos (ν * θ - z * Real.sin θ) =
      (∫ θ in (0 : ℝ)..π, cos (ν * θ) * cos (z * Real.sin θ)) +
        ∫ θ in (0 : ℝ)..π, sin (ν * θ) * sin (z * Real.sin θ) := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun θ _ => cos_sub _ _
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [angerJ_def, hsplit, h₁, h₂]
  field_simp

/-- The power series of the Weber function (DLMF 11.10.9, 11.10.10–11.10.11): for all complex
{lean}`ν` and {lean}`z`,
$`\mathbf{E}_\nu(z) = \sin(\pi\nu/2) S_1(\nu, z) - \cos(\pi\nu/2) S_2(\nu, z)` with
$`S_1(\nu, z) = \mathbf{F}_{12}(1 + \nu/2, 1 - \nu/2; -z^2/4)` and
$`S_2(\nu, z) = (z/2) \mathbf{F}_{12}(3/2 + \nu/2, 3/2 - \nu/2; -z^2/4)`.
-/
theorem weberE_eq_regularizedHGFun (ν z : ℂ) :
    weberE ν z = sin (π * ν / 2) * regularizedHGFun {1} {1 + ν / 2, 1 - ν / 2} (-z ^ 2 / 4) -
      cos (π * ν / 2) *
        (z / 2 * regularizedHGFun {1} {3 / 2 + ν / 2, 3 / 2 - ν / 2} (-z ^ 2 / 4)) := by
  have h₁ := integral_mul_cos_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k => integral_sin_pow_mul_sin_mul ν (2 * k)) z
  have h₂ := integral_mul_sin_mul_sin (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun k => integral_sin_pow_mul_cos_mul ν (2 * k + 1)) z
  have hsplit : ∫ θ in (0 : ℝ)..π, sin (ν * θ - z * Real.sin θ) =
      (∫ θ in (0 : ℝ)..π, sin (ν * θ) * cos (z * Real.sin θ)) -
        ∫ θ in (0 : ℝ)..π, cos (ν * θ) * sin (z * Real.sin θ) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun θ _ => sin_sub _ _
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [weberE_def, hsplit, h₁, h₂]
  field_simp

/-- At an integer order the Anger function is the Bessel function (DLMF 11.10.29):
$`\mathbf{J}_n(z) = J_n(z)` for every $`n \in \mathbb{Z}` and every complex {lean}`z`. -/
@[simp]
theorem angerJ_intCast (n : ℤ) (z : ℂ) : angerJ n z = besselJ n z := by
  -- `2 cos ψ = e^{iψ} + e^{−iψ}` with `ψ(θ) = nθ − z sin θ`, and `−ψ` is the phase at `(−n, −z)`.
  have hc (θ : ℝ) : cos (n * θ - z * Real.sin θ) = 2⁻¹ * (exp ((n * θ - z * Real.sin θ) * I) +
      exp ((((-n : ℤ) : ℂ) * θ - -z * Real.sin θ) * I)) := by
    have hψ : ((-n : ℤ) : ℂ) * θ - -z * Real.sin θ = -(n * θ - z * Real.sin θ) := by
      push_cast; ring
    rw [hψ, ← two_cos]
    ring
  have hcos : ∫ θ in (0 : ℝ)..2 * π, cos (n * θ - z * Real.sin θ) = 2 * π * besselJ n z := by
    simp only [hc, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_exp_mul_sub_mul_sin_mul_I,
      integral_exp_mul_sub_mul_sin_mul_I, Int.cast_neg, besselJ_neg_comm, neg_neg]
    ring
  -- DLMF 11.10.3 at an integer order: `cos 2πn = 1` and `sin 2πn = 0`.
  have h3 := integral_zero_two_pi_cos_mul_sub_mul_sin n z
  have ec : (2 * π * n : ℂ) = n * (2 * π) := by ring
  have es : (n * (2 * π) : ℂ) = (2 * n : ℤ) * π := by push_cast; ring
  rw [hcos, ec, cos_int_mul_two_pi, es, sin_int_mul_pi] at h3
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  linear_combination (norm := (field_simp; ring)) -(2 * π : ℂ)⁻¹ * h3

/-- At a natural order the Anger function is the Bessel function: $`\mathbf{J}_n(z) = J_n(z)`. -/
@[simp]
theorem angerJ_natCast (n : ℕ) (z : ℂ) : angerJ n z = besselJ n z := by
  exact_mod_cast angerJ_intCast n z

/-- At a numeral order the Anger function is the Bessel function: $`\mathbf{J}_n(z) = J_n(z)`. -/
@[simp]
theorem angerJ_ofNat (n : ℕ) [n.AtLeastTwo] (z : ℂ) :
    angerJ ofNat(n) z = besselJ ofNat(n) z :=
  angerJ_natCast n z

/-- At order zero the Anger function is the Bessel function: $`\mathbf{J}_0(z) = J_0(z)`. -/
@[simp]
theorem angerJ_zero_left (z : ℂ) : angerJ 0 z = besselJ 0 z := by
  exact_mod_cast angerJ_natCast 0 z

/-- At order one the Anger function is the Bessel function: $`\mathbf{J}_1(z) = J_1(z)`. -/
@[simp]
theorem angerJ_one_left (z : ℂ) : angerJ 1 z = besselJ 1 z := by
  exact_mod_cast angerJ_natCast 1 z

/-- The combined power series of the Weber function: for all complex {lean}`ν` and {lean}`z`,
$`\mathbf{E}_{\nu}(z) = \sum_j \sin(\pi(\nu - j)/2) (z/2)^j / (\Gamma(1 + (j + \nu)/2) \Gamma(1 + (j - \nu)/2))`.
-/
theorem hasSum_weberE (ν z : ℂ) :
    HasSum (fun j : ℕ => sin (π * (ν - j) / 2) * (z / 2) ^ j /
      (Gamma (1 + (j + ν) / 2) * Gamma (1 + (j - ν) / 2))) (weberE ν z) := by
  rw [weberE_eq_regularizedHGFun, sub_eq_add_neg]
  refine HasSum.even_add_odd (((hasSum_regularizedHGFun_one_pair _ _ z).mul_left
    (sin (π * ν / 2))).congr_fun fun k => ?_) ((((hasSum_regularizedHGFun_one_pair _ _ z).mul_left
      (z / 2)).mul_left (cos (π * ν / 2))).neg.congr_fun fun k => ?_)
  · -- The sine argument must be a shift by `kπ` for `sin_antiperiodic.sub_nat_mul_eq`.
    have harg : π * (ν - ((2 * k : ℕ) : ℂ)) / 2 = π * ν / 2 - k * π := by push_cast; ring
    have hΓ₁ : 1 + (((2 * k : ℕ) : ℂ) + ν) / 2 = k + (1 + ν / 2) := by push_cast; ring
    have hΓ₂ : 1 + (((2 * k : ℕ) : ℂ) - ν) / 2 = k + (1 - ν / 2) := by push_cast; ring
    rw [harg, sin_antiperiodic.sub_nat_mul_eq, hΓ₁, hΓ₂]
    ring
  · -- The additional half-period makes `sin_sub_pi_div_two` produce the cosine term.
    have harg : π * (ν - ((2 * k + 1 : ℕ) : ℂ)) / 2 = π * ν / 2 - π / 2 - k * π := by
      push_cast
      ring
    have hΓ₁ : 1 + (((2 * k + 1 : ℕ) : ℂ) + ν) / 2 = k + (3 / 2 + ν / 2) := by push_cast; ring
    have hΓ₂ : 1 + (((2 * k + 1 : ℕ) : ℂ) - ν) / 2 = k + (3 / 2 - ν / 2) := by push_cast; ring
    rw [harg, sin_antiperiodic.sub_nat_mul_eq, sin_sub_pi_div_two, hΓ₁, hΓ₂]
    ring

/-- The derivative of the Weber function in the order at $`\nu = 0` (DLMF 11.10.28):
$`\partial\mathbf{E}_{\nu}(z)/\partial\nu = (\pi/2) J_0(z)` at $`\nu = 0`, for every complex
{lean}`z`. -/
theorem hasDerivAt_weberE_order_zero (z : ℂ) :
    HasDerivAt (fun ν => weberE ν z) (π / 2 * besselJ 0 z) 0 := by
  have hJ := hasDerivAt_angerJ_order z 0
  have hE := hasDerivAt_weberE_order z 0
  have hπ := (hasDerivAt_id (0 : ℂ)).const_mul (π : ℂ)
  have hd := (hE.comp_of_eq (h := fun ν : ℂ => -ν) (0 : ℂ)
    (hasDerivAt_id (0 : ℂ)).neg (neg_zero.symm)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ν => (weberE_neg ν z).symm)
  have he := ((hπ.ccos.mul hE).sub (hπ.csin.mul hJ)).unique hd
  simp only [id, mul_zero, cos_zero, sin_zero, neg_zero, zero_mul, one_mul, zero_add,
    add_zero, mul_one, angerJ_zero_left] at he
  convert hE using 1
  linear_combination -he / 2

end Complex
