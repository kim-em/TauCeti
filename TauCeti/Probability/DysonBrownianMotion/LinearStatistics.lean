/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.Probability.DysonBrownianMotion.Lyapunov
public import TauCeti.Probability.Process.EmpiricalMeasure
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Basic.Complex.OfRealSub
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dyson generator on linear statistics of the empirical measure

For a configuration $`x : \operatorname{Fin}(n) \to \mathbb{R}` with empirical measure
$`L_x = n^{-1} \sum_i \delta_{x_i}` and a test function $`f`, the drift that Itô's formula attaches
to the linear statistic $`\langle f, L_x \rangle = n^{-1} \sum_i f(x_i)` along the Dyson system is
{name}`TauCeti.Probability.dysonGenerator` β n applied to $`\langle f, L_\cdot \rangle`. This file
computes it. In divided-difference form it is
$`(\beta n^2)^{-1} \sum_i f''(x_i) + n^{-2} \sum_{i < j} (f'(x_i) - f'(x_j)) / (x_i - x_j)`
({forward (full := TauCeti.Probability.dysonGenerator_integral_empiricalMeasureOfFintype)}`dysonGenerator_integral_empiricalMeasureOfFintype`),
for every configuration, coincident coordinates included. The double sum is half the integral of the
divided difference of $`f'` over the off-diagonal part of $`L_x \otimes L_x`, the form in which it
enters the limiting weak equation.

For the resolvent kernel $`f (t) = (t - z)^{-1}` with $`z` off the real axis, the statistic is the
resolvent transform $`m_x(z) = \int (t - z)^{-1} \, dL_x(t)`, and at a configuration with distinct
coordinates the partial-fraction identity
$`((x_j - z)^{-2} - (x_i - z)^{-2}) / (x_i - x_j) = ((x_i - z)^{-1} + (x_j - z)^{-1}) (x_i - z)^{-1} (x_j - z)^{-1}`
turns the drift into
$`m_x(z) \, \partial_z m_x(z) + (2 / \beta - 1) \, n^{-1} \int (t - z)^{-3} \, dL_x(t)`
({forward (full := TauCeti.Probability.dysonGenerator_resolventTransform_empiricalMeasureOfFintype)}`dysonGenerator_resolventTransform_empiricalMeasureOfFintype`).
The first term is the drift of the complex Burgers equation $`\partial_t m = m \, \partial_z m` of
{name (scope := "TauCeti.Probability.DysonBrownianMotion.Burgers")}`TauCeti.Probability.IsBurgersFlow`.
The second vanishes for $`\beta = 2` and its norm is at most
$`|2 / \beta - 1| \, n^{-1} \, |\operatorname{Im} z|^{-3}`
({forward (full := TauCeti.Probability.abs_dysonGenerator_resolventTransform_empiricalMeasureOfFintype_sub_le)}`abs_dysonGenerator_resolventTransform_empiricalMeasureOfFintype_sub_le`),
so the drift of the empirical resolvent transform is the Burgers drift up to an error of order
$`n^{-1}`, uniformly in the configuration. Since the generator takes real values, these statements
are made after applying an arbitrary real-linear functional $`\ell`, a continuous
$`\mathbb{R}`-linear map from $`\mathbb{C}` to $`\mathbb{R}`, such as the real or imaginary part.

## Main results

* {forward}`TauCeti.Probability.dysonGenerator_integral_empiricalMeasureOfFintype`: the generator of
  a linear statistic, in divided-difference form.
* {forward}`TauCeti.Probability.dysonGenerator_resolventTransform_empiricalMeasureOfFintype`: the
  generator of the empirical resolvent transform is the Burgers drift plus a correction of order
  $`n^{-1}`.
* {forward}`TauCeti.Probability.abs_dysonGenerator_resolventTransform_empiricalMeasureOfFintype_sub_le`:
  the bound $`\|\ell\| \, |2 / \beta - 1| \, n^{-1} \, |\operatorname{Im} z|^{-3}` on that
  correction after applying $`\mathcal{l}`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press, 2010, §4.3.2.
* L. C. G. Rogers, Z. Shi, _Interacting Brownian particles and the Wigner law_, Probab. Theory
  Related Fields 95 (1993), 555–570.
-/

public section

open MeasureTheory Filter Topology
open ContinuousLinearMap (proj)

namespace TauCeti.Probability

variable {β : ℝ} {n : ℕ}

/-- The partial-fraction identity behind the Burgers drift: for distinct coordinates, summing
$`((x_j - z)^{-2} - (x_i - z)^{-2}) / (x_i - x_j)` over the pairs $`i < j` gives
$`\left(\sum_i (x_i - z)^{-1}\right) \left(\sum_i (x_i - z)^{-2}\right) - \sum_i (x_i - z)^{-3}`,
written with the resolvent kernel {lean}`∀ t : ℝ, resolvent z t = ((t : ℂ) - z)⁻¹`. -/
private theorem sum_sum_Ioi_smul_resolvent_sq_sub_resolvent_sq {z : ℂ} (hz : z.im ≠ 0)
    {x : Fin n → ℝ} (hx : Function.Injective x) :
    ∑ i, ∑ j ∈ Finset.Ioi i,
        (x i - x j)⁻¹ • (resolvent z (x j) ^ 2 - resolvent z (x i) ^ 2) =
      (∑ i, resolvent z (x i)) * (∑ i, resolvent z (x i) ^ 2) - ∑ i, resolvent z (x i) ^ 3 := by
  have hpair (i j : Fin n) (hij : i ≠ j) :
      (x i - x j)⁻¹ • (resolvent z (x j) ^ 2 - resolvent z (x i) ^ 2) =
        (resolvent z (x i) + resolvent z (x j)) * resolvent z (x i) * resolvent z (x j) := by
    have hxij : (x i : ℂ) - x j ≠ 0 := by exact_mod_cast sub_ne_zero.2 (hx.ne hij)
    have hi := Complex.ofReal_sub_ne_zero_of_im_ne_zero hz (x i)
    have hj := Complex.ofReal_sub_ne_zero_of_im_ne_zero hz (x j)
    rw [Complex.real_smul, Complex.resolvent_real_eq_inv, Complex.resolvent_real_eq_inv]
    push_cast
    field_simp
    ring
  have hsum : ∑ i, ∑ j ∈ Finset.Ioi i,
        (x i - x j)⁻¹ • (resolvent z (x j) ^ 2 - resolvent z (x i) ^ 2) =
      ∑ i, ∑ j ∈ Finset.Ioi i,
        (resolvent z (x i) + resolvent z (x j)) * resolvent z (x i) * resolvent z (x j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
      hpair i j (Finset.mem_Ioi.1 hj).ne
  rw [hsum, Finset.sum_mul_sum_sq_eq_sum_pow_three_add_sum_sum_Ioi, add_sub_cancel_left]

variable [NeZero n]

/-- *The Dyson generator on a linear statistic of the empirical measure.* If {lean}`f` has
derivative {lean}`f'` near each coordinate of {lean}`x` and {lean}`f'` has derivative $`f'' (x_i)`
at $`x_i`, then the generator of $`y \mapsto \int f \, dL_y = n^{-1} \sum_i f(y_i)` at {lean}`x` is
$`(\beta n^2)^{-1} \sum_i f''(x_i) + n^{-2} \sum_{i < j} (f'(x_i) - f'(x_j)) / (x_i - x_j)`.
Coincident coordinates are allowed: their pairs contribute $`0`, as they do to {name}`dysonDrift`.
-/
theorem dysonGenerator_integral_empiricalMeasureOfFintype {f f' f'' : ℝ → ℝ} {x : Fin n → ℝ}
    (hf : ∀ i, ∀ᶠ y in 𝓝 (x i), HasDerivAt f (f' y) y)
    (hf' : ∀ i, HasDerivAt f' (f'' (x i)) (x i)) :
    dysonGenerator β n (fun y ↦ ∫ t, f t ∂(empiricalMeasureOfFintype y : Measure ℝ)) x =
      (β * n ^ 2)⁻¹ * ∑ i, f'' (x i) +
        ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, (f' (x i) - f' (x j)) * (x i - x j)⁻¹ := by
  have hF : (fun y : Fin n → ℝ ↦ ∫ t, f t ∂(empiricalMeasureOfFintype y : Measure ℝ)) =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i, f (y i) := by
    funext y
    rw [integral_empiricalMeasureOfFintype_of_measurableSingletonClass]
    simp
  have hev : ∀ᶠ y in 𝓝 x, ∀ i, HasDerivAt f (f' (y i)) (y i) :=
    eventually_all.2 fun i ↦ ((continuous_apply i).tendsto x).eventually (hf i)
  rw [hF, dysonGenerator_eq_of_hasFDerivAt (g := fun i y ↦ (n : ℝ)⁻¹ * f' (y i))
    (g' := fun i ↦ ((n : ℝ)⁻¹ * f'' (x i)) • (proj i : (Fin n → ℝ) →L[ℝ] ℝ))
    (hev.mono fun y hy ↦ ?_) fun i ↦ ?_]
  · have hdrift : ∑ i, dysonDrift n x i * ((n : ℝ)⁻¹ * f' (x i)) =
        (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ *
          ∑ i, ∑ j ∈ Finset.Ioi i, (f' (x i) - f' (x j)) * (x i - x j)⁻¹) := by
      simp_rw [mul_comm (dysonDrift n x _), mul_assoc, ← Finset.mul_sum,
        sum_mul_dysonDrift_eq_sum_Ioi]
    simp only [smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, ← Finset.mul_sum, hdrift]
    ring
  · refine ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ HasDerivAt.comp_hasFDerivAt y (hy i)
      (hasFDerivAt_apply (𝕜 := ℝ) i y)).const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    simp [Finset.smul_sum, smul_smul]
  · exact (HasDerivAt.comp_hasFDerivAt x (hf' i)
      (hasFDerivAt_apply (𝕜 := ℝ) i x)).const_mul (n : ℝ)⁻¹ |>.congr_fderiv (by rw [smul_smul])

/-- *The Dyson generator on the empirical resolvent transform.* For {lean}`z` off the real axis, a
configuration {lean}`x` with distinct coordinates and any real-linear functional {lean}`ℓ` on
$`\mathbb{C}`, the generator of $`y \mapsto \mathcal{l} (m_y (z))`, where $`m_y` is the resolvent
transform of the empirical measure $`L_y`, is {lean}`ℓ` of the Burgers drift
$`m_x(z) \, \partial_z m_x(z)` plus the correction
$`(2 / \beta - 1) \, n^{-1} \int (t - z)^{-3} \, dL_x(t)`, which vanishes for $`\beta = 2`. -/
theorem dysonGenerator_resolventTransform_empiricalMeasureOfFintype (ℓ : ℂ →L[ℝ] ℝ) {z : ℂ}
    (hz : z.im ≠ 0) {x : Fin n → ℝ} (hx : Function.Injective x) :
    dysonGenerator β n
        (fun y ↦ ℓ (resolventTransform (empiricalMeasureOfFintype y : Measure ℝ) z)) x =
      ℓ (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ) z *
          deriv (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ)) z +
        ((2 / β - 1) / n) • ∫ t, resolvent z t ^ 3 ∂(empiricalMeasureOfFintype x : Measure ℝ)) := by
  have hr (t : ℝ) : HasDerivAt (resolvent z) (-resolvent z t ^ 2) t :=
    spectrum.hasDerivAt_resolvent_const_left (Complex.mem_resolventSet_real hz t)
  have hr' (t : ℝ) :
      HasDerivAt (fun s ↦ -resolvent z s ^ 2) ((2 : ℝ) • resolvent z t ^ 3) t := by
    convert HasDerivAt.fun_neg (HasDerivAt.fun_pow (hr t) 2) using 1
    rw [Complex.real_smul]
    push_cast
    ring
  have hfun : (fun y : Fin n → ℝ ↦
      ℓ (resolventTransform (empiricalMeasureOfFintype y : Measure ℝ) z)) =
      fun y ↦ ∫ t, ℓ (resolvent z t) ∂(empiricalMeasureOfFintype y : Measure ℝ) := by
    funext y
    rw [resolventTransform_apply, integral_empiricalMeasureOfFintype_of_measurableSingletonClass,
      integral_empiricalMeasureOfFintype_of_measurableSingletonClass, map_smul, map_sum,
      smul_eq_mul]
  rw [hfun, dysonGenerator_integral_empiricalMeasureOfFintype
    (f := fun t ↦ ℓ (resolvent z t)) (f' := fun t ↦ ℓ (-resolvent z t ^ 2))
    (f'' := fun t ↦ ℓ ((2 : ℝ) • resolvent z t ^ 3))
    (fun i ↦ .of_forall fun t ↦ ℓ.hasFDerivAt.comp_hasDerivAt t (hr t))
    (fun i ↦ ℓ.hasFDerivAt.comp_hasDerivAt (x i) (hr' (x i))),
    (hasDerivAt_resolventTransform_of_im_ne_zero hz).deriv, resolventTransform_apply]
  simp only [integral_empiricalMeasureOfFintype_of_measurableSingletonClass, Fintype.card_fin]
  -- Move both real terms inside `ℓ`, then conclude from the complex identity `hC`.
  have e₁ : (β * n ^ 2)⁻¹ * ∑ i, ℓ ((2 : ℝ) • resolvent z (x i) ^ 3) =
      ℓ ((β * n ^ 2)⁻¹ • ∑ i, (2 : ℝ) • resolvent z (x i) ^ 3) := by
    rw [map_smul, map_sum, smul_eq_mul]
  have e₂ : ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
        (ℓ (-resolvent z (x i) ^ 2) - ℓ (-resolvent z (x j) ^ 2)) * (x i - x j)⁻¹ =
      ℓ (((n : ℝ) ^ 2)⁻¹ • ∑ i, ∑ j ∈ Finset.Ioi i,
        (x i - x j)⁻¹ • (resolvent z (x j) ^ 2 - resolvent z (x i) ^ 2)) := by
    simp only [map_sum, map_smul, map_sub, map_neg, smul_eq_mul]
    exact congrArg _ <| Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hC : (β * n ^ 2)⁻¹ • ∑ i, (2 : ℝ) • resolvent z (x i) ^ 3 +
      ((n : ℝ) ^ 2)⁻¹ • ∑ i, ∑ j ∈ Finset.Ioi i,
        (x i - x j)⁻¹ • (resolvent z (x j) ^ 2 - resolvent z (x i) ^ 2) =
      ((n : ℝ)⁻¹ • ∑ i, resolvent z (x i)) * ((n : ℝ)⁻¹ • ∑ i, resolvent z (x i) ^ 2) +
        ((2 / β - 1) / n) • ((n : ℝ)⁻¹ • ∑ i, resolvent z (x i) ^ 3) := by
    rw [sum_sum_Ioi_smul_resolvent_sq_sub_resolvent_sq hz hx, ← Finset.smul_sum]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [e₁, e₂, ← map_add, hC]

/-- *The drift of the empirical resolvent transform is the Burgers drift up to $`O(n^{-1})`.* For
{lean}`z` off the real axis and a configuration with distinct coordinates, the generator of
$`y \mapsto \mathcal{l} (m_y (z))` differs from $`\ell(m_x(z) \, \partial_z m_x(z))` by at most
$`\|\ell\| \, |2 / \beta - 1| \, n^{-1} \, |\operatorname{Im} z|^{-3}`, uniformly in the
configuration. -/
theorem abs_dysonGenerator_resolventTransform_empiricalMeasureOfFintype_sub_le (ℓ : ℂ →L[ℝ] ℝ)
    {z : ℂ} (hz : z.im ≠ 0) {x : Fin n → ℝ} (hx : Function.Injective x) :
    |dysonGenerator β n
        (fun y ↦ ℓ (resolventTransform (empiricalMeasureOfFintype y : Measure ℝ) z)) x -
      ℓ (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ) z *
        deriv (resolventTransform (empiricalMeasureOfFintype x : Measure ℝ)) z)| ≤
      ‖ℓ‖ * |2 / β - 1| / n * (|z.im|⁻¹) ^ 3 := by
  rw [dysonGenerator_resolventTransform_empiricalMeasureOfFintype ℓ hz hx, map_add,
    add_sub_cancel_left, ← Real.norm_eq_abs]
  have hint : ‖∫ t, resolvent z t ^ 3 ∂(empiricalMeasureOfFintype x : Measure ℝ)‖ ≤
      (|z.im|⁻¹) ^ 3 := by
    have hle : ∀ t : ℝ, ‖resolvent z t ^ 3‖ ≤ (|z.im|⁻¹) ^ 3 := fun t ↦ by
      rw [norm_pow]
      gcongr
      exact Complex.norm_resolvent_real_le z t hz
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ hle)).trans_eq
      (by rw [probReal_univ, mul_one])
  calc _ ≤ ‖ℓ‖ * ‖((2 / β - 1) / n) • ∫ t, resolvent z t ^ 3
        ∂(empiricalMeasureOfFintype x : Measure ℝ)‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (|(2 / β - 1) / n| * (|z.im|⁻¹) ^ 3) := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
    _ = _ := by
      rw [abs_div, Nat.abs_cast]
      ring

end TauCeti.Probability
