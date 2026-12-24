/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.SpecialFunctions.Gamma.Fourier
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex Gaussian norm-density integral

For a finite index type $`\iota` with $`n = |\iota|`, this file evaluates the complex
Gaussian-character integral on $`\iota \to \mathbb{C}`
```
∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2) = π ^ n * ((1 - πit) ^ n)⁻¹
```
via {name}`TauCeti.integral_cexp_neg_sum_mul_norm_sq_add`, and applies Fourier inversion
({name}`TauCeti.integral_fourierChar_smul_add_two_pi_I_mul_pow_inv`) to evaluate the
Fourier-inverted Gaussian norm-density integral
```
∫ t : ℝ, 𝐞 (-t * α / 2) • ∫ x : ι → ℂ, exp (-∑ j, ‖x j‖ ^ 2) * 𝐞 (t * (∑ j, ‖x j‖ ^ 2) / 2)
  = 2 * π ^ n * α ^ (n - 1) * exp (-α) / (n - 1)!
```
for $`2 \le n` and $`0 < \alpha` (equal to twice the density of $`\sum_j \|x_j\|^2` against the
Gaussian $`\exp\left(-\sum_j \|x_j\|^2\right)` on $`\iota \to \mathbb{C}`, with the factor $`2`
arising from the $`t / 2` scaling in the character).

## Main results

* {forward}`TauCeti.integral_cexp_neg_sum_norm_sq_mul_fourierChar`: for $`n = |\iota|`,
  $`\int_{x : \iota \to \mathbb{C}} \exp\left(-\sum_j \|x_j\|^2\right) \mathbf{e}\left(t \left(\sum_j \|x_j\|^2\right) / 2\right) = \pi^n \left((1 - \pi i t)^n\right)^{-1}`.
* {forward}`TauCeti.integral_fourierChar_smul_integral_cexp_neg_sum_norm_sq_mul_fourierChar`: for
  $`n = |\iota| \ge 2` and $`0 < \alpha`,
  $`\int_t \mathbf{e}(-t \alpha / 2) \cdot \int_{x : \iota \to \mathbb{C}} \exp\left(-\sum_j \|x_j\|^2\right) \mathbf{e}\left(t \left(\sum_j \|x_j\|^2\right) / 2\right)`
  equals $`2 \cdot \pi^n \cdot \alpha^{n - 1} \cdot \exp (-\alpha) / (n - 1)!`, twice the density of
  $`\sum_j \|x_j\|^2` against the Gaussian on $`\iota \to \mathbb{C}` (the factor $`2` coming from
  the $`t / 2` normalization).

## Provenance

Adapted from grh-lean ([https://github.com/lsernau/grh-lean][grhlean], Apache 2.0, Copyright 2026
Anthropic PBC), the file grh/src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean (the source's
Gaussian-times-additive-character integral lemma, the source's Fourier-inversion lemma for inverse
powers), generalized here to arbitrary finite index types {forward_lean}`[Fintype ι]`.

[grhlean]: https://github.com/lsernau/grh-lean
-/

public section

open Complex MeasureTheory Real

namespace TauCeti

/-- The Gaussian-character integral on $`\iota \to \mathbb{C}` at real frequency {lean}`t`: with
$`n = |\iota|`,
$`\int_{x : \iota \to \mathbb{C}} \exp\left(-\sum_j \|x_j\|^2\right) \mathbf{e}\left(t \left(\sum_j \|x_j\|^2\right) / 2\right) = \pi^n \left((1 - \pi i t)^n\right)^{-1}`.
-/
theorem integral_cexp_neg_sum_norm_sq_mul_fourierChar {ι : Type*} [Fintype ι] (t : ℝ) :
    ∫ x : ι → ℂ, cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2) =
      (Real.pi : ℂ) ^ Fintype.card ι * ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ := by
  have hre : 0 < (1 - Real.pi * Complex.I * t).re := by
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have h := integral_cexp_neg_sum_mul_norm_sq_add (a := fun _ : ι ↦ 1 - Real.pi * Complex.I * t)
    (fun _ ↦ hre) 0 0
  have hfun : (fun x : ι → ℂ ↦ cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
        Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2)) =
      fun x : ι → ℂ ↦ cexp (-∑ j : ι, (1 - Real.pi * Complex.I * t) * (‖x j‖ : ℂ) ^ 2 +
        ∑ j : ι, (0 : ι → ℂ) j * x j + ∑ j : ι, (0 : ι → ℂ) j * starRingEnd ℂ (x j)) := by
    ext x
    rw [Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
    push_cast
    ring
  rw [hfun, h]
  simp [Finset.prod_const, div_eq_mul_inv, mul_pow, inv_pow]

/-- With $`n = |\iota| \ge 2` and $`0 < \alpha`,
$`\int_{t \in \mathbb{R}} \mathbf{e}(-t \alpha / 2) \cdot \int_{x : \iota \to \mathbb{C}} \exp\left(-\sum_j \|x_j\|^2\right) \mathbf{e}\left(t \left(\sum_j \|x_j\|^2\right) / 2\right)`
equals $`2 \cdot \pi^n \cdot \alpha^{n - 1} \cdot \exp (-\alpha) / (n - 1)!`, twice the density of
$`\sum_j \|x_j\|^2` against the Gaussian on $`\iota \to \mathbb{C}` (with the factor $`2` coming
from the $`t / 2` scaling in the character). -/
theorem integral_fourierChar_smul_integral_cexp_neg_sum_norm_sq_mul_fourierChar {ι : Type*}
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        (∫ x : ι → ℂ, cexp (-(∑ j, ‖x j‖ ^ 2 : ℝ)) *
          Real.fourierChar (t * (∑ j, ‖x j‖ ^ 2) / 2)) =
      2 * (Real.pi : ℂ) ^ Fintype.card ι * (α : ℂ) ^ (Fintype.card ι - 1) * cexp (-α) /
        ((Fintype.card ι - 1).factorial : ℂ) := by
  simp_rw [integral_cexp_neg_sum_norm_sq_mul_fourierChar, ← mul_smul_comm]
  rw [integral_const_mul]
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun t : ℝ ↦ Real.fourierChar (-t * α / 2) •
      ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹) (-2 : ℝ)
  have hsub' : ∫ ω : ℝ, Real.fourierChar (ω * α) •
        ((1 + 2 * Real.pi * Complex.I * ω) ^ Fintype.card ι)⁻¹ =
      (2⁻¹ : ℝ) • ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ := by
    have heq : (fun ω : ℝ ↦ Real.fourierChar (-(-2 * ω) * α / 2) •
          ((1 - Real.pi * Complex.I * ↑(-2 * ω)) ^ Fintype.card ι)⁻¹) =
        fun ω : ℝ ↦ Real.fourierChar (ω * α) •
          ((1 + 2 * Real.pi * Complex.I * ω) ^ Fintype.card ι)⁻¹ := by
      ext ω
      congr 1
      · congr 1; ring
      · congr 2; push_cast; ring
    rw [← heq, hsub]
    norm_num
  have hint_t : ∫ t : ℝ, Real.fourierChar (-t * α / 2) •
        ((1 - Real.pi * Complex.I * t) ^ Fintype.card ι)⁻¹ =
      2 * ((α : ℂ) ^ (Fintype.card ι - 1) * cexp (-α) / ((Fintype.card ι - 1).factorial : ℂ)) := by
    have h1 := integral_fourierChar_smul_add_two_pi_I_mul_pow_inv
      (a := (1 : ℂ)) (by norm_num) hι hα
    rw [one_mul, hsub', Complex.real_smul] at h1
    push_cast at h1
    linear_combination 2 * h1
  rw [hint_t]
  ring

end TauCeti
