/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-two Siegel functions as eta quotients

The three Siegel functions of level two, $`g_0 = g_{(0, 1/2)}`, $`g_1 = g_{(1/2, 0)}` and
$`g_2 = g_{(1/2, 1/2)}`, are quotients of values of Mathlib's Dedekind eta function
{forward_lean}`η = ModularForm.eta`, with exact constants:
$`g_0(\tau) = 2 i (\eta(2\tau) / \eta(\tau))^2`, $`g_1(\tau) = -(\eta(\tau/2) / \eta(\tau))^2` and
$`g_2(\tau) = -e^{-\pi i / 3} (\eta((\tau + 1)/2) / \eta(\tau))^2`. These follow from the product
expansions of $`g_0, g_1, g_2` and the product identities for $`\eta` at $`2\tau`, $`\tau/2` and
$`(\tau + 1)/2`.

The transformation of $`\eta` under $`S : \tau \mapsto -1/\tau` then gives the transformation of the
level-two Siegel functions under $`S`, with exact roots of unity: $`g_0(-1/\tau) = -i g_1(\tau)`,
$`g_1(-1/\tau) = i g_0(\tau)` and $`g_2(-1/\tau) = g_2(\tau)`; the last follows from the first two
and $`g_0 g_1 g_2 = 2 \zeta_8`. Together with the translations $`\tau \mapsto \tau + 1`
({name (full := TauCeti.ModularForm.siegelFunction_zero_half_apply_add_one)}`siegelFunction_zero_half_apply_add_one`
and its two companions) this shows that $`\operatorname{SL}_2(\mathbb{Z})` permutes the twelfth
powers $`g_0^{12}, g_1^{12}, g_2^{12}`: $`S` exchanges $`g_0^{12}` and $`g_1^{12}` and fixes
$`g_2^{12}`, while $`T` fixes $`g_0^{12}` and exchanges $`g_1^{12}` and $`g_2^{12}`. Equivalently,
the monic cubic $`(X - g_0^{12})(X - g_1^{12})(X - g_2^{12})` is invariant under
$`\operatorname{SL}_2(\mathbb{Z})`: its coefficients are
$`\operatorname{SL}_2(\mathbb{Z})`-invariant holomorphic functions on the upper half-plane. This is
the input for expressing the cube root $`\gamma_2` of $`j` through the level-two Siegel functions.

## Main results

* {forward}`TauCeti.ModularForm.siegelFunction_zero_half_eq_eta`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_zero_eq_eta`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_half_eq_eta`: $`g_0, g_1, g_2` as eta quotients.
* {forward}`TauCeti.ModularForm.siegelFunction_zero_half_apply_neg_one_div`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_zero_apply_neg_one_div`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_half_apply_neg_one_div`: the transformation of
  $`g_0, g_1, g_2` under $`\tau \mapsto -1/\tau`.
* {forward}`TauCeti.ModularForm.prod_X_sub_C_siegelFunction_pow_twelve_smul`: the cubic with roots
  $`g_0^{12}, g_1^{12}, g_2^{12}` is invariant under $`\operatorname{SL}_2(\mathbb{Z})`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §12 (Weber's functions
  $`\mathfrak{f}, \mathfrak{f}_1, \mathfrak{f}_2` as eta quotients and their transformations under
  $`\operatorname{SL}_2(\mathbb{Z})`).
* D. S. Kubert, S. Lang, _Modular Units_, Chapter 2, §1.
-/

public section

open Complex Polynomial
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups

namespace TauCeti.ModularForm

/-! ### Eta quotients -/

/-- $`g_{(0, 1/2)}(\tau) = 2 i (\eta(2\tau) / \eta(\tau))^2` on the upper half-plane. -/
theorem siegelFunction_zero_half_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] τ = 2 * I * (η (2 * τ) / η τ) ^ 2 := by
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have he : cexp (π * I * τ / 6) = cexp (π * I * τ / 12) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [siegelFunction_zero_half hτ, eta_two_mul hτ, he]
  field_simp

/-- $`g_{(1/2, 0)}(\tau) = -(\eta(\tau/2) / \eta(\tau))^2` on the upper half-plane. -/
theorem siegelFunction_half_zero_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] τ = -(η (τ / 2) / η τ) ^ 2 := by
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have he : cexp (-(π * I * τ / 12)) = cexp (-(π * I * τ / 24)) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [siegelFunction_half_zero hτ, eta_div_two hτ, he]
  field_simp

/-- $`g_{(1/2, 1/2)}(\tau) = -e^{-\pi i / 3} (\eta((\tau + 1)/2) / \eta(\tau))^2` on the upper
half-plane. -/
theorem siegelFunction_half_half_eq_eta {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 1 / 2] τ = -cexp (-(π * I / 3)) * (η ((τ + 1) / 2) / η τ) ^ 2 := by
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have he : cexp (-(π * I / 4)) * cexp (-(π * I * τ / 12)) =
      cexp (-(π * I / 3)) * cexp (π * I / 24) ^ 2 * cexp (-(π * I * τ / 24)) ^ 2 := by
    simp only [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hq : (cexp (π * I / 24) * cexp (-(π * I * τ / 24)) * η τ *
      ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) / η τ =
      cexp (π * I / 24) * cexp (-(π * I * τ / 24)) *
        ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1)) := by
    field_simp
  rw [siegelFunction_half_half hτ, eta_add_one_div_two hτ, hq]
  linear_combination (-(∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2) * he

/-! ### The transformation $`\tau \mapsto -1/\tau` -/

/-- $`g_0(-1/\tau) = -i g_1(\tau)` on the upper half-plane, where $`g_0 = g_{(0, 1/2)}` and
$`g_1 = g_{(1/2, 0)}`. -/
theorem siegelFunction_zero_half_apply_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] (-1 / τ) = -I * siegelFunction ![1 / 2, 0] τ := by
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have hτ₂ : 0 < (τ / 2).im := by simpa using hτ
  have him : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have harg : 2 * (-1 / τ) = -1 / (τ / 2) := by field_simp
  rw [siegelFunction_zero_half_eq_eta him,
    siegelFunction_half_zero_eq_eta hτ, harg, div_pow, div_pow,
    eta_neg_one_div_sq hτ₂, eta_neg_one_div_sq hτ]
  field_simp

/-- $`g_1(-1/\tau) = i g_0(\tau)` on the upper half-plane, where $`g_0 = g_{(0, 1/2)}` and
$`g_1 = g_{(1/2, 0)}`. -/
theorem siegelFunction_half_zero_apply_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] (-1 / τ) = I * siegelFunction ![0, 1 / 2] τ := by
  have hτ₀ : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hη : η τ ≠ 0 := _root_.ModularForm.eta_ne_zero hτ
  have hτ₂ : 0 < (2 * τ).im := by simpa using hτ
  have him : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have hI (x : ℂ) : I * (2 * I * x) = -2 * x := by linear_combination 2 * x * I_sq
  have harg : -1 / τ / 2 = -1 / (2 * τ) := by field_simp
  rw [siegelFunction_half_zero_eq_eta him,
    siegelFunction_zero_half_eq_eta hτ, hI, harg, div_pow, div_pow,
    eta_neg_one_div_sq hτ₂, eta_neg_one_div_sq hτ]
  field_simp

/-- $`g_2(-1/\tau) = g_2(\tau)` on the upper half-plane, where $`g_2 = g_{(1/2, 1/2)}`. -/
theorem siegelFunction_half_half_apply_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 1 / 2] (-1 / τ) = siegelFunction ![1 / 2, 1 / 2] τ := by
  -- Compare `g₀ g₁ g₂ = 2 ζ₈` at `-1/τ` and at `τ`: the factors `g₀ g₁` agree.
  have him : 0 < (-1 / τ).im := im_neg_one_div_pos hτ
  have h₁ := siegelFunction_zero_half_mul_half_zero_mul_half_half him
  rw [siegelFunction_zero_half_apply_neg_one_div hτ,
    siegelFunction_half_zero_apply_neg_one_div hτ] at h₁
  have h₂ := siegelFunction_zero_half_mul_half_zero_mul_half_half hτ
  have h₀ : siegelFunction ![0, 1 / 2] τ * siegelFunction ![1 / 2, 0] τ ≠ 0 := by
    intro h
    rw [h, zero_mul] at h₂
    exact mul_ne_zero two_ne_zero (exp_ne_zero _) h₂.symm
  refine mul_left_cancel₀ h₀ ?_
  linear_combination h₁ - h₂ + siegelFunction ![0, 1 / 2] τ * siegelFunction ![1 / 2, 0] τ *
    siegelFunction ![1 / 2, 1 / 2] (-1 / τ) * I_sq

/-! ### The action of $`\operatorname{SL}_2(\mathbb{Z})` on the twelfth powers -/

/-- The cubic $`(X - g_0^{12})(X - g_1^{12})(X - g_2^{12})` is fixed by $`S`. -/
private theorem prod_X_sub_C_siegelFunction_pow_twelve_S_smul (τ : ℍ) :
    (X - C (siegelFunction ![0, 1 / 2] ↑(ModularGroup.S • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 0] ↑(ModularGroup.S • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] ↑(ModularGroup.S • τ) ^ 12)) =
      (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)) := by
  have hI : I ^ 12 = 1 := by
    have h12 : 12 = 4 * 3 := by norm_num
    rw [h12, pow_mul, I_pow_four, one_pow]
  have hneg : (-1 : ℂ) ^ 12 = 1 := by norm_num
  rw [ModularGroup.coe_S_smul, siegelFunction_zero_half_apply_neg_one_div τ.im_pos,
    siegelFunction_half_zero_apply_neg_one_div τ.im_pos,
    siegelFunction_half_half_apply_neg_one_div τ.im_pos, mul_pow, mul_pow, neg_pow, hI, hneg]
  simp only [one_mul]
  ring

/-- The cubic $`(X - g_0^{12})(X - g_1^{12})(X - g_2^{12})` is fixed by $`T`. -/
private theorem prod_X_sub_C_siegelFunction_pow_twelve_T_smul (τ : ℍ) :
    (X - C (siegelFunction ![0, 1 / 2] ↑(ModularGroup.T • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 0] ↑(ModularGroup.T • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] ↑(ModularGroup.T • τ) ^ 12)) =
      (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)) := by
  have h₆ : cexp (π * I / 6) ^ 12 = 1 := by
    have harg : ((12 : ℕ) : ℂ) * (π * I / 6) = 2 * π * I := by push_cast; ring
    rw [← Complex.exp_natCast_mul, harg, exp_two_pi_mul_I]
  have h₃ : cexp (-(π * I / 3)) ^ 12 = 1 := by
    have harg : ((12 : ℕ) : ℂ) * -(π * I / 3) = ((-2 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
    rw [← Complex.exp_natCast_mul, harg, exp_int_mul_two_pi_mul_I]
  rw [ModularGroup.coe_T_smul, siegelFunction_zero_half_apply_add_one,
    siegelFunction_half_zero_apply_add_one, siegelFunction_half_half_apply_add_one, mul_pow,
    mul_pow, mul_pow, h₆, h₃]
  simp only [one_mul]
  ring

/-- *$`\operatorname{SL}_2(\mathbb{Z})` permutes the twelfth powers of the level-two Siegel
functions*: for every $`\gamma \in \operatorname{SL}_2(\mathbb{Z})` and {lean}`τ` in the upper
half-plane, the monic cubic $`(X - g_0^{12})(X - g_1^{12})(X - g_2^{12})` takes the same value at
$`\gamma \tau` as at {lean}`τ`, where $`g_0 = g_{(0, 1/2)}`, $`g_1 = g_{(1/2, 0)}` and
$`g_2 = g_{(1/2, 1/2)}`. -/
theorem prod_X_sub_C_siegelFunction_pow_twelve_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (X - C (siegelFunction ![0, 1 / 2] ↑(γ • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 0] ↑(γ • τ) ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] ↑(γ • τ) ^ 12)) =
      (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)) :=
  TauCeti.Matrix.SpecialLinearGroup.apply_smul_eq_of_S_smul_of_T_smul
    (f := fun τ : ℍ ↦ (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) *
      (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)))
    prod_X_sub_C_siegelFunction_pow_twelve_S_smul prod_X_sub_C_siegelFunction_pow_twelve_T_smul γ τ

end TauCeti.ModularForm
