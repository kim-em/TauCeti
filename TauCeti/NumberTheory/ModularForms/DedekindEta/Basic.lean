/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Product identities for the Dedekind eta function

Mathlib's Dedekind eta function is $`\eta(\tau) = q^{1/24} \prod_{n \ge 1} (1 - q^n)` with
$`q = e^{2\pi i \tau}` and $`q^{1/24} = e^{2\pi i \tau / 24}` ({name}`ModularForm.eta`). This file
compares $`\eta` at $`2\tau`, $`\tau / 2` and $`(\tau + 1) / 2` with $`\eta(\tau)` by explicit
products: with $`s = e^{\pi i \tau}`, so that $`q = s^2`,
* $`\eta(2\tau) = e^{\pi i \tau / 12} \eta(\tau) \prod_{n \ge 1} (1 + q^n)`;
* $`\eta(\tau / 2) = e^{-\pi i \tau / 24} \eta(\tau) \prod_{n \ge 0} (1 - s^{2n+1})`;
* $`\eta((\tau + 1) / 2) = e^{\pi i / 24} e^{-\pi i \tau / 24} \eta(\tau) \prod_{n \ge 0} (1 + s^{2n+1})`.

Up to powers of $`q`, the three products on the right are Weber's modular functions
$`\mathfrak{f}_2/\sqrt{2}`, $`\mathfrak{f}_1` and $`\mathfrak{f}`, so these identities express
Weber's functions, and the level-two Siegel functions, as quotients of eta values. The file also
records the square of the transformation of $`\eta` under $`S : \tau \mapsto -1/\tau`,
$`\eta(-1/\tau)^2 = -i \tau \eta(\tau)^2`, which avoids the branch of $`\sqrt{\tau}` in Mathlib's
{name}`ModularForm.eta_comp_eq_csqrt_I_inv`, and compares that transformation at $`\tau` and at
$`c \tau` for real $`c > 0`, where the branches of $`\sqrt{c \tau}` and $`\sqrt{\tau}` differ by the
factor $`\sqrt{c}`.

## Main results

* {forward}`TauCeti.ModularForm.eta_eq_exp_mul_tprod`:
  $`\eta(\tau) = e^{2\pi i \tau / 24} \prod_{n \ge 1} (1 - q^n)`.
* {forward}`TauCeti.ModularForm.conj_eta`:
  $`\operatorname{conj}(\eta(\tau)) = \eta(-\operatorname{conj}(\tau))` for every
  $`\tau : \mathbb{C}`.
* {forward}`TauCeti.ModularForm.norm_eta_q_lt_one`: the factors $`q^n` of the product have modulus
  less than one.
* {forward}`TauCeti.ModularForm.discriminant_eq_qParam_mul_tprod_pow`:
  $`\Delta(\tau) = q (\prod_{n \ge 1} (1 - q^n))^{24}`, the product form of the discriminant with
  the power taken outside the product.
* {forward}`TauCeti.ModularForm.tendsto_eta_div_exp`: $`\eta(z) / e^{2\pi i z / 24} \to 1` as
  $`\operatorname{Im} z \to \infty`.
* {forward}`TauCeti.ModularForm.mdifferentiable_eta_zpow`: the integer powers of $`\eta` are
  holomorphic on the upper half-plane.
* {forward}`TauCeti.ModularForm.isBigO_eta_zpow_atImInfty`:
  $`\eta(\tau)^m = O(\exp (-\pi m \operatorname{Im} \tau / 12))` at $`i\infty` for every integer
  $`m`.
* {forward}`TauCeti.ModularForm.eta_two_mul`, {forward}`TauCeti.ModularForm.eta_div_two`,
  {forward}`TauCeti.ModularForm.eta_add_one_div_two`: the three product identities above.
* {forward}`TauCeti.ModularForm.eta_neg_one_div_sq`: $`\eta(-1/\tau)^2 = -i \tau \eta(\tau)^2` on
  the upper half-plane.
* {forward}`TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul`:
  $`\eta(-1/(c \tau)) \eta(\tau) = \sqrt{c} \eta(c \tau) \eta(-1/\tau)` for real $`c > 0`.

## References

* D. A. Cox, _Primes of the Form x² + ny²_, §12 (Weber's functions as eta quotients).
-/

public section

open Complex Filter Topology
open scoped ComplexConjugate Real ModularForm Manifold

namespace TauCeti.ModularForm

/-- Mathlib's Dedekind eta function as an exponential times the Euler product:
$`\eta(\tau) = e^{2\pi i \tau / 24} \prod_{n \ge 1} (1 - q^n)` with $`q = e^{2\pi i \tau}`. -/
theorem eta_eq_exp_mul_tprod (τ : ℂ) :
    η τ = cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  simp only [_root_.ModularForm.eta, _root_.ModularForm.eta_q_eq_pow, Function.Periodic.qParam,
    ofReal_ofNat]

/-- Conjugation of the eta function:
$`\operatorname{conj}(\eta(\tau)) = \eta(-\operatorname{conj}(\tau))` for every
$`\tau : \mathbb{C}`, since the factors of the product have this symmetry. -/
theorem conj_eta (τ : ℂ) : conj (η τ) = η (-conj τ) := by
  have hexp (c : ℝ) : conj (cexp (2 * π * I * τ / c)) = cexp (2 * π * I * -conj τ / c) := by
    simp [← exp_conj, map_ofNat]
  have h₁ := hexp 1
  have h₂ := hexp 24
  simp only [ofReal_one, div_one, ofReal_ofNat] at h₁ h₂
  rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, map_mul, h₂,
    Function.LeftInverse.map_tprod _ continuous_conj continuous_conj conj_conj]
  simp only [map_sub, map_one, map_pow, h₁]

/-- On the upper half-plane, the powers {lean}`_root_.ModularForm.eta_q n τ` $`= q^{n+1}` of
$`q = e^{2\pi i \tau}` have modulus less than one. -/
theorem norm_eta_q_lt_one (n : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    ‖_root_.ModularForm.eta_q n τ‖ < 1 := by
  simpa using pow_lt_one₀ (norm_nonneg _) (Function.Periodic.norm_qParam_lt_one one_pos hτ)
    n.succ_ne_zero

/-- The discriminant as $`q = e^{2\pi i \tau}` times the twenty-fourth power of the Euler product:
$`\Delta(\tau) = q (\prod_{n \ge 1} (1 - q^n))^{24}`. Mathlib's
{name}`ModularForm.discriminant_eq_q_prod` states this with the power inside the product. -/
theorem discriminant_eq_qParam_mul_tprod_pow (τ : UpperHalfPlane) :
    _root_.ModularForm.discriminant τ =
      Function.Periodic.qParam 1 (τ : ℂ) * (∏' n, (1 - _root_.ModularForm.eta_q n τ)) ^ 24 := by
  rw [_root_.ModularForm.discriminant_eq_q_prod]
  congr 1
  exact (_root_.ModularForm.multipliableLocallyUniformlyOn_eta.multipliable
    τ.coe_im_pos).tprod_pow _

/-- $`\eta(z) \sim e^{2 \pi i z / 24}` as $`\operatorname{Im} z \to \infty`: the quotient
$`\eta(z) / e^{2 \pi i z / 24}` is the Euler product $`\prod_{n \ge 1} (1 - q^n)`, which tends to
$`1` as $`q = e^{2 \pi i z} \to 0`. -/
theorem tendsto_eta_div_exp :
    Tendsto (fun z : ℂ ↦ η z / cexp (2 * π * I * z / 24)) (comap im atTop) (𝓝 1) := by
  have hq : Tendsto (fun z : ℂ ↦ cexp (2 * π * I * z)) (comap im atTop) (𝓝 0) :=
    ((Function.Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds).congr
      fun z ↦ by simp [Function.Periodic.qParam]
  refine (tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ 1) hq (by simpa using hq)).congr
    fun z ↦ ?_
  simp only [mul_one]
  rw [eta_eq_exp_mul_tprod, mul_div_cancel_left₀ _ (exp_ne_zero _)]

/-- The integer powers of $`\eta` are holomorphic on the upper half-plane, where $`\eta` has no
zeros. -/
theorem mdifferentiable_eta_zpow (m : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ : UpperHalfPlane ↦ η τ ^ m := fun τ ↦
  ((_root_.ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos).zpow
    (Or.inl (_root_.ModularForm.eta_ne_zero τ.im_pos))).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

/-- *Growth of the powers of $`\eta` at $`i\infty`.* For every integer {lean}`m`,
$`\eta(\tau)^m = O(\exp (-\pi m \operatorname{Im} \tau / 12))` as
$`\operatorname{Im} \tau \to \infty`: $`\eta(\tau)` is asymptotic to $`e^{2\pi i \tau / 24}`, whose
modulus is $`\exp(-\pi \operatorname{Im} \tau / 12)`. For negative {lean}`m` this bounds the growth
of $`(\eta^{-m})^{-1}`, since $`\eta` has no zeros on the upper half-plane. -/
theorem isBigO_eta_zpow_atImInfty (m : ℤ) :
    (fun τ : UpperHalfPlane ↦ η τ ^ m) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (-(π * m / 12) * τ.im) := by
  have h₁ : Tendsto (fun τ : UpperHalfPlane ↦ (η τ / cexp (2 * π * I * τ / 24)) ^ m)
      UpperHalfPlane.atImInfty (𝓝 1) := by
    simpa using (tendsto_eta_div_exp.comp UpperHalfPlane.tendsto_coe_atImInfty).zpow₀ m
      (Or.inl one_ne_zero)
  have h₂ : (fun τ : UpperHalfPlane ↦ cexp (2 * π * I * τ / 24) ^ m) =O[UpperHalfPlane.atImInfty]
      fun τ ↦ Real.exp (-(π * m / 12) * τ.im) := by
    refine Asymptotics.isBigO_of_le _ fun τ ↦ le_of_eq ?_
    rw [← Complex.exp_intCast_mul, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    congr 1
    simp only [mul_re, mul_im, div_re, div_im, ofReal_re, ofReal_im, I_re, I_im, intCast_re,
      intCast_im, re_ofNat, im_ofNat, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      Complex.normSq_ofNat]
    ring
  refine ((h₁.isBigO_one ℝ).mul h₂).congr (fun τ ↦ ?_) fun τ ↦ one_mul _
  rw [div_zpow, div_mul_cancel₀ _ (zpow_ne_zero _ (Complex.exp_ne_zero _))]

/-- $`\eta(2\tau) = e^{\pi i \tau / 12} \eta(\tau) \prod_{n \ge 1} (1 + q^n)` on the upper
half-plane, where $`q = e^{2\pi i \tau}`. -/
theorem eta_two_mul {τ : ℂ} (hτ : 0 < τ.im) :
    η (2 * τ) = cexp (π * I * τ / 12) * η τ *
      ∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1)) := by
  have hq : cexp (2 * π * I * (2 * τ)) = cexp (2 * π * I * τ) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have he :
      cexp (2 * π * I * (2 * τ) / 24) = cexp (π * I * τ / 12) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, hq, he,
    ← tprod_one_add_pow_mul_tprod_one_sub_pow (UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)]
  ring

/-- $`\eta(\tau / 2) = e^{-\pi i \tau / 24} \eta(\tau) \prod_{n \ge 0} (1 - s^{2n+1})` on the upper
half-plane, where $`s = e^{\pi i \tau}`. -/
theorem eta_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    η (τ / 2) = cexp (-(π * I * τ / 24)) * η τ *
      ∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1)) := by
  have hs : cexp (2 * π * I * (τ / 2)) = cexp (π * I * τ) := by
    congr 1
    ring
  have he : cexp (2 * π * I * (τ / 2) / 24) =
      cexp (-(π * I * τ / 24)) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, hs, he,
    tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul
      (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ),
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]
  ring

/--
$`\eta((\tau + 1) / 2) = e^{\pi i / 24} e^{-\pi i \tau / 24} \eta(\tau) \prod_{n \ge 0} (1 + s^{2n+1})`
on the upper half-plane, where $`s = e^{\pi i \tau}`. -/
theorem eta_add_one_div_two {τ : ℂ} (hτ : 0 < τ.im) :
    η ((τ + 1) / 2) = cexp (π * I / 24) * cexp (-(π * I * τ / 24)) * η τ *
      ∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1)) := by
  have hs : cexp (2 * π * I * ((τ + 1) / 2)) = -cexp (π * I * τ) := by
    have harg : 2 * π * I * ((τ + 1) / 2) = π * I * τ + π * I := by ring
    rw [harg, Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have he : cexp (2 * π * I * ((τ + 1) / 2) / 24) =
      cexp (π * I / 24) * cexp (-(π * I * τ / 24)) * cexp (2 * π * I * τ / 24) := by
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hs' : ‖-cexp (π * I * τ)‖ < 1 := by
    rw [norm_neg]
    exact TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ
  rw [eta_eq_exp_mul_tprod, eta_eq_exp_mul_tprod, hs, he,
    tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul hs', neg_sq,
    ← Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]
  simp only [sub_neg_pow_odd]
  ring

/-- *The square of the $`S`-transformation of $`\eta`*: $`\eta(-1/\tau)^2 = -i \tau \eta(\tau)^2` on
the upper half-plane. -/
theorem eta_neg_one_div_sq {τ : ℂ} (hτ : 0 < τ.im) : η (-1 / τ) ^ 2 = -I * τ * η τ ^ 2 := by
  have h : η (-1 / τ) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ) := by
    simpa using _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  rw [h, mul_pow, mul_pow, inv_pow, Complex.sq_sqrt, Complex.sq_sqrt, inv_I]
  ring

/-- *The $`S`-transformation of $`\eta` at a positive real multiple*: for real $`c > 0`,
$`\eta(-1/(c \tau)) \eta(\tau) = \sqrt{c} \eta(c \tau) \eta(-1/\tau)` on the upper half-plane. The
branch of $`\sqrt{c \tau}` in Mathlib's {name}`ModularForm.eta_comp_eq_csqrt_I_inv` is
$`\sqrt{c} \sqrt{\tau}`, so no sign is lost. -/
theorem eta_neg_one_div_ofReal_mul_mul {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    η (-1 / (c * τ)) * η τ = √c * η (c * τ) * η (-1 / τ) := by
  have hcτ : 0 < (c * τ : ℂ).im := by simpa [im_ofReal_mul] using mul_pos hc hτ
  have h₁ : η (-1 / (c * τ)) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (c * τ) * η (c * τ)) := by
    simpa using _root_.ModularForm.eta_comp_eq_csqrt_I_inv hcτ
  have h₂ : η (-1 / τ) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ) := by
    simpa using _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  have hsqrt : Complex.sqrt (c * τ) = √c * Complex.sqrt τ := by
    rw [Complex.sqrt_ofReal_mul hc.le τ, Complex.sqrt_of_nonneg (zero_le_real.2 hc.le), ofReal_re]
  rw [h₁, h₂, hsqrt]
  ring

end TauCeti.ModularForm
