/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# Siegel functions

For $`r = (r_1, r_2) \in \mathbb{R}^2` the *Siegel function* $`g_r` is the holomorphic function on
the upper half-plane given by the product
$`g_r(\tau) = -e^{\pi i B_2(r_1) \tau} e^{\pi i r_2 (r_1 - 1)} (1 - w) \prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})`,
where $`q = e^{2\pi i \tau}`, $`w = e^{2\pi i (r_1 \tau + r_2)}` and $`B_2(x) = x^2 - x + 1/6` is
the second Bernoulli polynomial. For rational $`r` these functions are the basic building blocks of
modular units of level $`N`: suitable powers and products of them are modular functions whose values
at imaginary quadratic points generate ray class fields, and they control the small-power class
field inclusions in the proof of the class number one theorem.

This file constructs $`g_r` and develops its elementary analytic and algebraic properties: the
defining product converges locally uniformly on the upper half-plane, so $`g_r` is holomorphic
there; $`g_r` vanishes nowhere on the upper half-plane when $`r \notin \mathbb{Z}^2`; and $`g_r`
transforms by an explicit constant of modulus one (a root of unity when $`r` is rational) under
integral translations of $`r`, and by an explicit root of unity under $`\tau \mapsto \tau + 1`. The
phases are exact: no root of unity is lost to a choice of branch. Finally it computes the three
Siegel functions of level two, $`g_0 = g_{(0, 1/2)}`, $`g_1 = g_{(1/2, 0)}` and
$`g_2 = g_{(1/2, 1/2)}`, as explicit products (up to constant factors they are the squares
$`\mathfrak{f}_2^2`, $`\mathfrak{f}_1^2` and $`\mathfrak{f}^2` of Weber's modular functions), proves
$`g_0 g_1 g_2 = 2 \zeta_8` with $`\zeta_8 = e^{2\pi i / 8}`, expands their fourth powers in
$`q = e^{2\pi i \tau}` and $`s = e^{\pi i \tau}`, and records how $`\tau \mapsto \tau + 1` permutes
them up to roots of unity.

## Main definitions and results

* {forward_lean}`TauCeti.ModularForm.siegelFunction r τ`: the Siegel function $`g_r(\tau)`.
* {forward}`TauCeti.ModularForm.siegelFunction_eq_qTheta`,
  {forward}`TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod`: $`g_r` as a phase times the
  theta product $`\theta_q(w)`, and as a phase times $`1 - w` and its two half products.
* {forward}`TauCeti.ModularForm.hasProdLocallyUniformlyOn_siegelFunction`: the defining product
  $`\prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})` converges locally uniformly on the upper
  half-plane.
* {forward}`TauCeti.ModularForm.differentiableOn_siegelFunction`,
  {forward}`TauCeti.ModularForm.mdifferentiable_siegelFunction`: $`g_r` is holomorphic on the upper
  half-plane, as a function on {name}`UpperHalfPlane.upperHalfPlaneSet` and as a function on
  $`\mathbb{H}`.
* {forward}`TauCeti.ModularForm.siegelFunction_ne_zero`: for $`r \notin \mathbb{Z}^2`, $`g_r` has no
  zero on the upper half-plane.
* {forward}`TauCeti.ModularForm.siegelFunction_add_intCast`: for $`s \in \mathbb{Z}^2`,
  $`g_{r + s} = (-1)^{s_1 s_2 + s_1 + s_2} e^{-\pi i (s_1 r_2 - s_2 r_1)} g_r`.
* {forward}`TauCeti.ModularForm.siegelFunction_apply_add_one`:
  $`g_r(\tau + 1) = e^{\pi i / 6} g_{(r_1, r_1 + r_2)}(\tau)`, the transformation under the
  translation $`T = [[1, 1], [0, 1]]` acting on the row vector $`r` on the right.
* {forward}`TauCeti.ModularForm.siegelFunction_zero_half`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_zero`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_half`: the product expansions of $`g_0`, $`g_1`
  and $`g_2`, and {forward}`TauCeti.ModularForm.siegelFunction_zero_half_pow_twelve`:
  $`g_0^{12} = 4096 q \prod_{n \ge 1} (1 + q^n)^{24}`.
* {forward}`TauCeti.ModularForm.siegelFunction_zero_half_mul_half_zero_mul_half_half`:
  $`g_0 g_1 g_2 = 2 \zeta_8` on the upper half-plane.
* {forward}`TauCeti.ModularForm.siegelFunction_zero_half_pow_four`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_zero_pow_four`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_half_pow_four`: the product expansions
  $`g_0^4 = 16 q^{1/3} / P(q)^8`, $`g_1^4 = s^{-1/3} P(s)^8` and $`g_2^4 = -s^{-1/3} P(-s)^8` for
  $`s = e^{\pi i \tau}`, $`q = s^2` and $`P(s) = \prod_{n \ge 0} (1 - s^{2n+1})`.
* {forward}`TauCeti.ModularForm.siegelFunction_pow_four_mul_mul`: $`g_0^4 g_1^4 g_2^4 = -16`.
* {forward}`TauCeti.ModularForm.siegelFunction_zero_half_apply_add_one`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_zero_apply_add_one`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_half_apply_add_one`: $`\tau \mapsto \tau + 1`
  sends $`g_0, g_1, g_2` to $`e^{\pi i / 6} g_0`, $`e^{\pi i / 6} g_2` and $`e^{-\pi i / 3} g_1`.

## References

* D. S. Kubert, S. Lang, _Modular Units_, Grundlehren der mathematischen Wissenschaften 244,
  Chapter 2, §1 (the Klein forms and Siegel functions and their transformation properties).
* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §2.
* D. A. Cox, _Primes of the Form x² + ny²_, §12 (Weber's functions
  $`\mathfrak{f}, \mathfrak{f}_1, \mathfrak{f}_2` and the identity
  $`\mathfrak{f} \mathfrak{f}_1 \mathfrak{f}_2 = \sqrt{2}`, equivalent to
  $`g_0 g_1 g_2 = 2 \zeta_8`).
-/

public section

open Complex
open UpperHalfPlane hiding I
open scoped Real Manifold

namespace TauCeti.ModularForm

local notation "𝕢" => Function.Periodic.qParam

/-- *The Siegel function* $`g_r(\tau)` attached to $`r = (r_1, r_2) \in \mathbb{R}^2`:
$`g_r(\tau) = -e^{\pi i B_2(r_1) \tau} e^{\pi i r_2 (r_1 - 1)} (1 - w) \prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})`
with $`q = e^{2\pi i \tau}`, $`w = e^{2\pi i (r_1 \tau + r_2)}` and
{forward_lean}`B₂ = bernoulliFun 2` the second Bernoulli polynomial $`x^2 - x + 1/6`. The product
converges for {lean}`τ` in the upper half-plane, where $`g_r` is holomorphic; elsewhere the value is
a junk value. -/
noncomputable def siegelFunction (r : Fin 2 → ℝ) (τ : ℂ) : ℂ :=
  -cexp (π * I * bernoulliFun 2 (r 0) * τ) * cexp (π * I * r 1 * (r 0 - 1)) *
    (1 - cexp (2 * π * I * (r 0 * τ + r 1))) *
    ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1))) *
      (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * τ + r 1))))

/-- The defining product of the Siegel function. -/
theorem siegelFunction_def (r : Fin 2 → ℝ) (τ : ℂ) :
    siegelFunction r τ =
      -cexp (π * I * bernoulliFun 2 (r 0) * τ) * cexp (π * I * r 1 * (r 0 - 1)) *
        (1 - cexp (2 * π * I * (r 0 * τ + r 1))) *
        ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1))) *
          (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * τ + r 1)))) :=
  (rfl)

/-- The Siegel function as a phase times the theta product $`\theta_q(w)`:
$`g_r(\tau) = -e^{\pi i B_2(r_1) \tau} e^{\pi i r_2 (r_1 - 1)} \theta_q(w)` with
$`q = e^{2\pi i \tau}` and $`w = e^{2\pi i (r_1 \tau + r_2)}`. -/
theorem siegelFunction_eq_qTheta (r : Fin 2 → ℝ) (τ : ℂ) :
    siegelFunction r τ =
      -cexp (π * I * bernoulliFun 2 (r 0) * τ) * cexp (π * I * r 1 * (r 0 - 1)) *
        qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (r 0 * τ + r 1))) := by
  rw [siegelFunction_def, qTheta_def, Complex.exp_neg]
  ring

section Analytic

/-! ### Convergence and holomorphy on the upper half-plane -/

/-- On the upper half-plane the Siegel function splits into its two half products,
$`g_r(\tau) = -e^{\pi i B_2(r_1) \tau} e^{\pi i r_2 (r_1 - 1)} (1 - w) P(w) P(w^{-1})` where
$`P(v) = \prod_{n \ge 1} (1 - q^n v)`, with $`q = e^{2\pi i \tau}` and
$`w = e^{2\pi i (r_1 \tau + r_2)}`.
-/
theorem siegelFunction_eq_mul_tprod_mul_tprod (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction r τ =
      -cexp (π * I * bernoulliFun 2 (r 0) * τ) * cexp (π * I * r 1 * (r 0 - 1)) *
        (1 - cexp (2 * π * I * (r 0 * τ + r 1))) *
        ((∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1)))) *
          ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) *
            cexp (-(2 * π * I * (r 0 * τ + r 1))))) := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  rw [siegelFunction_def, (multipliable_one_sub_pow_mul hq _).tprod_mul
    (multipliable_one_sub_pow_mul hq _)]

/-- The infinite product $`\prod_{n \ge 1} (1 - q^n w) (1 - q^n w^{-1})` defining the Siegel
function, with $`q = e^{2\pi i \tau}` and $`w = e^{2\pi i (r_1 \tau + r_2)}`, converges locally
uniformly on the upper half-plane. -/
theorem hasProdLocallyUniformlyOn_siegelFunction (r : Fin 2 → ℝ) :
    HasProdLocallyUniformlyOn
      (fun (n : ℕ) τ ↦ (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1))) *
        (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * τ + r 1)))))
      (fun τ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * (r 0 * τ + r 1))) *
        (1 - cexp (2 * π * I * τ) ^ (n + 1) * cexp (-(2 * π * I * (r 0 * τ + r 1)))))
      upperHalfPlaneSet := by
  have hw : DifferentiableOn ℂ (fun τ ↦ cexp (2 * π * I * (r 0 * τ + r 1))) upperHalfPlaneSet := by
    fun_prop
  have hw' : DifferentiableOn ℂ (fun τ ↦ cexp (-(2 * π * I * (r 0 * τ + r 1))))
      upperHalfPlaneSet := by
    fun_prop
  have hq : DifferentiableOn ℂ (fun τ : ℂ ↦ cexp (2 * π * I * τ)) upperHalfPlaneSet := by
    fun_prop
  have hq₁ : ∀ τ ∈ upperHalfPlaneSet, ‖cexp (2 * π * I * τ)‖ < 1 := fun τ hτ ↦
    norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have h := (hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_upperHalfPlaneSet hq.continuousOn
    hq₁ hw.continuousOn).mul₀
    (hasProdLocallyUniformlyOn_one_sub_pow_mul isOpen_upperHalfPlaneSet hq.continuousOn hq₁
      hw'.continuousOn)
    (differentiableOn_tprod_one_sub_pow_mul isOpen_upperHalfPlaneSet hq hq₁ hw).continuousOn
    (differentiableOn_tprod_one_sub_pow_mul isOpen_upperHalfPlaneSet hq hq₁ hw').continuousOn
  refine (h.congr fun s τ _ ↦ ?_).congr_right fun τ hτ ↦ ?_
  · simp [Finset.prod_mul_distrib]
  · have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
    exact ((multipliable_one_sub_pow_mul hq _).tprod_mul (multipliable_one_sub_pow_mul hq _)).symm

/-- *The Siegel function is holomorphic* on the upper half-plane. -/
theorem differentiableOn_siegelFunction (r : Fin 2 → ℝ) :
    DifferentiableOn ℂ (siegelFunction r) upperHalfPlaneSet := by
  refine DifferentiableOn.congr ?_ fun τ hτ ↦ siegelFunction_eq_mul_tprod_mul_tprod r hτ
  have hq₁ : ∀ τ ∈ upperHalfPlaneSet, ‖cexp (2 * π * I * τ)‖ < 1 := fun τ hτ ↦
    norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  refine (DifferentiableOn.mul (by fun_prop) ?_)
  exact (differentiableOn_tprod_one_sub_pow_mul isOpen_upperHalfPlaneSet (by fun_prop) hq₁
    (by fun_prop)).mul
    (differentiableOn_tprod_one_sub_pow_mul isOpen_upperHalfPlaneSet (by fun_prop) hq₁
      (by fun_prop))

/-- The Siegel function is holomorphic as a function on $`\mathbb{H}`. -/
theorem mdifferentiable_siegelFunction (r : Fin 2 → ℝ) :
    MDiff fun τ : ℍ ↦ siegelFunction r τ := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  exact (differentiableOn_siegelFunction r).congr fun z hz ↦ by
    simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- *The Siegel function has no zeros* on the upper half-plane when $`r \notin \mathbb{Z}^2`. -/
theorem siegelFunction_ne_zero {r : Fin 2 → ℝ} (hr : ∀ s : Fin 2 → ℤ, r ≠ fun i ↦ (s i : ℝ))
    {τ : ℂ} (hτ : 0 < τ.im) : siegelFunction r τ ≠ 0 := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  rw [siegelFunction_eq_qTheta]
  refine mul_ne_zero (by simp [exp_ne_zero]) (qTheta_ne_zero hq fun k hk ↦ ?_)
  have h : cexp (2 * π * I * τ) ^ (-k) * cexp (2 * π * I * (r 0 * τ + r 1)) = 1 := by
    rw [hk, ← zpow_add₀ (exp_ne_zero _), neg_add_cancel, zpow_zero]
  rw [exp_two_pi_mul_I_mul_zpow_mul_exp, ← ofReal_intCast, ← ofReal_add] at h
  obtain ⟨h0, j, h1⟩ := (exp_two_pi_mul_I_mul_ofReal_mul_add_ofReal_eq_one_iff hτ.ne').mp h
  refine hr ![k, j] ?_
  ext i
  fin_cases i
  · push_cast at h0
    simpa using (neg_add_eq_zero.mp h0).symm
  · simpa using h1

end Analytic

section Translation

/-! ### Translations of $`r` and of $`\tau` -/

/-- *Translating $`r_2` by an integer*:
$`g_{(r_1, r_2 + n)} = (-1)^n e^{\pi i n r_1} g_{(r_1, r_2)}`. -/
private theorem siegelFunction_add_zero_intCast (r : Fin 2 → ℝ) (n : ℤ) (τ : ℂ) :
    siegelFunction (r + ![0, (n : ℝ)]) τ =
      (-1) ^ n * cexp (π * I * n * r 0) * siegelFunction r τ := by
  have hw : cexp (2 * π * I * (r 0 * τ + ((r 1 + n : ℝ) : ℂ))) =
      cexp (2 * π * I * (r 0 * τ + r 1)) := by
    rw [show 2 * π * I * (r 0 * τ + ((r 1 + n : ℝ) : ℂ)) =
      2 * π * I * (r 0 * τ + r 1) + n * (2 * π * I) by push_cast; ring,
      Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [siegelFunction_eq_qTheta, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, hw]
  have h : cexp (π * I * ((r 1 + n : ℝ) : ℂ) * (r 0 - 1)) =
      cexp (n * -(π * I)) * cexp (π * I * n * r 0) * cexp (π * I * r 1 * (r 0 - 1)) := by
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_intCast_mul, Complex.exp_neg_pi_mul_I]
  ring

/-- *Translating $`r_1` by one*: $`g_{(r_1 + 1, r_2)} = -e^{-\pi i r_2} g_{(r_1, r_2)}` on the upper
half-plane. -/
private theorem siegelFunction_add_one_zero (r : Fin 2 → ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction (r + ![1, 0]) τ = -cexp (-(π * I * r 1)) * siegelFunction r τ := by
  have hq : ‖cexp (2 * π * I * τ)‖ < 1 := norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hw : cexp (2 * π * I * (((r 0 + 1 : ℝ) : ℂ) * τ + r 1)) =
      cexp (2 * π * I * τ) * cexp (2 * π * I * (r 0 * τ + r 1)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [siegelFunction_eq_qTheta, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, hw,
    qTheta_mul_left hq (exp_ne_zero _) (exp_ne_zero _), ← Complex.exp_neg]
  have h : cexp (π * I * bernoulliFun 2 (r 0 + 1) * τ) * cexp (π * I * r 1 * ((r 0 + 1 : ℝ) - 1)) *
      cexp (-(2 * π * I * (r 0 * τ + r 1))) =
      cexp (-(π * I * r 1)) * cexp (π * I * bernoulliFun 2 (r 0) * τ) *
        cexp (π * I * r 1 * (r 0 - 1)) := by
    simp only [← Complex.exp_add, bernoulliFun_two]
    congr 1
    push_cast
    ring
  linear_combination (qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * (r 0 * τ + r 1)))) * h

/-- Translating $`r_1` by a natural number {lean}`m`. -/
private theorem siegelFunction_add_natCast_zero (r : Fin 2 → ℝ) (m : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction (r + ![(m : ℝ), 0]) τ =
      (-1) ^ m * cexp (-(π * I * m * r 1)) * siegelFunction r τ := by
  induction m with
  | zero =>
    rw [show ![((0 : ℕ) : ℝ), 0] = 0 by ext i; fin_cases i <;> simp, add_zero]
    simp
  | succ m ih =>
    have h := siegelFunction_add_one_zero (r + ![(m : ℝ), 0]) hτ
    rw [add_assoc, show ![(m : ℝ), 0] + ![1, 0] = ![((m + 1 : ℕ) : ℝ), 0] by
      ext i; fin_cases i <;> simp] at h
    rw [h, ih]
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero]
    have h' : cexp (-(π * I * ((m + 1 : ℕ) : ℂ) * r 1)) =
        cexp (-(π * I * r 1)) * cexp (-(π * I * m * r 1)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h', pow_succ]
    ring

/-- *Translating $`r_1` by an integer*:
$`g_{(r_1 + m, r_2)} = (-1)^m e^{-\pi i m r_2} g_{(r_1, r_2)}` on the upper half-plane. -/
private theorem siegelFunction_add_intCast_zero (r : Fin 2 → ℝ) (m : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction (r + ![(m : ℝ), 0]) τ =
      (-1) ^ m * cexp (-(π * I * m * r 1)) * siegelFunction r τ := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using siegelFunction_add_natCast_zero r k hτ
  · have h := siegelFunction_add_natCast_zero (r + ![-(k : ℝ), 0]) k hτ
    rw [add_assoc, show ![-(k : ℝ), 0] + ![(k : ℝ), 0] = 0 by
      ext i; fin_cases i <;> simp, add_zero] at h
    simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero] at h
    simp only [Int.cast_neg, Int.cast_natCast]
    have h₁ : ((-1 : ℂ) ^ (-(k : ℤ))) * (-1) ^ k = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))]
    have h₂ : cexp (-(π * I * -(k : ℂ) * r 1)) * cexp (-(π * I * k * r 1)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring
    rw [h]
    linear_combination (-(siegelFunction (r + ![-(k : ℝ), 0]) τ) *
      cexp (-(π * I * -(k : ℂ) * r 1)) * cexp (-(π * I * k * r 1))) * h₁ -
      siegelFunction (r + ![-(k : ℝ), 0]) τ * h₂

/-- *Translating {lean}`r` by an integral vector.* For $`s = (s_1, s_2) \in \mathbb{Z}^2`,
$`g_{r + s} = (-1)^{s_1 s_2 + s_1 + s_2} e^{-\pi i (s_1 r_2 - s_2 r_1)} g_r` on the upper
half-plane. In particular $`g_r` depends on {lean}`r` modulo $`\mathbb{Z}^2` only up to a root of
unity when {lean}`r` is rational. -/
theorem siegelFunction_add_intCast (r : Fin 2 → ℝ) (s : Fin 2 → ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction (r + fun i ↦ (s i : ℝ)) τ =
      (-1) ^ (s 0 * s 1 + s 0 + s 1) * cexp (-(π * I * (s 0 * r 1 - s 1 * r 0))) *
        siegelFunction r τ := by
  have hs : (r + fun i ↦ (s i : ℝ)) = r + ![0, (s 1 : ℝ)] + ![(s 0 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail, add_comm]
  rw [hs, siegelFunction_add_intCast_zero _ _ hτ, siegelFunction_add_zero_intCast]
  simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpow : (-1 : ℂ) ^ (s 0 * s 1 + s 0 + s 1) =
      cexp (-(π * I * s 0 * s 1)) * (-1) ^ s 0 * (-1) ^ s 1 := by
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num),
      show -(π * I * s 0 * s 1) = ((s 0 * s 1 : ℤ) : ℂ) * -(π * I) by push_cast; ring,
      Complex.exp_intCast_mul, Complex.exp_neg_pi_mul_I]
  have hexp : cexp (-(π * I * s 0 * ((r 1 + s 1 : ℝ) : ℂ))) * cexp (π * I * s 1 * r 0) =
      cexp (-(π * I * s 0 * s 1)) * cexp (-(π * I * (s 0 * r 1 - s 1 * r 0))) := by
    simp only [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hpow]
  linear_combination ((-1) ^ s 0 * (-1) ^ s 1 * siegelFunction r τ) * hexp

/-- *The translation $`\tau \mapsto \tau + 1`*: $`g_r(\tau + 1) = e^{\pi i / 6} g_{r T}(\tau)`,
where $`r T = (r_1, r_1 + r_2)` is the row vector {lean}`r` multiplied on the right by
$`T = [[1, 1], [0, 1]]`. -/
theorem siegelFunction_apply_add_one (r : Fin 2 → ℝ) (τ : ℂ) :
    siegelFunction r (τ + 1) = cexp (π * I / 6) * siegelFunction ![r 0, r 0 + r 1] τ := by
  have hq : cexp (2 * π * I * (τ + 1)) = cexp (2 * π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, exp_two_pi_mul_I, mul_one]
  simp only [siegelFunction_eq_qTheta, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hq]
  have hw : cexp (2 * π * I * (r 0 * (τ + 1) + r 1)) =
      cexp (2 * π * I * (r 0 * τ + ((r 0 + r 1 : ℝ) : ℂ))) := by
    congr 1
    push_cast
    ring
  have h : cexp (π * I * bernoulliFun 2 (r 0) * (τ + 1)) * cexp (π * I * r 1 * (r 0 - 1)) =
      cexp (π * I / 6) * cexp (π * I * bernoulliFun 2 (r 0) * τ) *
        cexp (π * I * ((r 0 + r 1 : ℝ) : ℂ) * (r 0 - 1)) := by
    simp only [← Complex.exp_add, bernoulliFun_two]
    congr 1
    push_cast
    ring
  rw [hw]
  linear_combination (-qTheta (cexp (2 * π * I * τ))
    (cexp (2 * π * I * (r 0 * τ + ((r 0 + r 1 : ℝ) : ℂ))))) * h

/-- The factor $`e^{\pi i / 6}` in {name}`siegelFunction_apply_add_one` is a twelfth root of unity.
-/
theorem exp_pi_mul_I_div_six_pow_twelve : cexp (π * I / 6) ^ 12 = 1 := by
  rw [← Complex.exp_natCast_mul, show ((12 : ℕ) : ℂ) * (π * I / 6) = 2 * π * I by push_cast; ring,
    exp_two_pi_mul_I]

end Translation

section LevelTwo

/-! ### The Siegel functions of level two

With $`s = e^{\pi i \tau}`, so that $`q = s^2`, the three Siegel functions $`g_r` with
$`r \in (\tfrac{1}{2} \mathbb{Z})^2 \setminus \mathbb{Z}^2` modulo $`\mathbb{Z}^2` are the products
below. Multiplying them, Euler's identity
$`\prod_{n \ge 1} (1 + q^n) \prod_{n \ge 0} (1 - q^{2n+1}) = 1` collapses every infinite product,
leaving the constant $`2 \zeta_8`. -/

/-- $`g_{(0, 1/2)}(\tau) = 2 i e^{\pi i \tau / 6} (\prod_{n \ge 1} (1 + q^n))^2` on the upper
half-plane, where $`q = e^{2\pi i \tau}`. -/
theorem siegelFunction_zero_half {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] τ =
      2 * I * cexp (π * I * τ / 6) * (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) ^ 2 := by
  have hw : cexp (2 * π * I * (((0 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ))) = -1 := by
    rw [← exp_pi_mul_I]
    congr 1
    push_cast
    ring
  have hB : cexp (π * I * bernoulliFun 2 0 * τ) = cexp (π * I * τ / 6) := by
    rw [bernoulliFun_two]
    congr 1
    push_cast
    ring
  have hph : cexp (π * I * ((1 / 2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) - 1)) = -I := by
    rw [← exp_neg_pi_div_two_mul_I]
    congr 1
    push_cast
    ring
  rw [siegelFunction_eq_qTheta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hw, hB, hph, qTheta_neg_one (norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)]
  ring

/-- $`g_{(0, 1/2)}(\tau)^{12} = 4096 q (\prod_{n \ge 1} (1 + q^n))^{24}` on the upper half-plane,
where $`q = e^{2\pi i \tau}`. -/
theorem siegelFunction_zero_half_pow_twelve {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] τ ^ 12 =
      4096 * cexp (2 * π * I * τ) * (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) ^ 24 := by
  have hI : (2 * I) ^ 12 = 4096 := by
    rw [mul_pow, show I ^ 12 = (I ^ 4) ^ 3 by ring, I_pow_four]
    norm_num
  have he : cexp (π * I * τ / 6) ^ 12 = cexp (2 * π * I * τ) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [siegelFunction_zero_half hτ, mul_pow, mul_pow, hI, he, ← pow_mul]

/-- $`g_{(1/2, 0)}(\tau) = -e^{-\pi i \tau / 12} (\prod_{n \ge 0} (1 - s^{2n+1}))^2` on the upper
half-plane, where $`s = e^{\pi i \tau}`. -/
theorem siegelFunction_half_zero {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] τ =
      -cexp (-(π * I * τ / 12)) * (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1))) ^ 2 := by
  have hw : cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) * τ + ((0 : ℝ) : ℂ))) = cexp (π * I * τ) := by
    congr 1
    push_cast
    ring
  have hB : cexp (π * I * bernoulliFun 2 (1 / 2) * τ) = cexp (-(π * I * τ / 12)) := by
    rw [bernoulliFun_two]
    congr 1
    push_cast
    ring
  rw [siegelFunction_eq_qTheta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq τ, hw, hB,
    qTheta_sq_self (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ)]
  simp

/--
$`g_{(1/2, 1/2)}(\tau) = -e^{-\pi i / 4} e^{-\pi i \tau / 12} (\prod_{n \ge 0} (1 + s^{2n+1}))^2`
on the upper half-plane, where $`s = e^{\pi i \tau}`. -/
theorem siegelFunction_half_half {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 1 / 2] τ =
      -cexp (-(π * I / 4)) * cexp (-(π * I * τ / 12)) *
        (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2 := by
  have hs : ‖-cexp (π * I * τ)‖ < 1 := by
    rw [norm_neg]
    exact TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ
  have hq : cexp (2 * π * I * τ) = (-cexp (π * I * τ)) ^ 2 := by
    rw [neg_sq, Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq]
  have hw : cexp (2 * π * I * (((1 / 2 : ℝ) : ℂ) * τ + ((1 / 2 : ℝ) : ℂ))) =
      -cexp (π * I * τ) := by
    rw [← mul_neg_one, ← exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hB : cexp (π * I * bernoulliFun 2 (1 / 2) * τ) = cexp (-(π * I * τ / 12)) := by
    rw [bernoulliFun_two]
    congr 1
    push_cast
    ring
  have hph : cexp (π * I * ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - 1)) =
      cexp (-(π * I / 4)) := by
    congr 1
    push_cast
    ring
  rw [siegelFunction_eq_qTheta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hq, hw, hB, hph, qTheta_sq_self hs]
  simp only [sub_neg_pow_odd]
  ring

/-- *The product of the level-two Siegel functions*: $`g_0 g_1 g_2 = 2 \zeta_8` on the upper
half-plane, where $`g_0 = g_{(0, 1/2)}`, $`g_1 = g_{(1/2, 0)}`, $`g_2 = g_{(1/2, 1/2)}` and
$`\zeta_8 = e^{2\pi i / 8}`. -/
theorem siegelFunction_zero_half_mul_half_zero_mul_half_half {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] τ * siegelFunction ![1 / 2, 0] τ *
      siegelFunction ![1 / 2, 1 / 2] τ = 2 * cexp (2 * π * I / 8) := by
  -- Euler's identity in `q = s²` with `s = e^{π i τ}`, the odd product in `q` split into two odd
  -- products in `s`: `E O O⁺ = 1` with `E = ∏ (1 + qⁿ)` and `O, O⁺ = ∏ (1 ∓ s^{2n+1})`.
  have heuler := tprod_one_add_pow_mul_tprod_one_sub_pow_odd (norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)
  rw [Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq τ,
    ← tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd
      (TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff.mpr hτ),
    ← mul_assoc] at heuler
  -- The exponential prefactors multiply to `2 ζ₈`.
  have hexp : 2 * I * cexp (π * I * τ / 6) * cexp (-(π * I * τ / 12)) * cexp (-(π * I / 4)) *
      cexp (-(π * I * τ / 12)) = 2 * cexp (2 * π * I / 8) := by
    rw [show 2 * π * I / 8 = π / 2 * I + π * I * τ / 6 + -(π * I * τ / 12) + -(π * I / 4) +
      -(π * I * τ / 12) by ring]
    simp only [Complex.exp_add, exp_pi_div_two_mul_I]
    ring
  rw [siegelFunction_zero_half hτ, siegelFunction_half_zero hτ, siegelFunction_half_half hτ,
    Complex.exp_two_pi_mul_I_mul_eq_exp_pi_mul_I_mul_sq τ, ← hexp]
  -- Write the right-hand side as the prefactor times `(E O O⁺)² = 1`.
  conv_rhs => rw [← mul_one (2 * I * _ * _ * _ * _), ← (one_pow 2 : (1 : ℂ) ^ 2 = 1), ← heuler]
  ring

private theorem exp_neg_pi_I_mul_div_twelve_pow_four (τ : ℂ) :
    cexp (-(π * I * τ / 12)) ^ 4 = cexp (-(π * I * τ / 3)) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- $`g_0^4 = 16 q^{1/3} / (\prod_{n \ge 0} (1 - q^{2n+1}))^8` for $`q = e^{2\pi i \tau}`, where
$`q^{1/3} = e^{2\pi i \tau / 3}`. -/
theorem siegelFunction_zero_half_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![0, 1 / 2] τ ^ 4 =
      16 * 𝕢 3 τ / (∏' n : ℕ, (1 - 𝕢 1 τ ^ (2 * n + 1))) ^ 8 := by
  have hq : 𝕢 1 τ = cexp (2 * π * I * τ) := by simp [Function.Periodic.qParam]
  have heuler :=
    tprod_one_add_pow_mul_tprod_one_sub_pow_odd (norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩)
  have he : cexp (π * I * τ / 6) ^ 4 = 𝕢 3 τ := by
    rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [eq_div_iff (pow_ne_zero 8
      (tprod_one_sub_pow_odd_ne_zero (Function.Periodic.norm_qParam_lt_one one_pos hτ))), hq,
    siegelFunction_zero_half hτ, ← he]
  calc (2 * I * cexp (π * I * τ / 6) * (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) ^ 4 *
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (2 * n + 1))) ^ 8
      = 16 * I ^ 4 * cexp (π * I * τ / 6) ^ 4 *
          ((∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1))) *
            ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (2 * n + 1))) ^ 8 := by ring
    _ = 16 * cexp (π * I * τ / 6) ^ 4 := by rw [heuler, I_pow_four]; ring

/-- $`g_1^4 = s^{-1/3} (\prod_{n \ge 0} (1 - s^{2n+1}))^8` for $`s = e^{\pi i \tau}`, where
$`s^{-1/3} = e^{-\pi i \tau / 3}`. -/
theorem siegelFunction_half_zero_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] τ ^ 4 =
      cexp (-(π * I * τ / 3)) * (∏' n : ℕ, (1 - 𝕢 2 τ ^ (2 * n + 1))) ^ 8 := by
  rw [siegelFunction_half_zero hτ, Periodic.exp_pi_mul_I_mul_eq_qParam_two, mul_pow, neg_pow,
    exp_neg_pi_I_mul_div_twelve_pow_four, ← pow_mul]
  norm_num

/-- $`g_2^4 = -s^{-1/3} (\prod_{n \ge 0} (1 - (-s)^{2n+1}))^8` for $`s = e^{\pi i \tau}`, where
$`s^{-1/3} = e^{-\pi i \tau / 3}`. -/
theorem siegelFunction_half_half_pow_four {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 1 / 2] τ ^ 4 =
      -(cexp (-(π * I * τ / 3)) * (∏' n : ℕ, (1 - (-𝕢 2 τ) ^ (2 * n + 1))) ^ 8) := by
  have hodd : ∏' n : ℕ, (1 + 𝕢 2 τ ^ (2 * n + 1)) = ∏' n : ℕ, (1 - (-𝕢 2 τ) ^ (2 * n + 1)) :=
    tprod_congr fun n ↦ (sub_neg_pow_odd 1 _ n).symm
  rw [siegelFunction_half_half hτ, Periodic.exp_pi_mul_I_mul_eq_qParam_two, hodd, mul_pow, mul_pow,
    neg_pow,
    exp_neg_pi_I_mul_div_twelve_pow_four, exp_neg_pi_mul_I_div_four_pow_four, ← pow_mul]
  norm_num

/-- $`g_0^4 g_1^4 g_2^4 = -16`, the fourth power of $`g_0 g_1 g_2 = 2 \zeta_8`. -/
theorem siegelFunction_pow_four_mul_mul (τ : ℍ) :
    siegelFunction ![0, 1 / 2] τ ^ 4 * siegelFunction ![1 / 2, 0] τ ^ 4 *
      siegelFunction ![1 / 2, 1 / 2] τ ^ 4 = -16 := by
  -- Normalize the exponent to the quarter-turn form used by the shared power lemma.
  rw [← mul_pow, ← mul_pow, siegelFunction_zero_half_mul_half_zero_mul_half_half τ.im_pos,
    mul_pow, show 2 * π * I / 8 = π * I / 4 by ring, exp_pi_mul_I_div_four_pow_four]
  norm_num

/-- $`g_0(\tau + 1) = e^{\pi i / 6} g_0(\tau)` for $`g_0 = g_{(0, 1/2)}`. -/
theorem siegelFunction_zero_half_apply_add_one (τ : ℂ) :
    siegelFunction ![0, 1 / 2] (τ + 1) = cexp (π * I / 6) * siegelFunction ![0, 1 / 2] τ := by
  rw [siegelFunction_apply_add_one]
  simp

/-- $`g_1(\tau + 1) = e^{\pi i / 6} g_2(\tau)` for $`g_1 = g_{(1/2, 0)}` and
$`g_2 = g_{(1/2, 1/2)}`. -/
theorem siegelFunction_half_zero_apply_add_one (τ : ℂ) :
    siegelFunction ![1 / 2, 0] (τ + 1) = cexp (π * I / 6) * siegelFunction ![1 / 2, 1 / 2] τ := by
  rw [siegelFunction_apply_add_one]
  simp

/-- $`g_2(\tau + 1) = e^{-\pi i / 3} g_1(\tau)` for $`g_1 = g_{(1/2, 0)}` and
$`g_2 = g_{(1/2, 1/2)}`. -/
theorem siegelFunction_half_half_apply_add_one (τ : ℂ) :
    siegelFunction ![1 / 2, 1 / 2] (τ + 1) =
      cexp (-(π * I / 3)) * siegelFunction ![1 / 2, 0] τ := by
  -- `g₂ T = g_{(1/2, 1)}`, the translate of `g₁` by `(0, 1)`.
  have h := siegelFunction_add_zero_intCast ![1 / 2, 0] 1 τ
  have hr : ![1 / 2, 0] + ![0, ((1 : ℤ) : ℝ)] = ![1 / 2, 1 / 2 + 1 / 2] := by
    ext i; fin_cases i <;> norm_num
  have harg : -(π * I / 3) = π * I / 6 + π * I / 2 + -(π * I) := by ring
  have he : cexp (-(π * I / 3)) = -cexp (π * I / 6) * cexp (π * I / 2) := by
    rw [harg, Complex.exp_add, Complex.exp_add, exp_neg_pi_mul_I]
    ring
  have hph : (π : ℂ) * I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = π * I / 2 := by
    push_cast
    ring
  rw [hr] at h
  rw [siegelFunction_apply_add_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
  rw [h, he, hph]
  ring

end LevelTwo

end TauCeti.ModularForm
