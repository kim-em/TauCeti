/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Eta
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant
import scripts.DocRoles

set_option doc.verso true

/-!
# Weber's cubic: the level-two Siegel functions and the modular invariant $`j`

The twelfth powers of the three level-two Siegel functions $`g_0 = g_{(0, 1/2)}`,
$`g_1 = g_{(1/2, 0)}` and $`g_2 = g_{(1/2, 1/2)}` are the three roots of

  $`(X + 16)^3 - j X = X^3 + 48 X^2 + (768 - j) X + 4096`,

so that $`(g^{12} + 16)^3 = j g^{12}` for each of them. In Weber's notation
$`g_0^{12} = \mathfrak{f}_2^{24}`, $`g_1^{12} = \mathfrak{f}_1^{24}` and
$`g_2^{12} = -\mathfrak{f}^{24}`.

The proof compares elementary symmetric functions. The product $`g_0^{12} g_1^{12} g_2^{12} = -4096`
is the twelfth power of $`g_0 g_1 g_2 = 2 \zeta_8`. The cubic with roots
$`g_0^{12}, g_1^{12}, g_2^{12}` is invariant under $`\operatorname{SL}_2(\mathbb{Z})`
({name (full := TauCeti.ModularForm.prod_X_sub_C_siegelFunction_pow_twelve_smul)}`prod_X_sub_C_siegelFunction_pow_twelve_smul`),
so $`g_0^{12} + g_1^{12} + g_2^{12}` and
$`g_0^{12} g_1^{12} + g_0^{12} g_2^{12} + g_1^{12} g_2^{12} + j` are holomorphic
$`\operatorname{SL}_2(\mathbb{Z})`-invariant functions. Both have limits at $`i\infty`, so they are
constant ({name}`TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty`), and the constants are the
limits $`-48` and $`768`.

The limits come from the product expansions. With $`s = e^{\pi i \tau}`, $`q = s^2` and
$`\Phi(s) = \prod_{n \ge 0} (1 - s^{2n+1})^{24}`, one has $`g_1^{12} = s^{-1} \Phi(s)` and
$`g_2^{12} = -s^{-1} \Phi(-s)`, and $`\Phi(s) \Phi(-s) = \Phi(q)`. Since
$`\Phi(s) = 1 - 24 s + O(s^2)`, at $`i\infty`
$`g_1^{12} + g_2^{12} = (\Phi(s) - \Phi(-s)) / s \to -48` and
$`g_1^{12} g_2^{12} + q^{-1} = (1 - \Phi(q)) / q \to 24`, while
$`g_0^{12} = 4096 q / \Phi(q) \to 0`. Together with $`j - q^{-1} \to 744` this gives the two
constants.

This is the input for the cube root $`\gamma_2 = (g^{12} + 16) / g^4` of $`j`.

## Main results

* {forward}`TauCeti.ModularForm.prod_X_sub_C_siegelFunction_pow_twelve`: Weber's cubic
  $`(X - g_0^{12})(X - g_1^{12})(X - g_2^{12}) = (X + 16)^3 - j X`.
* {forward}`TauCeti.ModularForm.siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_zero_pow_twelve_add_sixteen_pow_three`,
  {forward}`TauCeti.ModularForm.siegelFunction_half_half_pow_twelve_add_sixteen_pow_three`:
  $`(g^{12} + 16)^3 = j g^{12}` for $`g = g_0, g_1, g_2`.

## References

* H. Weber, _Lehrbuch der Algebra_, Band III (the functions
  $`\mathfrak{f}, \mathfrak{f}_1, \mathfrak{f}_2` and the cubic satisfied by their 24th powers).
* D. A. Cox, _Primes of the Form x² + ny²_, §12 (Weber's functions and $`\gamma_2`).
* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §5.
-/

public section

open Complex Polynomial Filter Topology
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups Manifold

namespace TauCeti.ModularForm

local notation "𝕢" => Function.Periodic.qParam

/-! ### The twelfth powers as products in $`s = e^{\pi i \tau}` -/

/-- $`(\prod_{n \ge 0} (1 - s^{2n+1}))^{24} = 1 - 24 s + O(s^2)`. -/
private theorem hasDerivAt_tprod_one_sub_pow_odd_pow :
    HasDerivAt (fun s : ℂ ↦ (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 24) (-24) 0 := by
  simpa using (hasDerivAt_tprod_one_sub_pow_odd (𝕜 := ℂ)).fun_pow 24

/-- $`\Phi(s) \Phi(-s) = \Phi(s^2)` for $`\Phi(s) = (\prod_{n \ge 0} (1 - s^{2n+1}))^{24}` and
$`\|s\| < 1`. -/
private theorem tprod_one_sub_pow_odd_pow_mul_neg {s : ℂ} (hs : ‖s‖ < 1) :
    (∏' n : ℕ, (1 - s ^ (2 * n + 1))) ^ 24 * (∏' n : ℕ, (1 - (-s) ^ (2 * n + 1))) ^ 24 =
      (∏' n : ℕ, (1 - (s ^ 2) ^ (2 * n + 1))) ^ 24 := by
  have hodd : ∏' n : ℕ, (1 - (-s) ^ (2 * n + 1)) = ∏' n : ℕ, (1 + s ^ (2 * n + 1)) :=
    tprod_congr fun n ↦ sub_neg_pow_odd 1 _ n
  rw [hodd, ← mul_pow, tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hs]

private theorem exp_neg_pi_I_mul_div_three_pow_three (τ : ℂ) :
    cexp (-(π * I * τ / 3)) ^ 3 = (𝕢 2 τ)⁻¹ := by
  rw [Function.Periodic.qParam, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- $`g_1^{12} = s^{-1} (\prod_{n \ge 0} (1 - s^{2n+1}))^{24}` for $`s = e^{\pi i \tau}`. -/
private theorem siegelFunction_half_zero_pow_twelve {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] τ ^ 12 =
      (𝕢 2 τ)⁻¹ * (∏' n : ℕ, (1 - 𝕢 2 τ ^ (2 * n + 1))) ^ 24 := by
  calc siegelFunction ![1 / 2, 0] τ ^ 12 = (siegelFunction ![1 / 2, 0] τ ^ 4) ^ 3 := by ring
    _ = _ := by
      rw [siegelFunction_half_zero_pow_four hτ, ← exp_neg_pi_I_mul_div_three_pow_three]
      ring

/-- $`g_2^{12} = -s^{-1} (\prod_{n \ge 0} (1 - (-s)^{2n+1}))^{24}` for $`s = e^{\pi i \tau}`. -/
private theorem siegelFunction_half_half_pow_twelve {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 1 / 2] τ ^ 12 =
      -((𝕢 2 τ)⁻¹ * (∏' n : ℕ, (1 - (-𝕢 2 τ) ^ (2 * n + 1))) ^ 24) := by
  calc siegelFunction ![1 / 2, 1 / 2] τ ^ 12 = (siegelFunction ![1 / 2, 1 / 2] τ ^ 4) ^ 3 := by
        ring
    _ = _ := by
      rw [siegelFunction_half_half_pow_four hτ, ← exp_neg_pi_I_mul_div_three_pow_three]
      ring

/-- $`g_0^{12} g_1^{12} g_2^{12} = -4096`, the cube of $`g_0^4 g_1^4 g_2^4 = -16`. -/
private theorem siegelFunction_pow_twelve_mul_mul (τ : ℍ) :
    siegelFunction ![0, 1 / 2] τ ^ 12 * siegelFunction ![1 / 2, 0] τ ^ 12 *
      siegelFunction ![1 / 2, 1 / 2] τ ^ 12 = -4096 := by
  calc siegelFunction ![0, 1 / 2] τ ^ 12 * siegelFunction ![1 / 2, 0] τ ^ 12 *
        siegelFunction ![1 / 2, 1 / 2] τ ^ 12
      = (siegelFunction ![0, 1 / 2] τ ^ 4 * siegelFunction ![1 / 2, 0] τ ^ 4 *
          siegelFunction ![1 / 2, 1 / 2] τ ^ 4) ^ 3 := by ring
    _ = -4096 := by
      rw [siegelFunction_pow_four_mul_mul]
      norm_num

/-- $`g_1^{12} g_2^{12} = -q^{-1} (\prod_{n \ge 0} (1 - q^{2n+1}))^{24}` for $`q = e^{2\pi i \tau}`.
-/
private theorem siegelFunction_half_zero_pow_twelve_mul {τ : ℂ} (hτ : 0 < τ.im) :
    siegelFunction ![1 / 2, 0] τ ^ 12 * siegelFunction ![1 / 2, 1 / 2] τ ^ 12 =
      -((𝕢 1 τ)⁻¹ * (∏' n : ℕ, (1 - 𝕢 1 τ ^ (2 * n + 1))) ^ 24) := by
  have hq : 𝕢 1 τ = 𝕢 2 τ ^ 2 := by
    simpa using (TauCeti.Periodic.qParam_nat_mul_pow (h := 1) two_ne_zero τ).symm
  rw [siegelFunction_half_zero_pow_twelve hτ, siegelFunction_half_half_pow_twelve hτ, hq,
    ← tprod_one_sub_pow_odd_pow_mul_neg (Function.Periodic.norm_qParam_lt_one two_pos hτ)]
  ring

/-! ### Limits at $`i\infty` -/

/-- $`g_1^{12} + g_2^{12} \to -48` at $`i\infty`. -/
private theorem tendsto_siegelFunction_half_zero_pow_twelve_add :
    Tendsto (fun τ : ℍ ↦ siegelFunction ![1 / 2, 0] τ ^ 12 +
      siegelFunction ![1 / 2, 1 / 2] τ ^ 12) atImInfty (𝓝 (-48)) := by
  convert (tendsto_tprod_one_sub_pow_odd_pow_sub_neg_div 24).comp
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty two_pos) using 2 with τ
  · simp only [Function.comp_apply, siegelFunction_half_zero_pow_twelve τ.im_pos,
      siegelFunction_half_half_pow_twelve τ.im_pos]
    ring
  · norm_num

/-- $`g_1^{12} g_2^{12} + q^{-1} \to 24` at $`i\infty`. -/
private theorem tendsto_siegelFunction_half_zero_pow_twelve_mul_add_inv_qParam :
    Tendsto (fun τ : ℍ ↦ siegelFunction ![1 / 2, 0] τ ^ 12 *
      siegelFunction ![1 / 2, 1 / 2] τ ^ 12 + (𝕢 1 τ)⁻¹) atImInfty (𝓝 24) := by
  have h := (hasDerivAt_tprod_one_sub_pow_odd_pow.tendsto_slope_zero.comp
    (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos)).neg
  norm_num at h
  refine h.congr fun τ ↦ ?_
  simp only [siegelFunction_half_zero_pow_twelve_mul τ.im_pos]
  ring

/-- $`g_0^{12} \to 0` at $`i\infty`. -/
private theorem tendsto_siegelFunction_zero_half_pow_twelve :
    Tendsto (fun τ : ℍ ↦ siegelFunction ![0, 1 / 2] τ ^ 12) atImInfty (𝓝 0) := by
  have hq := (TauCeti.UpperHalfPlane.tendsto_qParam_atImInfty one_pos).mono_right
    nhdsWithin_le_nhds
  have h : Tendsto (fun τ : ℍ ↦ 4096 * 𝕢 1 τ / (∏' n : ℕ, (1 - 𝕢 1 τ ^ (2 * n + 1))) ^ 24)
      atImInfty (𝓝 0) := by
    have h := (hq.const_mul 4096).div (tendsto_tprod_one_sub_qParam_pow_odd_pow 24) one_ne_zero
    rwa [mul_zero, zero_div] at h
  refine h.congr fun τ ↦ ?_
  -- `g₀¹² = -4096 / (g₁¹² g₂¹²)`.
  have h₃ := siegelFunction_pow_twelve_mul_mul τ
  rw [mul_assoc, siegelFunction_half_zero_pow_twelve_mul τ.im_pos] at h₃
  have hq₀ : 𝕢 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hΦ₀ : (∏' n : ℕ, (1 - 𝕢 1 (τ : ℂ) ^ (2 * n + 1))) ^ 24 ≠ 0 :=
    pow_ne_zero 24 (tprod_one_sub_pow_odd_ne_zero (Function.Periodic.norm_qParam_lt_one one_pos
      τ.im_pos))
  rw [div_eq_iff hΦ₀]
  field_simp at h₃
  linear_combination h₃

/-! ### The symmetric functions of the twelfth powers -/

/-- $`g_0^{12} + g_1^{12} + g_2^{12} = -48`. -/
private theorem siegelFunction_pow_twelve_add_add (τ : ℍ) :
    siegelFunction ![0, 1 / 2] τ ^ 12 + siegelFunction ![1 / 2, 0] τ ^ 12 +
      siegelFunction ![1 / 2, 1 / 2] τ ^ 12 = -48 := by
  refine levelOne_eq_of_tendsto_atImInfty (F := fun τ : ℍ ↦ siegelFunction ![0, 1 / 2] τ ^ 12 +
    siegelFunction ![1 / 2, 0] τ ^ 12 + siegelFunction ![1 / 2, 1 / 2] τ ^ 12) ?_ ?_ ?_ τ
  · exact (((mdifferentiable_siegelFunction _).pow 12).add
      ((mdifferentiable_siegelFunction _).pow 12)).add
      ((mdifferentiable_siegelFunction _).pow 12)
  · exact fun γ τ ↦ (TauCeti.Polynomial.add_add_eq_and_mul_add_mul_add_mul_eq
      (prod_X_sub_C_siegelFunction_pow_twelve_smul γ τ)).1
  · have h := tendsto_siegelFunction_zero_half_pow_twelve.add
      tendsto_siegelFunction_half_zero_pow_twelve_add
    rw [zero_add] at h
    exact h.congr fun τ ↦ by ring

/-- $`g_0^{12} g_1^{12} + g_0^{12} g_2^{12} + g_1^{12} g_2^{12} = 768 - j`. -/
private theorem siegelFunction_pow_twelve_mul_add_mul_add_mul (τ : ℍ) :
    siegelFunction ![0, 1 / 2] τ ^ 12 * siegelFunction ![1 / 2, 0] τ ^ 12 +
      siegelFunction ![0, 1 / 2] τ ^ 12 * siegelFunction ![1 / 2, 1 / 2] τ ^ 12 +
      siegelFunction ![1 / 2, 0] τ ^ 12 * siegelFunction ![1 / 2, 1 / 2] τ ^ 12 = 768 - j τ := by
  have h := levelOne_eq_of_tendsto_atImInfty (F := fun τ : ℍ ↦
    siegelFunction ![0, 1 / 2] τ ^ 12 * siegelFunction ![1 / 2, 0] τ ^ 12 +
      siegelFunction ![0, 1 / 2] τ ^ 12 * siegelFunction ![1 / 2, 1 / 2] τ ^ 12 +
      siegelFunction ![1 / 2, 0] τ ^ 12 * siegelFunction ![1 / 2, 1 / 2] τ ^ 12 + j τ) (c := 768)
    ?_ ?_ ?_ τ
  · exact eq_sub_of_add_eq h
  · have h₀ := (mdifferentiable_siegelFunction ![0, 1 / 2]).pow 12
    have h₁ := (mdifferentiable_siegelFunction ![1 / 2, 0]).pow 12
    have h₂ := (mdifferentiable_siegelFunction ![1 / 2, 1 / 2]).pow 12
    exact (((h₀.mul h₁).add (h₀.mul h₂)).add (h₁.mul h₂)).add j_mdifferentiable
  · intro γ τ
    rw [(TauCeti.Polynomial.add_add_eq_and_mul_add_mul_add_mul_eq
      (prod_X_sub_C_siegelFunction_pow_twelve_smul γ τ)).2, j_smul_SL2Z]
  · -- Split as `g₀¹² (g₁¹² + g₂¹²) + (g₁¹² g₂¹² + q⁻¹) + (j - q⁻¹) → 0 · (-48) + 24 + 744`.
    have h := ((tendsto_siegelFunction_zero_half_pow_twelve.mul
      tendsto_siegelFunction_half_zero_pow_twelve_add).add
      tendsto_siegelFunction_half_zero_pow_twelve_mul_add_inv_qParam).add
      tendsto_j_sub_inv_qParam_atImInfty
    norm_num at h
    exact h.congr fun τ ↦ by ring

/-! ### Weber's cubic -/

/-- *Weber's cubic.* The twelfth powers of the level-two Siegel functions $`g_0 = g_{(0, 1/2)}`,
$`g_1 = g_{(1/2, 0)}` and $`g_2 = g_{(1/2, 1/2)}` are the three roots of $`(X + 16)^3 - j X`. -/
theorem prod_X_sub_C_siegelFunction_pow_twelve (τ : ℍ) :
    (X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) * (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12)) =
      (X + 16) ^ 3 - C (j τ) * X := by
  have h₁ := siegelFunction_pow_twelve_add_add τ
  have h₂ := siegelFunction_pow_twelve_mul_add_mul_add_mul τ
  have h₃ := siegelFunction_pow_twelve_mul_mul τ
  set a := siegelFunction ![0, 1 / 2] τ ^ 12
  set b := siegelFunction ![1 / 2, 0] τ ^ 12
  set c := siegelFunction ![1 / 2, 1 / 2] τ ^ 12
  have key : (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + a * c + b * c) * X - C (a * b * c) := by
    simp only [map_add, map_mul]
    ring
  rw [key, h₁, h₂, h₃]
  simp only [map_neg, map_sub, map_ofNat]
  ring

/-- A root {lean}`x` of Weber's cubic satisfies $`(x + 16)^3 = j x`. -/
private theorem add_sixteen_pow_three_of_eval_eq_zero {x : ℂ} (τ : ℍ)
    (hx : ((X - C (siegelFunction ![0, 1 / 2] τ ^ 12)) *
      (X - C (siegelFunction ![1 / 2, 0] τ ^ 12)) *
        (X - C (siegelFunction ![1 / 2, 1 / 2] τ ^ 12))).eval x = 0) :
    (x + 16) ^ 3 = j τ * x := by
  rw [prod_X_sub_C_siegelFunction_pow_twelve] at hx
  simp only [eval_sub, eval_pow, eval_add, eval_X, eval_ofNat, eval_mul, eval_C] at hx
  linear_combination hx

/-- $`(g_0^{12} + 16)^3 = j g_0^{12}` for $`g_0 = g_{(0, 1/2)}`. -/
theorem siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three (τ : ℍ) :
    (siegelFunction ![0, 1 / 2] τ ^ 12 + 16) ^ 3 = j τ * siegelFunction ![0, 1 / 2] τ ^ 12 :=
  add_sixteen_pow_three_of_eval_eq_zero τ (by simp)

/-- $`(g_1^{12} + 16)^3 = j g_1^{12}` for $`g_1 = g_{(1/2, 0)}`. -/
theorem siegelFunction_half_zero_pow_twelve_add_sixteen_pow_three (τ : ℍ) :
    (siegelFunction ![1 / 2, 0] τ ^ 12 + 16) ^ 3 = j τ * siegelFunction ![1 / 2, 0] τ ^ 12 :=
  add_sixteen_pow_three_of_eval_eq_zero τ (by simp)

/-- $`(g_2^{12} + 16)^3 = j g_2^{12}` for $`g_2 = g_{(1/2, 1/2)}`. -/
theorem siegelFunction_half_half_pow_twelve_add_sixteen_pow_three (τ : ℍ) :
    (siegelFunction ![1 / 2, 1 / 2] τ ^ 12 + 16) ^ 3 =
      j τ * siegelFunction ![1 / 2, 1 / 2] τ ^ 12 :=
  add_sixteen_pow_three_of_eval_eq_zero τ (by simp)

end TauCeti.ModularForm
