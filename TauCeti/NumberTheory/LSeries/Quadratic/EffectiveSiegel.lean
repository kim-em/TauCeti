/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionFree
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# A uniform lower bound for $`L(1, \chi)`, strengthening Siegel's theorem

There is an absolute constant $`c > 0` such that $`L(1, \chi) \ge c / \log N` for every nonprincipal
quadratic Dirichlet character $`\chi` of level $`N`, primitive or not
({forward}`TauCeti.quadratic_LFunction_one_lower_bound`). This is stronger than Siegel's classical
theorem, which gives for each $`\varepsilon > 0` a constant $`c_{\varepsilon} > 0` with
$`L(1, \chi) \ge c_{\varepsilon} q^{-\varepsilon}`, where $`c_{\varepsilon}` depends on
$`\varepsilon`. For a primitive character the level is its conductor $`q`. Since
$`\log q \le q^{\varepsilon} / \varepsilon`, the bound implies Siegel's bound
$`L(1, \chi) \ge c \varepsilon q^{-\varepsilon}` for every $`\varepsilon > 0`, with the same $`c`
for every $`\varepsilon` ({forward}`TauCeti.exists_pos_mul_mul_rpow_neg_le_LFunction_one_re`). For
the character $`\chi_D` of a fundamental discriminant $`D \ne 1`, of conductor $`|D|`, it reads
$`L(1, \chi_D) \ge c / \log |D|`
({forward}`TauCeti.fundamentalDiscriminantCharCast_LFunction_one_lower_bound`).

The existing proof of Siegel's theorem
({name (scope := "TauCeti.NumberTheory.LSeries.Quadratic.Siegel")}`TauCeti.Multiquadratic.quadratic_LFunction_siegel`,
after Goldfeld) splits on whether some quadratic character has a real zero close to $`1`, and its
constant depends on that hypothetical character. The proof here has no such case split: it rests on
the uniform exclusion of Landau–Siegel zeros, through the exception-free zero-free region
({name}`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`). The Lean
statement is existential and does not record the effectivity of $`c`.

Write $`L = \log N` and $`\sigma_1 = 1 + 1 / L`. The zero-free region bounds the logarithmic
derivative on the segment $`[1, \sigma_1]`, $`\operatorname{Re} L'/L(\sigma, \chi) \le B L`
({name}`TauCeti.LFunctions.exists_re_logDeriv_LFunction_le_mul_log`). Since $`L(\sigma, \chi)` is
real and positive on $`[1, \sigma_1]`, integrating $`\log L(\sigma, \chi)` from $`\sigma_1` down to
$`1` loses at most the factor $`e^B`. Finally the Euler product gives
$`L(\sigma_1, \chi) \ge \zeta(2 \sigma_1) / \zeta(\sigma_1) \ge 1 / (1 + L)`
({name}`DirichletCharacter.one_div_one_add_inv_sub_one_le_norm_LFunction`).

## Main results

* {forward}`TauCeti.quadratic_LFunction_one_lower_bound`: $`L(1, \chi) \ge c / \log N` for every
  nonprincipal quadratic character of level $`N`.
* {forward}`TauCeti.fundamentalDiscriminantCharCast_LFunction_one_lower_bound`:
  $`L(1, \chi_D) \ge c / \log |D|` for the character $`\chi_D` of every fundamental discriminant
  $`D \ne 1`.
* {forward}`TauCeti.exists_pos_mul_mul_rpow_neg_le_LFunction_one_re`: Siegel's bound
  $`L(1, \chi) \ge c \varepsilon N^{-\varepsilon}`, with one $`c` for every $`\varepsilon`.

## References

* OpenAI, _Uniform exclusion of Landau–Siegel zeros_, OpenAI mathematics release of
  1 October 2026, Theorem 1 and §1.
* J. B. Friedlander and H. Iwaniec, _A note on Dirichlet L-functions_, Expo. Math. 36 (2018),
  343–350 (the relation between the logarithmic zero gap and lower bounds for $`L(1, \chi)`).
* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Chapter 21.
-/

public section

open Complex DirichletCharacter
open scoped ComplexOrder

namespace TauCeti

/-- *A uniform lower bound for $`L(1, \chi)` of quadratic characters.* There is an absolute constant
$`c > 0` such that $`c / \log N \le L(1, \chi)` for every nonprincipal quadratic Dirichlet character
$`\chi` of every level $`N`, primitive or not. For a primitive character the level is its conductor.

This strengthens Siegel's classical theorem ($`L(1, \chi) \ge c_{\varepsilon} N^{-\varepsilon}` with
$`c_{\varepsilon}` depending on $`\varepsilon`), which follows from it
({forward}`TauCeti.exists_pos_mul_mul_rpow_neg_le_LFunction_one_re`). The uniform logarithmic bound
rests on the uniform exclusion of Landau–Siegel zeros
({name}`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`), with no case
split on an exceptional character. -/
theorem quadratic_LFunction_one_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsQuadratic →
      χ ≠ 1 → c / Real.log N ≤ (χ.LFunction 1).re := by
  obtain ⟨B, hB⟩ := LFunctions.exists_re_logDeriv_LFunction_le_mul_log
  refine ⟨Real.exp (-B) / 2, by positivity, fun N _ χ hχ hχ₁ ↦ ?_⟩
  set L := Real.log N
  have hL : 1 < L := one_lt_log_level_of_ne_one hχ₁
  set σ₁ : ℝ := 1 + L⁻¹
  have hLpos : 0 < L⁻¹ := inv_pos.mpr (by linarith)
  set f : ℝ → ℝ := fun x ↦ (χ.LFunction x).re
  have hf (x : ℝ) (hx : 1 ≤ x) : 0 < f x :=
    (Complex.pos_iff.mp (LFunction_pos_of_one_le hχ hχ₁ hx)).1
  have hderiv (x : ℝ) (hx : 1 ≤ x) :
      HasDerivAt (fun x ↦ Real.log (f x)) (logDeriv χ.LFunction x).re x :=
    hasDerivAt_log_re_LFunction_of_isQuadratic hχ (.inr hχ₁)
      (LFunction_pos_of_one_le hχ hχ₁ hx).ne'
  -- the mean value theorem for `log f` on `[1, σ₁]`, where `(log f)′ = Re L′/L ≤ B L`
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Real.log (f x))
    (fun x ↦ (logDeriv χ.LFunction x).re) (by linarith : (1 : ℝ) < σ₁)
    (fun x hx ↦ (hderiv x hx.1).continuousAt.continuousWithinAt) (fun x hx ↦ hderiv x hx.1.le)
  have hξB := hB N χ hχ₁ ξ hξ.1.le hξ.2.le
  rw [hslope, show σ₁ - 1 = L⁻¹ by simp [σ₁], div_inv_eq_mul] at hξB
  have hlog : Real.log (f σ₁) - B ≤ Real.log (f 1) := by
    linarith [le_of_mul_le_mul_right hξB (by linarith : (0 : ℝ) < L)]
  -- `f 1 ≥ e ^ (-B) f σ₁` and `f σ₁ = ‖L(σ₁, χ)‖ ≥ 1 / (1 + L) ≥ 1 / (2 L)`
  have h1 : Real.exp (-B) * f σ₁ ≤ f 1 := by
    rw [← Real.exp_log (hf 1 le_rfl), ← Real.exp_log (hf σ₁ (by linarith)), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hσ₁ : 1 / (1 + L) ≤ f σ₁ := by
    have h := χ.one_div_one_add_inv_sub_one_le_norm_LFunction (s := σ₁) (by simp [σ₁, hLpos])
    rwa [ofReal_re, show σ₁ - 1 = L⁻¹ by simp [σ₁], inv_inv,
      ← Complex.re_eq_norm.mpr (LFunction_pos_of_one_le hχ hχ₁ (s := σ₁) (by linarith)).le] at h
  have h2 : 1 / (2 * L) ≤ 1 / (1 + L) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have hf1 : f 1 = (χ.LFunction 1).re := by simp [f]
  calc Real.exp (-B) / 2 / L = Real.exp (-B) * (1 / (2 * L)) := by field_simp
    _ ≤ Real.exp (-B) * f σ₁ := by gcongr; exact h2.trans hσ₁
    _ ≤ (χ.LFunction 1).re := hf1 ▸ h1

/-- *A uniform lower bound for $`L(1, \chi_D)` for a fundamental discriminant.* There is an absolute
constant $`c > 0` such that every fundamental discriminant $`D \ne 1` satisfies
$`c / \log |D| \le L(1, \chi_D)`, read for the real part of $`L(1, \chi_D)`. This is
{name}`TauCeti.quadratic_LFunction_one_lower_bound` applied to $`\chi_D` at its level $`|D|`.

It strengthens Siegel's classical theorem ($`L(1, \chi_D) \ge c_{\varepsilon} |D|^{-\varepsilon}`
for each $`\varepsilon > 0`), and, like the bound it specialises, rests on the uniform exclusion of
Landau–Siegel zeros
({name}`TauCeti.LFunctions.exists_pos_re_le_one_sub_div_log_of_LFunction_eq_zero`). -/
theorem fundamentalDiscriminantCharCast_LFunction_one_lower_bound :
    ∃ c > 0, ∀ (D : ℤ) (hD : Int.IsFundamentalDiscr D) [NeZero D.natAbs], D ≠ 1 →
      c / Real.log |(D : ℝ)| ≤
        ((Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction 1).re := by
  obtain ⟨c, hc, hS⟩ := quadratic_LFunction_one_lower_bound
  refine ⟨c, hc, fun D hD _ h1 ↦ ?_⟩
  have hχ := hS _ _ (Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD)
    ((Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff hD).not.mpr h1)
  rwa [Nat.cast_natAbs, Int.cast_abs] at hχ

/-- *Siegel's theorem in power form.* There is an absolute constant $`c > 0` such that
$`c \varepsilon N^{-\varepsilon} \le L(1, \chi)` for every real $`\varepsilon` and every
nonprincipal quadratic Dirichlet character $`\chi` of level $`N`, primitive or not. For
$`\varepsilon > 0` this is Siegel's bound $`L(1, \chi) \ge c(\varepsilon) N^{-\varepsilon}`, where
$`c(\varepsilon) = c \varepsilon` depends on $`\varepsilon` only through the factor $`\varepsilon`;
for $`\varepsilon \le 0` the left side is not positive. -/
theorem exists_pos_mul_mul_rpow_neg_le_LFunction_one_re :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsQuadratic →
      χ ≠ 1 → c * ε * (N : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re := by
  obtain ⟨c, hc, hS⟩ := quadratic_LFunction_one_lower_bound
  refine ⟨c, hc, fun ε N _ χ hχ hχ₁ ↦ le_trans ?_ (hS N χ hχ hχ₁)⟩
  have hL : 0 < Real.log N := zero_lt_one.trans (one_lt_log_level_of_ne_one hχ₁)
  rw [le_div_iff₀ hL]
  calc c * ε * (N : ℝ) ^ (-ε) * Real.log N = c * (ε * Real.log N * (N : ℝ) ^ (-ε)) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left
        (Real.mul_log_mul_rpow_neg_le_one ε (Nat.cast_nonneg N)) hc.le
    _ = c := mul_one c

end TauCeti
