/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonvanishing on the line $`\operatorname{Re} s = 1` from a 3-4-1 bound

The classical $`3-4-1` argument proves that an $`L`-series does not vanish on the line
$`\operatorname{Re} s = 1` in two steps. The first is arithmetic: an Euler product and the
positivity of $`3 + 4 \cos \theta + \cos 2\theta` give, for real $`\sigma > 1`,

```
1 ≤ ‖L₀(σ) ^ 3 * L₁(σ + it) ^ 4 * L₂(σ + 2it)‖,
```

where $`L_0` is the series of the trivial character, $`L_1` that of a character $`\chi`, and $`L_2`
that of $`\chi^2`. The second step is analytic and uses no arithmetic: if
$`L_0(\sigma) = O((\sigma - 1)^{-1})` as $`\sigma \to 1^+`, $`L_2` stays bounded near $`1 + 2it`,
and $`L_1` is differentiable at $`1 + it` and vanishes there, then as $`\sigma \to 1^+` the product
is $`O((\sigma - 1)^{-3} (\sigma - 1)^4) = O(\sigma - 1)`, contradicting the lower bound. This file
proves the second step for arbitrary functions, so that each family of $`L`-series needs to supply
only its own $`3-4-1` bound and its analytic inputs.

The growth condition on $`f_0` is the one-sided bound $`f_0(\sigma) = O((\sigma - 1)^{-1})` as real
$`\sigma \to 1^+`. It follows from boundedness of $`(\sigma - 1) f_0(\sigma)` as $`\sigma \to 1^+`,
for instance from a limit, which is how such a bound is usually available for a Dedekind zeta
function;
{name (scope := "TauCeti.Analysis.Asymptotics.Lemmas")}`Asymptotics.isBigO_inv_sub_of_sub_smul_isBigO_one`
records that implication.

## Main results

* {forward}`TauCeti.LSeries.ne_zero_of_threeFourOne`: the $`3-4-1` bound together with the bound
  $`f_0(\sigma) = O((\sigma - 1)^{-1})`, differentiability of $`f_1` at $`1 + it` and continuity of
  $`f_2` at $`1 + 2it` forces $`f_1 (1 + it) \ne 0`.

## References

* H. Davenport, _Multiplicative Number Theory_, Chapter 4.
* The argument is the one in Mathlib's {module -checked}`Mathlib.NumberTheory.LSeries.Nonvanishing`,
  by Michael Stoll and David Loeffler, where the private lemma
  {name (scope := "Mathlib.NumberTheory.LSeries.Nonvanishing")}`DirichletCharacter.LFunction_ne_zero_of_not_quadratic_or_ne_one`
  carries it out for Dirichlet $`L`-functions. Here it is separated from the Dirichlet characters.
-/

public section

namespace TauCeti.LSeries

open Asymptotics Complex Filter
open scoped Topology

/-- *The $`3-4-1` nonvanishing criterion.* Let {lean}`f₀`, {lean}`f₁`, {lean}`f₂` be complex
functions and {lean}`t` real. Suppose that, as $`\sigma \to 1^+` through real values,

* $`1 \le \|f_0(\sigma)^3 \cdot f_1(\sigma + it)^4 \cdot f_2(\sigma + 2it)\|` eventually;
* $`f_0(\sigma) = O((\sigma - 1)^{-1})`;

and that {lean}`f₁` is differentiable over $`\mathbb{R}` at $`1 + it` (as any complex differentiable
function is) and {lean}`f₂` is continuous at $`1 + 2it`. Then $`f_1 (1 + it) \ne 0`.

The bound is the one an Euler product and $`3 + 4 \cos \theta + \cos 2\theta \ge 0` give when
{lean}`f₀`, {lean}`f₁`, {lean}`f₂` are the series of the trivial character, of a character $`\chi`,
and of $`\chi^2`; the analytic hypotheses are where a continuation of these series across
$`\operatorname{Re} s = 1` is used. -/
theorem ne_zero_of_threeFourOne {f₀ f₁ f₂ : ℂ → ℂ} {t : ℝ}
    (hbound : ∀ᶠ σ : ℝ in 𝓝[>] 1,
      1 ≤ ‖f₀ σ ^ 3 * f₁ (σ + I * t) ^ 4 * f₂ (σ + 2 * I * t)‖)
    (h₀ : (fun σ : ℝ ↦ f₀ σ) =O[𝓝[>] 1] fun σ : ℝ ↦ (σ - 1)⁻¹)
    (h₁ : DifferentiableAt ℝ f₁ (1 + I * t)) (h₂ : ContinuousAt f₂ (1 + 2 * I * t)) :
    f₁ (1 + I * t) ≠ 0 := by
  intro hz
  -- The horizontal line `σ ↦ σ + c` through `c + 1` tends to `c + 1` as `σ → 1⁺`.
  have hline (c : ℂ) : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + c) (𝓝[>] 1) (𝓝 (1 + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by simpa using (continuous_ofReal.add_const c).tendsto 1
  -- Since `f₁` vanishes at `1 + it`, it is `O(σ - 1)` along the horizontal line.
  have H₁ : (fun σ : ℝ ↦ f₁ (σ + I * t)) =O[𝓝[>] 1] fun σ : ℝ ↦ σ - 1 := by
    have := h₁.isBigO_sub.comp_tendsto (hline (I * t))
    simp only [Function.comp_def, hz, sub_zero, add_sub_add_right_eq_sub] at this
    exact this.trans (isBigO_of_le _ fun σ ↦ by simp [← ofReal_one, ← ofReal_sub])
  have H₂ : (fun σ : ℝ ↦ f₂ (σ + 2 * I * t)) =O[𝓝[>] 1] fun _ : ℝ ↦ (1 : ℝ) :=
    (h₂.tendsto.comp (hline (2 * I * t))).isBigO_one ℝ
  -- Hence the product is `O((σ - 1)⁻³ (σ - 1)⁴) = O(σ - 1)`, which tends to `0`.
  have H : (fun σ : ℝ ↦ f₀ σ ^ 3 * f₁ (σ + I * t) ^ 4 * f₂ (σ + 2 * I * t)) =o[𝓝[>] 1]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hlin : (fun σ : ℝ ↦ σ - 1) =o[𝓝[>] 1] fun _ : ℝ ↦ (1 : ℝ) :=
      (isLittleO_one_iff ℝ).mpr <| tendsto_sub_nhds_zero_iff.mpr nhdsWithin_le_nhds
    refine (((h₀.pow 3).mul (H₁.pow 4)).mul H₂).trans_isLittleO (hlin.congr' ?_ .rfl)
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    have : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ.ne'
    field_simp
  -- But the product is bounded below by `1`, so `1 = o(1)`, which is absurd.
  exact isLittleO_irrefl (.of_forall fun _ ↦ one_ne_zero) <|
    (IsBigO.of_bound' (by simpa using hbound)).trans_isLittleO H

end TauCeti.LSeries
