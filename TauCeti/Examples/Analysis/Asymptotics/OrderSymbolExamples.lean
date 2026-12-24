/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.SpecialFunctions.Exp.Decay
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

set_option doc.verso true

/-!
# Examples of the order symbols (DLMF 2.1.4–2.1.9)

The order symbols $`\sim`, $`o` and $`O` of DLMF §2.1(i) are Mathlib's
{name}`Asymptotics.IsEquivalent`, {name}`Asymptotics.IsLittleO` and {name}`Asymptotics.IsBigO`. This
file records the examples that DLMF gives for them, including the remark after 2.1.7 that
$`e^{-z} = o(1)` holds uniformly in a closed sector $`|ph z| \le \pi/2 - \delta` with $`\delta > 0`
but not in the open half-plane $`|ph z| < \pi/2`.

The examples cite the general results. DLMF 2.1.4, $`\operatorname{tanh}(z) \sim z` as $`z \to 0`,
is {name}`Complex.isEquivalent_tanh` of {module}`TauCeti.Analysis.SpecialFunctions.Hyperbolic`. DLMF
2.1.5, $`e^{-x} = o(1)` as $`x \to +\infty`, is Mathlib's
{name}`Real.tendsto_exp_neg_atTop_nhds_zero`. DLMF 2.1.6, $`\sin(\pi n + n^{-1}) = O(n^{-1})` as
$`n \to \pm\infty` in $`\mathbb{Z}`, follows from {name}`Real.abs_sin_add_int_mul_pi` of
{module}`TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi` and Mathlib's
{name}`Real.abs_sin_le_abs`. The sector statements are {name}`TauCeti.cexp_neg_isLittleO_one_sector`
and {name}`TauCeti.not_cexp_neg_isLittleO_one_rightHalfPlane` of
{module}`TauCeti.Analysis.SpecialFunctions.Exp.Decay`. DLMF 2.1.7, $`e^{ix} = O(1)` on
$`\mathbb{R}`, is {name}`Complex.norm_exp_ofReal_mul_I`. DLMF 2.1.8, that the tail from index $`n`
of a power series converging near $`0` is $`O(z^n)`, is {name}`TauCeti.tsum_tail_isBigO_pow` of
{module}`TauCeti.Analysis.Analytic.OfScalars`, recorded here for $`\mathbb{k} = \mathbb{C}`. DLMF
2.1.9, $`e^z = 1 + z + O(z^2)` as $`z \to 0`, is the case $`n = 2` of Mathlib's
{name}`Complex.exp_sub_sum_range_isBigO_pow`.

The proofs are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`),
file DLMF/AsymptoticApproximations/Basics/OrderSymbols.lean.
-/

public section

open Filter Asymptotics Complex
open scoped Topology Real

namespace TauCeti

/-- DLMF 2.1.4: `tanh z ∼ z` as `z → 0` in `ℂ`, the result `Complex.isEquivalent_tanh`. -/
example : (fun z : ℂ => tanh z) ~[𝓝 0] fun z => z :=
  Complex.isEquivalent_tanh

/-- DLMF 2.1.5: `e^{-x} = o(1)` as `x → +∞` in `ℝ`. -/
example : (fun x : ℝ => Real.exp (-x)) =o[atTop] fun _ => (1 : ℝ) :=
  (isLittleO_one_iff ℝ).mpr Real.tendsto_exp_neg_atTop_nhds_zero

/-- DLMF §2.1(i), after 2.1.7: `e^{-z} = o(1)` as `z → ∞` in the closed sector
`|ph z| ≤ π/2 - δ`, for every `δ > 0`, the result `TauCeti.cexp_neg_isLittleO_one_sector`. -/
example {δ : ℝ} (hδ : 0 < δ) :
    (fun z : ℂ => exp (-z)) =o[Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ}]
      fun _ => (1 : ℂ) :=
  cexp_neg_isLittleO_one_sector hδ

/-- DLMF §2.1(i), after 2.1.7: `e^{-z} = o(1)` fails as `z → ∞` in the open half-plane
`|ph z| < π/2`, the result `TauCeti.not_cexp_neg_isLittleO_one_rightHalfPlane`. -/
example :
    ¬ (fun z : ℂ => exp (-z)) =o[Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| < π / 2}]
      fun _ => (1 : ℂ) :=
  not_cexp_neg_isLittleO_one_rightHalfPlane

/-- DLMF 2.1.6: `sin(πn + n⁻¹) = O(n⁻¹)` as `n → ±∞` in `ℤ`, with constant `1` for every `n` by
`Real.abs_sin_add_int_mul_pi` and `Real.abs_sin_le_abs`. -/
example : (fun n : ℤ => Real.sin (π * n + (n : ℝ)⁻¹)) =O[atTop ⊔ atBot] fun n => (n : ℝ)⁻¹ :=
  IsBigO.of_bound 1 (Eventually.of_forall fun n => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, add_comm, mul_comm π, Real.abs_sin_add_int_mul_pi,
      one_mul]
    exact Real.abs_sin_le_abs)

/-- DLMF 2.1.7: `e^{ix} = O(1)` for `x ∈ ℝ`, on the whole real line (the filter `⊤`). -/
example : (fun x : ℝ => exp (x * I)) =O[⊤] fun _ => (1 : ℝ) :=
  isBigO_top.mpr ⟨1, fun x => by simp [norm_exp_ofReal_mul_I]⟩

/-- DLMF 2.1.8 over `ℂ`: if `∑ aₛ zˢ` converges for all sufficiently small `|z|`, then for each
`n`, `∑_{s ≥ n} aₛ zˢ = O(zⁿ)` as `z → 0`; the case `𝕜 = ℂ` of `TauCeti.tsum_tail_isBigO_pow`. -/
example {a : ℕ → ℂ} (ha : ∀ᶠ z in 𝓝 0, Summable fun s => a s * z ^ s) (n : ℕ) :
    (fun z : ℂ => ∑' s, a (s + n) * z ^ (s + n)) =O[𝓝 0] fun z => z ^ n :=
  tsum_tail_isBigO_pow ha n

/-- DLMF 2.1.9: `e^z = 1 + z + O(z²)` as `z → 0` in `ℂ`, the case `n = 2` of Mathlib's
`Complex.exp_sub_sum_range_isBigO_pow`. -/
example : (fun z : ℂ => exp z - 1 - z) =O[𝓝 0] fun z => z ^ 2 := by
  simpa [Finset.sum_range_succ, sub_sub] using Complex.exp_sub_sum_range_isBigO_pow 2

end TauCeti
