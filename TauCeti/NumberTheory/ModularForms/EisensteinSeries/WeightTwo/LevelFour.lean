/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.Divisors
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight-two form $`\sum_{n \text{ odd}} \sigma(n) q^n` on $`\Gamma_0(4)`

The combination $`F(z) = (E_2(z) - 3 E_2(2z) + 2 E_2(4z)) / (-24)` of the normalized weight-two
Eisenstein series $`E_2 = 1 - 24 \sum \sigma(n) q^n` is a holomorphic modular form of weight two on
$`\Gamma_0(4)`, with $`q`-expansion

  $`F = \sum_{n \text{ odd}} \sigma(n) q^n = q + 4 q^3 + 6 q^5 + 8 q^7 + 13 q^9 + \cdots`.

We build it from the corrected series $`E_2(z) - t E_2(tz)` of
{name}`TauCeti.EisensteinSeries.correctedE2` at $`t = 4` and $`t = 2`, the latter restricted from
$`\Gamma_0(2)` to $`\Gamma_0(4)`: $`F = ((E_2(z) - 4 E_2(4z)) - 3 (E_2(z) - 2 E_2(2z))) / 48`.
Together with $`\theta(z) = \operatorname{jacobiTheta}(2z)` it generates the forms of half-integral
weight on $`\Gamma_0(4)` (Cohen's basis $`\theta^{2k+1-4j} F^j`).

## Main definitions

* {forward}`TauCeti.EisensteinSeries.oddSigmaForm`: the form $`F` on $`\Gamma_0(4)`.

## Main results

* {forward}`TauCeti.EisensteinSeries.qExpansion_coeff_oddSigmaForm`: the $`n`-th coefficient of $`F`
  is $`\sigma(n)` for odd $`n` and $`0` for even $`n`.

## References

* N. Koblitz, _Introduction to Elliptic Curves and Modular Forms_, 2nd ed., Springer GTM 97,
  1993, Chapter IV, §1, Proposition 4.
* H. Cohen, *Sums involving the values at negative integers of L-functions of quadratic
  characters*, Math. Ann. *217* (1975), 271–285.
-/

public noncomputable section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ModularForm

open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauCeti.EisensteinSeries

/-- *The weight-two form $`F = \sum_{n \text{ odd}} \sigma(n) q^n` on $`\Gamma_0(4)`*, defined as
$`F(z) = ((E_2(z) - 4 E_2(4z)) - 3 (E_2(z) - 2 E_2(2z))) / 48 = (E_2(z) - 3 E_2(2z) + 2 E_2(4z)) / (-24)`
from the corrected weight-two Eisenstein series ({name}`TauCeti.EisensteinSeries.correctedE2`). Its
$`q`-expansion is {forward}`TauCeti.EisensteinSeries.qExpansion_coeff_oddSigmaForm`. -/
def oddSigmaForm : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 :=
  (48 : ℂ)⁻¹ • (correctedE2 4 - (3 : ℂ) •
    (correctedE2 2).restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by norm_num))))

/-- The underlying function of {name}`TauCeti.EisensteinSeries.oddSigmaForm`. -/
theorem coe_oddSigmaForm :
    ⇑oddSigmaForm = (48 : ℂ)⁻¹ • (⇑(correctedE2 4) - (3 : ℂ) • ⇑(correctedE2 2)) := by
  simp only [oddSigmaForm, FunLike.coe_smul, FunLike.coe_sub, ModularForm.coe_restrict]

/-- *The $`q`-expansion of $`F`*: the {lean}`n`-th coefficient of
{name}`TauCeti.EisensteinSeries.oddSigmaForm` is $`\sigma(n)` for odd {lean}`n` and $`0` for even
{lean}`n`. -/
@[simp]
theorem qExpansion_coeff_oddSigmaForm (n : ℕ) :
    (qExpansion 1 oddSigmaForm).coeff n = if Odd n then (σ 1 n : ℂ) else 0 := by
  have hΓ := one_mem_strictPeriods_Gamma0_map 4
  have hres : qExpansion 1 ⇑((correctedE2 2).restrict
      (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (by norm_num : 2 ∣ 4)))) =
      qExpansion 1 (correctedE2 2) := by
    rw [ModularForm.coe_restrict]
  rw [oddSigmaForm, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos hΓ, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ,
    hres]
  simp only [PowerSeries.coeff_smul, map_sub, qExpansion_coeff_correctedE2, smul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · norm_num
  simp only [hn, ↓reduceIte]
  push_cast
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · -- `σ(2m) - 3 σ(m) + 2 σ(m / 2) = 0`, comparing the odd divisors of `2m` and of `m`.
    rw [← two_mul] at hn ⊢
    have h₁ := ArithmeticFunction.sigma_one_eq_sum_odd_divisors_add (2 * m)
    have h₂ := ArithmeticFunction.sigma_one_eq_sum_odd_divisors_add m
    have hiff : 4 ∣ 2 * m ↔ 2 ∣ m := by omega
    have hdiv : 2 * m / 4 = m / 2 := by omega
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m two_pos,
      Nat.divisors_two_mul_filter_odd] at h₁
    simp only [hiff, hdiv, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m two_pos,
      Nat.not_odd_iff_even.mpr (even_two_mul m)]
    have h₁' : (σ 1 (2 * m) : ℂ) = (∑ d ∈ m.divisors with Odd d, d : ℕ) + 2 * σ 1 m := by
      exact_mod_cast h₁
    split_ifs at h₂ ⊢
    · have h₂' : (σ 1 m : ℂ) = (∑ d ∈ m.divisors with Odd d, d : ℕ) + 2 * σ 1 (m / 2) := by
        exact_mod_cast h₂
      linear_combination h₁' - h₂'
    · have h₂' : (σ 1 m : ℂ) = (∑ d ∈ m.divisors with Odd d, d : ℕ) := by
        exact_mod_cast h₂
      linear_combination h₁' - h₂'
  · have h2 : ¬2 ∣ n := fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
    have h4 : ¬4 ∣ n := fun h ↦ h2 ((by norm_num : 2 ∣ 4).trans h)
    simp only [hodd, h2, h4, ↓reduceIte]
    ring

end TauCeti.EisensteinSeries
