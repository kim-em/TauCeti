/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.AddChar
public import TauCeti.NumberTheory.Padics.Distribution.Mul.AddChar
import TauCeti.NumberTheory.Padics.AddChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Amice transform of a character twist

Let $`K` be a complete ultrametric normed $`\mathbb{Q}_p`-algebra and field, $`t \in K` with
$`\|t\| < 1`, and $`\chi_t(x) = (1 + t)^x`. Twisting a locally analytic distribution $`\mu` on
$`\mathbb{Z}_p` by $`\chi_t` ({name}`TauCeti.LocallyAnalyticDistribution.mulAddChar`) substitutes
$`(1 + t)(1 + T) - 1` into its Amice transform:

$`A_{\chi_t \mu}(T) = A_{\mu}((1 + t)(1 + T) - 1)`.

The substituted series has constant term $`t`, which need not vanish, so this is not a formal
substitution of power series. It holds in two forms.

* Coefficientwise, as a convergent series: since $`((1 + t)(1 + T) - 1)^m = (t + (1 + t) T)^m` has
  coefficient $`\binom{m}{n} (1 + t)^n t^{m - n}` at $`T^n`, the $`n`-th moment of $`\chi_t \mu` is
  $`\sum_m b_m \binom{m}{n} (1 + t)^n t^{m - n}`, where $`b_m` are the moments of $`\mu`
  ({forward (full := TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_mulAddChar)}`hasSum_coeff_amiceTransform_mulAddChar`).
  Indeed $`\mu` takes on every locally analytic function the value $`\sum_m b_m a_m`, where $`a_m`
  are its Mahler coefficients, and those of $`x \mapsto \binom{x}{n} (1 + t)^x` are
  $`\binom{m}{n} (1 + t)^n t^{m - n}`
  ({name}`PadicInt.mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul`).
* By evaluation on the open unit disc: for $`\|w\| < 1`, the value of $`A_{\chi_t \mu}` at $`w` is
  that of $`A_{\mu}` at $`(1 + t)(1 + w) - 1`, again a point of the open unit disc
  ({forward (full := TauCeti.LocallyAnalyticDistribution.evalAt_amiceTransform_mulAddChar)}`evalAt_amiceTransform_mulAddChar`).
  Both values are integrals of characters, and $`\chi_t \chi_w = \chi_{(1 + t)(1 + w) - 1}`.

## Main results

* {forward}`TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_mulAddChar`: the moments
  of $`\chi_t \mu` as convergent series in those of $`\mu`.
* {forward}`TauCeti.LocallyAnalyticDistribution.evalAt_amiceTransform_mulAddChar`:
  $`A_{\chi_t \mu}(w) = A_{\mu}((1 + t)(1 + w) - 1)` for $`\|w\| < 1`.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.4.
-/

public section

open Filter Topology

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [Module ℚ_[p] K] [IsBoundedSMul ℚ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- *The moments of a character twist.* For $`\|t\| < 1`, the {lean}`n`-th moment of $`\chi_t \mu`
is the convergent series $`\sum_m b_m \binom{m}{n} (1 + t)^n t^{m - n}` in the moments $`b_m` of
{lean}`μ`: the coefficient of $`T^n` in $`A_\mu((1 + t)(1 + T) - 1) = \sum_m b_m (t + (1 + t) T)^m`.
-/
theorem hasSum_coeff_amiceTransform_mulAddChar {t : K} (ht : ‖t‖ < 1)
    (μ : LocallyAnalyticDistribution p K) (n : ℕ) :
    HasSum (fun m ↦ (amiceTransform μ).coeff m * m.choose n • ((1 + t) ^ n * t ^ (m - n)))
      ((amiceTransform (mulAddChar t ht μ)).coeff n) := by
  rw [coeff_amiceTransform, coe_mulAddChar_apply]
  refine (hasSum_coeff_amiceTransform_smul_mahlerEquiv μ _).congr_fun fun m ↦ ?_
  rw [PadicInt.mahlerEquiv_eq_choose_smul_of_coe_eq_mahler_smul
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht) n (fun x ↦ ?_) m, smul_eq_mul]
  rw [LocallyAnalytic.eval_mulAddChar, eval_mahlerTerm, PadicInt.mahlerTerm_apply,
    mul_smul_comm, mul_one]

/-- *The Amice transform of a character twist, on the open unit disc.* For $`\|t\|, \|w\| < 1`, the
Amice transform of $`\chi_t \mu` takes at {lean}`w` the value of the Amice transform of {lean}`μ` at
$`(1 + t)(1 + w) - 1`. -/
theorem evalAt_amiceTransform_mulAddChar {t : K} (ht : ‖t‖ < 1)
    (μ : LocallyAnalyticDistribution p K) {w : K} (hw : ‖w‖ < 1) :
    (amiceTransform (mulAddChar t ht μ)).evalAt w =
      (amiceTransform μ).evalAt ((1 + t) * (1 + w) - 1) := by
  obtain ⟨k, hk⟩ := exists_lt_amiceRadius (p := p) hw
  have hu := norm_mul_sub_one_lt le_rfl (a := 1 + t) (b := 1 + w) (by simpa using ht)
    (by simpa using hw)
  have hrt := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht
  have hrw := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw
  have hru := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu
  rw [← stage_addCharExpansion _ hk, stage_apply, coe_mulAddChar_apply,
    apply_eq_evalAt_amiceTransform μ hru]
  -- The product `χ_t χ_w` is the character `χ_{(1 + t)(1 + w) - 1}`.
  ext x
  rw [LocallyAnalytic.eval_mulAddChar, eval_ofStage, eval_addCharExpansion K hk hrw,
    ← PadicInt.addChar_of_value_at_one_mul_addChar_of_value_at_one hrt hrw hru, mul_apply]

end LocallyAnalyticDistribution

end TauCeti
