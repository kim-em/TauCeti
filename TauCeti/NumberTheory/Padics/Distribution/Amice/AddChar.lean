/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform
public import TauCeti.RingTheory.PowerSeries.EvalAt
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrating additive characters against locally analytic distributions

Let $`K` be a complete nontrivially normed field with ultrametric norm and contractive
$`\mathbb{Z}_p`-action, and let $`\mu` be a locally analytic distribution on $`\mathbb{Z}_p` with
values in $`K`, with moments $`b_n = \mu\left(x \mapsto \binom{x}{n}\right)` and Amice transform
$`A_{\mu} = \sum_n b_n T^n`. This file shows that on every locally analytic function $`f` evaluating
to the character $`\chi_z(x) = (1 + z)^x`, $`\mu` takes the value of its Amice transform at $`z`:

$`\mu(f) = A_{\mu}(z) = \sum_n b_n z^n`.

This is the special case of a formula for every locally analytic function $`f`:
$`\mu(f) = \sum_n b_n a_n`, where $`a_n` are the Mahler coefficients of $`f`. Write $`f` as the
class of a vector of a stage $`\operatorname{LA}_h(K)`. By Amice's theorem
({name}`TauCeti.AnalyticStage.amiceEquiv`) this vector is the convergent series
$`\sum_n e_{h,n} \cdot d_n` of Amice's vectors, with $`d_n \to 0`, and its Mahler coefficients are
$`a_n = \lfloor n / p^h\rfloor! d_n` ({name}`TauCeti.AnalyticStage.mahlerEquiv_eval`). On the other
hand $`\mu` takes the value $`\lfloor n / p^h\rfloor! d_n b_n` on $`e_{h,n} \cdot d_n`
({name}`TauCeti.LocallyAnalyticDistribution.stage_amiceTerm`), and its restriction to
$`\operatorname{LA}_h(K)` is continuous, so the value of $`\mu` is the convergent sum
$`\sum_n b_n a_n`
({name}`TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_smul_mahlerEquiv`). The
Mahler coefficients of $`\chi_z` are the powers $`z^n`
({name}`PadicInt.mahlerEquiv_eq_pow_of_coe_eq_addChar`). No $`\mathbb{Q}_p`-structure on $`K` is
needed for this.

When $`K` is moreover a normed $`\mathbb{Q}_p`-module, the character $`\chi_z` is locally analytic
for every $`z` with $`\|z\| < 1`: for $`\|z\| < r_h`, with $`r_h = p^{-1 / ((p - 1) p^h)}`, it is
the evaluation of the vector {name}`TauCeti.AnalyticStage.addCharExpansion` applied to $`p`, $`h`
and $`z` of $`\operatorname{LA}_h(K)`, and $`r_h \to 1`. On that vector the restriction of $`\mu` to
$`\operatorname{LA}_h(K)` takes the value $`A_{\mu}(z)`.

## Main results

* {forward}`TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_smul_pow`: on every
  locally analytic function evaluating to $`\chi_z`, $`\mu` takes the value of the convergent series
  $`\sum_n b_n z^n`.
* {forward}`TauCeti.LocallyAnalyticDistribution.apply_eq_evalAt_amiceTransform`: $`\mu` takes the
  value $`A_{\mu}(z)` on every locally analytic function evaluating to $`\chi_z`.
* {forward}`TauCeti.LocallyAnalyticDistribution.stage_addCharExpansion`: on the stage
  $`\operatorname{LA}_h(K)`, $`\mu` takes the value $`A_{\mu}(z)` on the expansion of $`\chi_z`, for
  $`\|z\| < r_h`.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.2, Lemme II.2.1.
-/

public section

open Filter Topology Nat ZeroAtInftyContinuousMap

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

/-- *Integration of characters, as a convergent series.* On every locally analytic function
{lean}`f` evaluating to the character $`\chi_z(x) = (1 + z)^x`, a locally analytic distribution
{lean}`μ` takes the value $`\sum_n b_n z^n`, the series of its moments $`b_n` against the powers of
{lean}`z`, and this series converges. The hypothesis {lean}`hr`, $`z^n \to 0`, names the character.
-/
theorem hasSum_coeff_amiceTransform_smul_pow (μ : LocallyAnalyticDistribution p K) {z : K}
    (hr : Tendsto (z ^ ·) atTop (𝓝 0)) {f : LocallyAnalytic p K K}
    (hf : ⇑(LocallyAnalytic.eval K f) = PadicInt.addChar_of_value_at_one z hr) :
    HasSum (fun n ↦ (amiceTransform μ).coeff n • z ^ n)
      ((μ : Module.Dual K (LocallyAnalytic p K K)) f) := by
  simpa only [PadicInt.mahlerEquiv_eq_pow_of_coe_eq_addChar hr hf] using
    hasSum_coeff_amiceTransform_smul_mahlerEquiv μ f

/-- *Integration of characters.* On every locally analytic function {lean}`f` whose evaluation is
the character $`\chi_z(x) = (1 + z)^x`, a locally analytic distribution {lean}`μ` takes the value
$`\mu f = A_{\mu}(z)` of its Amice transform at {lean}`z`. The hypothesis {lean}`hr`, $`z^n \to 0`,
names the character. The existence of such an {lean}`f` is a separate result: when {lean}`K` is
moreover a normed $`\mathbb{Q}_p`-module, the expansion
{name}`TauCeti.AnalyticStage.addCharExpansion` evaluates to $`\chi_z` for every {lean}`z` with
$`\|z\| < 1` ({name}`TauCeti.AnalyticStage.eval_addCharExpansion`), see
{forward}`stage_addCharExpansion`. -/
theorem apply_eq_evalAt_amiceTransform (μ : LocallyAnalyticDistribution p K) {z : K}
    (hr : Tendsto (z ^ ·) atTop (𝓝 0)) {f : LocallyAnalytic p K K}
    (hf : ⇑(LocallyAnalytic.eval K f) = PadicInt.addChar_of_value_at_one z hr) :
    (μ : Module.Dual K (LocallyAnalytic p K K)) f = (amiceTransform μ).evalAt z := by
  rw [PowerSeries.evalAt_def, (hasSum_coeff_amiceTransform_smul_pow μ hr hf).tsum_eq]

/-- *Integration of a character on a stage.* For $`\|z\| < r_h`, the restriction of a distribution
{lean}`μ` to the stage $`\operatorname{LA}_h(K)` takes on the expansion of $`\chi_z(x) = (1 + z)^x`
the value at {lean}`z` of the Amice transform of {lean}`μ`. -/
@[simp high]
theorem stage_addCharExpansion [Module ℚ_[p] K] [IsBoundedSMul ℚ_[p] K]
    (μ : LocallyAnalyticDistribution p K) {h : ℕ} {z : K} (hz : ‖z‖ < amiceRadius p h) :
    stage h μ (addCharExpansion p h z hz) = (amiceTransform μ).evalAt z := by
  have hr := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hz.trans (amiceRadius_lt_one h))
  rw [stage_apply, apply_eq_evalAt_amiceTransform μ hr]
  rw [eval_ofStage, eval_addCharExpansion K hz hr]

end LocallyAnalyticDistribution

end TauCeti
