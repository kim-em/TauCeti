/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Remainder
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.RelativeBound
import scripts.DocRoles

set_option doc.verso true

/-!
# Growth of the Struve functions in the order

For fixed $`z` and $`\delta > 0`, as $`\nu \to \infty` in the closed sector
$`|ph \nu| \le \pi - \delta`,

$`\mathbf{H}_{\nu}(z) \sim \mathbf{L}_{\nu}(z) \sim (z / (\pi \nu \sqrt{2})) \exp(\nu (1 + \ln z - \ln 2 - \ln \nu))`,

with principal logarithms (DLMF 11.6.5, where the exponential is written as
$`(e z / (2\nu))^{\nu}`). The split logarithms specify the branch. For $`z \ne 0` and $`\nu \ne 0`,
the principal power of the quotient agrees when $`\arg z - \arg \nu \in (-\pi, \pi]`; wrapping can
change its value in general. The filter is
$`\operatorname{cobounded}(\mathbb{C}) \sqcap \mathcal{P}\{\nu \mid |\arg \nu| \le \pi - \delta\}`.
For $`z = 0` both sides vanish for large $`\nu`; for $`z \ne 0` this is the leading behaviour of the
series.

The proof has two steps. Write $`\mathbf{F}_{12}(b_1, b_2; x)` for {name}`Complex.regularizedHGFun`
applied to $`\{1\}`, $`\{b_1, b_2\}` and $`x`. The relative bound for the Struve series
({name}`Complex.norm_Gamma_mul_Gamma_mul_regularizedHGFun_sub_one_lt`) shows that
$`\Gamma(3/2) \Gamma(\nu + 3/2) \mathbf{F}_{12}(3/2, \nu + 3/2; x) \to 1` in the sector, since every
factor $`\nu + 3/2 + n` has modulus at least $`|\nu| \sin (\delta / 2)`. So both functions are
asymptotic to the first term $`(z/2)^{\nu+1} / (\Gamma(3/2) \Gamma(\nu + 3/2))` of their series. The
shifted sector form of Stirling's formula ({name}`Complex.isEquivalent_Gamma_add_cobounded_sector`)
turns that term into the right-hand side.

## Main results

* {forward}`Complex.isEquivalent_struveH_large_order`: DLMF 11.6.5 for $`\mathbf{H}_{\nu}`.
* {forward}`Complex.isEquivalent_struveL_large_order`: DLMF 11.6.5 for $`\mathbf{L}_{\nu}`.

## References

* _NIST Digital Library of Mathematical Functions_, §11.6(ii), Eq. 11.6.5,
  {url}`https://dlmf.nist.gov/11.6.E5`.

The statement and the strategy (Stirling for the leading term of the series, the rest of the series
being negligible) follow B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
{url}`https://github.com/bjbraams/lean-DLMF`, file
[DLMF/Struve/Asymptotics/LargeOrder.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Struve/Asymptotics/LargeOrder.lean)
(its large-order theorems for $`\mathbf{H}_{\nu}` and $`\mathbf{L}_{\nu}` and its two lemmas on
the leading term of the series); the tail estimate is replaced by the relative bound and Binet's
function by the Stirling remainder.
-/

public section

open Filter Asymptotics Bornology Topology
open scoped Real

namespace Complex

/-- Substituting Stirling's leading term into the first Struve coefficient gives the
right-hand side of DLMF 11.6.5. -/
private theorem cpow_div_stirling_eq {z ν : ℂ} (hz : z ≠ 0) (hν : ν ≠ 0) :
    (z / 2) ^ (ν + 1) /
      (Gamma (3 / 2) * (√(2 * π) * exp ((ν + 1) * log ν - ν))) =
      z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) := by
  have hlog2 : log (z / 2) = log z - log 2 := by
    apply (log_div_eq_sub_log_iff hz two_ne_zero).2
    simpa using And.intro (neg_pi_lt_arg z) (arg_le_pi z)
  have hsqrt : (√(2 * π) : ℂ) = √2 * √π := by
    rw [Real.sqrt_mul zero_le_two]
    push_cast
    ring
  have hπ : (√π : ℂ) * √π = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hπ0 : (√π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [Gamma_three_halves, hsqrt, cpow_def_of_ne_zero
    (div_ne_zero hz two_ne_zero), hlog2]
  have e1 : z / (π * ν * √2) = exp (log z - log ν) / (√π * √π * √2) := by
    rw [exp_sub, exp_log hz, exp_log hν, hπ]
    field_simp
  have e2 (X Y : ℂ) :
      exp X / (√π / 2 * (√2 * √π * exp Y)) = exp (X - Y + log 2) / (√π * √π * √2) := by
    rw [exp_add, exp_sub, exp_log two_ne_zero]
    field_simp
  rw [e1, e2, div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring

/-- The common form of DLMF 11.6.5 for $`\mathbf{H}_{\nu}` and $`\mathbf{L}_{\nu}`: for every
{lean}`z`, {lean}`x` and $`\delta > 0`, $`(z/2)^{\nu+1} \mathbf{F}_{12}(3/2, \nu + 3/2; x)` is
asymptotic to the right-hand side of DLMF 11.6.5 as $`\nu \to \infty` in
$`|\arg \nu| \le \pi - \delta`; for $`z = 0` both sides vanish once $`\nu \ne -1`. -/
private theorem isEquivalent_cpow_mul_regularizedHGFun (z x : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} x)
      ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · refine IsEquivalent.refl.congr_left ?_
    filter_upwards [(eventually_ne_cobounded (-1)).filter_mono inf_le_left] with ν hν
    rw [zero_div, zero_div, zero_mul, zero_cpow fun h => hν (eq_neg_of_add_eq_zero_left h),
      zero_mul]
  have hΓ := (IsEquivalent.refl (u := fun _ : ℂ => Gamma (3 / 2))).mul
    (Complex.isEquivalent_Gamma_add_cobounded_sector (3 / 2) hδ)
  have hlead := (IsEquivalent.refl (u := fun ν : ℂ => (z / 2) ^ (ν + 1))).div hΓ
  have hlead' : (fun ν => (z / 2) ^ (ν + 1) / (Gamma (3 / 2) * Gamma (ν + 3 / 2)))
      ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) := by
    refine hlead.congr_right ?_
    filter_upwards [eventually_ne_cobounded 0 |>.filter_mono inf_le_left] with ν hν
    simp only [Pi.div_apply, Pi.mul_apply]
    have hνshift : ν + 3 / 2 - 1 / 2 = ν + 1 := by norm_num [add_sub_assoc]
    rw [hνshift]
    exact cpow_div_stirling_eq hz hν
  refine (hlead'.mul_of_tendsto_one
    (tendsto_Gamma_mul_Gamma_mul_regularizedHGFun x hδ)).congr_left ?_
  filter_upwards [eventually_Gamma_add_ne_zero_cobounded_sector (3 / 2) hδ] with ν hΓ
  have hΓ := mul_ne_zero
    (Gamma_ne_zero_of_re_pos (by norm_num : 0 < (3 / 2 : ℂ).re)) hΓ
  rw [Pi.mul_apply, ← mul_assoc, div_mul_cancel₀ _ hΓ]

/-- *Growth of $`\mathbf{H}_{\nu}` in the order* (DLMF 11.6.5). For every {lean}`z` and
$`\delta > 0`, as $`\nu \to \infty` in the sector $`|\arg \nu| \le \pi - \delta`,
$`\mathbf{H}_{\nu}(z) \sim (z / (\pi \nu \sqrt{2})) \exp(\nu (1 + \ln z - \ln 2 - \ln \nu))`, with
principal logarithms. For $`z = 0` both sides vanish once $`\nu \ne -1`. -/
theorem isEquivalent_struveH_large_order (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => struveH ν z) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) :=
  (isEquivalent_cpow_mul_regularizedHGFun z _ hδ).congr_left
    (.of_forall fun ν => (struveH_def ν z).symm)

/-- *Growth of $`\mathbf{L}_{\nu}` in the order* (DLMF 11.6.5). For every {lean}`z` and
$`\delta > 0`, as $`\nu \to \infty` in the sector $`|\arg \nu| \le \pi - \delta`,
$`\mathbf{L}_{\nu}(z) \sim (z / (\pi \nu \sqrt{2})) \exp(\nu (1 + \ln z - \ln 2 - \ln \nu))`, with
principal logarithms. For $`z = 0` both sides vanish once $`\nu \ne -1`. -/
theorem isEquivalent_struveL_large_order (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun ν => struveL ν z) ~[cobounded ℂ ⊓ 𝓟 {ν | |arg ν| ≤ π - δ}]
      fun ν => z / (π * ν * √2) * exp (ν * (1 + log z - log 2 - log ν)) :=
  (isEquivalent_cpow_mul_regularizedHGFun z _ hδ).congr_left
    (.of_forall fun ν => (struveL_def ν z).symm)

end Complex
