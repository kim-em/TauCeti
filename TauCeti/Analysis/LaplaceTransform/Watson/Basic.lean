/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Complex.Sector.RealPart
import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.LaplaceTransform.Remainder
import TauCeti.MeasureTheory.Integral.Exp.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Watson's lemma

Let $`\alpha : \mathbb{N} \to \mathbb{C}` have exponents with positive real parts, let
$`c : \mathbb{N} \to \mathbb{C}`, and let $`q : \mathbb{R} \to \mathbb{C}` have
$`t \mapsto e^{-\sigma t} q(t)` integrable on $`(0, \infty)` for some real $`\sigma` and, for every
$`N`,

$`q(t) - \sum_{s<N} c_s t^{\alpha_s - 1} = O(t^{\operatorname{Re} \alpha_N - 1})`   as $`t \to 0+`.

Then the Laplace integral has the asymptotic expansion

$`\int_0^\infty e^{-zt} q(t)\,dt \sim \sum \Gamma(\alpha_s) c_s z^{-\alpha_s}`

as $`z = x \to +\infty` along the real line (DLMF 2.3.7–2.3.8) and, more generally, as
$`z \to \infty` in every closed sector $`|\arg z| \le \pi/2 - \delta` with $`\delta > 0` (DLMF
2.4.1). DLMF has $`\alpha_s = (s + \lambda)/\mu`; for a general sequence of exponents this is the
extension of Bleistein and Handelsman, *Asymptotic Expansions of Integrals*, §4.1. Formally the
conclusion is {name}`Asymptotics.HasAsymptoticExpansion`: for every $`N` the remainder after $`N`
terms is $`O(z^{-\alpha_N})`. It is an asymptotic expansion in DLMF's sense when
$`\operatorname{Re} \alpha_s` is strictly increasing, which makes $`(s, z) \mapsto z^{-\alpha_s}` an
{name}`Asymptotics.IsAsymptoticScale`; on the real line the theorem is stated without that
hypothesis, and then it is only this family of remainder bounds and the coefficients need not be
unique.

The terms are Laplace transforms of powers, {name}`TauCeti.hasLaplace_cpow_sub_one`, so the
remainder after $`N` terms is the Laplace integral of $`q(t) - \sum_{s<N} c_s t^{\alpha_s - 1}`
({forward}`Asymptotics.integral_cexp_neg_mul_mul_sub_sum_eq`). That integral is
$`O((re z)^{-\operatorname{Re} \alpha_N})` as $`re z \to +\infty`, by
{name}`TauCeti.isBigO_integral_cexp_neg_mul_smul` of
{module}`TauCeti.Analysis.LaplaceTransform.Remainder`. On the sector $`\operatorname{re} z` is
comparable to $`\|z\|` ({name}`TauCeti.isTheta_re_norm_principal_abs_arg_le` of
{module}`TauCeti.Analysis.Complex.Sector.RealPart`), and $`\|z\|^{-\operatorname{Re} \alpha_N}` is
comparable to $`\|z^{-\alpha_N}\|`.

Near $`0` the hypothesis gives $`q(t) = O(t^{\operatorname{Re} \alpha_0 - 1})`, which is integrable,
so the integrability of $`e^{-\sigma t} q(t)` on $`(0, \infty)` amounts to local integrability of
$`q` on $`(0, \infty)` together with integrability of $`e^{-\sigma t} q(t)` on $`(1, \infty)`: see
{name (scope := "TauCeti.MeasureTheory.Integral.Asymptotics")}`TauCeti.integrableOn_exp_neg_mul_smul_iff`
in {module}`TauCeti.MeasureTheory.Integral.Asymptotics`.

## Main results

* {forward}`Asymptotics.integral_cexp_neg_mul_mul_sub_sum_eq`: the remainder of the expansion is the
  Laplace integral of the remainder of $`q`, for $`\sigma \le re z` and $`0 < \operatorname{re} z`.
* {forward}`Asymptotics.hasAsymptoticExpansion_laplace`: Watson's lemma on the real line.
* {forward}`Asymptotics.hasAsymptoticExpansion_laplace_sector_of_re_pos`: Watson's lemma in the
  sector $`|\arg z| \le \pi/2 - \delta`.
* {forward}`Asymptotics.hasAsymptoticExpansion_laplace_sector`: the same for strictly increasing
  $`\operatorname{Re} \alpha_s`, when it is an asymptotic expansion in DLMF's sense.

The proofs are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`):
the remainder bound and Watson's lemma with exponents in steps of $`1` from
[DLMFMathlib/Analysis/Asymptotics/Watson.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMFMathlib/Analysis/Asymptotics/Watson.lean),
the sector form from
[DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean)
(the source's sector form of the expansion), and the statements for an arbitrary sequence of
exponents from
[DLMF/AsymptoticApproximations/Integrals/Watson.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/AsymptoticApproximations/Integrals/Watson.lean)
(the source's theorem on the real line with real exponents, the source's companion theorem in a
sector with complex exponents). There the sector is written $`\delta \|z\| \le re z` (the source's
sector filter); here it is the sector $`|\arg z| \le \pi/2 - \delta` of DLMF.

## References

* DLMF §2.3(ii), {url}`https://dlmf.nist.gov/2.3.ii`, and §2.4(i),
  {url}`https://dlmf.nist.gov/2.4.i`.
* N. Bleistein and R. A. Handelsman, _Asymptotic Expansions of Integrals_, §4.1.
-/

public section

noncomputable section

open MeasureTheory Set Filter Finset Complex TauCeti
open scoped Topology Real

namespace Asymptotics

/-- The remainder of Watson's expansion is a Laplace integral. If $`\operatorname{Re} \alpha_s > 0`
for $`s < N`, $`t \mapsto e^{-\sigma t} q(t)` is integrable on $`(0, \infty)`, {lean}`σ ≤ re z` and
{lean}`0 < re z`, then
$`\int_0^\infty e^{-zt} q(t)\,dt - \sum_{s<N} \Gamma(\alpha_s) c_s z^{-\alpha_s}` is the Laplace
integral at {lean}`z` of $`q(t) - \sum_{s<N} c_s t^{\alpha_s - 1}`. -/
theorem integral_cexp_neg_mul_mul_sub_sum_eq {q : ℝ → ℂ} {α c : ℕ → ℂ} {σ : ℝ} {N : ℕ} {z : ℂ}
    (hα : ∀ s < N, 0 < (α s).re)
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0)) (hσ : σ ≤ z.re)
    (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * q t) - ∑ s ∈ range N, z ^ (-α s) • (Gamma (α s) * c s) =
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • (q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1)) := by
  have hLq : HasLaplace q z (∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * q t) := by
    have hσ' : IntegrableOn (fun t : ℝ => cexp (-(σ : ℂ) * t) • q t) (Ioi 0) :=
      hint.congr_fun (fun t _ => by simp [Complex.real_smul]) measurableSet_Ioi
    exact HasLaplace.intro (integrable_cexp_neg_mul_smul_of_re_le hσ'
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => le_of_lt ht) (by simpa using hσ))
      (setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp)
  have hL := (hLq.sub (hasLaplace_sum (u := range N) fun s hs =>
    (hasLaplace_cpow_sub_one (hα s (mem_range.mp hs)) hz).const_smul (c s))).integral_eq
  have hsum : ∑ s ∈ range N, z ^ (-α s) • (Gamma (α s) * c s) =
      ∑ s ∈ range N, c s • (Gamma (α s) * z ^ (-α s)) :=
    sum_congr rfl fun s _ => by
      simp only [smul_eq_mul]
      ring
  rw [hsum, ← hL]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]

/-- *Watson's lemma in a sector* (DLMF 2.4.1, for a general sequence of exponents). Let
$`\alpha : \mathbb{N} \to \mathbb{C}` have $`\operatorname{Re} \alpha_s > 0` for all $`s`, and let
$`q : \mathbb{R} \to \mathbb{C}` have $`t \mapsto e^{-\sigma t} q(t)` integrable on $`(0, \infty)`
and, for every {lean}`N`,
$`q(t) - \sum_{s<N} c_s t^{\alpha_s - 1} = O(t^{\operatorname{Re} \alpha_N - 1})` as $`t \to 0+`.
Then for every $`\delta > 0`,
$`\int_0^\infty e^{-zt} q(t)\,dt \sim \sum \Gamma(\alpha_s) c_s z^{-\alpha_s}` as $`z \to \infty` in
the sector $`|\arg z| \le \pi/2 - \delta`, with principal powers, in the sense of
{name}`HasAsymptoticExpansion`: for every {lean}`N` the remainder after {lean}`N` terms is
$`O(z^{-\alpha_N})`. This is an asymptotic expansion in DLMF's sense when
$`\operatorname{Re} \alpha_s` is strictly increasing
({forward}`Asymptotics.hasAsymptoticExpansion_laplace_sector`); otherwise it is only this family of
remainder bounds. The Laplace integral converges for $`re z \ge \sigma`, which holds eventually
along the sector filter. For $`\delta > \pi/2` the sector is empty, and for $`\delta = \pi/2` it is
the nonnegative real axis. -/
theorem hasAsymptoticExpansion_laplace_sector_of_re_pos {q : ℝ → ℂ} {α c : ℕ → ℂ} {σ δ : ℝ}
    (hα : ∀ s, 0 < (α s).re) (hδ : 0 < δ)
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0))
    (hq : ∀ N, (fun t : ℝ => q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1)) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun s z => z ^ (-α s)) (fun s => Gamma (α s) * c s)
      fun z => ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * q t := by
  have hθ : π / 2 - δ < π / 2 := by linarith
  have hre := tendsto_re_cobounded_inf_principal_abs_arg_le hθ
  refine HasAsymptoticExpansion.of_isBigO fun N => ?_
  -- on the sector, `(re z)^{-Re α_N}` is comparable to `‖z‖^{-Re α_N}`, hence to `z^{-α_N}`
  have hscale : (fun z : ℂ => z.re ^ (-(α N).re)) =O[Bornology.cobounded ℂ ⊓
      𝓟 {z | |arg z| ≤ π / 2 - δ}] fun z => z ^ (-α N) := by
    have h1 := ((isTheta_re_norm_principal_abs_arg_le hθ).mono inf_le_right).rpow
      (r := -(α N).re) (hre.eventually (eventually_ge_atTop 0))
      (Eventually.of_forall fun z => norm_nonneg z)
    have h2 := isTheta_cpow_const_rpow (l := Bornology.cobounded ℂ ⊓
      𝓟 {z | |arg z| ≤ π / 2 - δ}) (f := id) (b := -α N) fun h => by
        simp only [neg_re, neg_eq_zero] at h
        exact absurd h (hα N).ne'
    exact h1.isBigO.trans h2.symm.isBigO
  refine ((isBigO_integral_cexp_neg_mul_smul hre (hq N)).trans hscale).congr' ?_ EventuallyEq.rfl
  filter_upwards [hre.eventually (eventually_ge_atTop σ), hre.eventually (eventually_gt_atTop 0)]
    with z hσ hz
  exact (integral_cexp_neg_mul_mul_sub_sum_eq (fun s _ => hα s) hint hσ hz).symm

/-- *Watson's lemma* (DLMF 2.3.7–2.3.8, for a general sequence of exponents). Let
$`\alpha : \mathbb{N} \to \mathbb{C}` have $`\operatorname{Re} \alpha_s > 0` for all $`s`, and let
$`q : \mathbb{R} \to \mathbb{C}` have $`t \mapsto e^{-\sigma t} q(t)` integrable on $`(0, \infty)`
and, for every {lean}`N`,
$`q(t) - \sum_{s<N} c_s t^{\alpha_s - 1} = O(t^{\operatorname{Re} \alpha_N - 1})` as $`t \to 0+`.
Then $`\int_0^\infty e^{-xt} q(t)\,dt \sim \sum \Gamma(\alpha_s) c_s x^{-\alpha_s}` as
$`x \to +\infty`, in the sense of {name}`HasAsymptoticExpansion`: for every {lean}`N` the remainder
after {lean}`N` terms is $`O(x^{-\operatorname{Re} \alpha_N})`. This is an asymptotic expansion in
DLMF's sense when $`\operatorname{Re} \alpha_s` is strictly increasing, which makes
{lean}`fun s x => (x : ℂ) ^ (-α s)` an {name}`IsAsymptoticScale`; otherwise it is only this family
of remainder bounds, and the coefficients need not be unique. It is the restriction of
{name}`Asymptotics.hasAsymptoticExpansion_laplace_sector_of_re_pos` to the positive real axis.

If instead {lean}`q` is locally integrable on $`(0, \infty)` (hloc) and
$`t \mapsto e^{-\sigma t} q(t)` is integrable on $`(1, \infty)` (hint₁), pass the mpr direction of
{name (scope := "TauCeti.MeasureTheory.Integral.Asymptotics")}`TauCeti.integrableOn_exp_neg_mul_smul_iff`
at {lean}`hα 0` and hq0, applied to ⟨hloc, hint₁⟩ as {lean}`hint`, where hq0, a proof of
{lean}`q =O[𝓝[>] 0] fun t => t ^ ((α 0).re - 1)`, is {lean}`by simpa using hq 0`. -/
theorem hasAsymptoticExpansion_laplace {q : ℝ → ℂ} {α c : ℕ → ℂ} {σ : ℝ}
    (hα : ∀ s, 0 < (α s).re) (hint : IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0))
    (hq : ∀ N, (fun t : ℝ => q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1)) :
    HasAsymptoticExpansion atTop (fun s (x : ℝ) => (x : ℂ) ^ (-α s)) (fun s => Gamma (α s) * c s)
      fun x : ℝ => ∫ t in Ioi (0 : ℝ), cexp (-(x * t)) * q t :=
  -- the positive real axis lies in the degenerate sector `|arg z| ≤ π/2 - π/2 = 0`
  (hasAsymptoticExpansion_laplace_sector_of_re_pos hα (half_pos Real.pi_pos) hint hq).comp_tendsto
    (tendsto_inf.2 ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ, tendsto_principal.2 <|
      (eventually_ge_atTop 0).mono fun x hx => by simp [arg_ofReal_of_nonneg hx]⟩)

/-- *Watson's lemma in a sector* (DLMF 2.4.1, for a general sequence of exponents). Let
$`\alpha : \mathbb{N} \to \mathbb{C}` have $`\operatorname{Re} \alpha_0 > 0` and strictly increasing
real parts, and let $`q : \mathbb{R} \to \mathbb{C}` have $`t \mapsto e^{-\sigma t} q(t)` integrable
on $`(0, \infty)` and, for every {lean}`N`,
$`q(t) - \sum_{s<N} c_s t^{\alpha_s - 1} = O(t^{\operatorname{Re} \alpha_N - 1})` as $`t \to 0+`.
Then for every $`\delta > 0`,
$`\int_0^\infty e^{-zt} q(t)\,dt \sim \sum \Gamma(\alpha_s) c_s z^{-\alpha_s}` as $`z \to \infty` in
the sector $`|\arg z| \le \pi/2 - \delta`, with principal powers: for every {lean}`N` the remainder
after {lean}`N` terms is $`O(z^{-\alpha_N})`, and the strictly increasing real parts make
$`(s, z) \mapsto z^{-\alpha_s}` an asymptotic scale. DLMF's case is $`\alpha_s = (s + \lambda)/\mu`,
and {name}`Asymptotics.hasAsymptoticExpansion_laplace` is the restriction to the positive real axis.
This is {name}`Asymptotics.hasAsymptoticExpansion_laplace_sector_of_re_pos`, which needs only
$`\operatorname{Re} \alpha_s > 0` for all $`s`. -/
theorem hasAsymptoticExpansion_laplace_sector {q : ℝ → ℂ} {α c : ℕ → ℂ} {σ δ : ℝ}
    (hα0 : 0 < (α 0).re) (hα : StrictMono fun s => (α s).re) (hδ : 0 < δ)
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • q t) (Ioi 0))
    (hq : ∀ N, (fun t : ℝ => q t - ∑ s ∈ range N, c s * (t : ℂ) ^ (α s - 1))
      =O[𝓝[>] 0] fun t => t ^ ((α N).re - 1)) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π / 2 - δ})
      (fun s z => z ^ (-α s)) (fun s => Gamma (α s) * c s)
      fun z => ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * q t :=
  hasAsymptoticExpansion_laplace_sector_of_re_pos
    (fun s => hα0.trans_le (hα.monotone (Nat.zero_le s))) hδ hint hq

end Asymptotics
