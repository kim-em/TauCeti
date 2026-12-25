/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MellinTransform
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential damping of half-line integrals

Damping an integrand on a half-line $`u \ge a` by $`\exp(-u(\sigma - 1))` leaves the integral of an
integrable function unchanged in the limit $`\sigma \to 1^+`: the damping factor is bounded on the
half-line uniformly in $`\sigma \in [1, 2]`, so dominated convergence applies.

This is the Abelian step of a Tauberian argument, where a Dirichlet series is tested on a vertical
line $`\operatorname{Re} s = \sigma` inside its half-plane of convergence and the line is pushed to
the boundary;
{name (scope := "TauCeti.NumberTheory.LSeries.WienerIkehara.Limit")}`TauCeti.LSeries.tsum_term_mul_fourier_sub_pole_eq_integral_boundary`
uses it for the simple-pole term of the Wiener--Ikehara identity.

Separately, increasing the damping rate from $`\sigma` to $`x \ge \sigma` multiplies the integrand
by $`e^{-(x-\sigma)t}`, which is at most $`1` for $`t \ge 0` and at most $`e^{-(x-\sigma)\delta}`
for $`t \ge \delta` ({name}`TauCeti.exp_neg_sub_mul_le_of_le`). This preserves integrability for any
measure carried by $`[0, \infty)`, and on $`(\delta, \infty)` it gains the factor
$`e^{-(x-\sigma)\delta}`: this bounds the tail of a Laplace integral.

## Main results

* {forward}`TauCeti.tendsto_setIntegral_exp_smul`: the damped integral converges to the undamped one
  as $`\sigma` decreases to $`1`.
* {forward}`MeasureTheory.IntegrableOn.tendsto_setIntegral_Ioi_exp_neg_mul_smul`: on an open
  half-line the same limit holds for the damping rate decreasing to zero.
* {forward}`TauCeti.integrable_exp_neg_mul_smul_of_le`: if $`e^{-\sigma t} G(t)` is integrable for a
  measure carried by $`[0, \infty)`, so is the more strongly damped $`e^{-xt} G(t)` for every
  $`x \ge \sigma`.
* {forward}`TauCeti.norm_setIntegral_Ioi_exp_neg_mul_smul_le`: on $`(\delta, \infty)` the extra
  damping $`e^{-(x-\sigma)t}` is at most $`e^{-(x-\sigma)\delta}`, which bounds the tail of a
  Laplace integral.

* {forward}`TauCeti.integrableOn_exp_neg_mul_rpow_smul_of_isBigO`: local integrability and power
  growth at zero, together with stretched-exponential growth at infinity, give weighted
  integrability.
* {forward}`MeasureTheory.IntegrableOn.exp_neg_mul_rpow_smul_of_le`: increasing a
  stretched-exponential damping rate preserves integrability on $`(0, \infty)`.

The stretched-exponential criteria are adapted from B. Braams,
[lean-DLMF](https://github.com/bjbraams/lean-DLMF) ({url}`https://github.com/bjbraams/lean-DLMF`),
file
[DLMFMathlib/Analysis/Asymptotics/WatsonKernel.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMFMathlib/Analysis/Asymptotics/WatsonKernel.lean)
(the source's integrability criterion for a stretched exponential times a big-O bounded function,
the source's comparison lemma for stretched exponentials with a smaller rate).
-/

public section

namespace TauCeti

open Filter MeasureTheory Set Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ} {f : ℝ → E}
  {a : ℝ}

/-- As $`\sigma` decreases to $`1`, the one-sided Laplace transform
{lean}`fun sigma : ℝ => ∫ u in Ici a, Real.exp (-u * (sigma - 1)) • f u ∂μ` of a function integrable
on the half-line $`u \ge a` converges to its undamped integral. -/
theorem tendsto_setIntegral_exp_smul (hf : IntegrableOn f (Ici a) μ) :
    Tendsto (fun sigma : ℝ ↦ ∫ u in Ici a, Real.exp (-u * (sigma - 1)) • f u ∂μ)
      (𝓝[≥] 1) (𝓝 (∫ u in Ici a, f u ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ Real.exp (max 0 (-a)) * ‖f u‖)
    (.of_forall fun sigma ↦ (Continuous.aestronglyMeasurable (by fun_prop)).smul hf.1) ?_
    (hf.norm.const_mul _) (.of_forall fun u ↦ ?_)
  · filter_upwards [Icc_mem_nhdsGE (by norm_num : (1 : ℝ) < 2)] with sigma ⟨h1, h2⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u (hu : a ≤ u)
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    gcongr
    rcases le_total 0 u with h | h <;> nlinarith [le_max_left 0 (-a), le_max_right 0 (-a)]
  · have hexp : Tendsto (fun sigma : ℝ ↦ Real.exp (-u * (sigma - 1))) (𝓝 1) (𝓝 1) :=
      (by fun_prop : Continuous fun sigma : ℝ ↦ Real.exp (-u * (sigma - 1))).tendsto' 1 1 (by simp)
    simpa using (hexp.mono_left nhdsWithin_le_nhds).smul_const (f u)

/-- For a function integrable on $`(a, \infty)`, the damped integral with factor
$`\exp (-\varepsilon \cdot t)` converges to the undamped integral as $`\varepsilon` tends to zero
from above. -/
theorem _root_.MeasureTheory.IntegrableOn.tendsto_setIntegral_Ioi_exp_neg_mul_smul
    (hf : IntegrableOn f (Ioi a) μ) :
    Tendsto (fun ε : ℝ ↦ ∫ t in Ioi a, Real.exp (-ε * t) • f t ∂μ)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi a, f t ∂μ)) := by
  -- Apply the limit at rate `sigma - 1` to the measure restricted to the open half-line.
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hmap : Tendsto (fun ε : ℝ ↦ ε + 1) (𝓝[>] 0) (𝓝[≥] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ)) |>.add_const 1).mono_left nhdsWithin_le_nhds)
      (hε.mono fun ε h ↦ by simpa using h.le)
  have hrestrict : (μ.restrict (Ioi a)).restrict (Ici a) = μ.restrict (Ioi a) := by
    rw [Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr Ioi_subset_Ici_self]
  have hf' : IntegrableOn f (Ici a) (μ.restrict (Ioi a)) := by
    rw [IntegrableOn, hrestrict]
    exact hf.integrable
  have hexp (ε t : ℝ) : -t * ((ε + 1) - 1) = -ε * t := by ring
  simpa only [Function.comp_def, hrestrict, hexp] using
    (tendsto_setIntegral_exp_smul hf').comp hmap

/-- If $`t \mapsto e^{-\sigma t} G(t)` is integrable for a measure {lean}`μ` carried by
$`[0, \infty)`, then so is $`t \mapsto e^{-xt} G(t)` for every $`x \ge \sigma`. -/
theorem integrable_exp_neg_mul_smul_of_le {G : ℝ → E} {σ x : ℝ}
    (hint : Integrable (fun t => Real.exp (-σ * t) • G t) μ) (hμ : ∀ᵐ t ∂μ, 0 ≤ t)
    (hx : σ ≤ x) : Integrable (fun t => Real.exp (-x * t) • G t) μ := by
  have h := hint.bdd_smul 1 (φ := fun t => Real.exp (-(x - σ) * t))
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-(x - σ) * t)).aestronglyMeasurable
    (by
      filter_upwards [hμ] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using exp_neg_sub_mul_le_of_le hx ht)
  refine h.congr (.of_forall fun t => ?_)
  simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
  ring_nf

/-- The part of a Laplace integral beyond {lean}`δ`: if $`t \mapsto e^{-\sigma t} G(t)` is
integrable on $`(\delta, \infty)` for a measure {lean}`μ` and $`x \ge \sigma`, then
$`\left\| \int_\delta^\infty e^{-xt} G(t) \, d\mu(t) \right\| \le e^{-(x-\sigma)\delta} \int_\delta^\infty \left\| e^{-\sigma t} G(t) \right\| \, d\mu(t)`.
-/
theorem norm_setIntegral_Ioi_exp_neg_mul_smul_le {G : ℝ → E} {σ x δ : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-σ * t) • G t) (Ioi δ) μ) (hx : σ ≤ x) :
    ‖∫ t in Ioi δ, Real.exp (-x * t) • G t ∂μ‖ ≤
      Real.exp (-(x - σ) * δ) * ∫ t in Ioi δ, ‖Real.exp (-σ * t) • G t‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : δ < t)
  have hsplit : Real.exp (-x * t) = Real.exp (-(x - σ) * t) * Real.exp (-σ * t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_neg_sub_mul_le_of_le hx ht.le) (by positivity)

/-- A function {lean}`G` valued in a normed real vector space and locally integrable on
$`(0, \infty)`, with $`G(t) = O(t^{s-1})` as $`t \to 0+` for some $`s > 0` and
$`G(t) = O(e^{b t^{\kappa}})` as $`t \to +\infty` with $`\kappa > 0`, is integrable on
$`(0, \infty)` against $`e^{-c t^{\kappa}}` for every $`c > b`. -/
theorem integrableOn_exp_neg_mul_rpow_smul_of_isBigO {G : ℝ → E} {κ b c s : ℝ}
    (hκ : 0 < κ) (hbc : b < c) (hs : 0 < s) (hGi : LocallyIntegrableOn G (Ioi 0))
    (hG0 : G =O[𝓝[>] 0] fun t => t ^ (s - 1))
    (hGtop : G =O[atTop] fun t => Real.exp (b * t ^ κ)) :
    IntegrableOn (fun t => Real.exp (-c * t ^ κ) • G t) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-c * t ^ κ)) (Ioi 0) := fun t _ =>
    (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const t κ (Or.inr hκ.le)))).continuousWithinAt
  have hloc := hGi.norm.continuousOn_mul hcont isOpen_Ioi.isLocallyClosed
  -- at `+∞` the product is `O(e^{-(c-b) t^κ}) = O(t^{-2})`
  have htop : (fun t : ℝ => Real.exp (-c * t ^ κ) * ‖G t‖) =O[atTop] fun t : ℝ => t ^ (-2 : ℝ) := by
    have h := (isBigO_refl (fun t : ℝ => Real.exp (-c * t ^ κ)) atTop).mul hGtop.norm_left
    have he : (fun t : ℝ => Real.exp (-c * t ^ κ) * Real.exp (b * t ^ κ)) =
        fun t => Real.exp (-(c - b) * t ^ κ) := by
      ext t
      rw [← Real.exp_add]
      ring_nf
    rw [he] at h
    exact h.trans (isLittleO_exp_neg_mul_rpow_rpow_atTop (sub_pos.2 hbc) hκ (-2)).isBigO
  -- at `0+` the factor `e^{-c t^κ}` tends to `1`
  have hzero : (fun t : ℝ => Real.exp (-c * t ^ κ) * ‖G t‖) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (s - 1) := by
    have he : Tendsto (fun t : ℝ => Real.exp (-c * t ^ κ)) (𝓝[>] 0) (𝓝 1) := by
      have hpow := tendsto_rpow_nhdsGT_zero hκ
      simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp (hpow.const_mul (-c))
    simpa only [one_mul] using (isBigO_const_of_tendsto he one_ne_zero).mul hG0.norm_left
  have hint : IntegrableOn (fun t => Real.exp (-c * t ^ κ) * ‖G t‖) (Ioi 0) := by
    simpa only [sub_self, Real.rpow_zero, one_mul] using
      mellin_convergent_of_isBigO_scalar (s := 1) (a := 2) (b := 1 - s) hloc htop
        (by norm_num) (by simpa using hzero) (by linarith)
  exact (integrable_norm_iff
    ((by fun_prop : Measurable fun t : ℝ => Real.exp (-c * t ^ κ)).aestronglyMeasurable.smul
      hGi.aestronglyMeasurable)).1 (by
        simpa only [IntegrableOn, Pi.smul_apply', norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le] using hint)

/-- For a function valued in a normed real vector space, integrability against a stretched
exponential $`e^{-c t^{\kappa}}` on $`(0, \infty)` passes to every larger rate $`z \ge c`. -/
theorem _root_.MeasureTheory.IntegrableOn.exp_neg_mul_rpow_smul_of_le {g : ℝ → E} {κ c z : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-c * t ^ κ) • g t) (Ioi 0)) (hcz : c ≤ z) :
    IntegrableOn (fun t => Real.exp (-z * t ^ κ) • g t) (Ioi 0) := by
  have h := hint.bdd_smul 1
    (φ := fun t => Real.exp (-(z - c) * t ^ κ))
    (by fun_prop : Measurable fun t : ℝ => Real.exp (-(z - c) * t ^ κ)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using exp_neg_sub_mul_le_of_le hcz (Real.rpow_nonneg ht.le κ))
  refine h.congr (.of_forall fun t => ?_)
  simp only [Pi.smul_apply', smul_smul, ← Real.exp_add]
  ring_nf

end TauCeti
