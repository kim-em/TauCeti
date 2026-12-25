/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.Deriv.Slope
import scripts.DocRoles

set_option doc.verso true

/-!
# Parameter derivatives in $`L^\infty`

Let $`f(s, r)` be a family of functions of $`r`, depending on a real parameter $`s`, with derivative
$`f'(s, r)` in $`s`, and let $`F(s)` and $`F'` be classes in $`L^\infty` represented by $`f(s)` and
$`f'(t)`. The $`L^\infty` norm of $`\operatorname{slope}(F, t, s) - F'` is the essential supremum of
$`\|\operatorname{slope}(f(\cdot, r), t, s) - f'(t, r)\|`, so $`F` has derivative $`F'` at $`t` as
soon as the difference quotients of $`s \mapsto f s r` converge to $`f'(t, r)` uniformly in $`r` on
a set carrying the measure. By the mean value inequality
({name}`TauCeti.tendstoUniformlyOn_slope_of_tendstoUniformlyOn`), this holds when the derivatives
$`f'(s)` converge to $`f'(t)` uniformly there, for instance when $`f'` is jointly continuous and the
set is compact.

## Main results

* {forward}`TauCeti.hasDerivAt_Lp_top_of_ae_eq`: if $`f' s \to f' t` uniformly on a set $`K`
  carrying the measure, then the classes of $`f(s)` in $`L^\infty` have the class of $`f'(t)` as
  derivative at $`t`.
* {forward}`TauCeti.hasDerivAt_Lp_top_of_ae_eq_of_continuousOn`: the same when $`f'` is jointly
  continuous on $`\operatorname{univ} \times K` for a compact set $`K`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace TauCeti

variable {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure α} {K : Set α} {f f' : ℝ → α → E} {t : ℝ} {F : ℝ → Lp E ∞ ν} {F' : Lp E ∞ ν}

/-- *Parameter derivatives in $`L^\infty`.* Let $`f(s, r)` have derivative $`f'(s, r)` in $`s` for
$`s` near {lean}`t` and $`r \in K`, where almost every point lies in {lean}`K`, and let $`f'(s)`
converge to {lean}`f' t` uniformly on {lean}`K` as $`s \to t`. If the classes $`F(s)` and {lean}`F'`
in $`L^\infty` are represented by $`f(s)` and {lean}`f' t`, then {lean}`F` has derivative {lean}`F'`
at {lean}`t`. -/
theorem hasDerivAt_Lp_top_of_ae_eq (hK : ∀ᵐ r ∂ν, r ∈ K)
    (hf : ∀ᶠ s in 𝓝 t, ∀ r ∈ K, HasDerivAt (f · r) (f' s r) s)
    (hf' : TendstoUniformlyOn f' (f' t) (𝓝 t) K) (hF : ∀ s, F s =ᵐ[ν] f s)
    (hF' : F' =ᵐ[ν] f' t) : HasDerivAt F F' t := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff_ball.1 hf
  -- The difference quotients of `s ↦ f s r` converge to `f' t r` uniformly in `r ∈ K`.
  have hslope := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_slope_of_tendstoUniformlyOn hδ (fun r hr s hs ↦ hδf s hs r hr) hf')
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hslope (ε / 2) (half_pos hε)] with s hs
  rw [dist_eq_norm, slope_def_module]
  refine (Lp.norm_le_of_ae_bound_top (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  filter_upwards [hF s, hF t, hF', Lp.coeFn_sub ((s - t)⁻¹ • (F s - F t)) F',
    Lp.coeFn_smul (s - t)⁻¹ (F s - F t), Lp.coeFn_sub (F s) (F t), hK]
    with r h₁ h₂ h₃ h₄ h₅ h₆ hr
  rw [h₄, Pi.sub_apply, h₅, Pi.smul_apply, h₆, Pi.sub_apply, h₁, h₂, h₃, ← dist_eq_norm,
    dist_comm]
  have h := hs r hr
  simp only [slope_def_module] at h
  exact h.le

/-- *Parameter derivatives in $`L^\infty`, jointly continuous form.* Let $`f(s, r)` have derivative
$`f'(s, r)` in $`s` for $`s` near {lean}`t` and $`r \in K`, where {lean}`K` is compact, almost every
point lies in {lean}`K` and {lean}`f'` is jointly continuous on {lean}`univ ×ˢ K`. If the classes
$`F(s)` and {lean}`F'` in $`L^\infty` are represented by $`f(s)` and {lean}`f' t`, then {lean}`F`
has derivative {lean}`F'` at {lean}`t`. -/
theorem hasDerivAt_Lp_top_of_ae_eq_of_continuousOn [TopologicalSpace α] (hKc : IsCompact K)
    (hK : ∀ᵐ r ∂ν, r ∈ K) (hf : ∀ᶠ s in 𝓝 t, ∀ r ∈ K, HasDerivAt (f · r) (f' s r) s)
    (hf' : ContinuousOn (Function.uncurry f') (univ ×ˢ K)) (hF : ∀ s, F s =ᵐ[ν] f s)
    (hF' : F' =ᵐ[ν] f' t) : HasDerivAt F F' t := by
  refine hasDerivAt_Lp_top_of_ae_eq hK hf (Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_) hF hF'
  obtain ⟨v, hv, hvε⟩ :=
    hKc.mem_uniformity_of_prod hf' (mem_univ t) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with s hs r hr
  rw [dist_comm]
  exact hvε s hs r hr

end TauCeti
