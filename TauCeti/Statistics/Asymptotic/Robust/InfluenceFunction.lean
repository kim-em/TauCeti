/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.MeasureTheory.Integral.Bochner.Dirac
import scripts.DocRoles

set_option doc.verso true

/-!
# Influence functions

The influence function of a functional $`T` on measures on $`\mathbb{R}` at $`F` measures the effect
of an infinitesimal contamination of $`F` at a point $`x`: it is the right derivative at
$`\varepsilon = 0` of $`\varepsilon \mapsto T((1 - \varepsilon) F + \varepsilon \delta_x)`
({forward}`TauCeti.HasInfluenceFunction`).

A location M-functional $`T` solves $`\int \psi(y - T(G)) \, dG(y) = 0`. If
$`\lambda(\theta) = \int \psi(y - \theta) \, dF(y)` has derivative $`-\gamma \ne 0` at
$`\theta_0 = T(F)` and the contaminated functional is right differentiable at $`0`, its influence
function is $`\operatorname{IF}(x) = \psi(x - \theta_0) / \gamma`
({forward}`TauCeti.hasInfluenceFunction_mFunctional`): along the contamination
$`\theta_{\varepsilon} = T((1 - \varepsilon) F + \varepsilon \delta_x)` the defining equation reads
$`(1 - \varepsilon) \lambda(\theta_{\varepsilon}) + \varepsilon \psi(x - \theta_{\varepsilon}) = 0`,
so the difference quotient $`\lambda(\theta_{\varepsilon}) / \varepsilon` is
$`-\psi(x - \theta_{\varepsilon}) / (1 - \varepsilon)`, which tends to $`-\psi(x - \theta_0)`, while
by the chain rule it tends to $`-\gamma \operatorname{IF}(x)`. For $`\psi(u) = u` this is the mean,
with $`\gamma = 1` and $`\operatorname{IF}(x) = x - \mu`.

## Main definitions

* {forward}`TauCeti.HasInfluenceFunction` $`T` $`F` $`\operatorname{IF}`: $`\operatorname{IF}` is
  the influence function of $`T` at $`F`.

## Main results

* {forward}`TauCeti.HasInfluenceFunction.unique`: the influence function is unique.
* {forward}`TauCeti.hasInfluenceFunction_const`: a constant functional has influence function $`0`.
* {forward}`TauCeti.hasInfluenceFunction_mFunctional`: the influence function of a location
  M-functional.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, §20.1,
  pp. 291–293.
* F. R. Hampel, E. M. Ronchetti, P. J. Rousseeuw and W. A. Stahel, *Robust Statistics: The
  Approach Based on Influence Functions*, Wiley, 1986, §2.1b and §2.3a.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace TauCeti

/-- The *influence function* {lean}`IF` of a functional {lean}`T` on measures on $`\mathbb{R}` at
{lean}`F`: for every $`x`, the map
$`\varepsilon \mapsto T((1 - \varepsilon) F + \varepsilon \delta_x)` has right derivative
$`\operatorname{IF}(x)` at $`0`. The mixture is formed with {name}`ENNReal.ofReal`, so it is a
contamination of {lean}`F` for $`0 \le \varepsilon \le 1`. -/
def HasInfluenceFunction (T : Measure ℝ → ℝ) (F : Measure ℝ) (IF : ℝ → ℝ) : Prop :=
  ∀ x, HasDerivWithinAt (fun ε : ℝ ↦
    T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)) (IF x) (Ici 0) 0

/-- The defining property of {name}`HasInfluenceFunction`. -/
theorem hasInfluenceFunction_iff {T : Measure ℝ → ℝ} {F : Measure ℝ} {IF : ℝ → ℝ} :
    HasInfluenceFunction T F IF ↔ ∀ x, HasDerivWithinAt (fun ε : ℝ ↦
      T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)) (IF x) (Ici 0) 0 :=
  Iff.rfl

/-- The influence function of a functional at a measure is unique, since a right derivative is. -/
theorem HasInfluenceFunction.unique {T : Measure ℝ → ℝ} {F : Measure ℝ} {IF IF' : ℝ → ℝ}
    (h : HasInfluenceFunction T F IF) (h' : HasInfluenceFunction T F IF') : IF = IF' :=
  funext fun x ↦ (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h x) (h' x)

/-- A constant functional has influence function $`0` at every measure. -/
theorem hasInfluenceFunction_const (c : ℝ) (F : Measure ℝ) :
    HasInfluenceFunction (fun _ ↦ c) F 0 :=
  fun _ ↦ hasDerivWithinAt_const _ _ c

/-- *The influence function of a location M-functional* (van der Vaart, §20.1): let {lean}`ψ` be
continuous and let {lean}`T` solve $`\int \psi(y - T(G)) \, dG(y) = 0` on the contaminations
$`G = (1 - \varepsilon) F + \varepsilon \delta_x` for all small $`\varepsilon \ge 0`. If
$`\psi(\cdot - T(F))` is {lean}`F`-integrable, $`\lambda(\theta) = \int \psi(y - \theta) \, dF(y)`
has derivative $`-\gamma \ne 0` at $`\theta_0 = T(F)`, and every contaminated functional
$`\varepsilon \mapsto T((1 - \varepsilon) F + \varepsilon \delta_x)` is right differentiable at
$`0`, then the influence function of {lean}`T` at {lean}`F` is
$`\operatorname{IF}(x) = \psi(x - \theta_0) / \gamma`. -/
theorem hasInfluenceFunction_mFunctional (ψ : ℝ → ℝ) (hψc : Continuous ψ)
    (T : Measure ℝ → ℝ) (F : Measure ℝ)
    (hT : ∀ x, ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∫ y, ψ (y - T (ENNReal.ofReal (1 - ε) • F +
      ENNReal.ofReal ε • Measure.dirac x)) ∂(ENNReal.ofReal (1 - ε) • F +
        ENNReal.ofReal ε • Measure.dirac x) = 0)
    (hint : Integrable (fun y ↦ ψ (y - T F)) F) (γ : ℝ) (hγ : γ ≠ 0)
    (hlam : HasDerivAt (fun θ ↦ ∫ y, ψ (y - θ) ∂F) (-γ) (T F))
    (hdiff : ∀ x, DifferentiableWithinAt ℝ (fun ε : ℝ ↦
      T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)) (Ici 0) 0) :
    HasInfluenceFunction T F fun x ↦ ψ (x - T F) / γ := by
  intro x
  set g : ℝ → ℝ := fun ε ↦ T (ENNReal.ofReal (1 - ε) • F + ENNReal.ofReal ε • Measure.dirac x)
  set lam : ℝ → ℝ := fun θ ↦ ∫ y, ψ (y - θ) ∂F
  have hg0 : g 0 = T F := by simp [g]
  have hd : HasDerivWithinAt g (derivWithin g (Ici 0) 0) (Ici 0) 0 := (hdiff x).hasDerivWithinAt
  have hgc : Tendsto g (𝓝[≥] 0) (𝓝 (T F)) := hg0 ▸ hd.continuousWithinAt.tendsto
  have hlam' : HasDerivAt lam (-γ) (g 0) := hg0 ▸ hlam
  -- `λ(θ) ≠ λ(θ₀) = 0` near `θ₀`, so `ψ(· - θ)` is integrable there
  have hlam0 : lam (T F) = 0 := by
    simpa using (hT x).self_of_nhdsWithin (mem_Ici.2 le_rfl)
  have hint' : ∀ᶠ θ in 𝓝 (T F), Integrable (fun y ↦ ψ (y - θ)) F := by
    filter_upwards [eventually_nhdsWithin_iff.1 (hlam.eventually_ne (c := 0) (neg_ne_zero.2 hγ))]
      with θ hθ
    by_cases h : θ = T F
    · exact h ▸ hint
    · exact Integrable.of_integral_ne_zero (hθ h)
  -- along the contamination, `(1 - ε) λ(θ_ε) + ε ψ(x - θ_ε) = 0`
  have heq : ∀ᶠ ε in 𝓝[≥] 0, (1 - ε) * lam (g ε) + ε * ψ (x - g ε) = 0 := by
    filter_upwards [hT x, hgc.eventually hint', Icc_mem_nhdsGE one_pos] with ε hε hi hε1
    rw [← hε, integral_ofReal_smul_add_ofReal_smul_dirac hi hε1.1 hε1.2]
    simp only [smul_eq_mul, lam]
  -- the difference quotient of `λ ∘ θ` at `0` tends both to `-γ IF(x)` and to `-ψ(x - θ₀)`
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 (hlam'.comp_hasDerivWithinAt (x := (0 : ℝ)) hd))
  have hψ : Tendsto (fun ε ↦ -ψ (x - g ε) / (1 - ε)) (𝓝[>] 0) (𝓝 (-ψ (x - T F) / (1 - 0))) :=
    ((((hψc.tendsto _).comp (tendsto_const_nhds.sub hgc)).neg).div
      (tendsto_const_nhds.sub nhdsWithin_le_nhds) (by norm_num)).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlim := tendsto_nhds_unique (hslope.congr' ?_) hψ
  · rw [sub_zero, div_one] at hlim
    convert hd using 1
    rw [div_eq_iff hγ]
    linarith
  · filter_upwards [heq.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
      self_mem_nhdsWithin, Ioo_mem_nhdsGT one_pos] with ε hε hε0 hε1
    have h0 : ε ≠ 0 := (mem_Ioi.1 hε0).ne'
    have h1 : 1 - ε ≠ 0 := sub_ne_zero.2 hε1.2.ne'
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, hg0, hlam0, sub_zero, sub_zero]
    field_simp
    linarith

end TauCeti
