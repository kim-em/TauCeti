/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower semicontinuity of relative entropy along density convergence

For a finite reference measure $`\rho`, relative entropy is lower semicontinuous along sequences of
measures whose Radon–Nikodym densities with respect to $`\rho` converge $`\rho`-almost everywhere:
the measure with the limit density has relative entropy at most the $`\liminf` of the entropies. The
proof is Fatou's lemma applied to the entropy integrand {name}`InformationTheory.klFun` of the
densities.

## Main results

* {forward}`TauCeti.klDiv_withDensity_le_liminf`: if the densities of measures $`p(n)` converge
  $`\rho`-almost everywhere to $`g`, then
  {forward_lean (ns := TauCeti)}`InformationTheory.klDiv (MeasureTheory.Measure.withDensity ρ g) ρ`
  is at most $`\liminf(\operatorname{klDiv}(p(n), \rho))`.
-/

public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace TauCeti

/-- *Lower semicontinuity of relative entropy along density convergence.* If the densities
$`\operatorname{rnDeriv}(p(n), \rho)` of measures $`p(n)` converge {lean}`ρ`-almost everywhere
to {lean}`g`, then the measure with density {lean}`g` has relative entropy at most the
{name}`liminf` of the relative entropies $`\operatorname{klDiv}(p(n), \rho)`, by Fatou's lemma.
A measure which is not absolutely continuous has infinite entropy. -/
theorem klDiv_withDensity_le_liminf {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {p : ℕ → Measure α} {g : α → ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure (ρ.withDensity fun z ↦ ENNReal.ofReal (g z))]
    [∀ n, IsFiniteMeasure (p n)]
    (hlim : ∀ᵐ z ∂ρ, Tendsto (fun n ↦ ((p n).rnDeriv ρ z).toReal) atTop (𝓝 (g z))) :
    klDiv (ρ.withDensity fun z ↦ ENNReal.ofReal (g z)) ρ ≤
      liminf (fun n ↦ klDiv (p n) ρ) atTop := by
  set F : ℕ → α → ℝ := fun n z ↦ ((p n).rnDeriv ρ z).toReal
  have hg : AEMeasurable g ρ := aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ (Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable) hlim
  have hg0 : 0 ≤ᵐ[ρ] g := hlim.mono fun z hz ↦ ge_of_tendsto' hz fun n ↦ ENNReal.toReal_nonneg
  calc klDiv (ρ.withDensity fun z ↦ ENNReal.ofReal (g z)) ρ
      = ∫⁻ z, ENNReal.ofReal (klFun (g z)) ∂ρ := by
        rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_withDensity₀ ρ hg.ennreal_ofReal, hg0]
          with z hz hz0
        rw [hz, ENNReal.toReal_ofReal hz0]
    _ = ∫⁻ z, liminf (fun n ↦ ENNReal.ofReal (klFun (F n z))) atTop ∂ρ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with z hz
        exact (((ENNReal.continuous_ofReal.comp continuous_klFun).tendsto _).comp
          hz).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ z, ENNReal.ofReal (klFun (F n z)) ∂ρ) atTop :=
        lintegral_liminf_le' fun n ↦ by fun_prop
    _ ≤ liminf (fun n ↦ klDiv (p n) ρ) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        by_cases h : p n ≪ ρ
        · exact (klDiv_eq_lintegral_klFun_of_ac h).ge
        · simp [klDiv_of_not_ac h]

end TauCeti
