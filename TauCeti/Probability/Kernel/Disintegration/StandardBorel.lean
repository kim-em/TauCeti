/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import TauCeti.Probability.Kernel.Composition.MeasureCompProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Measure-level standard Borel disintegration transport

This file provides the measure-level counterpart of Mathlib's
{name}`ProbabilityTheory.Kernel.compProd_fst_borelMarkovFromReal` from
{module}`Mathlib.Probability.Kernel.Disintegration.StandardBorel`: transporting a disintegration
$`\rho.\mathrm{fst} \otimes_m \eta = \rho.\operatorname{map}(\operatorname{Prod.map}(\mathrm{id},
\operatorname{embeddingReal}(\Omega)))` along $`\operatorname{embeddingReal}(\Omega)` to a
disintegration $`\rho.\mathrm{fst} \otimes_m
\operatorname{Kernel.borelMarkovFromReal}(\Omega, \eta) = \rho`
on a nonempty standard Borel space $`\Omega`.

## Main statements

* {forward}`MeasureTheory.Measure.compProd_fst_borelMarkovFromReal`: transporting a real-valued
  disintegrating kernel $`\eta : \operatorname{Kernel}(\beta, \mathbb{R})` to a disintegrating
  kernel $`\operatorname{Kernel.borelMarkovFromReal}(\Omega, \eta)` for a measure
  $`\rho : \operatorname{Measure}(\beta \times \Omega)`.
-/

public section

noncomputable section

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- Measure-level counterpart of {name}`ProbabilityTheory.Kernel.compProd_fst_borelMarkovFromReal`:
if an s-finite kernel {lean}`η : Kernel β ℝ` disintegrates the embedded measure
{lean}`ρ.map (Prod.map id (embeddingReal Ω))` of a measure {lean}`ρ : Measure (β × Ω)` on a nonempty
standard Borel space {lean}`Ω`, then {lean}`Kernel.borelMarkovFromReal Ω η` disintegrates {lean}`ρ`.
-/
theorem compProd_fst_borelMarkovFromReal {β Ω : Type*} [MeasurableSpace β] [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] (ρ : Measure (β × Ω)) (η : Kernel β ℝ)
    [IsSFiniteKernel η]
    (hη : ρ.fst ⊗ₘ η = ρ.map (Prod.map (id : β → β) (embeddingReal Ω))) :
    ρ.fst ⊗ₘ Kernel.borelMarkovFromReal Ω η = ρ := by
  let e : Ω → ℝ := embeddingReal Ω
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Ω
  have hρ_eq : (ρ.fst ⊗ₘ η).map (Prod.map (id : β → β) he.invFun) = ρ := by
    rw [hη, Measure.map_map (measurable_id.prodMap he.measurable_invFun)
      (measurable_id.prodMap he.measurable)]
    have hcomp : Prod.map (id : β → β) he.invFun ∘ Prod.map (id : β → β) e = id := by
      ext ⟨b, ω⟩
      · rfl
      · exact he.leftInverse_invFun ω
    rw [hcomp, Measure.map_id]
  have : SFinite ρ := by
    rw [← hρ_eq]
    infer_instance
  let κ : Kernel Unit (β × Ω) := Kernel.const Unit ρ
  have hfst_map : (ρ.map (Prod.map (id : β → β) e)).fst = ρ.fst :=
    Measure.fst_map_prodMk measurable_fst (he.measurable.comp measurable_snd)
  have hη' : (κ.map (Prod.map (id : β → β) e)).fst ⊗ₖ η.prodMkLeft Unit =
      κ.map (Prod.map (id : β → β) e) := by
    rw [Kernel.map_const _ (measurable_id.prodMap he.measurable), Kernel.fst_const, hfst_map,
      Kernel.const_compProd_prodMkLeft, hη]
  have hdis := Kernel.compProd_fst_borelMarkovFromReal κ (η.prodMkLeft Unit) hη'
  have hprod : Kernel.borelMarkovFromReal Ω (η.prodMkLeft Unit) =
      (Kernel.borelMarkovFromReal Ω η).prodMkLeft Unit := by
    ext p : 1
    rw [Kernel.prodMkLeft_apply, Kernel.borelMarkovFromReal_apply, Kernel.borelMarkovFromReal_apply,
      Kernel.prodMkLeft_apply]
  rw [Kernel.fst_const, hprod, Kernel.const_compProd_prodMkLeft] at hdis
  simpa [κ] using congrArg (fun k ↦ k ()) hdis

end MeasureTheory.Measure
