/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# A fundamental domain for the rational vectors

Let $`V = (J, x)` be a hermitian space over a CM field $`E` with an adelic frame. Its rational
vectors $`\Lambda_V = x^{-1} E^{\iota}` have a measurable fundamental domain in
$`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` for translation, for every
measure: the adelic vectors whose frame coordinates $`x u` lie in $`(F \times \hat{O})^{\iota}`,
where {forward_lean}`F × Ô` is the fundamental domain of $`E` in its adeles
({name}`TauCeti.GlobalNumberFields.adeleFundamentalDomain`). Integrals over $`\mathbb{A}^{\iota}`
against a Haar measure then unfold into means over the compact quotient
$`\mathbb{A}^{\iota} / \Lambda_V`, the covolume of $`\Lambda_V` appearing as a factor.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.exists_isAddFundamentalDomain_range_rationalVectors`:
  $`\Lambda_V` has a measurable fundamental domain for translation by right addition, for every
  measure on $`\mathbb{A}^{\iota}`.
-/

public section

open MeasureTheory NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti

namespace FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- *The rational vectors have a fundamental domain*: for every measure on $`\mathbb{A}^{\iota}`
there is a measurable fundamental domain in $`\mathbb{A}^{\iota}` for translation by the rational
vectors $`\Lambda_V = x^{-1} E^{\iota}`, acting by right addition. -/
theorem exists_isAddFundamentalDomain_range_rationalVectors
    (ν : Measure ((ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E]))) :
    ∃ 𝓕, MeasurableSet 𝓕 ∧ IsAddFundamentalDomain V.rationalVectors.range.op 𝓕 ν := by
  have h_meas : MeasurableSet
      (V.frameCoords ⁻¹' Set.univ.pi fun _ ↦ adeleFundamentalDomain E) :=
    V.frameCoords.continuous.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_adeleFundamentalDomain E)
  refine ⟨_, h_meas, isAddFundamentalDomain_op_iff.2
    (.of_existsUnique_sub V.rationalVectors (fun _ ↦ AddMonoidHom.mem_range)
      h_meas.nullMeasurableSet fun u ↦ ?_)⟩
  -- In frame coordinates, `u - x⁻¹ γ` is `x u - γ`.
  simpa only [Set.mem_preimage, map_sub, frameCoords_rationalVectors, Pi.sub_def,
    Function.comp_apply] using
    existsUnique_sub_algebraMap_mem_pi_adeleFundamentalDomain E (V.frameCoords u)

end FramedHermitianSpace

end TauCeti
