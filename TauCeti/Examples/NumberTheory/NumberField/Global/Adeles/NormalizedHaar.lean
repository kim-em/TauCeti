/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RatFundamentalDomain
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized Haar measure on the adeles of $`\mathbb{Q}`: the unit box

Check of {name}`TauCeti.GlobalNumberFields.adeleHaar`: for $`K = \mathbb{Q}`, the box
$`[0,1) \times \prod_p \mathbb{Z}_p` in
$`\mathbb{A}_{\mathbb{Q}} = \mathbb{R} \times \mathbb{A}_{\mathbb{Q},f}`, which is
{name}`TauCeti.GlobalNumberFields.ratFundamentalDomain`, has mass $`1`
({forward (full := TauCeti.Examples.RatAdeleHaar.adeleHaar_ratFundamentalDomain)}`adeleHaar_ratFundamentalDomain`).
The box is the product of its real and finite factors
({forward (full := TauCeti.Examples.RatAdeleHaar.ratFundamentalDomain_eq_prod)}`ratFundamentalDomain_eq_prod`).
The real factor $`[0,1)` is the set of infinite adeles whose coordinate at the unique (real)
infinite place lies in $`[0,1)`
({forward (full := TauCeti.Examples.RatAdeleHaar.realUnitInterval)}`realUnitInterval`); it has
{name (full := TauCeti.GlobalNumberFields.infiniteAdeleHaar)}`infiniteAdeleHaar` mass $`1` because
$`\mathbb{Q}` has no complex place, so the factor $`2^r_2` is $`1`
({forward (full := TauCeti.Examples.RatAdeleHaar.infiniteAdeleHaar_realUnitInterval)}`infiniteAdeleHaar_realUnitInterval`),
and the integral adeles have
{name (full := TauCeti.GlobalNumberFields.finiteAdeleHaar)}`finiteAdeleHaar` mass $`1` by
definition.
-/

public section

noncomputable section

open IsDedekindDomain MeasureTheory Measure NumberField TauCeti.GlobalNumberFields
  NumberField.mixedEmbedding

namespace TauCeti.Examples.RatAdeleHaar

/-- The unique infinite place of $`\mathbb{Q}`, as a real place. -/
abbrev realPlace : {w : InfinitePlace ℚ // w.IsReal} :=
  ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩

/-- The infinite adeles of $`\mathbb{Q}` whose real coordinate lies in $`[0, 1)`. -/
def realUnitInterval : Set (InfiniteAdeleRing ℚ) :=
  InfiniteAdeleRing.continuousAddEquivMixedSpace ℚ ⁻¹' {x | x.1 realPlace ∈ Set.Ico 0 1}

open scoped Classical in
/-- *$`[0, 1)` has mass $`1`* for the normalized Haar measure on the infinite adeles of
$`\mathbb{Q}`. -/
theorem infiniteAdeleHaar_realUnitInterval : infiniteAdeleHaar ℚ realUnitInterval = 1 := by
  rw [infiniteAdeleHaar_apply, realUnitInterval,
    Set.image_preimage_eq _ (InfiniteAdeleRing.continuousAddEquivMixedSpace ℚ).surjective]
  have hS : {x : mixedSpace ℚ | x.1 realPlace ∈ Set.Ico 0 1} =
      (Set.univ.pi fun _ ↦ Set.Ico 0 1) ×ˢ Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, and_true]
    exact ⟨fun h w ↦ Subsingleton.elim w realPlace ▸ h, fun h ↦ h realPlace⟩
  rw [IsTotallyReal.nrComplexPlaces_eq_zero ℚ, pow_zero, one_mul, hS, volume_eq_prod, prod_prod,
    volume_pi_pi, volume_pi, Measure.pi_of_empty]
  simp

/-- The standard fundamental domain {name}`ratFundamentalDomain` of $`\mathbb{A}_{\mathbb{Q}}` is
the box $`[0,1) \times \prod_p \mathbb{Z}_p`. -/
theorem ratFundamentalDomain_eq_prod :
    ratFundamentalDomain = realUnitInterval ×ˢ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ := by
  ext ⟨x, y⟩
  refine Iff.trans ?_ Set.mem_prod.symm
  simp [realUnitInterval, AdeleRing.ratRealComponent_apply,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply, FiniteAdeleRing.mem_integralAdeles]

/-- *The Check $`\mu_{\mathbb{A}}([0,1) \times \prod_p \mathbb{Z}_p) = 1`* for $`K = \mathbb{Q}`. -/
theorem adeleHaar_ratFundamentalDomain : adeleHaar ℚ ratFundamentalDomain = 1 := by
  rw [ratFundamentalDomain_eq_prod, adeleHaar_prod, infiniteAdeleHaar_realUnitInterval,
    finiteAdeleHaar_integralAdeles, one_mul]

end TauCeti.Examples.RatAdeleHaar
