/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.FieldTheory.Galois.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois group of a normal subextension as a quotient

Let $`E/F` be a normal extension and $`M` an intermediate field normal over $`F`. Restriction of
automorphisms is a surjection $`\operatorname{Gal}(E/F) \to \operatorname{Gal}(M/F)` whose kernel is
the fixing subgroup of $`M`, so it descends to an isomorphism of groups

$$`\operatorname{Gal}(E/F) \mathbin{/} M.\operatorname{fixingSubgroup} \simeq \operatorname{Gal}(M/F).`

This file proves that the isomorphism is one of *topological* groups, for the quotient topology on
the left and the Krull topology on the right: {forward}`TauCeti.quotientFixingSubgroupEquiv` is an
isomorphism of topological groups for any normal $`E/F` and any intermediate field $`M` normal over
$`F`, with no separability assumed anywhere. So the quotient of $`\operatorname{Gal}(E/F)` cut out
by a normal subextension and the Galois group of that subextension are interchangeable, topology
included: a quotient of $`\operatorname{Gal}(E/F)` is compact, profinite, or finite exactly when
$`\operatorname{Gal}(M/F)` is. Its reading at an algebraic closure, comparing a quotient of
$`\operatorname{absoluteGaloisGroup}(K)` with $`\operatorname{Gal}(M/K)`, is in
{module -checked}`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient`.

Normality of $`M/F` alone makes {name}`IntermediateField.fixingSubgroup` of $`M` a normal subgroup
of $`\operatorname{Gal}(E/F)`, since it is the kernel of restriction
({name}`IntermediateField.fixingSubgroup_normal`, in
{module}`TauCeti.FieldTheory.Galois.Restriction`); Mathlib's
{name}`IsGalois.fixingSubgroup_normal_of_isGalois` asks in addition that $`E/F` and $`M/F` be
separable, which an algebraic closure in positive characteristic need not be. The same separability
is what keeps {name}`InfiniteGalois.normalAutEquivQuotient`, which identifies the quotient of
$`\operatorname{Gal}(E/F)` by a closed normal subgroup with the Galois group of its fixed field,
from covering an algebraic closure; that identification is also one of abstract groups only.

## Main results

* {forward}`TauCeti.quotientFixingSubgroupEquiv`: the isomorphism of topological groups
  $`\operatorname{Gal}(E/F) / \operatorname{fixingSubgroup}(M) \simeq_{t*} \operatorname{Gal}(M/F)`,
  for $`E/F` and $`M/F` normal.
* {forward}`TauCeti.isOpenMap_restrictNormalHom`,
  {forward}`TauCeti.isQuotientMap_restrictNormalHom`: restriction
  $`\operatorname{Gal}(E/F) \to \operatorname{Gal}(M/F)` is an open quotient map.
-/

public section

noncomputable section

namespace TauCeti

variable (F E : Type*) [Field F] [Field E] [Algebra F E] (M : IntermediateField F E) [Normal F M]
  [Normal F E]

-- The multiplicative equivalence is named so that the structure field of
-- `quotientFixingSubgroupEquiv` and the continuity proof below refer to one and the same term
-- rather than to two separately built copies identified by definitional unfolding.
/-- Restriction to a normal intermediate field, descended to the quotient by its fixing subgroup:
the underlying multiplicative equivalence of {forward}`quotientFixingSubgroupEquiv`. -/
private def quotientFixingSubgroupMulEquiv :
    Gal(E/F) ⧸ M.fixingSubgroup ≃* Gal(↥M/F) :=
  QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective E)
    M.restrictNormalHom_ker.symm

private theorem continuous_quotientFixingSubgroupMulEquiv :
    Continuous (quotientFixingSubgroupMulEquiv F E M) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
    (InfiniteGalois.restrictNormalHom_continuous M)

/-- *The Galois group of a normal subextension is a quotient of the Galois group*, as a
topological group: for $`E/F` and $`M/F` normal, restriction induces an isomorphism
{lean}`Gal(E/F) ⧸ M.fixingSubgroup ≃ₜ* Gal(M/F)`. -/
def quotientFixingSubgroupEquiv : Gal(E/F) ⧸ M.fixingSubgroup ≃ₜ* Gal(↥M/F) where
  __ := quotientFixingSubgroupMulEquiv F E M
  __ := Continuous.homeoOfEquivCompactToT2 (f := (quotientFixingSubgroupMulEquiv F E M).toEquiv)
    (continuous_quotientFixingSubgroupMulEquiv F E M)

variable {F E M}

/-- The isomorphism {name}`quotientFixingSubgroupEquiv` sends the class of {lean}`σ` to its
restriction, which is what identifies it with the map Mathlib's API is about; its value at a point
of {lean}`M` is then {name}`AlgEquiv.restrictNormalHom_apply`, namely {lean}`σ` evaluated there. -/
@[simp]
theorem quotientFixingSubgroupEquiv_mk (σ : Gal(E/F)) :
    quotientFixingSubgroupEquiv F E M (σ : Gal(E/F) ⧸ M.fixingSubgroup) =
      AlgEquiv.restrictNormalHom M σ :=
  (rfl)

/-- The inverse of the isomorphism sends the restriction of {lean}`σ` back to the class of
{lean}`σ`; with {name}`AlgEquiv.restrictNormalHom_surjective` this computes it on every element. -/
@[simp]
theorem quotientFixingSubgroupEquiv_symm_restrictNormalHom (σ : Gal(E/F)) :
    (quotientFixingSubgroupEquiv F E M).symm (AlgEquiv.restrictNormalHom M σ) =
      (σ : Gal(E/F) ⧸ M.fixingSubgroup) := by
  rw [← quotientFixingSubgroupEquiv_mk σ, ContinuousMulEquiv.symm_apply_apply]

variable (M)

/-- *Restriction to a normal intermediate field is an open map*
$`\operatorname{Gal}(E/F) \to \operatorname{Gal}(M/F)`: it is the quotient map onto
{lean}`Gal(E/F) ⧸ M.fixingSubgroup` followed by {name}`quotientFixingSubgroupEquiv`. -/
theorem isOpenMap_restrictNormalHom :
    IsOpenMap (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) M) := by
  have h : ⇑(AlgEquiv.restrictNormalHom (F := F) (K₁ := E) M) =
      quotientFixingSubgroupEquiv F E M ∘ ((↑) : Gal(E/F) → Gal(E/F) ⧸ M.fixingSubgroup) :=
    funext fun σ ↦ (quotientFixingSubgroupEquiv_mk σ).symm
  rw [h]
  exact (quotientFixingSubgroupEquiv F E M).toHomeomorph.isOpenMap.comp
    QuotientGroup.isOpenMap_coe

/-- *Restriction to a normal intermediate field is a quotient map*: $`\operatorname{Gal}(M/F)`
carries the quotient topology of $`\operatorname{Gal}(E/F)`. -/
theorem isQuotientMap_restrictNormalHom :
    Topology.IsQuotientMap (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) M) :=
  (isOpenMap_restrictNormalHom M).isQuotientMap (InfiniteGalois.restrictNormalHom_continuous M)
    (AlgEquiv.restrictNormalHom_surjective E)

end TauCeti
