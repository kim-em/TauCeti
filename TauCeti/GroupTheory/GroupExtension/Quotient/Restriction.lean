/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Sylow
public import TauCeti.GroupTheory.Complement.Local
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.GroupTheory.GroupExtension.Quotient.Cohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricting the class of a quotient extension and the cohomological Gaschütz proof

Let $`N` be an abelian normal subgroup of $`G` and $`N \le H`. The quotient $`H / N` is the image of
$`H` in $`G / N`, and {name}`Subgroup.subgroupOf` $`N` $`H` is $`N`. This file proves that these
identifications induce an isomorphism {forward}`Subgroup.subgroupOfGroupCohomologyIso` in every
degree $`n`, and that the class of the quotient extension of $`G` by $`N` in $`H^2(G / N, N)`
restricts, on the image of $`H`, to the class of the quotient extension of $`H` by $`N`.
Consequently $`N` has a local complement in $`H` if and only if that restricted class vanishes
({forward}`Subgroup.exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero`).

Comparing this restriction with corestriction yields the cohomological proofs of Gaschütz's
splitting theorem and of Sylow complement detection:

* If $`N` has a local complement in $`H`, then $`[G : H]` kills the class of the quotient extension
  of $`G` ({forward}`Subgroup.IsLocalComplement.index_nsmul_cohomologyClass_eq_zero`). Since the
  exponent of $`N` also kills that class
  ({name}`TauCeti.FactorSet.exponent_nsmul_cohomologyClass_eq_zero`), coprimality of $`[G : H]` and
  that exponent forces the class to vanish
  ({forward}`Subgroup.IsLocalComplement.cohomologyClass_factorSet_quotientExtension_eq_zero`), and
  then $`N` has a complement in $`G`
  ({forward}`Subgroup.IsLocalComplement.exists_isComplement'_of_coprime_exponent`). Coprimality with
  $`|N|` implies coprimality with the exponent. More generally, restriction to the image of $`H` is
  injective in every degree when $`[G : H]` is prime to the exponent of $`N`
  ({forward}`Subgroup.map_subtype_injective_of_coprime_exponent`). The exponent form covers infinite
  abelian normal subgroups of bounded exponent, which the transfer proof in
  {module -checked}`TauCeti.GroupTheory.Complement.Gaschutz` does not; that proof, in turn, is
  universe-polymorphic and produces an explicit complement.
* If $`N` is a $`p`-subgroup ({name}`IsPGroup` $`p` $`N`, not necessarily finite) and $`P` is a
  Sylow $`p`-subgroup of $`G` of finite index, then the image of $`P` in $`G / N` is a Sylow
  $`p`-subgroup of $`G / N`, so restriction to it is injective in every degree
  ({forward}`IsPGroup.map_sylow_injective`) and the quotient-extension class of $`G` vanishes if and
  only if that of $`P` does
  ({forward}`IsPGroup.cohomologyClass_factorSet_quotientExtension_eq_zero_iff_sylow`).

Combined with {name}`Subgroup.exists_complement_iff_cohomologyClass_eq_zero`, these give
self-contained cohomological proofs of Gaschütz's splitting theorem and of Sylow complement
detection for $`G` in {lean}`Type`, checked in the {name}`Lean.Parser.Command.example` declarations
at the end of the file without importing {module -checked}`TauCeti.GroupTheory.Complement.Gaschutz`
or {module -checked}`TauCeti.GroupTheory.Complement.Sylow`.

## Main definitions

* {forward}`Subgroup.subgroupOfRepIso` and {forward}`Subgroup.subgroupOfRepHom`:
  {name}`Subgroup.subgroupOf` $`N` $`H` $`\simeq N` as an isomorphism and a morphism of
  representations of the image of $`H` in $`G / N`, with {forward}`Subgroup.subgroupOfRepInvHom` the
  inverse coefficient map.
* {forward}`Subgroup.subgroupOfGroupCohomologyIso`: the resulting isomorphism between
  $`H^n(H / \operatorname{subgroupOf}(N, H), \operatorname{subgroupOf}(N, H))` and $`H^n` of
  {name}`Subgroup.map` $`H` under {name}`QuotientGroup.mk'` $`N`, with coefficients $`N`.

## Main results

* {forward}`Subgroup.map_subtype_cohomologyClass_factorSet_quotientExtension`: the restriction
  formula, with
  {forward}`Subgroup.map_subtype_cohomologyClass_factorSet_quotientExtension_eq_zero_iff` and
  {forward}`Subgroup.exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero` its vanishing
  criteria.
* {forward}`Subgroup.IsLocalComplement.index_nsmul_cohomologyClass_eq_zero`: a local complement in
  $`H` forces $`[G : H]` to kill the class of the quotient extension.
* {forward}`Subgroup.map_subtype_injective_of_coprime_exponent`: injectivity of restriction across
  an index prime to the exponent of $`N`.
* {forward}`Subgroup.cohomologyClass_factorSet_quotientExtension_eq_zero_iff_of_coprime_exponent`
  and {forward}`Subgroup.exists_isLocalComplement_iff_cohomologyClass_eq_zero_of_coprime_exponent`:
  detection of the extension class, and the resulting local-complement criterion, across an index
  prime to the exponent of $`N`.
* {forward}`IsPGroup.map_sylow_injective` and
  {forward}`IsPGroup.cohomologyClass_factorSet_quotientExtension_eq_zero_iff_sylow`: injectivity of
  restriction and detection of the extension class on a finite-index Sylow $`p`-subgroup, with
  {forward}`IsPGroup.exists_isLocalComplement_sylow_iff_cohomologyClass_eq_zero` the resulting
  local-complement criterion.
* {forward}`Subgroup.IsLocalComplement.exists_isComplement'_of_coprime_exponent`, with its vanishing
  step {forward}`Subgroup.IsLocalComplement.cohomologyClass_factorSet_quotientExtension_eq_zero`:
  Gaschütz's splitting theorem, proved cohomologically, for $`[G : H]` prime to the exponent of
  $`N`.

## References

* W. Gaschütz, _Zur Erweiterungstheorie der endlichen Gruppen_, J. reine angew. Math. 190
  (1952), 93–107.
* K. S. Brown, _Cohomology of Groups_, Chapter IV, §3 and Chapter III, §9.
* J. S. Milne, _Class Field Theory_, Chapter II, Corollary 1.33.
-/

public section

namespace Subgroup

open groupCohomology CategoryTheory
open scoped IsMulCommutative

section

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal] [IsMulCommutative N] {H : Subgroup G}

attribute [local instance] quotientConjugationAction

/-- Identifying {lean}`N.subgroupOf H` with {lean}`N` intertwines the quotient conjugation actions
of {lean}`H ⧸ N.subgroupOf H` and of its image in $`G / N`. -/
theorem subgroupOfEquivOfLe_smul (hNH : N ≤ H) (y : H ⧸ N.subgroupOf H) (n : N.subgroupOf H) :
    N.subgroupOfEquivOfLe hNH (y • n) =
      (quotientSubgroupOfMulEquivMap N H y : G ⧸ N) • N.subgroupOfEquivOfLe hNH n := by
  induction y using QuotientGroup.induction_on with | H h => ?_
  apply Subtype.ext
  simp [MulAut.conjNormal_apply]

/-- Identifying {lean}`N.subgroupOf H` with {lean}`N` is an isomorphism of representations of the
image of {lean}`H` in $`G / N`. That image acts on {lean}`N.subgroupOf H` through
{name}`Subgroup.quotientSubgroupOfMulEquivMap` and the quotient conjugation action of {lean}`H`, and
on {lean}`N` by restricting the quotient conjugation action of {lean}`G`. -/
noncomputable def subgroupOfRepIso (hNH : N ≤ H) :
    Rep.res (quotientSubgroupOfMulEquivMap N H).symm.toMonoidHom
        (Rep.ofMulDistribMulAction (H ⧸ N.subgroupOf H) (N.subgroupOf H)) ≅
      Rep.res (H.map (QuotientGroup.mk' N)).subtype (Rep.ofMulDistribMulAction (G ⧸ N) N) :=
  Rep.mkIso (Representation.Equiv.mk (N.subgroupOfEquivOfLe hNH).toAdditive.toIntLinearEquiv
    fun q ↦ by
      ext x
      have h := subgroupOfEquivOfLe_smul hNH ((quotientSubgroupOfMulEquivMap N H).symm q) x.toMul
      rw [MulEquiv.apply_symm_apply] at h
      exact congrArg Additive.ofMul h)

/-- Identifying {lean}`N.subgroupOf H` with {lean}`N` is a morphism of representations of the image
of {lean}`H` in $`G / N`. -/
noncomputable def subgroupOfRepHom (hNH : N ≤ H) :
    Rep.res (quotientSubgroupOfMulEquivMap N H).symm.toMonoidHom
        (Rep.ofMulDistribMulAction (H ⧸ N.subgroupOf H) (N.subgroupOf H)) ⟶
      Rep.res (H.map (QuotientGroup.mk' N)).subtype (Rep.ofMulDistribMulAction (G ⧸ N) N) :=
  (subgroupOfRepIso hNH).hom

@[simp]
theorem subgroupOfRepIso_hom (hNH : N ≤ H) :
    (subgroupOfRepIso hNH).hom = subgroupOfRepHom hNH :=
  (rfl)

@[simp]
theorem subgroupOfRepHom_hom_apply (hNH : N ≤ H) (x : Additive (N.subgroupOf H)) :
    (subgroupOfRepHom hNH).hom x = Additive.ofMul (N.subgroupOfEquivOfLe hNH x.toMul) :=
  (rfl)

end

variable {G : Type} [Group G] {N : Subgroup G} [N.Normal] [IsMulCommutative N] {H : Subgroup G}

attribute [local instance] quotientConjugationAction

/-- For $`N \le H`, the group isomorphism {lean}`quotientSubgroupOfMulEquivMap N H` and the
coefficient isomorphism {lean}`N.subgroupOfEquivOfLe hNH` identify the cohomology of
{lean}`H ⧸ N.subgroupOf H` on {lean}`N.subgroupOf H` with the cohomology of the image of {lean}`H`
in $`G / N` on {lean}`N`, in every degree {lean}`n`. -/
noncomputable def subgroupOfGroupCohomologyIso (hNH : N ≤ H) (n : ℕ) :
    groupCohomology (Rep.ofMulDistribMulAction (H ⧸ N.subgroupOf H) (N.subgroupOf H)) n ≅
      groupCohomology (Rep.res (H.map (QuotientGroup.mk' N)).subtype
        (Rep.ofMulDistribMulAction (G ⧸ N) N)) n :=
  groupCohomology.mapIso (quotientSubgroupOfMulEquivMap N H)
    (N.subgroupOfEquivOfLe hNH).toAdditive.toIntLinearEquiv
    (fun y => LinearMap.ext fun (x : Additive (N.subgroupOf H)) =>
      congrArg Additive.ofMul (subgroupOfEquivOfLe_smul hNH y x.toMul))
    n

/-- The forward direction of {name}`Subgroup.subgroupOfGroupCohomologyIso` is the map on cohomology
induced by {lean}`(quotientSubgroupOfMulEquivMap N H).symm` and {name}`Subgroup.subgroupOfRepHom`.
-/
@[simp]
theorem subgroupOfGroupCohomologyIso_hom (hNH : N ≤ H) (n : ℕ) :
    (subgroupOfGroupCohomologyIso hNH n).hom =
      groupCohomology.map (quotientSubgroupOfMulEquivMap N H).symm.toMonoidHom
        (subgroupOfRepHom hNH) n :=
  groupCohomology.map_congr rfl (LinearMap.ext fun _ => rfl) n

@[simp]
theorem subgroupOfRepIso_inv_hom_apply (hNH : N ≤ H) (x : Additive N) :
    (subgroupOfRepIso hNH).inv.hom x =
      Additive.ofMul ((N.subgroupOfEquivOfLe hNH).symm x.toMul) :=
  (rfl)

/-- Identifying {lean}`N` with {lean}`N.subgroupOf H` is a morphism of
{lean}`H ⧸ N.subgroupOf H`-representations, representing the coefficient map of the inverse of
{name}`Subgroup.subgroupOfGroupCohomologyIso` (in every degree). -/
noncomputable def subgroupOfRepInvHom (hNH : N ≤ H) :
    Rep.res (quotientSubgroupOfMulEquivMap N H).toMonoidHom
        (Rep.res (H.map (QuotientGroup.mk' N)).subtype (Rep.ofMulDistribMulAction (G ⧸ N) N)) ⟶
      Rep.ofMulDistribMulAction (H ⧸ N.subgroupOf H) (N.subgroupOf H) :=
  Rep.ofHom (σ := (Rep.ofMulDistribMulAction (H ⧸ N.subgroupOf H) (N.subgroupOf H)).ρ)
    ⟨(subgroupOfRepIso hNH).inv.hom.toLinearMap, fun y ↦ by
      simpa [MulEquiv.symm_apply_apply] using
        (subgroupOfRepIso hNH).inv.hom.isIntertwining' (quotientSubgroupOfMulEquivMap N H y)⟩

@[simp]
theorem subgroupOfRepInvHom_hom_apply (hNH : N ≤ H) (x : Additive N) :
    (subgroupOfRepInvHom hNH).hom x =
      Additive.ofMul ((N.subgroupOfEquivOfLe hNH).symm x.toMul) :=
  (rfl)

@[simp]
theorem subgroupOfGroupCohomologyIso_inv (hNH : N ≤ H) (n : ℕ) :
    (subgroupOfGroupCohomologyIso hNH n).inv =
      groupCohomology.map (quotientSubgroupOfMulEquivMap N H).toMonoidHom
        (subgroupOfRepInvHom hNH) n :=
  groupCohomology.map_congr rfl (by ext; rfl) n

/-- A section of the quotient extension of {lean}`G`, read on the image of {lean}`H`, is a section
of the quotient extension of {lean}`H`. -/
private noncomputable def restrictSection (hNH : N ≤ H) (σ : N.quotientExtension.Section) :
    (N.subgroupOf H).quotientExtension.Section where
  toFun y := ⟨σ (quotientSubgroupOfMulEquivMap N H y), by
    have h := σ.rightHom_section (quotientSubgroupOfMulEquivMap N H y : G ⧸ N)
    rw [quotientExtension_rightHom] at h
    have hmem : σ (quotientSubgroupOfMulEquivMap N H y) ∈
        (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) := by
      rw [mem_comap, h]
      exact (quotientSubgroupOfMulEquivMap N H y).property
    rwa [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNH] at hmem⟩
  rightInverse_rightHom y := by
    simp only [quotientExtension_rightHom]
    apply (quotientSubgroupOfMulEquivMap N H).injective
    apply Subtype.ext
    rw [QuotientGroup.mk'_apply, coe_quotientSubgroupOfMulEquivMap_mk]
    simp

omit [IsMulCommutative N] in
private theorem coe_restrictSection (hNH : N ≤ H) (σ : N.quotientExtension.Section)
    (y : H ⧸ N.subgroupOf H) :
    (restrictSection hNH σ y : G) = σ (quotientSubgroupOfMulEquivMap N H y) :=
  (rfl)

/-- The factor set of the restricted section is the factor set of the original section, read on
the image of {lean}`H`. -/
private theorem coe_factorSet_restrictSection (hNH : N ≤ H) (σ : N.quotientExtension.Section)
    (hσ : σ 1 = 1) (hσ' : restrictSection hNH σ 1 = 1) (y₁ y₂ : H ⧸ N.subgroupOf H) :
    ((TauCeti.GroupExtension.factorSet (restrictSection hNH σ) hσ'
        (N.subgroupOf H).quotientExtension_inducesAction (y₁, y₂) : H) : G) =
      TauCeti.GroupExtension.factorSet σ hσ N.quotientExtension_inducesAction
        (quotientSubgroupOfMulEquivMap N H y₁, quotientSubgroupOfMulEquivMap N H y₂) := by
  have h₁ := congrArg Subtype.val (TauCeti.GroupExtension.inl_factorSet (restrictSection hNH σ)
    hσ' (N.subgroupOf H).quotientExtension_inducesAction y₁ y₂)
  have h₂ := TauCeti.GroupExtension.inl_factorSet σ hσ N.quotientExtension_inducesAction
    (quotientSubgroupOfMulEquivMap N H y₁ : G ⧸ N) (quotientSubgroupOfMulEquivMap N H y₂)
  simp only [quotientExtension_inl, subtype_apply] at h₁ h₂
  rw [h₁, h₂]
  simp [coe_restrictSection]

/-- *The restriction formula for the class of the quotient extension.* Restricted to the image of
$`H \ge N` in $`G / N`, the class of the quotient extension of {lean}`G` by {lean}`N` is the class
of the quotient extension of {lean}`H` by {lean}`N.subgroupOf H`, transported along
{name}`Subgroup.quotientSubgroupOfMulEquivMap` and {name}`Subgroup.subgroupOfRepHom`. Both classes
are presented by the factor sets of arbitrary normalized sections. -/
theorem map_subtype_cohomologyClass_factorSet_quotientExtension (hNH : N ≤ H)
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1)
    (τ : (N.subgroupOf H).quotientExtension.Section) (hτ : τ 1 = 1) :
    groupCohomology.map (H.map (QuotientGroup.mk' N)).subtype (𝟙 _) 2
        (TauCeti.GroupExtension.factorSet σ hσ N.quotientExtension_inducesAction).cohomologyClass =
      groupCohomology.map (quotientSubgroupOfMulEquivMap N H).symm.toMonoidHom
          (subgroupOfRepHom hNH) 2
        (TauCeti.GroupExtension.factorSet τ hτ
          (N.subgroupOf H).quotientExtension_inducesAction).cohomologyClass := by
  have hτ' : restrictSection hNH σ 1 = 1 := by
    apply Subtype.ext
    rw [coe_restrictSection, map_one, OneMemClass.coe_one, hσ, OneMemClass.coe_one]
  rw [TauCeti.GroupExtension.cohomologyClass_factorSet_eq τ (restrictSection hNH σ) hτ hτ',
    TauCeti.FactorSet.cohomologyClass_def, TauCeti.FactorSet.cohomologyClass_def,
    H2π_comp_map_apply, H2π_comp_map_apply]
  congr 1
  ext q₁ q₂
  have key : TauCeti.GroupExtension.factorSet σ hσ N.quotientExtension_inducesAction (q₁, q₂) =
      N.subgroupOfEquivOfLe hNH (TauCeti.GroupExtension.factorSet (restrictSection hNH σ) hτ'
        (N.subgroupOf H).quotientExtension_inducesAction
          ((quotientSubgroupOfMulEquivMap N H).symm q₁,
            (quotientSubgroupOfMulEquivMap N H).symm q₂)) := by
    apply Subtype.ext
    rw [subgroupOfEquivOfLe_apply_coe, coe_factorSet_restrictSection, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, TauCeti.groupCohomology.mapCocycles₂_apply]
  simp only [TauCeti.FactorSet.coe_toCocycles₂]
  rw [subgroupOfRepHom_hom_apply, Rep.hom_id]
  -- The identity morphism acts as the identity and `Additive.toMul ∘ Additive.ofMul = id`.
  exact congrArg Additive.ofMul key

/-- Restricted to the image of $`H \ge N` in $`G / N`, the class of the quotient extension of
{lean}`G` by {lean}`N` vanishes if and only if the class of the quotient extension of {lean}`H` by
{lean}`N.subgroupOf H` vanishes. -/
theorem map_subtype_cohomologyClass_factorSet_quotientExtension_eq_zero_iff (hNH : N ≤ H)
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1)
    (τ : (N.subgroupOf H).quotientExtension.Section) (hτ : τ 1 = 1) :
    groupCohomology.map (H.map (QuotientGroup.mk' N)).subtype (𝟙 _) 2
        (TauCeti.GroupExtension.factorSet σ hσ
          N.quotientExtension_inducesAction).cohomologyClass = 0 ↔
      (TauCeti.GroupExtension.factorSet τ hτ
        (N.subgroupOf H).quotientExtension_inducesAction).cohomologyClass = 0 := by
  rw [map_subtype_cohomologyClass_factorSet_quotientExtension hNH σ hσ τ hτ,
    ← subgroupOfGroupCohomologyIso_hom hNH 2]
  exact map_eq_zero_iff _ (subgroupOfGroupCohomologyIso hNH 2).toLinearEquiv.injective

/-- For $`N \le H`, the abelian normal subgroup {lean}`N` has a local complement in {lean}`H` if and
only if the restriction of the quotient-extension class of {lean}`G` to the image of {lean}`H` in
$`G / N` vanishes. -/
theorem exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero (hNH : N ≤ H)
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1) :
    (∃ K : Subgroup G, N.IsLocalComplement K H) ↔
      groupCohomology.map (H.map (QuotientGroup.mk' N)).subtype (𝟙 _) 2
        (TauCeti.GroupExtension.factorSet σ hσ
          N.quotientExtension_inducesAction).cohomologyClass = 0 := by
  let τ := TauCeti.GroupExtension.normalizeSection
    (N.subgroupOf H).quotientExtension.surjInvRightHom
  have hτ : τ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  exact (exists_isLocalComplement_iff_exists_isComplement'_subgroupOf hNH).trans <|
    ((N.subgroupOf H).exists_complement_iff_cohomologyClass_eq_zero τ hτ).trans
      (map_subtype_cohomologyClass_factorSet_quotientExtension_eq_zero_iff hNH σ hσ τ hτ).symm

/-- *A local complement in {lean}`H` forces the index of {lean}`H` to kill the class of the quotient
extension.* If {lean}`N` has a local complement in {lean}`H`, then $`[G : H]` kills the class in
$`H^2(G / N, N)` of the quotient extension of {lean}`G` by {lean}`N`: the restriction of the class
to the image of {lean}`H` is the class of the split quotient extension of {lean}`H`, and restriction
followed by corestriction is multiplication by the index. When {lean}`H` has infinite index,
{lean}`H.index = 0` and the statement is trivial. Neither {lean}`G` nor {lean}`N` need be finite. -/
theorem IsLocalComplement.index_nsmul_cohomologyClass_eq_zero {K : Subgroup G}
    (hK : N.IsLocalComplement K H) (σ : N.quotientExtension.Section) (hσ : σ 1 = 1) :
    H.index •
      (TauCeti.GroupExtension.factorSet σ hσ N.quotientExtension_inducesAction).cohomologyClass =
        0 := by
  have hindex : (H.map (QuotientGroup.mk' N)).index = H.index :=
    H.index_map_eq (QuotientGroup.mk'_surjective N) ((QuotientGroup.ker_mk' N).trans_le hK.left_le)
  rw [← hindex]
  exact TauCeti.groupCohomology.index_nsmul_eq_zero_of_map_eq_zero _ <|
    (exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero hK.left_le σ hσ).1 ⟨K, hK⟩

/-- When $`[G : H]` is prime to the exponent of {lean}`N`, restriction from $`H^n(G / N, N)` to
$`H^n` of {lean}`H.map (QuotientGroup.mk' N)` with coefficients $`N` is injective in every degree
{lean}`n`. Coprimality of $`[G : H]` with $`|N|` implies the hypothesis, by
{name}`Group.exponent_dvd_nat_card`. -/
theorem map_subtype_injective_of_coprime_exponent
    (hcop : Nat.Coprime H.index (Monoid.exponent N)) (n : ℕ) :
    Function.Injective (groupCohomology.map (H.map (QuotientGroup.mk' N)).subtype
      (𝟙 (Rep.res (H.map (QuotientGroup.mk' N)).subtype
        (Rep.ofMulDistribMulAction (G ⧸ N) N))) n) :=
  TauCeti.groupCohomology.map_subtype_injective_of_coprime _
    (A := Rep.ofMulDistribMulAction (G ⧸ N) N)
    -- `nsmul` on the carrier of `Rep.ofMulDistribMulAction` is `Additive.ofMul` of `pow` on `N`
    -- by definition, so `exponent N • a = 0` is `Additive.ofMul` of `pow_exponent_eq_one`.
    (fun a ↦ congrArg Additive.ofMul (Monoid.pow_exponent_eq_one (G := N) a.toMul))
    (hcop.of_dvd_left (H.index_map_dvd (QuotientGroup.mk'_surjective N))) n

/-- *Cohomological Gaschütz vanishing.* If an abelian normal subgroup {lean}`N` has a local
complement in a subgroup {lean}`H` whose index $`[G : H]` is prime to the exponent of {lean}`N`,
then the class in $`H^2(G / N, N)` of the quotient extension of {lean}`G` by {lean}`N` vanishes,
since both the index and the exponent kill it. Neither {lean}`G` nor {lean}`N` need be finite; when
the exponent of {lean}`N` is unbounded, the coprimality forces $`H = \top`. Coprimality of
$`[G : H]` with $`|N|` implies the hypothesis, by {name}`Group.exponent_dvd_nat_card`. -/
theorem IsLocalComplement.cohomologyClass_factorSet_quotientExtension_eq_zero {K : Subgroup G}
    (hK : N.IsLocalComplement K H) (hcop : Nat.Coprime H.index (Monoid.exponent N))
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1) :
    (TauCeti.GroupExtension.factorSet σ hσ
      N.quotientExtension_inducesAction).cohomologyClass = 0 :=
  (nsmul_eq_zero_iff_of_coprime hcop).1
    ⟨hK.index_nsmul_cohomologyClass_eq_zero σ hσ,
      TauCeti.FactorSet.exponent_nsmul_cohomologyClass_eq_zero _⟩

/-- When $`[G : H]` is prime to the exponent of the normal subgroup {lean}`N`, then $`N \le H`:
$`[N : N \sqcap H]` divides $`[G : H]`, and the exponent of $`N / (N \sqcap H)` divides both its
order and the exponent of {lean}`N`, so it is $`1`. -/
private theorem le_of_coprime_index_exponent (hcop : Nat.Coprime H.index (Monoid.exponent N)) :
    N ≤ H := by
  have hdvd : H.relIndex N ∣ H.index :=
    relIndex_sup_of_le_normalizer (le_normalizer_of_normal (H := N)) ▸
      relIndex_dvd_index_of_le le_sup_left
  have hsub : Subsingleton (N ⧸ H.subgroupOf N) := Monoid.exp_eq_one_iff.1 <|
    Nat.Coprime.eq_one_of_dvd ((hcop.coprime_dvd_left hdvd).coprime_dvd_right
      (Group.exponent_quotient_dvd (H.subgroupOf N))).symm
        (by rw [relIndex, index_eq_card]; exact Group.exponent_dvd_nat_card)
  exact subgroupOf_eq_top.1 (QuotientGroup.subgroup_eq_top_of_subsingleton _ hsub)

/-- When $`[G : H]` is prime to the exponent of {lean}`N`, the class of the quotient extension of
{lean}`G` by {lean}`N` vanishes if and only if the class of the quotient extension of {lean}`H` by
{lean}`N.subgroupOf H` vanishes. That $`N \le H` follows automatically: $`[N : N \sqcap H]` divides
$`[G : H]`, and the exponent of $`N / (N \sqcap H)` divides both its order and the exponent of
{lean}`N`, so it is $`1`. Coprimality of $`[G : H]` with $`|N|` implies the hypothesis, by
{name}`Group.exponent_dvd_nat_card`. -/
theorem cohomologyClass_factorSet_quotientExtension_eq_zero_iff_of_coprime_exponent
    (hcop : Nat.Coprime H.index (Monoid.exponent N))
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1)
    (τ : (N.subgroupOf H).quotientExtension.Section) (hτ : τ 1 = 1) :
    (TauCeti.GroupExtension.factorSet σ hσ
        N.quotientExtension_inducesAction).cohomologyClass = 0 ↔
      (TauCeti.GroupExtension.factorSet τ hτ
        (N.subgroupOf H).quotientExtension_inducesAction).cohomologyClass = 0 :=
  (map_eq_zero_iff _ (map_subtype_injective_of_coprime_exponent hcop 2)).symm.trans
    (map_subtype_cohomologyClass_factorSet_quotientExtension_eq_zero_iff
      (le_of_coprime_index_exponent hcop) σ hσ τ hτ)

/-- *Cohomological Gaschütz criterion for local complements.* When $`[G : H]` is coprime to the
exponent of {lean}`N` (which forces $`N \le H` since {lean}`N` is normal), {lean}`N` has a local
complement in {lean}`H` if and only if the quotient extension class of {lean}`G` by {lean}`N`
vanishes. Coprimality of $`[G : H]` with $`|N|` implies the hypothesis, by
{name}`Group.exponent_dvd_nat_card`. Combined with
{name}`Subgroup.exists_complement_iff_cohomologyClass_eq_zero`, this recovers Gaschütz's splitting
theorem on {lean}`G : Type` without crossed transfer. -/
theorem exists_isLocalComplement_iff_cohomologyClass_eq_zero_of_coprime_exponent
    (hcop : Nat.Coprime H.index (Monoid.exponent N))
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1) :
    (∃ K : Subgroup G, N.IsLocalComplement K H) ↔
      (TauCeti.GroupExtension.factorSet σ hσ N.quotientExtension_inducesAction).cohomologyClass =
        0 :=
  (exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero
      (le_of_coprime_index_exponent hcop) σ hσ).trans
    (map_eq_zero_iff _ (map_subtype_injective_of_coprime_exponent hcop 2))

/-- *Gaschütz's splitting theorem for abelian normal subgroups of bounded exponent.* If {lean}`N`
has a local complement in {lean}`H` and $`[G : H]` is prime to the exponent of {lean}`N`, then
{lean}`N` has a complement in {lean}`G`.

For finite {lean}`N` the exponent and the order have the same prime divisors, so this is
{name (scope := "TauCeti.GroupTheory.Complement.Gaschutz")}`Subgroup.IsLocalComplement.exists_isComplement'_of_coprime_index`;
the present form also applies to infinite {lean}`N` of bounded exponent, such as an infinite
elementary abelian $`p`-group. -/
theorem IsLocalComplement.exists_isComplement'_of_coprime_exponent {K : Subgroup G}
    (hK : N.IsLocalComplement K H) (hcop : Nat.Coprime H.index (Monoid.exponent N)) :
    ∃ D : Subgroup G, N.IsComplement' D :=
  (N.exists_complement_iff_cohomologyClass_eq_zero _
      (TauCeti.GroupExtension.normalizeSection_one N.quotientExtension.surjInvRightHom)).2
    (hK.cohomologyClass_factorSet_quotientExtension_eq_zero hcop _ _)

end Subgroup

namespace IsPGroup

open groupCohomology CategoryTheory
open scoped IsMulCommutative

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal]
  [IsMulCommutative N]

attribute [local instance] Subgroup.quotientConjugationAction

/-- For an abelian normal {lean}`p`-subgroup {lean}`N` of {lean}`G` (not necessarily finite) and a
Sylow {lean}`p`-subgroup {lean}`P` of finite index, restriction from $`H^n(G / N, N)` to $`H^n` of
{lean}`P.map (QuotientGroup.mk' N)` with coefficients $`N` is injective in every degree {lean}`n`.
-/
theorem map_sylow_injective (hN : IsPGroup p N) (P : Sylow p G) [P.FiniteIndex]
    (n : ℕ) :
    Function.Injective (groupCohomology.map ((P : Subgroup G).map (QuotientGroup.mk' N)).subtype
      (𝟙 (Rep.res ((P : Subgroup G).map (QuotientGroup.mk' N)).subtype
        (Rep.ofMulDistribMulAction (G ⧸ N) N))) n) := by
  let Pbar : Sylow p (G ⧸ N) := (P.isPGroup.map (QuotientGroup.mk' N)).toSylow
    (P.not_dvd_index <| ·.trans <| P.index_map_dvd (QuotientGroup.mk'_surjective N))
  have : Pbar.FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective (P : Subgroup G) (QuotientGroup.mk'_surjective N)
  exact TauCeti.groupCohomology.map_sylow_injective_of_isAddPGroup
    (Rep.ofMulDistribMulAction (G ⧸ N) N) n p Pbar
    fun a ↦ let ⟨j, hj⟩ := hN a.toMul; ⟨j, congrArg Additive.ofMul hj⟩

/-- *Cohomological Sylow detection of the extension class.* For an abelian normal {lean}`p`-subgroup
{lean}`N` of {lean}`G` (not necessarily finite) and a Sylow {lean}`p`-subgroup {lean}`P` of finite
index, the class of the quotient extension of {lean}`G` by {lean}`N` vanishes if and only if the
class of the quotient extension of {lean}`P` by {lean}`N.subgroupOf P` vanishes. -/
theorem cohomologyClass_factorSet_quotientExtension_eq_zero_iff_sylow
    (hN : IsPGroup p N) (P : Sylow p G) [P.FiniteIndex]
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1)
    (τ : (N.subgroupOf P).quotientExtension.Section) (hτ : τ 1 = 1) :
    (TauCeti.GroupExtension.factorSet σ hσ
        N.quotientExtension_inducesAction).cohomologyClass = 0 ↔
      (TauCeti.GroupExtension.factorSet τ hτ
        (N.subgroupOf P).quotientExtension_inducesAction).cohomologyClass = 0 :=
  (map_eq_zero_iff _ (hN.map_sylow_injective P 2)).symm.trans
    (Subgroup.map_subtype_cohomologyClass_factorSet_quotientExtension_eq_zero_iff
      (hN.le_sylow_of_normal P) σ hσ τ hτ)

/-- *Cohomological Sylow detection for local complements.* For an abelian normal {lean}`p`-subgroup
{lean}`N` of {lean}`G` (not necessarily finite) and a finite-index Sylow {lean}`p`-subgroup
{lean}`P` of {lean}`G`, {lean}`N` has a local complement in {lean}`P` if and only if the quotient
extension class of {lean}`G` by {lean}`N` vanishes. Combined with
{name}`Subgroup.exists_complement_iff_cohomologyClass_eq_zero`, this recovers Sylow detection of
complements on {lean}`G : Type` without assuming {lean}`[Finite G]` or {lean}`[Finite N]`. -/
theorem exists_isLocalComplement_sylow_iff_cohomologyClass_eq_zero
    (hN : IsPGroup p N) (P : Sylow p G) [P.FiniteIndex]
    (σ : N.quotientExtension.Section) (hσ : σ 1 = 1) :
    (∃ K : Subgroup G, N.IsLocalComplement K P) ↔
      (TauCeti.GroupExtension.factorSet σ hσ N.quotientExtension_inducesAction).cohomologyClass =
        0 :=
  (Subgroup.exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero
      (hN.le_sylow_of_normal P) σ hσ).trans
    (map_eq_zero_iff _ (hN.map_sylow_injective P 2))

end IsPGroup

section CohomologicalSplittingExamples

open scoped IsMulCommutative

/-- Self-contained cohomological proof of Gaschütz's splitting theorem for `G : Type` and `[G : H]`
prime to `|N|`, as a special case of
`Subgroup.IsLocalComplement.exists_isComplement'_of_coprime_exponent`, without crossed
transfers. -/
example {G : Type} [Group G] {N K H : Subgroup G} [N.Normal] [IsMulCommutative N]
    (hK : N.IsLocalComplement K H) (hcop : Nat.Coprime H.index (Nat.card N)) :
    ∃ D : Subgroup G, N.IsComplement' D :=
  hK.exists_isComplement'_of_coprime_exponent (hcop.coprime_dvd_right Group.exponent_dvd_nat_card)

/-- Self-contained cohomological proof of Sylow complement detection for `G : Type` (valid even for
infinite abelian normal `p`-subgroups `N`), combining `IsPGroup.map_sylow_injective`,
`Subgroup.exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero`, and
`Subgroup.exists_complement_iff_cohomologyClass_eq_zero`. -/
example {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {N : Subgroup G} [N.Normal]
    [IsMulCommutative N] (hN : IsPGroup p N) (P : Sylow p G) [P.FiniteIndex] :
    (∃ D : Subgroup G, N.IsComplement' D) ↔ ∃ K : Subgroup G, N.IsLocalComplement K P := by
  let _ := N.quotientConjugationAction
  let σ := TauCeti.GroupExtension.normalizeSection N.quotientExtension.surjInvRightHom
  have hσ : σ 1 = 1 := TauCeti.GroupExtension.normalizeSection_one _
  exact (N.exists_complement_iff_cohomologyClass_eq_zero σ hσ).trans <|
    (map_eq_zero_iff _ (hN.map_sylow_injective P 2)).symm.trans
      (Subgroup.exists_isLocalComplement_iff_map_subtype_cohomologyClass_eq_zero
        (hN.le_sylow_of_normal P) σ hσ).symm

end CohomologicalSplittingExamples
