/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of the tangent Lie algebra of a product of groups

The tangent Lie algebra of a product $`G \times K` at the identity is the product of those of $`G`
and $`K` ({name}`TauCeti.Manifold.tangentSpaceProdEquiv` at $`1`), with the differentials of the
projections $`pr_G`, $`pr_K` and inclusions of $`G \times K` as the linear projections and
inclusions ({name}`MonoidHom.groupLieAlgebraMap_fst` and its companions). Dually, a pair of
covectors $`\nu \in \mathfrak{g}^*`, $`\nu' \in \mathfrak{k}^*` gives the covector
$`\nu \circ d(pr_G) + \nu' \circ d(pr_K)` on the Lie algebra of $`G \times K`, and this is a linear
equivalence $`\mathfrak{g}^* \times \mathfrak{k}^* \simeq \operatorname{Lie}(G \times K)^*` whose
inverse restricts a covector along the inclusions of the two factors.

## Main definitions

* {forward}`TauCeti.Lie.groupLieAlgebraDualProdDualEquivDual`: the linear equivalence
  $`\mathfrak{g}^* \times \mathfrak{k}^* \simeq \operatorname{Lie}(G \times K)^*`.
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace HK]
  {J : ModelWithCorners 𝕜 F HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K]

variable (𝕜 I G J K) in
/-- The dual of the tangent Lie algebra of a product of Lie groups is the product of the duals: the
pair $`(\nu, \nu') \in \mathfrak{g}^* \times \mathfrak{k}^*` corresponds to the covector
$`\nu \circ d(pr_G) + \nu' \circ d(pr_K)` on the Lie algebra of $`G \times K`. This is Mathlib's
{name}`Module.dualProdDualEquivDual` transported along the identification
{name}`TauCeti.Manifold.tangentSpaceProdEquiv` of the tangent space of $`G \times K` at the identity
with the product of the tangent spaces of {lean}`G` and {lean}`K`. -/
def groupLieAlgebraDualProdDualEquivDual :
    (Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) ≃ₗ[𝕜]
      Module.Dual 𝕜 (GroupLieAlgebra (I.prod J) (G × K)) :=
  (Module.dualProdDualEquivDual 𝕜 _ _).trans
    (Manifold.tangentSpaceProdEquiv (I := I) (J := J) (1 : G × K)).toLinearEquiv.dualMap

/-- The covector of $`G \times K` defined by $`(\nu, \nu')` evaluates as
$`\nu \circ d(pr_G) + \nu' \circ d(pr_K)`. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_apply
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K))
    (ξ : GroupLieAlgebra (I.prod J) (G × K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ξ =
      ν.1 ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ) +
        ν.2 ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ) := by
  -- `TangentSpace` is not reducible to a product type, so `simp` cannot apply the product
  -- lemmas here; after unfolding, both sides are `ν.1 ξ.1 + ν.2 ξ.2` by definition.
  rw [groupLieAlgebraDualProdDualEquivDual, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, Manifold.tangentSpaceProdEquiv_apply,
    MonoidHom.groupLieAlgebraMap_fst, MonoidHom.groupLieAlgebraMap_snd]
  rfl

/-- The covector of $`G \times K` defined by $`(\nu, \nu')` restricts to {lean}`ν` along the
inclusion of {lean}`G`. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ∘ₗ
        ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap =
      ν.1 := by
  ext ξ
  simp

/-- The covector of $`G \times K` defined by $`(\nu, \nu')` restricts to $`\nu'` along the inclusion
of {lean}`K`. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inr
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ∘ₗ
        ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap =
      ν.2 := by
  ext ξ
  simp

/-- *Annihilators of a sum of factor subspaces.* For subspaces $`S \subseteq \mathfrak{g}` and
$`S' \subseteq \mathfrak{k}`, the covector of $`G \times K` defined by $`(\nu, \nu')` annihilates
the sum of the images of {lean}`S` and {lean}`S'` under the inclusions of the two factors exactly
when {lean}`ν` annihilates {lean}`S` and $`\nu'` annihilates {lean}`S'`. -/
theorem groupLieAlgebraDualProdDualEquivDual_mem_dualAnnihilator_sup_map_iff
    {S : Submodule 𝕜 (GroupLieAlgebra I G)} {S' : Submodule 𝕜 (GroupLieAlgebra J K)}
    (ν : Module.Dual 𝕜 (GroupLieAlgebra I G) × Module.Dual 𝕜 (GroupLieAlgebra J K)) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K ν ∈
        (S.map ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap ⊔
          S'.map ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap
            ).dualAnnihilator ↔
      ν.1 ∈ S.dualAnnihilator ∧ ν.2 ∈ S'.dualAnnihilator := by
  have h₁ := LinearMap.congr_fun
    (groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl (I := I) (J := J) ν)
  have h₂ := LinearMap.congr_fun
    (groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inr (I := I) (J := J) ν)
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h₁ h₂
  simp only [Submodule.dualAnnihilator_sup_eq, Submodule.mem_inf, Submodule.mem_dualAnnihilator,
    Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ContinuousLinearMap.coe_coe, h₁, h₂]

/-- A covector of $`G \times K` is the covector defined by its restrictions along the inclusions of
the two factors. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl_groupLieAlgebraMap_inr
    (ω : Module.Dual 𝕜 (GroupLieAlgebra (I.prod J) (G × K))) :
    groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K
        (ω ∘ₗ ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap,
          ω ∘ₗ ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap) =
      ω := by
  ext ξ
  simp [← map_add]

/-- The pair of covectors of {lean}`G` and {lean}`K` defined by a covector of $`G \times K` consists
of its restrictions along the inclusions of the two factors. -/
@[simp]
theorem groupLieAlgebraDualProdDualEquivDual_symm_apply
    (ω : Module.Dual 𝕜 (GroupLieAlgebra (I.prod J) (G × K))) :
    (groupLieAlgebraDualProdDualEquivDual 𝕜 I G J K).symm ω =
      (ω ∘ₗ ((MonoidHom.inl G K).groupLieAlgebraMap I (I.prod J)).toLinearMap,
        ω ∘ₗ ((MonoidHom.inr G K).groupLieAlgebraMap J (I.prod J)).toLinearMap) := by
  rw [LinearEquiv.symm_apply_eq,
    groupLieAlgebraDualProdDualEquivDual_comp_groupLieAlgebraMap_inl_groupLieAlgebraMap_inr]

end TauCeti.Lie
