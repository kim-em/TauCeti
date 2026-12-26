/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.OpenSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Discrete subgroups and their traces

The trace $`\Gamma \cap N` of a discrete subgroup $`\Gamma` on a subgroup $`N`, presented as
{lean}`fun {G : Type} [Group G] (Γ N : Subgroup G) => Γ.subgroupOf N`, is discrete in $`N`
({forward}`Subgroup.discreteTopology_subgroupOf`). This is registered as an instance, so that
instance search finds discreteness of $`\Gamma \cap N` for statements about the action of
$`\Gamma \cap N` on $`N`. The points of a discrete subgroup of a topological group form a locally
finite family ({forward}`Subgroup.locallyFinite_singleton`), so a compact set meets only finitely
many of them. In a σ-compact $`T_1` topological group, every discrete subgroup is countable
({forward}`Subgroup.countable_of_discreteTopology`).

Conversely, discreteness of a subgroup $`K` of a group with separately continuous multiplication
(for instance a topological group) can be read on an open piece: if $`f \colon G \to G'` is an open
homomorphism, for instance the inclusion of an open subgroup, and the preimage of $`K` under $`f` is
discrete, then $`K` is discrete ({forward}`IsOpenMap.discreteTopology_of_subgroup_comap`). Only a
neighbourhood of the identity matters, and $`f` carries one onto a neighbourhood of the identity of
$`G'`. This passes discreteness of a subgroup of $`\operatorname{PSL}(2, \mathbb{R})` to subgroups
of $`\operatorname{PGL}(2, \mathbb{R})` that meet the open image of
$`\operatorname{PSL}(2, \mathbb{R})` in its image.
-/

public section

open Topology

namespace Subgroup

section Trace

variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]

/-- The trace $`\Gamma \cap N` of a discrete subgroup on a subgroup {lean}`N` is discrete in
{lean}`N`. -/
instance discreteTopology_subgroupOf (N : Subgroup G) : DiscreteTopology (Γ.subgroupOf N) :=
  .preimage_of_continuous_injective (Γ : Set G) continuous_subtypeVal Subtype.val_injective

/-- The points of a discrete subgroup form a locally finite family in the ambient group. -/
theorem locallyFinite_singleton [IsTopologicalGroup G] :
    LocallyFinite fun γ : Γ ↦ ({(γ : G)} : Set G) := by
  have hd : IsDiscrete (Γ : Set G) := isDiscrete_iff_discreteTopology.mpr inferInstance
  obtain ⟨U, hU, -, hsep⟩ := hd.exists_nhds_eq_one_of_image_mulRight_inter_nonempty
  intro x
  have hx : (fun y ↦ x⁻¹ * y) ⁻¹' U ∈ 𝓝 x :=
    (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds (by simpa using hU)
  refine ⟨_, hx, Set.Subsingleton.finite ?_⟩
  rintro a ⟨_, rfl, ha⟩ b ⟨_, rfl, hb⟩
  apply Subtype.ext
  exact inv_mul_eq_one.mp (hsep _ (Γ.mul_mem (Γ.inv_mem a.property) b.property)
    ⟨x⁻¹ * b, ⟨x⁻¹ * a, ha, by simp [mul_assoc]⟩, hb⟩)

/-- A discrete subgroup of a σ-compact $`T_1` topological group is countable. -/
theorem countable_of_discreteTopology [IsTopologicalGroup G] [SigmaCompactSpace G] [T1Space G] :
    Countable Γ :=
  have : SigmaCompactSpace Γ := Γ.isClosed_of_discreteTopology.sigmaCompactSpace
  countable_of_Lindelof_of_discrete

end Trace

end Subgroup

namespace IsOpenMap

variable {G G' : Type*} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  [SeparatelyContinuousMul G']

/-- A subgroup {lean}`K` of a group with separately continuous multiplication is discrete as soon as
its preimage under an open group homomorphism {lean}`f` is discrete: the image under {lean}`f` of a
neighbourhood isolating the identity in the preimage isolates the identity in {lean}`K`. -/
theorem discreteTopology_of_subgroup_comap {f : G →* G'} (hf : IsOpenMap f) {K : Subgroup G'}
    [DiscreteTopology (K.comap f)] : DiscreteTopology K := by
  have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
  have h1 : (K : Set G').restrictPreimage f '' ({1} : Set (K.comap f)) = {1} := by
    refine Set.image_singleton.trans (congrArg _ (Subtype.ext ?_))
    -- `restrictPreimage` is defined on `f ⁻¹' K`, which agrees with `K.comap f` only up to
    -- unfolding, so its value `f 1` at `1` is read off by definition rather than rewritten
    exact map_one f
  exact discreteTopology_of_isOpen_singleton_one
    (h1 ▸ hf.restrictPreimage (K : Set G') _ (isOpen_discrete ({1} : Set (K.comap f))))

end IsOpenMap
