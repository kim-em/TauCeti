/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of Mackey subgroups

For subgroups $`U` and $`V` of a topological group $`G` and $`s : G`, the Mackey subgroup
$`\operatorname{mackeySubgroup}(s, U, V) = V \sqcap sUs^{-1}`, read inside $`V`, inherits openness
and compactness from $`U`.

## Main results

* {forward}`Subgroup.isOpen_mackeySubgroup_subgroupOf`: if $`U` is open, $`V \sqcap sUs^{-1}` is
  open in $`V`.
* {forward}`Subgroup.isCompact_mackeySubgroup_subgroupOf`: if $`U` is compact and $`V` is closed,
  $`V \sqcap sUs^{-1}` is compact in $`V`.
-/

public section

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] (U V : Subgroup G)

/-- For an open subgroup {lean}`U` of a topological group, every Mackey subgroup
$`V \sqcap sUs^{-1}` is open in {lean}`V`. -/
theorem isOpen_mackeySubgroup_subgroupOf [ContinuousMul G] (hU : IsOpen (U : Set G)) (s : G) :
    IsOpen (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  have h : (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      (fun x : V => s⁻¹ * (x : G) * s) ⁻¹' (U : Set G) := by
    ext x
    simp [Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff]
  rw [h]
  exact hU.preimage (by fun_prop)

/-- For a compact subgroup {lean}`U` and a closed subgroup {lean}`V` of a topological group, every
Mackey subgroup $`V \sqcap sUs^{-1}` is compact. -/
theorem isCompact_mackeySubgroup_subgroupOf [SeparatelyContinuousMul G]
    (hV : IsClosed (V : Set G)) (hU : IsCompact (U : Set G)) (s : G) :
    IsCompact (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) := by
  have e : (((mackeySubgroup s U V).subgroupOf V : Subgroup V) : Set V) =
      Subtype.val ⁻¹' ((fun k ↦ s * k * s⁻¹) '' (U : Set G)) := by
    ext x
    simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff,
      Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨_, hx.2, by group⟩, ?_⟩
    rintro ⟨k, hk, e⟩
    refine ⟨x.property, ?_⟩
    rw [← e]
    simpa [mul_assoc] using hk
  rw [e]
  exact hV.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hU.image ((continuous_mul_const _).comp (continuous_const_mul s)))

end Subgroup
