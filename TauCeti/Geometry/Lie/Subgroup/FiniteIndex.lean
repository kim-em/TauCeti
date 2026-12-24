/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.CartanChart
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Open subgroups and subgroups of finite index through their Lie algebras

Let $`T` and $`K` be subgroups of a finite-dimensional Lie group $`G`. By the closed-subgroup
theorem, $`T \cap K` is open in $`K` as soon as $`T` and $`K` are closed and $`T` contains the Lie
algebra of $`K` ({name}`TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le`). This file
proves the converse, for arbitrary subgroups $`T` and $`K`: if $`T \cap K` is open in $`K`, every
one-parameter subgroup of $`K` stays in $`T`, since it is a connected curve through $`1` and an open
subgroup is also closed ({forward}`TauCeti.Lie.lieSubalgebraOfSubgroup_le_of_isOpen_subgroupOf`).

For a compact $`K` and a closed $`T` this turns finiteness of the index into a statement about Lie
algebras: $`T \cap K` has finite index in $`K` exactly when
$`\operatorname{Lie}(K) \subseteq \operatorname{Lie}(T)`
({forward}`TauCeti.Lie.finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le`), since in a
compact group the open subgroups are the closed subgroups of finite index. For instance, a closed
subgroup of a compact Lie group with the same Lie algebra as the whole group has finite index.

## Main results

* {forward}`TauCeti.Lie.lieSubalgebraOfSubgroup_le_of_isOpen_subgroupOf`: a subgroup $`T` open in a
  subgroup $`K` contains the Lie algebra of $`K`.
* {forward}`TauCeti.Lie.finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le`: a closed
  subgroup $`T` has finite index in a compact subgroup $`K` exactly when it contains the Lie algebra
  of $`K`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd edition (2013), Theorem 20.12.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- *A subgroup {lean}`T` open in a subgroup {lean}`K` contains the Lie algebra of {lean}`K`*: every
one-parameter subgroup of {lean}`K` is a connected curve through $`1`, so it stays in the clopen
subgroup $`T \cap K` of {lean}`K`. This is the converse of
{name}`TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le`. -/
theorem lieSubalgebraOfSubgroup_le_of_isOpen_subgroupOf {T K : Subgroup G}
    (h : IsOpen (T.subgroupOf K : Set K)) :
    lieSubalgebraOfSubgroup (I := I) K ≤ lieSubalgebraOfSubgroup (I := I) T := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  refine lieSubalgebraOfSubgroup_le_iff.2 fun X hXK ↦ ?_
  -- The one-parameter subgroup of `X` is a path in `K` from `1`, and `T ∩ K` is clopen in `K`.
  let γ : ℝ → K := fun t ↦ ⟨lieExp (I := I) (t • X), hXK t⟩
  have hγ : Continuous γ := (continuous_lieExp_smul X).subtype_mk _
  have hclopen : IsClopen (γ ⁻¹' (T.subgroupOf K : Set K)) :=
    ⟨((T.subgroupOf K).isClosed_of_isOpen h).preimage hγ, h.preimage hγ⟩
  have huniv := hclopen.eq_univ ⟨0, by simp [γ, Subgroup.mem_subgroupOf]⟩
  exact mem_lieSubalgebraOfSubgroup_of_forall fun t ↦
    Subgroup.mem_subgroupOf.1 (Set.eq_univ_iff_forall.1 huniv t)

/-- *A closed subgroup {lean}`T` has finite index in a compact subgroup {lean}`K` exactly when it
contains the Lie algebra of {lean}`K`.* If it contains $`\operatorname{Lie}(K)`, then $`T \cap K` is
open in the compact group {lean}`K`
({name}`TauCeti.Lie.isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le`), so it has finite index.
Conversely, a closed subgroup of finite index is open, and an open subgroup contains
$`\operatorname{Lie}(K)` ({name}`TauCeti.Lie.lieSubalgebraOfSubgroup_le_of_isOpen_subgroupOf`). -/
theorem finite_quotient_subgroupOf_iff_lieSubalgebraOfSubgroup_le {T K : Subgroup G}
    (hT : IsClosed (T : Set G)) (hK : IsCompact (K : Set G)) :
    Finite (K ⧸ T.subgroupOf K) ↔
      lieSubalgebraOfSubgroup (I := I) K ≤ lieSubalgebraOfSubgroup (I := I) T := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨fun _ ↦ ?_, fun h ↦ Subgroup.quotient_finite_of_isOpen _
    (isOpen_subgroupOf_of_lieSubalgebraOfSubgroup_le hT hK.isClosed h)⟩
  have _ : (T.subgroupOf K).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact lieSubalgebraOfSubgroup_le_of_isOpen_subgroupOf
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (hT.preimage continuous_subtypeVal))

end TauCeti.Lie
