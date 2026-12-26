/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Cofinite convergence in a nonarchimedean group is a finiteness condition

In a nonarchimedean additive group the open subgroups form a basis of neighbourhoods of zero, so
a family converges to zero along the cofinite filter exactly when each open subgroup omits only
finitely many of its members.

The $`\Rightarrow` direction is available in any topological additive group: an open subgroup is a
neighbourhood of zero, so cofinitely many members lie in it. It is nonarchimedeanness that gives
the converse, and with it the upgrade from a _consequence_ of convergence to a _criterion_ for it.

Nothing here looks at the index type, so it is arbitrary.

## Main results

* {forward}`NonarchimedeanAddGroup.zeroAtFilter_cofinite_iff_finite_notMem`
-/

public section

open Filter Topology

namespace NonarchimedeanAddGroup

variable {ι : Type*} {G : Type*} [AddGroup G] [TopologicalSpace G] [NonarchimedeanAddGroup G]

/-- *Cofinite convergence, as a finiteness condition on open subgroups.* A family tends to $`0`
along the cofinite filter exactly when, for every open additive subgroup $`W`, all but finitely
many of its members lie in $`W`.

Both directions are the single fact that the open subgroups are a basis of {lean}`𝓝 0`
({name}`NonarchimedeanAddGroup.nhds_zero_hasBasis_openAddSubgroup`), read through
{name}`Filter.HasBasis.tendsto_right_iff`: convergence along a filter is membership of each basic
neighbourhood eventually, and {name}`Filter.eventually_cofinite` turns "eventually along
{name}`cofinite`" into the finiteness of the exceptional set. -/
theorem zeroAtFilter_cofinite_iff_finite_notMem {f : ι → G} :
    ZeroAtFilter cofinite f ↔ ∀ W : OpenAddSubgroup G, {n | f n ∉ (W : Set G)}.Finite := by
  simp only [ZeroAtFilter, (nhds_zero_hasBasis_openAddSubgroup G).tendsto_right_iff, true_implies,
    Filter.eventually_cofinite]

end NonarchimedeanAddGroup
