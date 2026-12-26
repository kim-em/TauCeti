/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuative topologies are nonarchimedean

Let $`R` be a ring whose topology is the one defined by its valuative relation
({name}`IsValuativeTopology` $`R`). The open balls $`\{x \mid v(x) < \gamma\}` around $`0` are
additive subgroups and form a neighbourhood basis of $`0`, so $`R` is a nonarchimedean topological
ring. Mathlib records this only for the topology {name}`ValuativeRel.topologicalSpace` that it
builds from the relation by hand ({name}`ValuativeRel.nonarchimedeanRing`); here it is an instance
for every topology satisfying {name}`IsValuativeTopology` $`R`, obtained by transporting Mathlib's
instance along {name}`Valuation.toTopologicalSpace_eq`.

Combined with Mathlib's instance
{name (scope := "Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected")}`NonarchimedeanAddGroup.instTotallySeparated`
this makes every Hausdorff valuative ring totally separated, hence totally disconnected. A
division ring with a valuative topology is Hausdorff (the instance
{name (scope := "Mathlib.Topology.Algebra.ValuativeRel.Completion")}`IsValuativeTopology.instT2Space`
in Mathlib), so in particular a nonarchimedean local field is a totally disconnected space.

## Main declarations

* {forward}`TauCeti.instNonarchimedeanRingOfIsValuativeTopology`: a ring with a valuative topology
  is a nonarchimedean ring.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] [ValuativeRel R] [TopologicalSpace R] [IsValuativeTopology R]

/-- A ring whose topology is defined by its valuative relation is a nonarchimedean ring: every
neighbourhood of $`0` contains an open ball $`\{x \mid v(x) < \gamma\}`, which is an open additive
subgroup. -/
instance (priority := low) instNonarchimedeanRingOfIsValuativeTopology : NonarchimedeanRing R := by
  rw [(ValuativeRel.valuation R).toTopologicalSpace_eq]
  exact ValuativeRel.nonarchimedeanRing R

end TauCeti
