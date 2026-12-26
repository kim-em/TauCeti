/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.FrattiniSeries
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Frattini.Basic
import Mathlib.Topology.Separation.Connected
import scripts.DocRoles

set_option doc.verso true

/-!
# One step of the Frattini series is a pro-$`p` Frattini subgroup

One step $`\operatorname{proPFrattiniStep}(p, H) = \operatorname{closure}(H^p [H, H])` of the
Frattini series, defined for arbitrary topological groups in
{module}`TauCeti.Topology.Algebra.Group.FrattiniSeries`, is for a prime $`p` and a closed subgroup
$`H` of a profinite group the pro-$`p` Frattini subgroup {name}`TauCeti.proPFrattini` $`p` $`H` of
$`H`, transported to the ambient group along the inclusion. This is the verbal description
{name}`TauCeti.proPFrattini_eq_topologicalClosure` applied inside $`H`.

This bridge is kept apart from the rest of the Frattini series so that the relative Frattini
argument in {module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ProP.Burnside` can use it:
the Frattini series module itself lies above
{module -checked}`TauCeti.Topology.Algebra.Group.Profinite.ProP.Burnside` in the import graph.

## Main results

* {forward}`TauCeti.proPFrattiniStep_eq_map_proPFrattini`: for a prime $`p` and a closed subgroup
  $`H` of a profinite group, $`\operatorname{proPFrattiniStep}(p, H)` is the pro-$`p` Frattini
  subgroup of $`H`, viewed inside the ambient group.
-/

public section

namespace TauCeti

open Subgroup

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- *One step of the Frattini series is the pro-{lean}`p` Frattini subgroup.* For a prime {lean}`p`
and a closed subgroup {lean}`H` of a profinite group, {lean}`proPFrattiniStep p H` is the
pro-{lean}`p` Frattini subgroup of {lean}`H`, viewed inside the ambient group along the inclusion.
-/
theorem proPFrattiniStep_eq_map_proPFrattini (hp : p.Prime) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) :
    proPFrattiniStep p H = (proPFrattini p H).map H.subtype := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  -- The `p`-th powers of `H`, computed in `H` and transported, are the `p`-th powers of `H`.
  have himage : ⇑H.subtype '' (Set.range fun x : H ↦ x ^ p) = (· ^ p) '' (H : Set G) := by
    rw [← Set.range_comp]
    refine Set.ext fun x ↦ ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.property, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, by simp⟩
  rw [proPFrattini_eq_topologicalClosure hp,
    H.subtype.map_topologicalClosure continuous_subtypeVal _
      (isClosed_topologicalClosure _).isCompact,
    Subgroup.map_sup, MonoidHom.map_closure, himage, H.map_subtype_commutator,
    proPFrattiniStep_def]

end TauCeti
