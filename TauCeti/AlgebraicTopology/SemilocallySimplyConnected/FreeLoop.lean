/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Subspace
public import TauCeti.Topology.MappingSpace.FreeLoop
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilocal simple connectivity of the contractible free loops

The contractible free loops $`\mathcal{L}_0Q` form a union of path components of the free loop space
$`C(S^1, Q)` ({name}`TauCeti.pathComponent_subset_contractibleLoops`), so they are semilocally
simply connected whenever $`C(S^1, Q)` is
({name}`TauCeti.SemilocallySimplyConnectedSpace.subtype_of_pathComponent_subset`). This holds for
any space $`Q`; for $`Q` a manifold see {module -checked}`TauCeti.Geometry.Manifold.MappingSpace`.

## Main results

* {forward}`TauCeti.semilocallySimplyConnectedSpace_contractibleLoops`: $`\mathcal{L}_0Q` is
  semilocally simply connected when $`C(S^1, Q)` is.
-/

public section

namespace TauCeti

/-- The contractible free loops $`\mathcal{L}_0Q` are semilocally simply connected when the free
loop space is: a null-homotopy of a loop of contractible free loops stays in $`\mathcal{L}_0Q`, a
union of path components. -/
instance semilocallySimplyConnectedSpace_contractibleLoops {Q : Type*}
    [TopologicalSpace Q] [SemilocallySimplyConnectedSpace C(Circle, Q)] :
    SemilocallySimplyConnectedSpace (contractibleLoops Q) :=
  .subtype_of_pathComponent_subset fun _ ↦ pathComponent_subset_contractibleLoops

end TauCeti
