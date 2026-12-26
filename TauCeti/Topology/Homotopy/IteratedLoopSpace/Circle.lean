/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.Circle.BasedMapLift
public import TauCeti.Topology.MappingSpace.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import scripts.DocRoles

set_option doc.verso true

/-!
# The higher iterated loop spaces of the circle are contractible

For $`k \ge 2` the $`k`-fold iterated loop space $`\Omega^k S^1` of the circle, based at $`1`, is
contractible. It is homeomorphic to the based mapping space $`\operatorname{Map}_*(S^k, S^1)`
({name}`TauCeti.BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace`), and for
$`k \ge 2` the sphere $`S^k` is compact, simply connected and locally path-connected, so every based
map $`S^k \to S^1` has a based angle function depending continuously on the map and
$`\operatorname{Map}_*(S^k, S^1)` is contractible ({name}`Circle.contractibleSpace_basedMap`). In
particular all homotopy groups $`\pi_j(\Omega^2S^1) \cong \pi_{j+2}(S^1)` vanish, and $`\Omega^2S^1`
is path-connected.

## Main declarations

* {forward}`Circle.contractibleSpace_iteratedLoopSpace`: $`\Omega^{n + 2} S^1` is contractible.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Proposition 1.33 and §4.1.
-/

public section

open Metric TauCeti

namespace Circle

/-- *The higher iterated loop spaces of the circle are contractible*: for every {lean}`n`, the
$`(n + 2)`-fold loop space $`\Omega^{n + 2} S^1` of the circle based at $`1` is contractible. In
particular $`\Omega^2S^1` is contractible, so $`\pi_j(\Omega^2S^1) \cong \pi_{j+2}(S^1)` vanishes
for every $`j \ge 0`. -/
instance contractibleSpace_iteratedLoopSpace (n : ℕ) :
    ContractibleSpace (BasedTopologicalSpace.iteratedLoopSpace ⟨Circle, 1⟩ (n + 2)).carrier :=
  -- the sphere is a manifold, hence locally path-connected
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2 + 1))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (n + 2))) _
  (BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace (n + 2) ⟨Circle, 1⟩
    ⟨EuclideanSpace.single 0 1, by simp⟩).symm.contractibleSpace

end Circle
