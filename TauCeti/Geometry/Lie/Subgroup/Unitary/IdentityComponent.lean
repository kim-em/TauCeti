/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.Matrix
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Connected

import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.Geometry.Manifold.Instances.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The identity component of a closed subgroup of the unitary group

Let $`G` be a closed subgroup of the unitary group $`U(n)`, that is {name}`Matrix.unitaryGroup`
applied to $`n` and $`\Bbbk`, over $`\mathbb{R}` or $`\mathbb{C}`. Since $`U(n)` is a Lie group
({name}`Unitary.instLieGroup`), the closed-subgroup theorem makes $`G` locally path connected
({name}`Subgroup.locallyPathConnectedSpace_of_isClosed`). Hence its identity component is open, and
since $`G` is compact, the identity component has finite index: $`G` has finitely many connected
components. With finitely many components, the identity component of a closed subgroup of a Lie
group is characteristic ({name}`Subgroup.characteristic_connectedComponentOfOne_of_isClosed`),
preserved even by automorphisms that are not continuous.

These statements are made for the underlying subgroup of $`U(n)` (that is,
{name}`ClosedSubgroup.toSubgroup` applied to $`G`), which carries the topological group structure
inherited from $`U(n)`; the smooth structure of $`U(n)` is only used in the proofs.

## Main results

* {forward}`ClosedSubgroup.instLocallyPathConnectedSpace`: a closed subgroup of $`U(n)` is locally
  path connected, so its identity component is open by {name}`isOpen_connectedComponent`, and it has
  finitely many components by {name}`Subgroup.finite_quotient_connectedComponentOfOne`.
* {forward}`ClosedSubgroup.instCharacteristicConnectedComponentOfOne`: its identity component is a
  characteristic subgroup.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd edition (2013), Theorem 20.12 (the
  closed-subgroup theorem).
-/

public section

open scoped ContDiff Manifold

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

section Transport

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- A closed subgroup of $`U(n)` is locally path connected. Stated for the topology of the operator
norm on matrices, in which $`U(n)` is a Lie group ({name}`Unitary.instLieGroup`); it agrees with the
entrywise topology by definition. -/
private theorem locallyPathConnectedSpace_coe (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    LocallyPathConnectedSpace G :=
  Subgroup.locallyPathConnectedSpace_of_isClosed (Unitary.model (Matrix n n 𝕜)) G.isClosed'

/-- The identity component of a closed subgroup of $`U(n)` with finitely many components is
characteristic, by the corresponding statement for closed subgroups of the Lie group $`U(n)`. -/
private theorem characteristic_connectedComponentOfOne_of_finite
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (_ : Finite (G.toSubgroup ⧸ Subgroup.connectedComponentOfOne G.toSubgroup)) :
    (Subgroup.connectedComponentOfOne G.toSubgroup).Characteristic :=
  Subgroup.characteristic_connectedComponentOfOne_of_isClosed (Unitary.model (Matrix n n 𝕜))
    G.isClosed'

end Transport

variable (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))

/-- A closed subgroup of $`U(n)` is locally path connected. -/
instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace G.toSubgroup :=
  -- The operator-norm topology of `locallyPathConnectedSpace_coe` is the entrywise topology by
  -- definition (`Matrix.linftyOpTopologicalSpace_eq`).
  locallyPathConnectedSpace_coe G

/-- The identity component of a closed subgroup of $`U(n)` is a characteristic subgroup: every
automorphism of the abstract group, continuous or not, preserves it. -/
instance instCharacteristicConnectedComponentOfOne :
    (Subgroup.connectedComponentOfOne G.toSubgroup).Characteristic :=
  have : Finite (G.toSubgroup ⧸ Subgroup.connectedComponentOfOne G.toSubgroup) := inferInstance
  -- The hypothesis is elaborated for the operator-norm topology, which agrees with the entrywise
  -- topology by definition but is not the same instance, so it is supplied by `exact`.
  characteristic_connectedComponentOfOne_of_finite G (by exact this)

end ClosedSubgroup
