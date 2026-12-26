/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointTopology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Separation, countability and local compactness of the point topology

Let $`A` be a $`k`-algebra and $`R` a topological $`k`-algebra. The point topology on the
$`R`-points $`k`-algebra homomorphisms from $`A` to $`R` is induced from the product topology on
$`A \to R`, and for $`A` of finite type also from $`R^n` by evaluation at finitely many generators.
Point-set properties of $`R` therefore pass to the points:

* if $`R` is Hausdorff, so are the points;
* if $`R` is totally disconnected, so are the points;
* if $`R` is second countable and $`A` is of finite type, so are the points;
* if $`R` is locally compact and T1 and $`A` is of finite type, so are the points (this is
  {name}`TauCeti.PointTopology.locallyCompactSpace_of_finiteType`, made an instance here).

All four are instances, both on $`k`-algebra homomorphisms from $`A` to $`R` and on the convolution
type {name}`WithConv` of that type, carrying the group of points of an affine group scheme. Over a
nonarchimedean local field $`E`, which is Hausdorff, totally disconnected, locally compact and
second countable ({module -checked}`TauCeti.NumberTheory.LocalField.Topology`), they make the group
$`G(E)` of points of an affine group $`G = \operatorname{Spec} H` over $`E` a Hausdorff and totally
disconnected topological group, locally compact and second countable when $`H` is of finite type.

## Main declarations

* {forward}`TauCeti.PointTopology.instT2Space`,
  {forward}`TauCeti.PointTopology.instT2SpaceWithConv`.
* {forward}`TauCeti.PointTopology.instTotallyDisconnectedSpace`,
  {forward}`TauCeti.PointTopology.instTotallyDisconnectedSpaceWithConv`.
* {forward}`TauCeti.PointTopology.instSecondCountableTopology`,
  {forward}`TauCeti.PointTopology.instSecondCountableTopologyWithConv`.
* {forward}`TauCeti.PointTopology.instLocallyCompactSpaceWithConv`, with
  {name}`TauCeti.PointTopology.locallyCompactSpace_of_finiteType` made an instance.

## References

* B. Conrad, _Weil and Grothendieck approaches to adelic points_, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2.
-/

public section

open Topology

namespace TauCeti.PointTopology

section Semiring

variable {k A R : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Semiring R] [Algebra k R]
  [TopologicalSpace R]

/-- Points with values in a Hausdorff ring form a Hausdorff space. -/
instance instT2Space [T2Space R] : T2Space (A →ₐ[k] R) :=
  isEmbedding_coeFn.t2Space

/-- The convolution type {lean}`WithConv (A →ₐ[k] R)` of points with values in a Hausdorff ring is a
Hausdorff space. -/
instance instT2SpaceWithConv [T2Space R] : T2Space (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isEmbedding.t2Space

/-- Points with values in a totally disconnected ring form a totally disconnected space. -/
instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (A →ₐ[k] R) :=
  isEmbedding_coeFn.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The convolution type {lean}`WithConv (A →ₐ[k] R)` of points with values in a totally
disconnected ring is a totally disconnected space. -/
instance instTotallyDisconnectedSpaceWithConv [TotallyDisconnectedSpace R] :
    TotallyDisconnectedSpace (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end Semiring

section CommSemiring

variable {k A R : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A] [CommSemiring R]
  [Algebra k R] [TopologicalSpace R] [IsTopologicalSemiring R]

/-- Points of a finite type algebra with values in a second countable ring form a second countable
space, since finitely many generators embed them in a finite power of the ring. -/
instance instSecondCountableTopology [SecondCountableTopology R] [Algebra.FiniteType k A] :
    SecondCountableTopology (A →ₐ[k] R) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  exact (isEmbedding_eval_generators (a := ((↑) : s → A))
    (by simpa using hs)).secondCountableTopology

/-- The convolution type {lean}`WithConv (A →ₐ[k] R)` of points of a finite type algebra with values
in a second countable ring is a second countable space. -/
instance instSecondCountableTopologyWithConv [SecondCountableTopology R]
    [Algebra.FiniteType k A] : SecondCountableTopology (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isEmbedding.secondCountableTopology

end CommSemiring

section CommRing

variable {k A R : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalSemiring R] [T1Space R] [LocallyCompactSpace R]
  [Algebra.FiniteType k A]

attribute [instance] locallyCompactSpace_of_finiteType

/-- The convolution type {lean}`WithConv (A →ₐ[k] R)` of points of a finite type algebra with values
in a locally compact T1 ring is a locally compact space. -/
instance instLocallyCompactSpaceWithConv : LocallyCompactSpace (WithConv (A →ₐ[k] R)) :=
  isHomeomorph_ofConv.isClosedEmbedding.locallyCompactSpace

end CommRing

end TauCeti.PointTopology
