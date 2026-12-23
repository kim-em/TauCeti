/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
import scripts.DocRoles

set_option doc.verso true

/-!
# Tori as Eilenberg--Mac Lane spaces

An arbitrary indexed product of real additive circles with nonzero periods is a
$`K(\Pi i, \mathbb{Z}, 1)`.

These results derive directly from the Eilenberg--Mac Lane product API and the circle
calculation in {module}`TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane`.

## Main declarations

* {forward}`AddCircle.isAspherical_pi`: an indexed product of real circles is aspherical.
* {forward}`AddCircle.isEilenbergMacLaneSpaceOne_pi`: an indexed product of nondegenerate real
  circles is a $`K(\Pi i, \mathbb{Z}, 1)`.
* {forward}`Circle.isAspherical_pi`: an indexed product of copies of the unit circle of
  $`\mathbb{C}` is aspherical. Every topological group isomorphic to a torus $`(S^1)^r` is therefore
  aspherical, through
  {name (scope := "TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv")}`TauCeti.IsAspherical.of_homotopyEquiv`;
  so is the infinite product $`\mathbb{N} \to S^1`, which is not a torus.
-/

public section

open scoped Topology Topology.Homotopy

noncomputable section

namespace AddCircle

variable {ι : Type*}

/-- Every indexed product of real additive circles is aspherical. -/
theorem isAspherical_pi (p : ι → ℝ) (x : ∀ i, AddCircle (p i)) :
    TauCeti.IsAspherical (∀ i, AddCircle (p i)) x :=
  TauCeti.IsAspherical.pi fun i ↦ isAspherical (p i) (x i)

/-- An indexed product of real additive circles with nonzero periods is an Eilenberg--Mac Lane space
of type $`K(\Pi i, \mathbb{Z}, 1)`. No finiteness assumption on the index type is needed. -/
theorem isEilenbergMacLaneSpaceOne_pi (p : ι → ℝ) (hp : ∀ i, p i ≠ 0) (x : ∀ i, AddCircle (p i)) :
    TauCeti.IsEilenbergMacLaneSpaceOne (∀ _ : ι, Multiplicative ℤ)
      (∀ i, AddCircle (p i)) x :=
  TauCeti.IsEilenbergMacLaneSpaceOne.pi fun i ↦
    isEilenbergMacLaneSpaceOne (p i) (hp i) (x i)

end AddCircle

namespace Circle

/-- Every indexed product of copies of the unit circle of $`\mathbb{C}` is aspherical. No finiteness
assumption on the index type is needed. -/
theorem isAspherical_pi {ι : Type*} (x : ι → Circle) : TauCeti.IsAspherical (ι → Circle) x :=
  TauCeti.IsAspherical.pi fun i ↦ isAspherical (x i)

end Circle

end
