/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy

import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Circles as Eilenberg--Mac Lane spaces

A real additive circle of nonzero period is a $`K(\mathbb{Z}, 1)`: it is path-connected, its
fundamental group is infinite cyclic, and all its higher homotopy groups vanish.

These results package the existing circle calculations into the Eilenberg--Mac Lane API. The
fundamental-group witness is {name}`AddCircle.fundamentalGroupMulEquiv`, and higher homotopy
vanishing is supplied by {name}`AddCircle.subsingleton_homotopyGroup`.

## Main declarations

* {forward}`AddCircle.isAspherical`: every real additive circle is aspherical.
* {forward}`AddCircle.isEilenbergMacLaneSpaceOne`: a nondegenerate real circle is a
  $`K(\mathbb{Z}, 1)`.
* {forward}`Circle.isAspherical`: the unit circle of $`\mathbb{C}` is aspherical, through its
  homeomorphism {name}`AddCircle.homeomorphCircle'` with the real circle of period $`2\pi`.
-/

public section

open scoped Topology Topology.Homotopy

noncomputable section

namespace AddCircle

/-- Every real additive circle is aspherical. The nonzero-period hypothesis is needed only
for the later identification of its fundamental group with $`\mathbb{Z}`. -/
theorem isAspherical (p : ℝ) (x : AddCircle p) :
    TauCeti.IsAspherical (AddCircle p) x :=
  TauCeti.IsAspherical.mk inferInstance fun _ ↦ inferInstance

/-- A real additive circle with nonzero period is an Eilenberg--Mac Lane space of type
$`K(\mathbb{Z}, 1)`, with $`\mathbb{Z}` written multiplicatively to match the fundamental group. -/
theorem isEilenbergMacLaneSpaceOne (p : ℝ) (hp : p ≠ 0) (x : AddCircle p) :
    TauCeti.IsEilenbergMacLaneSpaceOne (Multiplicative ℤ) (AddCircle p) x := by
  obtain ⟨e, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact TauCeti.IsEilenbergMacLaneSpaceOne.mk
    (isAspherical p _) ⟨fundamentalGroupMulEquiv p hp ⟨e, rfl⟩⟩

end AddCircle

namespace Circle

/-- The unit circle of $`\mathbb{C}` is aspherical: it is homeomorphic to the real circle of period
$`2\pi` ({name}`AddCircle.homeomorphCircle'`). -/
theorem isAspherical (x : Circle) : TauCeti.IsAspherical Circle x :=
  (AddCircle.isAspherical _ 0).of_homotopyEquiv AddCircle.homeomorphCircle'.toHomotopyEquiv x

end Circle

end
