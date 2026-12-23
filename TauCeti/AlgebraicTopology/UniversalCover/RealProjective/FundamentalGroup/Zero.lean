/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental group of zero-dimensional real projective space

Real projective zero-space is a single point: the unit sphere in $`\mathbb{R}^1` consists of two
antipodal points, and the antipodal quotient identifies them. The sibling modules compute the
fundamental group of $`\mathrm{RP}^1`
({name (scope := "TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Line")}`TauCeti.RealProjectiveSpace.Line.fundamentalGroupMulEquiv`)
and of $`\mathrm{RP}^n` for $`2 \le n`
({name (scope := "TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic")}`TauCeti.RealProjectiveSpace.fundamentalGroupMulEquiv`);
this file supplies the remaining boundary case $`n = 0`.

The instance {name}`TauCeti.RealProjectiveSpace.instUniqueZero` gives uniqueness directly. Mathlib's
generic contractibility instance for a nonempty subsingleton space makes $`\mathrm{RP}^0`
contractible and hence simply connected. It follows that the fundamental group at its unique point
is the trivial group.

## Main declarations

* {forward}`TauCeti.RealProjectiveSpace.Zero.fundamentalGroupMulEquiv`: the fundamental group of
  $`\mathrm{RP}^0` is the trivial group {name}`PUnit`.
* {forward}`TauCeti.RealProjectiveSpace.Zero.card_fundamentalGroup`: the fundamental group has one
  element.

## References

* A. Hatcher, _Algebraic Topology_, Section 1.1.
-/

public section

namespace TauCeti.RealProjectiveSpace.Zero

noncomputable section

/-- *The fundamental group of $`\mathrm{RP}^0` is trivial.* At its unique basepoint it is isomorphic
to the one-element group {name}`PUnit`. -/
def fundamentalGroupMulEquiv (x : RealProjectiveSpace 0) :
    FundamentalGroup (RealProjectiveSpace 0) x ≃* PUnit :=
  letI : Unique (FundamentalGroup (RealProjectiveSpace 0) x) := uniqueOfSubsingleton 1
  MulEquiv.ofUnique

/-- The fundamental group of $`\mathrm{RP}^0` has exactly one element. -/
-- This needs no `@[simp]`: `Nat.card_unique` already proves it, so `simpNF` rejects the duplicate.
theorem card_fundamentalGroup (x : RealProjectiveSpace 0) :
    Nat.card (FundamentalGroup (RealProjectiveSpace 0) x) = 1 := by
  calc
    _ = Nat.card PUnit.{1} := Nat.card_congr (fundamentalGroupMulEquiv x).toEquiv
    _ = 1 := Nat.card_unique

end

end TauCeti.RealProjectiveSpace.Zero
