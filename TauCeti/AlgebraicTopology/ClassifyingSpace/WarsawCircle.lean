/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
import TauCeti.AlgebraicTopology.WarsawCircle.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Sharpness of CW type in $`K(G, 1)` uniqueness via the Warsaw circle

{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsAspherical.exists_homotopyEquiv`
and
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv`
show that two aspherical or $`K(G, 1)` spaces of CW type with isomorphic fundamental groups are
homotopy equivalent, while
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsAspherical.exists_isWeakHomotopyEquivalence_classifyingSpace`
constructs a weak homotopy equivalence $`\operatorname{classifyingSpace}(G) \to X` into an arbitrary
$`K(G, 1)` space without assuming CW type on $`X`.

This file records the concrete counterexamples supplied by the Warsaw circle
{name}`TauCeti.WarsawCircle` demonstrating that the {forward_lean (ns := TauCeti)}`CWType`
hypothesis on *both* spaces in
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsAspherical.exists_homotopyEquiv`
and
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv`
cannot be weakened to {forward_lean (ns := TauCeti)}`CWType` on just one side (see
{module}`TauCeti.AlgebraicTopology.WarsawCircle.Homotopy` for the corresponding sharpness
counterexamples for Whitehead's theorem):

* For any trivial group $`G`, both $`\operatorname{classifyingSpace}(G)` and
  {forward_lean (ns := TauCeti)}`WarsawCircle` are $`K(G, 1)` spaces, and every continuous map in
  either direction between $`\operatorname{classifyingSpace}(G)` and
  {forward_lean (ns := TauCeti)}`WarsawCircle` is a weak homotopy equivalence
  ({name}`ContinuousMap.isWeakHomotopyEquivalence_of_subsingleton_homotopyGroup`).
* Yet $`\operatorname{classifyingSpace}(G)` is contractible
  ({forward_lean (ns := TauCeti)}`instContractibleSpaceClassifyingSpace`) and of CW type, whereas
  {forward_lean (ns := TauCeti)}`WarsawCircle` is not contractible
  ({name (full := TauCeti.WarsawCircle.not_contractibleSpace)}`WarsawCircle.not_contractibleSpace`),
  so there is no homotopy equivalence between $`\operatorname{classifyingSpace}(G)` and
  {forward_lean (ns := TauCeti)}`WarsawCircle` in either direction
  ({name (full := TauCeti.WarsawCircle.isEmpty_homotopyEquiv_contractibleSpace)}`WarsawCircle.isEmpty_homotopyEquiv_contractibleSpace`,
  {name (full := TauCeti.WarsawCircle.isEmpty_contractibleSpace_homotopyEquiv)}`WarsawCircle.isEmpty_contractibleSpace_homotopyEquiv`).

## Main results

* {forward}`TauCeti.exists_isAspherical_cwType_left_isEmpty_homotopyEquiv` and
  {forward}`TauCeti.exists_isAspherical_cwType_right_isEmpty_homotopyEquiv`:
  {forward_lean (ns := TauCeti)}`CWType` on only the left or only the right space does not suffice
  in
  {name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsAspherical.exists_homotopyEquiv`.
* {forward}`TauCeti.exists_isEilenbergMacLaneSpaceOne_cwType_left_isEmpty_homotopyEquiv` and
  {forward}`TauCeti.exists_isEilenbergMacLaneSpaceOne_cwType_right_isEmpty_homotopyEquiv`:
  {forward_lean (ns := TauCeti)}`CWType` on only one space does not suffice in
  {name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv`.

## References

* R. Schwamberger and R. M. Vogt, _Dold spaces in homotopy theory_, Algebr. Geom. Topol. *9*
  (2009), 1585--1622.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.B and Section 4.1.
-/

public section

open scoped ContinuousMap

universe u

namespace TauCeti

/-- *Sharpness of left-only {name}`CWType`* in
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsAspherical.exists_homotopyEquiv`.
There exist based aspherical spaces $`(X, x)` and $`(Y, y)` in {lean}`Type` with {name}`CWType` $`X`
and isomorphic fundamental groups such that $`X \simeq_{h} Y` is empty: take
{forward_lean}`X = classifyingSpace Unit` and {forward_lean}`Y = WarsawCircle`. -/
theorem exists_isAspherical_cwType_left_isEmpty_homotopyEquiv :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (x : X) (y : Y),
      CWType X ∧ IsAspherical X x ∧ IsAspherical Y y ∧
        Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y y) ∧ IsEmpty (X ≃ₕ Y) := by
  refine ⟨classifyingSpace Unit, WarsawCircle, inferInstance, inferInstance,
    classifyingSpaceBasepoint Unit, WarsawCircle.basepoint, inferInstance,
    (isEilenbergMacLaneSpaceOne_classifyingSpace Unit).isAspherical,
    WarsawCircle.isAspherical WarsawCircle.basepoint, ?_,
    WarsawCircle.isEmpty_contractibleSpace_homotopyEquiv⟩
  obtain ⟨e⟩ := (isEilenbergMacLaneSpaceOne_classifyingSpace Unit).nonempty_fundamentalGroupMulEquiv
  exact ⟨e.trans (MulEquiv.ofBijective (1 : Unit →* _) (Function.bijective_of_subsingleton' _))⟩

/-- *Sharpness of right-only {name}`CWType`* in
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsAspherical.exists_homotopyEquiv`.
There exist based aspherical spaces $`(X, x)` and $`(Y, y)` in {lean}`Type` with {name}`CWType` $`Y`
and isomorphic fundamental groups such that $`X \simeq_{h} Y` is empty: take
{forward_lean}`X = WarsawCircle` and {forward_lean}`Y = classifyingSpace Unit`. -/
theorem exists_isAspherical_cwType_right_isEmpty_homotopyEquiv :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (x : X) (y : Y),
      CWType Y ∧ IsAspherical X x ∧ IsAspherical Y y ∧
        Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y y) ∧ IsEmpty (X ≃ₕ Y) := by
  obtain ⟨X, Y, _, _, x, y, hCW, hX, hY, ⟨e⟩, hEmpty⟩ :=
    exists_isAspherical_cwType_left_isEmpty_homotopyEquiv
  exact ⟨Y, X, inferInstance, inferInstance, y, x, hCW, hY, hX, ⟨e.symm⟩,
    ⟨fun h ↦ hEmpty.false h.symm⟩⟩

/-- *Sharpness of left-only {name}`CWType`* in
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv`.
For any trivial group {lean}`G`, there exist $`K(G, 1)` spaces $`(X, x)` and $`(Y, y)` in
{lean}`Type` with {name}`CWType` $`X` that are not homotopy equivalent. -/
theorem exists_isEilenbergMacLaneSpaceOne_cwType_left_isEmpty_homotopyEquiv
    (G : Type u) [Group G] [Subsingleton G] :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (x : X) (y : Y),
      CWType X ∧ IsEilenbergMacLaneSpaceOne G X x ∧ IsEilenbergMacLaneSpaceOne G Y y ∧
        IsEmpty (X ≃ₕ Y) := by
  refine ⟨classifyingSpace Unit, WarsawCircle, inferInstance, inferInstance,
    classifyingSpaceBasepoint Unit, WarsawCircle.basepoint, inferInstance, ?_,
    WarsawCircle.isEilenbergMacLaneSpaceOne G WarsawCircle.basepoint,
    WarsawCircle.isEmpty_contractibleSpace_homotopyEquiv⟩
  exact (isEilenbergMacLaneSpaceOne_classifyingSpace Unit).of_mulEquiv
    (MulEquiv.ofBijective (1 : Unit →* G) (Function.bijective_of_subsingleton' _))

/-- *Sharpness of right-only {name}`CWType`* in
{name (scope := "TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness")}`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv`.
For any trivial group {lean}`G`, there exist $`K(G, 1)` spaces $`(X, x)` and $`(Y, y)` in
{lean}`Type` with {name}`CWType` $`Y` that are not homotopy equivalent. -/
theorem exists_isEilenbergMacLaneSpaceOne_cwType_right_isEmpty_homotopyEquiv
    (G : Type u) [Group G] [Subsingleton G] :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (x : X) (y : Y),
      CWType Y ∧ IsEilenbergMacLaneSpaceOne G X x ∧ IsEilenbergMacLaneSpaceOne G Y y ∧
        IsEmpty (X ≃ₕ Y) := by
  obtain ⟨X, Y, _, _, x, y, hCW, hX, hY, hEmpty⟩ :=
    exists_isEilenbergMacLaneSpaceOne_cwType_left_isEmpty_homotopyEquiv G
  exact ⟨Y, X, inferInstance, inferInstance, y, x, hCW, hY, hX, ⟨fun h ↦ hEmpty.false h.symm⟩⟩

end TauCeti
