/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Covering
public import TauCeti.AlgebraicTopology.Homotopy.Whitehead
public import TauCeti.Topology.CWComplex.Classical.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# Simply connected covers of CW type over aspherical spaces are contractible

Let $`p : E \to B` be a covering map into an aspherical space $`B` with simply connected total space
$`E`. Then $`E` is weakly contractible
({name}`IsCoveringMap.subsingleton_homotopyGroup_of_isAspherical`), so whenever $`E` has CW type
({name}`TauCeti.CWType` of $`E`) both $`E` and {forward_lean}`(Set.univ : Set E)` are contractible
by Whitehead's theorem ({forward}`IsCoveringMap.contractibleSpace_of_cwType_of_isAspherical` and
{forward}`IsCoveringMap.contractibleSpace_univ_of_isAspherical`). In particular, if $`B` is
Hausdorff and carries a CW structure on {forward_lean}`(Set.univ : Set B)`, then $`E` has CW type
through the lifted CW structure {name}`TauCeti.cwComplexPreimage`, so both $`E` and
$`p^{-1}(\operatorname{univ})` are contractible
({forward}`IsCoveringMap.contractibleSpace_of_isAspherical` and
{forward}`IsCoveringMap.contractibleSpace_preimage_univ_of_isAspherical`).

These supply the contractibility hypotheses for
{name (scope := "TauCeti.AlgebraicTopology.Cellular.FreeAction")}`TauCeti.cellActionResolution` and
{name (scope := "TauCeti.AlgebraicTopology.Cellular.Resolution")}`TauCeti.cellularResolution`.

## Main results

* {forward}`IsCoveringMap.contractibleSpace_of_cwType_of_isAspherical`: a simply connected cover of
  CW type over an aspherical base is contractible.
* {forward}`IsCoveringMap.contractibleSpace_univ_of_isAspherical`: the subspace
  {forward_lean}`(Set.univ : Set E)` is contractible when $`E` is a simply connected cover of CW
  type over an aspherical base.
* {forward}`IsCoveringMap.contractibleSpace_of_isAspherical`: the simply connected cover of an
  aspherical CW complex is contractible.
* {forward}`IsCoveringMap.contractibleSpace_preimage_univ_of_isAspherical`: the same for the lift
  $`p^{-1}(\operatorname{univ})` of the CW structure on the whole base.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 4.1, Theorem 4.5
  and the corollary after it.
-/

public section

open Set Topology

universe w

namespace IsCoveringMap

open TauCeti

section CWType

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {b : B}

/-- *A simply connected cover of CW type over an aspherical space is contractible.* -/
theorem contractibleSpace_of_cwType_of_isAspherical (hp : IsCoveringMap p) [CWType E]
    [SimplyConnectedSpace E] (hb : IsAspherical B b) :
    ContractibleSpace E :=
  let ⟨e⟩ := PathConnectedSpace.nonempty (X := E)
  contractibleSpace_of_subsingleton_homotopyGroup e
    (hp.subsingleton_homotopyGroup_of_isAspherical rfl (hb.of_basepoint (p e)))

/-- *The subspace {lean}`univ : Set E` of a simply connected cover {lean}`E` of CW type over an
aspherical space is contractible.* -/
theorem contractibleSpace_univ_of_isAspherical (hp : IsCoveringMap p) [CWType E]
    [SimplyConnectedSpace E] (hb : IsAspherical B b) :
    ContractibleSpace (univ : Set E) :=
  have := hp.contractibleSpace_of_cwType_of_isAspherical hb
  (Homeomorph.Set.univ E).contractibleSpace

end CWType

section BaseCW

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {b : B}

/-- *The simply connected cover of an aspherical CW complex is contractible.* -/
theorem contractibleSpace_of_isAspherical (hp : IsCoveringMap p) [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace E] (hb : IsAspherical B b) :
    ContractibleSpace E := by
  let := cwComplexPreimage (univ : Set B) hp
  have := hp.t2Space
  let φ : (p ⁻¹' (univ : Set B)) ≃ₜ E :=
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ E)
  have : CWType E := φ.symm.cwType
  exact hp.contractibleSpace_of_cwType_of_isAspherical hb

/-- *The lift of an aspherical CW complex to a simply connected cover is contractible*: the form of
{name}`IsCoveringMap.contractibleSpace_of_isAspherical` for {lean}`p ⁻¹' univ`, the space carrying
the lifted CW structure. -/
theorem contractibleSpace_preimage_univ_of_isAspherical (hp : IsCoveringMap p) [T2Space B]
    [CWComplex (univ : Set B)] [SimplyConnectedSpace E] (hb : IsAspherical B b) :
    ContractibleSpace (p ⁻¹' (univ : Set B)) :=
  have := hp.contractibleSpace_of_isAspherical hb
  ((Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ E)).contractibleSpace

end BaseCW

end IsCoveringMap
