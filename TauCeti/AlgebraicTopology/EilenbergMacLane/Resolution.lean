/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.FreeAction
public import TauCeti.AlgebraicTopology.Cellular.Resolution
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# The cellular resolution of an aspherical space

Let $`p : E \to B` be a quotient covering map for an action of a group $`G` on a simply connected
space $`E` over an aspherical base $`(B, b)`.

* When $`B` is a Hausdorff CW complex, the lift {forward_lean (ns := TauCeti)}`p ⁻¹' Set.univ` of
  its CW structure to $`E` is contractible
  ({name}`IsCoveringMap.contractibleSpace_preimage_univ_of_isAspherical`), and its cellular chains
  form a free resolution of {forward_lean (ns := TauCeti)}`Rep.trivial k G k`
  ({forward}`TauCeti.cellularResolutionOfIsAspherical`).
* More generally, for _any_ Hausdorff CW structure on $`E` whose open cells are carried onto open
  cells of the same dimension by $`G` and on whose cells $`G` acts freely (the lifted CW structure
  always qualifies by {name}`TauCeti.exists_smul_openCell_cellPreimage` and
  {name}`TauCeti.eq_one_of_smul_openCell_cellPreimage`), $`E` is contractible by Whitehead's theorem
  ({name}`IsCoveringMap.contractibleSpace_univ_of_isAspherical`), and its augmented cellular chain
  complex forms a free resolution of {forward_lean (ns := TauCeti)}`Rep.trivial k G k`
  ({forward}`TauCeti.cellActionResolutionOfIsAspherical`), free in degree $`n` on the $`G`-orbits of
  $`n`-cells of $`E` and, when $`B` lies in the universe of $`E`, on the $`n`-cells of the induced
  CW structure on $`B` ({name}`TauCeti.quotientCellularChainRepIsoFree`).

In both cases $`G` acts on the left on $`E` by deck transformations through the given action of
{name}`IsQuotientCoveringMap` for $`p` and $`G`:
{name (scope := "TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.ActingGroup")}`IsQuotientCoveringMap.deckMulEquiv`
(in {module -checked}`TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.ActingGroup`)
identifies $`G` with the group of deck transformations of $`p`, and Mathlib's
{name}`IsQuotientCoveringMap.fundamentalGroupEquiv` identifies $`G` with the opposite
$`\operatorname{FundamentalGroup}(B, b)^{\mathrm{mop}}` of the fundamental group of $`B`. On the
based-path universal cover
{name (scope := "TauCeti.AlgebraicTopology.UniversalCover.Action")}`TauCeti.UniversalCover` of $`B`
at $`b`,
{name (scope := "TauCeti.AlgebraicTopology.UniversalCover.Action")}`TauCeti.UniversalCover.smul_mk`
makes a loop class $`\gamma` act on the left by prepending $`\gamma^{-1}`, giving a left action of
$`\operatorname{FundamentalGroup}(B, b)` itself.

## Main definitions

* {forward}`TauCeti.cellularResolutionOfIsAspherical`: the projective resolution of the trivial
  representation of $`G` by the lifted cellular chains of a simply connected quotient covering of
  an aspherical CW complex.
* {forward}`TauCeti.cellActionResolutionOfIsAspherical`: the projective resolution of the trivial
  representation of $`G` by the cellular chains of any free cellular $`G`-CW structure on a simply
  connected quotient covering of an aspherical space.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Section I.4 and Section II.4.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.B.
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex
open scoped Pointwise

universe w

namespace TauCeti

section Lifted

variable {E B : Type w} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {G : Type w}
  [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G) [T2Space B]
  [CWComplex (univ : Set B)] [SimplyConnectedSpace E] {b : B}
  (hb : IsAspherical B b) (k : Type w) [CommRing k]

/-- *The cellular resolution of an aspherical CW complex*: if $`p : E \to B` is a quotient covering
map for an action of {lean}`G` on a simply connected space {lean}`E`, and {lean}`B` is an aspherical
Hausdorff CW complex, then the cellular chains of the lift {lean}`p ⁻¹' univ` of the CW structure on
{lean}`B` form a projective resolution of the trivial representation of {lean}`G` over {lean}`k`. In
degree $`n` they are free over $`k[G]` with one generator for each $`n`-cell of {lean}`B`
({name}`TauCeti.cellularChainRepIsoFree`). -/
def cellularResolutionOfIsAspherical : ProjectiveResolution (Rep.trivial k G k) :=
  haveI := hG.isCoveringMap.contractibleSpace_preimage_univ_of_isAspherical hb
  cellularResolution univ hG k

/-- The complex of {name}`TauCeti.cellularResolutionOfIsAspherical` is the lifted cellular chain
complex. -/
@[simp]
lemma cellularResolutionOfIsAspherical_complex :
    (cellularResolutionOfIsAspherical hG hb k).complex = cellularChainComplexRep univ hG k :=
  haveI := hG.isCoveringMap.contractibleSpace_preimage_univ_of_isAspherical hb
  cellularResolution_complex ..

-- As for `TauCeti.cellularResolution_π`, the public statement cannot unfold the unexposed body of
-- `TauCeti.cellularResolutionOfIsAspherical`, so it transports along
-- `cellularResolutionOfIsAspherical_complex`.
/-- The augmentation of {name}`TauCeti.cellularResolutionOfIsAspherical` is that of the lifted
cellular chain complex. -/
@[simp]
lemma cellularResolutionOfIsAspherical_π :
    (cellularResolutionOfIsAspherical hG hb k).π =
      eqToHom (cellularResolutionOfIsAspherical_complex hG hb k) ≫
        cellularChainComplexRepAugmentation univ hG k :=
  haveI := hG.isCoveringMap.contractibleSpace_preimage_univ_of_isAspherical hb
  cellularResolution_π ..

end Lifted

section FreeCellAction

variable {E : Type w} {B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type w} [Group G] [MulAction G E] (hG : IsQuotientCoveringMap p G) [T2Space E]
  [CWComplex (univ : Set E)]
  (hcell : ∀ (g : G) (n : ℕ) (i : cell (univ : Set E) n),
    ∃ j : cell (univ : Set E) n, g • openCell n i = openCell n j)
  (hfree : ∀ (g : G) (n : ℕ) (i : cell (univ : Set E) n),
    g • openCell n i = openCell n i → g = 1)
  [SimplyConnectedSpace E] {b : B} (hb : IsAspherical B b) (k : Type w) [CommRing k]

/-- *The cellular resolution from any free cellular CW cover of an aspherical space*: if
$`p : E \to B` is a quotient covering map for a {lean}`G`-action on a simply connected Hausdorff CW
complex {lean}`E` over an aspherical base $`(B, b)`, and {lean}`G` acts freely on the cells of
{lean}`E` carrying open cells onto open cells of the same dimension, then the augmented cellular
chain complex of {lean}`E` is a projective resolution of {lean}`Rep.trivial k G k`. In degree $`n`
it is free over $`k[G]` on the {lean}`G`-orbits of $`n`-cells of {lean}`E`
({name}`TauCeti.cellActionChainRepIsoFreeOrbitQuotient`) and, when {lean}`B : Type w`, on the
$`n`-cells of the orbit-space CW structure on {lean}`B`
({name}`TauCeti.quotientCellularChainRepIsoFree`). -/
def cellActionResolutionOfIsAspherical : ProjectiveResolution (Rep.trivial k G k) :=
  haveI := hG.toContinuousConstSMul
  haveI := hG.isCoveringMap.contractibleSpace_univ_of_isAspherical hb
  cellActionResolution (univ : Set E) hcell hfree k

/-- The complex of {name}`TauCeti.cellActionResolutionOfIsAspherical` is the equivariant cellular
chain complex of {lean}`E`. -/
@[simp]
lemma cellActionResolutionOfIsAspherical_complex :
    haveI := hG.toContinuousConstSMul
    (cellActionResolutionOfIsAspherical hG hcell hfree hb k).complex =
      cellActionChainComplexRep (univ : Set E) hcell k :=
  haveI := hG.toContinuousConstSMul
  haveI := hG.isCoveringMap.contractibleSpace_univ_of_isAspherical hb
  cellActionResolution_complex ..

-- As for `TauCeti.cellActionResolution_π`, the public statement transports along
-- `cellActionResolutionOfIsAspherical_complex`.
/-- The augmentation of {name}`TauCeti.cellActionResolutionOfIsAspherical` is that of the
equivariant cellular chain complex of {lean}`E`. -/
@[simp]
lemma cellActionResolutionOfIsAspherical_π :
    haveI := hG.toContinuousConstSMul
    (cellActionResolutionOfIsAspherical hG hcell hfree hb k).π =
      eqToHom (cellActionResolutionOfIsAspherical_complex hG hcell hfree hb k) ≫
        cellActionChainComplexRepAugmentation (univ : Set E) hcell k :=
  haveI := hG.toContinuousConstSMul
  haveI := hG.isCoveringMap.contractibleSpace_univ_of_isAspherical hb
  cellActionResolution_π ..

end FreeCellAction

end TauCeti
