/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Excision
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Additivity
public import TauCeti.AlgebraicTopology.Singular.Fibration.CellFiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative cubical chains of the skeletal pairs of a Serre fibration

Let $`p : E \longrightarrow B` be a Serre fibration and $`C \subseteq B` a relative CW complex with
skeleta $`X^n = \operatorname{skeletonLT}(C, n + 1)`. For each $`n`-cell $`j`, let
$`(P_j, \partial P_j)` be the pullback of $`p` along the characteristic map of $`j`, relative to its
part over the boundary sphere ({name}`TauCeti.TopCat.cellDiskPullbackPair`). The projections
$`(P_j, \partial P_j) \longrightarrow (p^{-1}(X^n), p^{-1}(X^{n-1}))`
({name}`TauCeti.TopCat.cellDiskPullbackPairMap`) assemble into a chain map

$`\bigoplus_j N(P_j, \partial P_j) \longrightarrow N(p^{-1}(X^n), p^{-1}(X^{n-1}))`

of relative normalized cubical chain complexes, over any ring $`k`, and this map is a
quasi-isomorphism
({forward}`TauCeti.TopCat.quasiIso_sigmaDesc_cubicalChainComplexMap_cellDiskPullbackPairMap`). It is
the excision step that cuts the relative chains of consecutive stages of the filtration
$`E_n = p^{-1}(X^n)` into the relative chains over the single cells. For the based path fibration of
a CW complex, the relative chains over a single cell are quasi-isomorphic to a free module over the
chains on the loop space, so this is the form in which Brown's semi-free model of the path chains is
compared, one skeleton at a time, with the skeletal filtration of the path chains.

The statement on homology is
{name}`TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair`, for singular chains. It
transfers to cubical chains along the comparison of relative cubical and singular homology, in two
steps:

* the projection from the pullback $`(P, \partial P)` of $`p` to the disks of all $`n`-cells is a
  cubical quasi-isomorphism
  ({forward}`TauCeti.TopCat.quasiIso_cubicalChainComplexMap_cellPullbackPairMap`), the cubical form
  of {name}`TauCeti.TopCat.isIso_singularHomologyMap_cellPullbackPairMap`;
* $`(P, \partial P)` is the coproduct of the $`(P_j, \partial P_j)` in {name}`TopPair`
  ({name}`TauCeti.TopCat.isColimitCofanCellDiskPullbackPairι`), and relative cubical chains are
  additive up to quasi-isomorphism ({name}`TopPair.quasiIso_sigmaDesc_cubicalChainComplexMap`).

## Main results

* {forward}`TauCeti.TopCat.quasiIso_cubicalChainComplexMap_cellPullbackPairMap`: the projection
  $`N(P, \partial P) \longrightarrow N(p^{-1}(X^n), p^{-1}(X^{n-1}))` is a quasi-isomorphism.
* {forward}`TauCeti.TopCat.quasiIso_sigmaDesc_cubicalChainComplexMap_cellDiskPullbackPairMap`: the
  map $`\bigoplus_j N(P_j, \partial P_j) \longrightarrow N(p^{-1}(X^n), p^{-1}(X^{n-1}))` is a
  quasi-isomorphism.

## References

* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  Chapter II.
* W. S. Massey, _Singular Homology Theory_, GTM 70, Springer, 1980, Chapter VII.
-/

public section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (hp : serreFibrations p) (k : Type u) [Ring k]

include hp

variable (C) in
/-- *The pullback to the disks of the cells computes the relative cubical chains of a skeletal
pair.* For a Serre fibration {lean}`p`, the projection
$`(P, \partial P) \longrightarrow (p^{-1}(X^n), p^{-1}(X^{n-1}))` from the pullback of {lean}`p` to
the disks of the {lean}`n`-cells, relative to its part over their boundary spheres, induces a
quasi-isomorphism of relative normalized cubical chain complexes. -/
theorem quasiIso_cubicalChainComplexMap_cellPullbackPairMap (n : ℕ) :
    QuasiIso (TopPair.cubicalChainComplexMap k (cellPullbackPairMap p C n)) :=
  (quasiIso_iff _).2 fun q ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2
    (have := isIso_singularHomologyMap_cellPullbackPairMap C hp k n q
    TopPair.isIso_homologyMap_cubicalChainComplexMap_of_isIso _ q)

variable (C) in
/-- *The relative cubical chains of a skeletal pair of a Serre fibration are the sum of those over
the cells.* For a Serre fibration {lean}`p` over a relative CW complex, the chain map
$`\bigoplus_j N(P_j, \partial P_j) \longrightarrow N(p^{-1}(X^n), p^{-1}(X^{n-1}))`, given on the
summand of the {lean}`n`-cell $`j` by the projection from the pullback of {lean}`p` along its
characteristic map, relative to the part over the boundary sphere, is a quasi-isomorphism of
relative normalized cubical chain complexes. -/
theorem quasiIso_sigmaDesc_cubicalChainComplexMap_cellDiskPullbackPairMap (n : ℕ) :
    QuasiIso (Sigma.desc fun j : cell C n ↦
      TopPair.cubicalChainComplexMap k (cellDiskPullbackPairMap p C n j)) := by
  have := TopPair.quasiIso_sigmaDesc_cubicalChainComplexMap k
    (isColimitCofanCellDiskPullbackPairι p C n)
  have := quasiIso_cubicalChainComplexMap_cellPullbackPairMap C hp k n
  -- Each projection factors through the inclusion of its cell into the pullback over all cells.
  rw [show (Sigma.desc fun j : cell C n ↦
      TopPair.cubicalChainComplexMap k (cellDiskPullbackPairMap p C n j)) =
        (Sigma.desc fun j ↦ TopPair.cubicalChainComplexMap k (cellDiskPullbackPairι p C n j)) ≫
          TopPair.cubicalChainComplexMap k (cellPullbackPairMap p C n) by
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, cellDiskPullbackPairMap_def,
      TopPair.cubicalChainComplexMap_comp]]
  infer_instance

end TopCat

end TauCeti
