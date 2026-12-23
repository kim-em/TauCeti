/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.CellularChains
import scripts.DocRoles

set_option doc.verso true

/-!
# The first differential of the Serre spectral sequence, one pair of cells at a time

Let $`p : E \longrightarrow B` be a Serre fibration and $`C \subseteq B` a relative CW complex with
skeleta $`X^n`. The first page of the Serre spectral sequence of $`p` is identified with the
cellular chains of $`C` with coefficients in the local system of fibre homology $`H_q(F)`,

$`E^1_{n,q} = H_{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \cong H_n(X^n, X^{n-1}; H_q(F))`

({name}`TauCeti.TopCat.serreChainsIso`). The classical computation $`E^2_{n,q} \cong H_n(B; H_q(F))`
of the second page asks that this identification carry the first differential, the connecting
morphism of the triple $`(p^{-1}(X^{n+1}), p^{-1}(X^n), p^{-1}(X^{n-1}))`, to the cellular
differential with coefficients in $`H_q(F)`. This file reduces that comparison to one statement for
each $`(n + 1)`-cell $`j` and each $`n`-cell $`i`, read along the fibre over the centre $`b` of $`i`
({forward}`TauCeti.TopCat.singularHomologyδ_comp_serreChainsIso_hom_eq_iff`):

* on the first page, the contribution $`H_{q+n+1}(P_j, \partial P_j; R)` of $`j`, followed by the
  first differential and the localization
  $`H_{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \longrightarrow H_{q+n}(p^{-1}(X^n), p^{-1}(X^n \setminus \{b\}); R)`
  along the fibre over $`b`;
* on the cellular chains, the contribution $`H_{n+1}(D^{n+1}, S^n; \chi_j^* H_q(F))` of $`j`,
  followed by the cellular differential and the localization
  $`H_n(X^n, X^{n-1}; H_q(F)) \longrightarrow H_n(X^n, X^n \setminus \{b\}; H_q(F))` at $`b`;

and the two composites are compared through the identifications of the contributions
({name}`TauCeti.TopCat.cellDiskPullbackPairTwistedIso`) and of the local homology groups
({name}`TauCeti.TopCat.serreLocalHomologyIso`). The first differential corresponds to the cellular
differential exactly when the two composites agree for every such pair of cells. The contributions
of the $`(n + 1)`-cells exhaust the source, and the localizations at the centres of the $`n`-cells
detect morphisms into the cellular chains ({name}`TauCeti.twistedCellularChainGroup_hom_ext`), so
this is the coefficient of $`i` in the differential of $`j`, on both sides.

This file does not prove that the composites agree. The row $`q = 0` is compared with the cellular
differential with coefficients in $`H_0(F)` through the fibre-class maps
({name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents")}`TauCeti.TopCat.singularHomologyδ_comp_serreFiberClassMap`),
which have no analogue in positive fibre degree. Out of the $`1`-cells, the first differential is
identified with the cellular differential in every fibre degree
({name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.LocalCoefficients")}`TauCeti.TopCat.singularHomologyδ_comp_serreZeroChainsIso_hom`),
through an identification
{name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.LocalCoefficients")}`TauCeti.TopCat.serreOneChainsIso`
of $`E^1_{1,q}` with the cellular $`1`-chains that is built from the connecting maps of the pairs
over the $`1`-cells rather than from {name (full := TauCeti.TopCat.serreChainsIso)}`serreChainsIso`.

## Main results

* {forward}`TauCeti.TopCat.singularHomologyδ_comp_serreChainsIso_hom_eq_iff`: the first differential
  of the Serre spectral sequence corresponds to the cellular differential with coefficients in the
  fibre homology exactly when it does so on the contribution of every $`(n + 1)`-cell, read along
  the fibre over the centre of every $`n`-cell.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, the proof of Theorem 1.3 (the second page with local coefficients).
-/

public section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (hp : serreFibrations p) (R : Type u) [Ring R]

variable (C) in
/-- *The first differential of the Serre spectral sequence is the cellular differential exactly when
it is so cell by cell.* The connecting morphism of the triple
$`(p^{-1}(X^{n+1}), p^{-1}(X^n), p^{-1}(X^{n-1}))` corresponds under
{name}`TauCeti.TopCat.serreChainsIso` to the cellular differential with coefficients in the fibre
homology $`H_q(F)` exactly when, for every $`(n + 1)`-cell $`j` and every {lean}`n`-cell $`i` with
centre $`b`, the two ways of reading the differential of the contribution of $`j` along the fibre
over $`b` agree: through the first differential and the localization along the fibre over $`b`, and
through the cellular differential and the localization of cellular chains at $`b`, the contributions
and local homology groups being identified by {name}`TauCeti.TopCat.cellDiskPullbackPairTwistedIso`
and {name}`TauCeti.TopCat.serreLocalHomologyIso`. -/
theorem singularHomologyδ_comp_serreChainsIso_hom_eq_iff (n q : ℕ) :
    (preimageSkeletonTriple p C n).singularHomologyδ (ModuleCat.of R R) (q + (n + 1)) (q + n)
          rfl ≫ (serreChainsIso C hp R n q).hom =
        (serreChainsIso C hp R (n + 1) q).hom ≫
          twistedCellularDifferential C (serreFiberLocalSystemOn C R hp q) n ↔
      ∀ (j : cell C (n + 1)) (i : cell C n) (x : skeletonObj C (n + 1))
        (hx : (x : B) = map n i 0),
        (cellDiskPullbackPair p C (n + 1) j).singularHomologyMap
            (cellDiskPullbackPairMap p C (n + 1) j) (ModuleCat.of R R) (q + (n + 1)) ≫
          (preimageSkeletonTriple p C n).singularHomologyδ (ModuleCat.of R R) (q + (n + 1))
            (q + n) rfl ≫
          (preimageSkeletonPair p C n).singularHomologyMap
            (preimageSkeletonPairToComplFiber p C n (map_zero_notMem_skeletonLT i))
            (ModuleCat.of R R) (q + n) ≫
          (serreLocalHomologyIso C hp R n q i x hx).hom =
        (cellDiskPullbackPairTwistedIso hp R (n + 1) q j).hom ≫
          TopPair.twistedHomologyMap (characteristicCellPairMap C j)
            (skeletonSystem C (serreFiberLocalSystemOn C R hp q) (n + 1 + 1)) (n + 1) ≫
          twistedCellularDifferential C (serreFiberLocalSystemOn C R hp q) n ≫
          twistedCellularChainLocalization C (serreFiberLocalSystemOn C R hp q) x
            (hx ▸ map_zero_notMem_skeletonLT i) := by
  -- The codomain of the localization of cellular chains is typed through the ambient space of a
  -- pair, which `rw` cannot see through, so the equations are chained by `congrArg` and `trans`.
  constructor
  · intro h j i x hx
    exact (congrArg (_ ≫ _ ≫ ·)
      (serreChainsIso_hom_comp_twistedCellularChainLocalization C hp R n q i x hx).symm).trans
        ((congrArg (_ ≫ ·) ((reassoc_of% h) _)).trans
          (singularHomologyMap_cellDiskPullbackPairMap_comp_serreChainsIso_hom_assoc C hp R
            (n + 1) q j _))
  · intro h
    refine (isColimitCofanSingularHomologyPreimageSkeletonPair C hp R (n + 1)
      (q + (n + 1))).hom_ext fun ⟨j⟩ ↦ ?_
    refine twistedCellularChainGroup_hom_ext C (serreFiberLocalSystemOn C R hp q)
      fun i x hx ↦ ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
    refine (congrArg (_ ≫ _ ≫ ·)
      (serreChainsIso_hom_comp_twistedCellularChainLocalization C hp R n q i x hx)).trans ?_
    refine (h j i x hx).trans ?_
    refine (singularHomologyMap_cellDiskPullbackPairMap_comp_serreChainsIso_hom_assoc C hp R
      (n + 1) q j _).symm.trans ?_
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _).symm

end TopCat

end TauCeti
