/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.SecondPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Naturality of the row $`q = 0` of the second page of the Serre spectral sequence

Let $`p : E \longrightarrow B` and $`p' : E' \longrightarrow B` be Serre fibrations,
$`f : E \longrightarrow E'` a map over $`B`, that is with $`f \gg p' = p`, and $`C \subseteq B` a
relative CW complex with skeleta $`X^n` and base $`D`. The map $`f` induces a morphism of Serre
spectral sequences ({name}`TauCeti.TopCat.serreSpectralSequenceMapOver`) and a morphism of the local
systems $`H_0(F) : b \mapsto H_0(p^{-1}(b); R)` and $`H_0(F')` of the path components of the fibres,
acting on the fibre over each point $`b` by the map induced by the restriction
$`p^{-1}(b) \longrightarrow p'^{-1}(b)` of $`f` ({name}`TauCeti.TopCat.serreFiberLocalSystemOnMap`).
This file shows that the identification of the row $`q = 0` of the second page with the homology of
$`C` relative to $`D` with coefficients in $`H_0(F)`,

$`E^2_{n,0} \cong H_n(C, D; H_0(F))`

({name}`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`), carries the
first morphism to the change of coefficients along the second
({forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`).
The fibres need not be path connected; when a fibre has several components, $`f` may identify or
permute them, and the map on the second page records this through the coefficients.

The proof follows the construction of the identification.

* *The fibre-class maps.* The fibre-class map
  $`H_n(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \longrightarrow H_n(X^n, X^{n-1}; H_0(F))` sends a simplex
  $`\sigma` to $`p \circ \sigma` with coefficient the class of the initial vertex of $`\sigma` in
  its fibre. Applied to $`f \circ \sigma` it gives $`p' \circ f \circ \sigma = p \circ \sigma` with
  coefficient the class of the image under $`f` of that vertex, which is the image of its class
  under the map of fibres ({forward}`TauCeti.TopCat.serreFiberClassMap_naturality`).
* *The first page.* Through the identification of the first page with the relative homology of
  consecutive preimages of skeleta, the morphism of spectral sequences is the map of pairs induced
  by $`f`, so the identification of $`E^1_{n,0}` with the cellular chains of $`C` with coefficients
  in $`H_0(F)` is natural ({forward}`TauCeti.TopCat.serreFiberClassFirstPageXIso_hom_naturality`).
* *The second page.* On the class of a cycle of the first page both composites are the class of the
  image of the cycle under the fibre-class map and the change of coefficients
  ({forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality`).
  The comparison of cellular homology with twisted singular homology is natural in the coefficient
  system ({name}`TauCeti.twistedCellularSingularHomologyIso_hom_naturality_coefficient`).

The spectral sequences are indexed as in {name}`TauCeti.filteredSpaceSpectralSequence`: the first
page is the page numbered $`2`, the second page is the page numbered $`3`, and the classical
position $`(n, 0)` is $`(a, b) = (1 - 2n, n - 1)`.

## Main results

* {forward}`TauCeti.TopCat.serreFiberClassMap_naturality`: the fibre-class maps are natural in maps
  over $`B`.
* {forward}`TauCeti.TopCat.serreFiberClassFirstPageXIso_hom_naturality`: so is the identification of
  the row $`q = 0` of the first page with cellular chains with coefficients in $`H_0(F)`.
* {forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality`,
  {forward}`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality`:
  so are the identifications of the row $`q = 0` of the second page with cellular homology and with
  twisted singular homology $`H_n(C, D; H_0(F))`.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Theorem 1.3 and the local-coefficient form of the homology spectral sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} [T2Space B]
  (C : Set B) {D : Set B} [RelCWComplex C D] (hp : serreFibrations p) (hp' : serreFibrations p')
  (R : Type u) [Ring R] (hf : f ≫ p' = p)

/-- The projection of the pair $`(p'^{-1}(X^n), p'^{-1}(X^{n-1}))` to the skeletal pair, precomposed
with the map of pairs induced by {lean}`f`, is the projection of $`(p^{-1}(X^n), p^{-1}(X^{n-1}))`,
since $`p' \circ f = p`. -/
private lemma preimagePairMap_comp_preimageSkeletonPairProj_fst (n : ℕ) :
    TopPair.Hom.fst (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n) ≫
        preimageSkeletonPairProj p' C n) =
      TopPair.Hom.fst (preimageSkeletonPairProj p C n) := by
  ext x
  apply Subtype.ext
  rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopCat.Hom.preimagePairMap_fst]
  -- Both projections read off the image in `B` of the underlying point.
  exact (congrArg p' (TopCat.Hom.coe_preimageMap_apply f hf _ x)).trans
    (ConcreteCategory.congr_hom hf x.val)

include hp hp' in
/-- *The fibre-class maps are natural in maps over the base.* For a map {lean}`f` over {lean}`B`
between Serre fibrations {lean}`p` and {lean}`p'`, the fibre-class maps
$`H_n(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \longrightarrow H_n(X^n, X^{n-1}; H_0(F))`
({name}`TauCeti.TopCat.serreFiberClassMap`) carry the map induced by {lean}`f` on the pairs of
consecutive preimages of skeleta to the change of coefficients along the morphism
{name}`TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems of $`H_0` of the fibres. -/
@[reassoc]
theorem serreFiberClassMap_naturality (n : ℕ) :
    TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n))
        (ModuleCat.of R R) n ≫ serreFiberClassMap p' hp' R C n =
      serreFiberClassMap p hp R C n ≫
        twistedCellularChainGroupCoefficientMap C
          (serreFiberLocalSystemOnMap C R hp hp' hf 0) n := by
  rw [serreFiberClassMap_def, serreFiberClassMap_def, twistedCellularChainGroupCoefficientMap_def]
  -- The skeletal system lives on `skeletonObj C (n + 1)`, the ambient space of the skeletal pair
  -- only up to unfolding, so the rewriting lemmas are applied in term mode.
  refine (TopPair.singularHomologyMap_comp_sectionHomologyMap _ _ _ _ n).trans <|
    (TopPair.sectionHomologyMap_congr _ _
      (preimagePairMap_comp_preimageSkeletonPairProj_fst C hf n) n).trans <|
    Eq.trans ?_ (TopPair.sectionHomologyMap_comp_twistedHomologyCoefficientMap _ _ _ _ n).symm
  refine congrArg (TopPair.sectionHomologyMap _ _ · n) (NatTrans.ext (funext fun x ↦ ?_))
  -- `erw` throughout: the composites pass through the skeletal system on
  -- `skeletonObj C (n + 1)`, which `rw` cannot match against the pulled-back systems.
  erw [NatTrans.comp_app, NatTrans.comp_app, TopPair.pullbackSection_app, eqToHom_app,
    serreSkeletonFiberClassSection_app, serreSkeletonFiberClassSection_app,
    LocalCoefficientSystem.pullback_map_app, LocalCoefficientSystem.pullback_map_app,
    serreFiberLocalSystemOnMap_app]
  -- The map of pairs induced by `f` sends `x` to `f x`.
  have hx : (TopPair.Hom.fst (TopCat.Hom.preimagePairMap f hf
      (skeletonLT_subset_skeletonLT_succ C n)) x.as).val = f x.as.val := by
    rw [TopCat.Hom.preimagePairMap_fst]
    exact TopCat.Hom.coe_preimageMap_apply f hf _ x.as
  -- Both sides are the class of the point `f x` of `E'` in its fibre over `p x`; on the right it is
  -- the image of the class of `x` under the map of fibres induced by `f`.
  refine (singularHomology₀Section_comp_serreFiberLocalSystemObjIso_inv_comp_eqToHom hp'
    (ModuleCat.of R R) ?_ _ (f.preimageMap hf {p x.as.val} ⟨x.as.val, rfl⟩) ?_ _).trans ?_
  · exact (congrArg p' hx).trans (ConcreteCategory.congr_hom hf x.as.val)
  · exact hx.trans (TopCat.Hom.coe_preimageMap_apply f hf {p x.as.val} ⟨x.as.val, rfl⟩).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)).symm
  exact (singularHomology₀Section_naturality_assoc _ _ _ _).symm

include hp hp' in
/-- *The row $`q = 0` of the first page is natural in maps over the base.* For a map {lean}`f` over
{lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, the identifications
$`E^1_{n,0} \cong H_n(X^n, X^{n-1}; H_0(F))` of {name}`TauCeti.TopCat.serreFiberClassFirstPageXIso`,
through the fibre-class maps, carry the morphism of Serre spectral sequences induced by {lean}`f` to
the change of coefficients along the morphism {name}`TauCeti.TopCat.serreFiberLocalSystemOnMap` of
the local systems of $`H_0` of the fibres. -/
@[reassoc]
theorem serreFiberClassFirstPageXIso_hom_naturality (n : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = n - 1)
    (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequenceMapOver C R hf).hom 2 le_rfl).f pq ≫
        (serreFiberClassFirstPageXIso C hp' R n pq hb ha).hom =
      (serreFiberClassFirstPageXIso C hp R n pq hb ha).hom ≫
        twistedCellularChainGroupCoefficientMap C
          (serreFiberLocalSystemOnMap C R hp hp' hf 0) n := by
  -- Read the morphism as the map of the pairs of preimages of skeleta, then use the naturality of
  -- the fibre-class maps.
  rw [serreFiberClassFirstPageXIso_hom, serreFiberClassFirstPageXIso_hom,
    serreSpectralSequenceMapOver_f_comp_firstPageXIso_hom_comp_eqToHom_assoc C R hf n n pq hb ha,
    serreFiberClassMap_naturality C hp hp' R hf n, Category.assoc, Category.assoc]

include hp hp' in
/-- *The row $`q = 0` of the second page, as cellular homology, is natural in maps over the base.*
For a map {lean}`f` over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, the
identifications of $`E^2_{n,0}` with the cellular homology of {lean}`C` with coefficients in
$`H_0(F)` ({name}`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedCellularHomology`) carry
the morphism of Serre spectral sequences induced by {lean}`f` to the map of cellular homology
induced by the morphism {name}`TauCeti.TopCat.serreFiberLocalSystemOnMap` of the local systems of
$`H_0` of the fibres. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequenceMapOver C R hf).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXIsoTwistedCellularHomology C hp' R n pq hb ha).hom =
      (serreSpectralSequenceSecondPageXIsoTwistedCellularHomology C hp R n pq hb ha).hom ≫
        HomologicalComplex.homologyMap (twistedCellularChainComplexCoefficientMap C
          (serreFiberLocalSystemOnMap C R hp hp' hf 0)) n := by
  -- Both sides are compared on the classes of the cycles of the first page.
  rw [← cancel_epi (((serreSpectralSequence C p R).page 2 le_rfl).homologyπ pq ≫
    ((serreSpectralSequence C p R).iso 2 3 pq rfl le_rfl).hom), Category.assoc, Category.assoc,
    ← (serreSpectralSequenceMapOver C R hf).comm_assoc 2 3 pq rfl le_rfl,
    HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom,
    homologyπ_comp_serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_assoc,
    HomologicalComplex.homologyπ_naturality]
  simp only [← Category.assoc]
  congr 1
  -- On cycles, this is the naturality of the first-page identification.
  rw [← cancel_mono ((twistedCellularChainComplex C (serreFiberLocalSystemOn C R hp' 0)).iCycles n)]
  simp [serreFiberClassFirstPageXIso_hom_naturality_assoc C hp hp' R hf n pq hb ha]

include hp hp' in
/-- *The row $`q = 0` of the second page is natural in maps over the base.* Let {lean}`f` be a map
over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, and $`C \subseteq B` a relative CW
complex with base {lean}`D`. The identifications $`E^2_{n,0} \cong H_n(C, D; H_0(F))` of the row
$`q = 0` of the second page with the homology of {lean}`C` relative to {lean}`D` with coefficients
in the local system of $`H_0` of the fibres
({name}`TauCeti.TopCat.serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology`) carry the
morphism of Serre spectral sequences induced by {lean}`f` to the change of coefficients along the
morphism {name}`TauCeti.TopCat.serreFiberLocalSystemOnMap`, which acts on the fibre over each point
$`b` of {lean}`C` by the map $`H_0(p^{-1}(b); R) \longrightarrow H_0(p'^{-1}(b); R)` induced by
{lean}`f`. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom_naturality (n : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) :
    ((serreSpectralSequenceMapOver C R hf).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp' R n pq hb ha).hom =
      (serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology C hp R n pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          (serreFiberLocalSystemOnMap C R hp hp' hf 0) n := by
  rw [serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom,
    serreSpectralSequenceSecondPageXRowZeroIsoTwistedHomology_hom,
    serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality_assoc C hp hp' R hf,
    twistedCellularSingularHomologyIso_hom_naturality_coefficient, Category.assoc]

end TauCeti.TopCat
