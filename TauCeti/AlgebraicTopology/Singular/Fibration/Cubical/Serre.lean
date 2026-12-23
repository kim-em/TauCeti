/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.FilteredSpace
public import TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre spectral sequence on cubical chains

Let $`p : E \longrightarrow B` be a map and $`C \subseteq B` a relative CW complex. Filtering the
normalized cubical chains of $`E` by those of the preimages $`p^{-1}(C^i)` of the skeleta gives the
*Serre spectral sequence on cubical chains*
({forward}`TauCeti.TopCat.cubicalSerreSpectralSequence`), the form in which Serre originally built
it and in which it meets the chains on Moore loop spaces, which are cubical because the cubical
cross product is strictly associative. Its abutment in degree $`-n` is the cubical homology
$`H_n(E)` ({name}`TauCeti.chainFiltrationAbutmentIso`).

A map over a cellular map of bases acts on this spectral sequence by the induced map of normalized
cubical chains on total spaces ({forward}`TauCeti.TopCat.cubicalSerreSpectralSequenceMap`, the
cubical counterpart of
{name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.Naturality")}`TauCeti.TopCat.serreSpectralSequenceMap`).

The comparison of simplicial and cubical chains is an isomorphism from the simplicial Serre spectral
sequence {name}`TauCeti.TopCat.serreSpectralSequence` onto the cubical one on every page $`r \ge 2`
({name}`TauCeti.isIso_singularToCubicalSpectralSequenceMap_hom_f`, an instance of the comparison for
any filtered space). Through it, the computations of the simplicial Serre spectral sequence of a
Serre fibration hold on cubical chains:

* *First quadrant.* The object at $`(a, b)` on the first page (numbered $`2`) vanishes when
  $`0 \le a + 2b` ({forward}`TauCeti.TopCat.isZero_cubicalSerreSpectralSequence_page_two_X`).
* *First page.* The object at $`(a, b)`, with $`b = k - 1` and $`a + b = -(q + k)`, is the direct
  sum $`\bigoplus_j H_q(p^{-1}(\chi_j(0)); R)` over the $`k`-cells $`j` of $`C` of the homology of
  the fibre over the centre of the cell
  ({forward}`TauCeti.TopCat.cubicalSerreSpectralSequenceFirstPageXIsoSigma`).

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* W. S. Massey, _Singular Homology Theory_, GTM 70, Springer, 1980, Chapter VII.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

section Defs

variable {E B : _root_.TopCat.{u}} [T2Space B]

/-- *The Serre spectral sequence on cubical chains* of $`p : E \longrightarrow B` over a relative CW
complex $`C \subseteq B`, with coefficients in {lean}`R`: the spectral sequence
{name}`TauCeti.cubicalFilteredSpaceSpectralSequence` of the filtration of the normalized cubical
chains of {lean}`E` by those of the preimages $`p^{-1}(C^i)` of the skeleta
({name}`TauCeti.preimageSkeleton`). -/
abbrev cubicalSerreSpectralSequence (C : Set B) {D : Set B} [RelCWComplex C D] (p : E ⟶ B)
    (R : Type u) [Ring R] :=
  cubicalFilteredSpaceSpectralSequence R (monotone_preimageSkeleton (C := C) p)

end Defs

section Maps

open Set

variable {E E' B : _root_.TopCat.{u}} [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]
  {p : E ⟶ B} {f : E ⟶ E'}

section Cellular

variable {B' : _root_.TopCat.{u}} [T2Space B'] (C' : Set B') {D' : Set B'} [RelCWComplex C' D']
  {p' : E' ⟶ B'} {g : B ⟶ B'} (R : Type u) [Ring R]

/-- The map of cubical Serre spectral sequences induced by a map over a cellular map {lean}`g`,
using the preimages of the skeleta as filtrations. No fibration hypothesis is needed. -/
abbrev cubicalSerreSpectralSequenceMap (hfg : f ≫ p' = p ≫ g)
    (hg : ∀ n : ℕ, MapsTo g (skeletonLT C n) (skeletonLT C' n)) :
    cubicalSerreSpectralSequence C p R ⟶ cubicalSerreSpectralSequence C' p' R :=
  cubicalFilteredSpaceSpectralSequenceMap R (monotone_preimageSkeleton p)
    (monotone_preimageSkeleton p') f
    (mapsTo_preimageSkeleton_of_mapsTo_skeletonLT
      (by rw [← TopCat.coe_comp, hfg, TopCat.coe_comp]) hg)

end Cellular

variable {p' : E' ⟶ B} (R : Type u) [Ring R]

/-- A map of total spaces over the same base induces a map of cubical Serre spectral sequences. -/
abbrev cubicalSerreSpectralSequenceMapOver (hf : f ≫ p' = p) :
    cubicalSerreSpectralSequence C p R ⟶ cubicalSerreSpectralSequence C p' R :=
  cubicalSerreSpectralSequenceMap C C R (g := 𝟙 B) (hf.trans (Category.comp_id p).symm)
    fun _ ↦ by rw [TopCat.coe_id]; exact mapsTo_id _

end Maps

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]
  (R : Type u) [Ring R]

variable (hp : serreFibrations p)
include hp

variable (C) in
/-- *The Serre spectral sequence on cubical chains is a first-quadrant spectral sequence.* For a
Serre fibration {lean}`p`, the object at {lean}`pq` $`= (a, b)` on the first page (numbered $`2`)
vanishes when $`0 \le a + 2b`. -/
theorem isZero_cubicalSerreSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h : 0 ≤ pq.1 + 2 * pq.2) :
    IsZero (((cubicalSerreSpectralSequence C p R).page 2).X pq) :=
  (isZero_serreSpectralSequence_page_two_X hp R C pq h).of_iso
    (singularCubicalSpectralSequencePageXIso R (monotone_preimageSkeleton (C := C) p) 2 le_rfl
      pq).symm

variable (C) in
/-- *The first page of the Serre spectral sequence on cubical chains.* For a Serre fibration
$`p : E \longrightarrow B` and a relative CW complex $`C \subseteq B`, the object of the first page
(numbered $`2`) at {lean}`pq` $`= (a, b)`, with $`b = k - 1` and $`a + b = -(q + k)`, is the direct
sum $`\bigoplus_j H_q(p^{-1}(\chi_j(0)); R)` over the {lean}`k`-cells $`j` of {lean}`C`. -/
def cubicalSerreSpectralSequenceFirstPageXIsoSigma (k q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = k - 1)
    (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((cubicalSerreSpectralSequence C p R).page 2).X pq ≅
      ∐ fun j : cell C k ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (p ⁻¹' {map k j 0} : Set E)) :=
  (singularCubicalSpectralSequencePageXIso R (monotone_preimageSkeleton (C := C) p) 2 le_rfl
      pq).symm ≪≫ serreSpectralSequenceFirstPageXIsoSigma C hp R k q pq hb ha

variable (C) in
/-- The first-page map first compares with simplicial chains and then takes the simplicial
cell decomposition. -/
lemma cubicalSerreSpectralSequenceFirstPageXIsoSigma_hom (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    (cubicalSerreSpectralSequenceFirstPageXIsoSigma C R hp k q pq hb ha).hom =
      (singularCubicalSpectralSequencePageXIso R (monotone_preimageSkeleton (C := C) p) 2 le_rfl
        pq).inv ≫ (serreSpectralSequenceFirstPageXIsoSigma C hp R k q pq hb ha).hom :=
  (rfl)

end TopCat

end TauCeti
