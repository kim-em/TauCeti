/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Comparison
public import TauCeti.AlgebraicTopology.Singular.Fibration.ArbitraryBase
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre spectral sequence in cubical singular chains

The Serre spectral sequence of a map $`p : E \longrightarrow B` over a relative CW complex
$`C \subseteq B` ({name}`TauCeti.TopCat.serreSpectralSequence`) is the spectral sequence of the
filtration of the simplicial singular chains of $`E` by those of the preimages of the skeleta.
Filtering the normalized cubical singular chains of $`E` in the same way gives the cubical Serre
spectral object ({forward}`TauCeti.TopCat.cubicalSerreSpectralObject`), and the comparison of
simplicial and cubical singular chains, as a morphism of filtered complexes, identifies the two
spectral objects ({forward}`TauCeti.TopCat.serreSpectralObjectIsoCubical`, an instance of
{name}`TauCeti.chainFiltrationSpectralObjectIso`). So the Serre spectral sequence, its pages, its
abutment and the filtration of its abutment are all computed by cubical chains.

For a Serre fibration, the abutment and the first page of the Serre spectral sequence of a base
change along any $`g : B' \longrightarrow B` are then read in normalized cubical singular homology
of the total space and of the fibres. Over an arbitrary base, the Serre spectral sequence is that of
the pullback to the CW approximation ({name}`TopCat.Hom.arbitraryBaseSerreSpectralSequence`), so the
same holds.

## Main definitions

* {forward}`TauCeti.TopCat.cubicalSerreSpectralObject`: the spectral object of the filtration of the
  normalized cubical chains of $`E` by those of the preimages of the skeleta of $`C`.
* {forward}`TauCeti.TopCat.serreSpectralObjectIsoCubical`: the Serre spectral object is isomorphic
  to its cubical version.
* {forward}`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIsoCubical`,
  {forward}`TauCeti.TopCat.serreSpectralSequencePullbackFirstPageXIsoSigmaCubical`: the abutment and
  the first page of the Serre spectral sequence of a base change, in cubical singular homology.
* {forward}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIsoCubical`: for a Serre fibration, the
  abutment in degree $`-n` is the normalized cubical singular homology $`H^{\square}_n(E; R)` of the
  total space.
* {forward}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical`: the object
  of the first page at the position of $`E^1_{k,q}` is the sum, over the $`k`-cells of the CW
  approximation of $`B`, of the normalized cubical singular homology $`H^{\square}_q` of the fibre
  over the image of the centre of the cell.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* W. S. Massey, _Singular Homology Theory_, Graduate Texts in Mathematics 70, Springer, 1980,
  Chapter II.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TauCeti

namespace TopCat

section SpectralObject

variable {E B : _root_.TopCat.{u}} [T2Space B]

/-- *The cubical Serre spectral object* of $`p : E \longrightarrow B` over a relative CW complex
$`C \subseteq B`, with coefficients in {lean}`R`: the spectral object of the filtration of the
normalized cubical singular chains of {lean}`E` by those of the preimages $`p^{-1}(C^i)` of the
skeleta. -/
abbrev cubicalSerreSpectralObject (C : Set B) {D : Set B} [RelCWComplex C D] (p : E ⟶ B)
    (R : Type u) [Ring R] :=
  CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
    (monotone_chainFiltration (normalizedCubicalChainComplex R)
      (monotone_preimageSkeleton (C := C) p)))

/-- *The Serre spectral sequence is computed by cubical chains.* The Serre spectral object of
$`p : E \longrightarrow B` over a relative CW complex $`C \subseteq B`, built from simplicial
singular chains, is isomorphic to the cubical Serre spectral object, through the comparison of
simplicial and cubical singular chains. -/
def serreSpectralObjectIsoCubical (C : Set B) {D : Set B} [RelCWComplex C D] (p : E ⟶ B)
    (R : Type u) [Ring R] :
    serreSpectralObject C p R ≅ cubicalSerreSpectralObject C p R :=
  chainFiltrationSpectralObjectIso (singularToCubical R) (monotone_preimageSkeleton (C := C) p)

/-- The isomorphism {name}`TauCeti.TopCat.serreSpectralObjectIsoCubical` is the morphism of spectral
objects induced by the comparison {name}`TauCeti.singularToCubical`, as a morphism of filtered
complexes. -/
@[simp]
lemma serreSpectralObjectIsoCubical_hom (C : Set B) {D : Set B} [RelCWComplex C D] (p : E ⟶ B)
    (R : Type u) [Ring R] :
    (serreSpectralObjectIsoCubical C p R).hom =
      CochainComplex.spectralObjectMap (chainFiltrationMap (singularToCubical R)
        (monotone_preimageSkeleton (C := C) p) (monotone_preimageSkeleton (C := C) p) (𝟙 E)
        fun _ _ hx ↦ hx) :=
  chainFiltrationSpectralObjectIso_hom _ _

end SpectralObject

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) (R : Type u) [Ring R]

include hp

section Pullback

variable {B' : _root_.TopCat.{u}} [T2Space B'] {C D : Set B'} [RelCWComplex C D]

variable (C) in
/-- *The abutment of the Serre spectral sequence of a base change in cubical singular homology.* Let
$`p : E \longrightarrow B` be a Serre fibration, $`g : B' \longrightarrow B` a weak homotopy
equivalence and $`C \subseteq B'` a relative CW complex. The abutment in degree $`-n` of the Serre
spectral sequence over {lean}`C` of the base change $`B' \times_B E \longrightarrow B'` is the
normalized cubical singular homology $`H^{\square}_n(E; R)`: the isomorphism
{name}`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIso` with simplicial singular homology,
followed by the comparison {name}`TauCeti.singularCubicalHomologyIso`. -/
def serreSpectralObjectPullbackAbutmentIsoCubical {g : B' ⟶ B}
    (hg : g.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    (serreSpectralObject C (_root_.TopCat.pullbackFst g p) R).abutment (-n) ≅
      ((normalizedCubicalChainComplex R).obj E).homology n :=
  serreSpectralObjectPullbackAbutmentIso hp R C hg n ≪≫ singularCubicalHomologyIso R E n

/-- The isomorphism {name}`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIsoCubical` is the
abutment isomorphism with simplicial singular homology, followed by the map induced on homology by
the comparison {name}`TauCeti.singularToCubical`. -/
@[reassoc]
lemma serreSpectralObjectPullbackAbutmentIsoCubical_hom {g : B' ⟶ B}
    (hg : g.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    (serreSpectralObjectPullbackAbutmentIsoCubical hp R C hg n).hom =
      (serreSpectralObjectPullbackAbutmentIso hp R C hg n).hom ≫
        HomologicalComplex.homologyMap ((singularToCubical R).app E) n :=
  congrArg ((serreSpectralObjectPullbackAbutmentIso hp R C hg n).hom ≫ ·)
    (singularCubicalHomologyIso_hom (k := R) E n)

/-- The inverse of {name}`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIsoCubical` is the map
induced on homology by the comparison {name}`TauCeti.cubicalToSingular`, followed by the inverse of
the abutment isomorphism with simplicial singular homology. -/
@[reassoc]
lemma serreSpectralObjectPullbackAbutmentIsoCubical_inv {g : B' ⟶ B}
    (hg : g.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    (serreSpectralObjectPullbackAbutmentIsoCubical hp R C hg n).inv =
      HomologicalComplex.homologyMap ((cubicalToSingular R).app E) n ≫
        (serreSpectralObjectPullbackAbutmentIso hp R C hg n).inv :=
  congrArg (· ≫ (serreSpectralObjectPullbackAbutmentIso hp R C hg n).inv)
    (singularCubicalHomologyIso_inv (k := R) E n)

variable (C) in
/-- *The first page of the Serre spectral sequence of a base change in cubical singular homology.*
Let $`p : E \longrightarrow B` be a Serre fibration, $`g : B' \longrightarrow B` a map and
$`C \subseteq B'` a relative CW complex. The object of the first page (numbered $`2`) of the Serre
spectral sequence over {lean}`C` of the base change $`B' \times_B E \longrightarrow B'` at
$`pq = (a, b)`, with $`b = k - 1` and $`a + b = -(q + k)`, is
$`\bigoplus_j H^{\square}_q(p^{-1}(g(\chi_j(0))); R)`, the sum of the normalized cubical singular
homology of the fibres of {lean}`p` over the images under {lean}`g` of the centres of the
{lean}`k`-cells $`j` of {lean}`C`. -/
def serreSpectralSequencePullbackFirstPageXIsoSigmaCubical (g : B' ⟶ B) (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X pq ≅
      ∐ fun j : cell C k ↦
        ((normalizedCubicalChainComplex R).obj (p.fiber (g (map k j 0)))).homology q :=
  serreSpectralSequencePullbackFirstPageXIsoSigma hp R C g k q pq hb ha ≪≫
    Sigma.mapIso fun _ ↦ singularCubicalHomologyIso R _ q

/-- The isomorphism {name}`TauCeti.TopCat.serreSpectralSequencePullbackFirstPageXIsoSigmaCubical` is
the first-page isomorphism with simplicial singular homology of the fibres, followed on each summand
by the map induced on homology by the comparison {name}`TauCeti.singularToCubical`. -/
@[reassoc]
lemma serreSpectralSequencePullbackFirstPageXIsoSigmaCubical_hom (g : B' ⟶ B) (k q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    (serreSpectralSequencePullbackFirstPageXIsoSigmaCubical hp R C g k q pq hb ha).hom =
      (serreSpectralSequencePullbackFirstPageXIsoSigma hp R C g k q pq hb ha).hom ≫
        Limits.Sigma.map fun _ ↦ HomologicalComplex.homologyMap ((singularToCubical R).app _) q :=
  congrArg ((serreSpectralSequencePullbackFirstPageXIsoSigma hp R C g k q pq hb ha).hom ≫ ·)
    (sigmaMapIso_singularCubicalHomologyIso_hom R _ q)

/-- On the summand of the {lean}`k`-cell {lean}`j`, the inverse of
{name}`TauCeti.TopCat.serreSpectralSequencePullbackFirstPageXIsoSigmaCubical` is the map induced on
homology by the comparison {name}`TauCeti.cubicalToSingular`, followed by the inverse of the
first-page isomorphism with simplicial singular homology. -/
@[reassoc]
lemma ι_serreSpectralSequencePullbackFirstPageXIsoSigmaCubical_inv (g : B' ⟶ B) (k q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) (j : cell C k) :
    Sigma.ι _ j ≫
        (serreSpectralSequencePullbackFirstPageXIsoSigmaCubical hp R C g k q pq hb ha).inv =
      HomologicalComplex.homologyMap ((cubicalToSingular R).app (p.fiber (g (map k j 0)))) q ≫
        Sigma.ι (fun j : cell C k ↦
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
            (ModuleCat.of R R)).obj (p.fiber (g (map k j 0)))) j ≫
        (serreSpectralSequencePullbackFirstPageXIsoSigma hp R C g k q pq hb ha).inv :=
  (congrArg (Sigma.ι _ j ≫ · ≫ _) (sigmaMapIso_singularCubicalHomologyIso_inv R _ q)).trans
    (Sigma.ι_map_assoc _ j _)

end Pullback

/-- *The abutment of the Serre spectral sequence in cubical singular homology.* For a Serre
fibration $`p : E \longrightarrow B`, the abutment in degree $`-n` of the Serre spectral sequence
over an arbitrary base is the normalized cubical singular homology $`H^{\square}_n(E; R)` of the
total space: the isomorphism {name}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso` with simplicial
singular homology, followed by the comparison {name}`TauCeti.singularCubicalHomologyIso`. -/
def arbitraryBaseSerreAbutmentIsoCubical (n : ℕ) :
    (p.arbitraryBaseSerreSpectralObject R).abutment (-n) ≅
      ((normalizedCubicalChainComplex R).obj E).homology n :=
  -- Not stated as the case of `serreSpectralObjectPullbackAbutmentIsoCubical`: the definition of
  -- `arbitraryBaseSerreAbutmentIso` as its pullback version is not exposed outside its file.
  arbitraryBaseSerreAbutmentIso hp R n ≪≫ singularCubicalHomologyIso R E n

/-- The isomorphism {name}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIsoCubical` is the abutment
isomorphism with simplicial singular homology, followed by the map induced on homology by the
comparison {name}`TauCeti.singularToCubical`. -/
@[reassoc]
lemma arbitraryBaseSerreAbutmentIsoCubical_hom (n : ℕ) :
    (arbitraryBaseSerreAbutmentIsoCubical hp R n).hom =
      (arbitraryBaseSerreAbutmentIso hp R n).hom ≫
        HomologicalComplex.homologyMap ((singularToCubical R).app E) n :=
  congrArg ((arbitraryBaseSerreAbutmentIso hp R n).hom ≫ ·)
    (singularCubicalHomologyIso_hom (k := R) E n)

/-- The inverse of {name}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIsoCubical` is the map induced on
homology by the comparison {name}`TauCeti.cubicalToSingular`, followed by the inverse of the
abutment isomorphism with simplicial singular homology. -/
@[reassoc]
lemma arbitraryBaseSerreAbutmentIsoCubical_inv (n : ℕ) :
    (arbitraryBaseSerreAbutmentIsoCubical hp R n).inv =
      HomologicalComplex.homologyMap ((cubicalToSingular R).app E) n ≫
        (arbitraryBaseSerreAbutmentIso hp R n).inv :=
  congrArg (· ≫ (arbitraryBaseSerreAbutmentIso hp R n).inv)
    (singularCubicalHomologyIso_inv (k := R) E n)

/-- *The first page of the Serre spectral sequence in cubical singular homology.* For a Serre
fibration $`p : E \longrightarrow B`, the object of the first page (numbered $`2`) at
$`pq = (a, b)`, with $`b = k - 1` and $`a + b = -(q + k)`, is the direct sum
$`\bigoplus_j H^{\square}_q(p^{-1}(f(\chi_j(0))); R)` of the normalized cubical singular homology of
the fibres over the images of the centres of the {lean}`k`-cells $`j` of the CW approximation
$`f : \Gamma B \longrightarrow B`. In the classical indexing this is $`E^1_{k,q}`. -/
def arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 2).X pq ≅
      ∐ fun j : cell (univ : Set (sigmaCWApproximation B)) k ↦
        ((normalizedCubicalChainComplex R).obj
          (p.fiber (sigmaCWApproximationMap B (map k j 0)))).homology q :=
  -- Built from `arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma`, whose definition as the
  -- pullback version is not exposed outside its file.
  arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp R k q pq hb ha ≪≫
    Sigma.mapIso fun _ ↦ singularCubicalHomologyIso R _ q

/-- The isomorphism
{name}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical` is the first-page
isomorphism with simplicial singular homology of the fibres, followed on each summand by the map
induced on homology by the comparison {name}`TauCeti.singularToCubical`. -/
@[reassoc]
lemma arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical_hom (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical hp R k q pq hb ha).hom =
      (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp R k q pq hb ha).hom ≫
        Limits.Sigma.map fun _ ↦ HomologicalComplex.homologyMap ((singularToCubical R).app _) q :=
  congrArg ((arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp R k q pq hb ha).hom ≫ ·)
    (sigmaMapIso_singularCubicalHomologyIso_hom R _ q)

/-- On the summand of the {lean}`k`-cell {lean}`j`, the inverse of
{name}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical` is the map
induced on homology by the comparison {name}`TauCeti.cubicalToSingular`, followed by the inverse of
the first-page isomorphism with simplicial singular homology. -/
@[reassoc]
lemma ι_arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical_inv (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ))
    (j : cell (univ : Set (sigmaCWApproximation B)) k) :
    Sigma.ι _ j ≫
        (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigmaCubical hp R k q pq hb ha).inv =
      HomologicalComplex.homologyMap
          ((cubicalToSingular R).app (p.fiber (sigmaCWApproximationMap B (map k j 0)))) q ≫
        Sigma.ι (fun j : cell (univ : Set (sigmaCWApproximation B)) k ↦
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
            (ModuleCat.of R R)).obj (p.fiber (sigmaCWApproximationMap B (map k j 0)))) j ≫
        (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp R k q pq hb ha).inv :=
  (congrArg (Sigma.ι _ j ≫ · ≫ _) (sigmaMapIso_singularCubicalHomologyIso_inv R _ q)).trans
    (Sigma.ι_map_assoc _ j _)

end TopCat

end TauCeti
