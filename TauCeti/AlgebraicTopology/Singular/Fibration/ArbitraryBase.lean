/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Sigma
public import TauCeti.AlgebraicTopology.Singular.Fibration.FirstPage
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.TopCat
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# The Serre spectral sequence over an arbitrary base

Let $`p : E \longrightarrow B` be a Serre fibration over an arbitrary space $`B`, path-connected or
not, with no CW structure. Pull $`p` back along the CW approximation
$`f : \Gamma B \longrightarrow B` ({name}`TauCeti.sigmaCWApproximationMap`) to the Serre fibration
$`p' : E' \longrightarrow \Gamma B`, where $`E' = \Gamma B \times_B E`. The Serre spectral sequence
of $`p` is the Serre spectral sequence of $`p'` over the CW complex $`\Gamma B`
({forward}`TopCat.Hom.arbitraryBaseSerreSpectralSequence`), the spectral sequence of the filtration
of $`E'` by the preimages of the skeleta of $`\Gamma B`.

Since $`f` is a weak homotopy equivalence, so is the projection $`E' \longrightarrow E`
({name}`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`), and it induces isomorphisms on
singular homology. So the spectral sequence converges to the homology of $`E` itself:

* *Abutment.* The abutment in degree $`-n` is $`H_n(E; R)`
  ({forward}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso`), filtered by the images of the homology
  of the preimages in $`E'` of the skeleta of $`\Gamma B`.
* *First page.* The object at $`(a, b)` of the first page (numbered $`2`), with $`b = k - 1` and
  $`a + b = -(q + k)`, is $`\bigoplus_j H_q(p^{-1}(f(\chi_j(0))); R)`, the sum over the $`k`-cells
  $`j` of $`\Gamma B` of the homology of the fibre of $`p` over the image of the centre of the cell
  ({forward}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma`). It vanishes when
  $`0 \le a + 2b`, that is in negative fibre degree
  ({forward}`TauCeti.TopCat.isZero_arbitraryBaseSerreSpectralSequence_page_two_X`).
* *Finite filtration.* In degree $`n` the filtration of the abutment vanishes below $`0` and is
  everything from $`n` on
  ({forward}`TopCat.Hom.isZero_arbitraryBaseSerreSpectralObject_abutmentFiltration`,
  {forward}`TauCeti.TopCat.isIso_arbitraryBaseSerreSpectralObject_abutmentFiltrationι`), so it is
  finite, exhaustive and separated.
* *Strong convergence.* On every late enough page the object at $`(a, b)` is the graded piece
  $`F_{b+1} H / F_b H` of the filtration of $`H_{-(a+b)}(E; R)`
  ({forward}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequencePageXIsoGraded`).

The abutment and first-page identifications hold for the base change of $`p` along any weak homotopy
equivalence $`g : B' \longrightarrow B`, over any relative CW complex $`C \subseteq B'`
({forward}`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIso`; the first-page identification
{forward}`TauCeti.TopCat.serreSpectralSequencePullbackFirstPageXIsoSigma` needs no hypothesis on
$`g`). The canonical spectral sequence instantiates them at the CW approximation.

No connectedness, finiteness or dimension hypothesis is imposed on $`B` or on the fibres: the CW
approximation has one summand for each path component of $`B`, so a disconnected base is covered
by the same construction.

*Naturality.* A map $`f : E \longrightarrow E'` over $`B` induces the map
$`\Gamma B \times_B E \longrightarrow \Gamma B \times_B E'` of the pullbacks over $`\Gamma B`, hence
a morphism of Serre spectral sequences over an arbitrary base
({forward}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceMapOver`), functorial in $`f`. Between
Serre fibrations it is described at both ends:

* on the abutments it is the map $`H_n(f)`
  ({forward}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso_hom_naturality`);
* on the first page it is the sum, over the cells of $`\Gamma B`, of the maps induced on the
  homology of the fibres
  ({forward}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma_hom_naturality`).

If $`f` induces isomorphisms on the homology of every fibre, the morphism is an isomorphism of
spectral sequences ({forward}`TauCeti.TopCat.isIso_arbitraryBaseSerreSpectralSequenceMapOver`). So
is the morphism induced by a fibre homotopy equivalence over $`B`, between any maps to $`B`
({forward}`TauCeti.FiberHomotopyEquiv.isIso_arbitraryBaseSerreSpectralSequenceMapOver`), for
instance the inclusion of a Hurewicz fibration into its Moore-path replacement
({name (scope := "TauCeti.Topology.PathSpace.Moore.Replacement.Equiv")}`TauCeti.MooreReplacement.fiberHomotopyEquiv`).

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Theorem 5.2 and Section 5.1.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1 (CW approximation) and Section 5.1 (the Serre spectral sequence).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex

namespace TopCat.Hom

variable {E B : TopCat.{u}} (p : E ⟶ B) (R : Type u) [Ring R]

/-- *The Serre spectral sequence over an arbitrary base.* For $`p : E \longrightarrow B`, the Serre
spectral sequence {name}`TauCeti.TopCat.serreSpectralSequence` of the pullback
$`\Gamma B \times_B E \longrightarrow \Gamma B` of {lean}`p` to the CW approximation
{lean}`TauCeti.sigmaCWApproximation B` of {lean}`B`, with coefficients in {lean}`R`. -/
abbrev arbitraryBaseSerreSpectralSequence :=
  TauCeti.TopCat.serreSpectralSequence (univ : Set (TauCeti.sigmaCWApproximation B))
    (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R

/-- *The spectral object of the Serre spectral sequence over an arbitrary base*: the spectral object
{name}`TauCeti.TopCat.serreSpectralObject` of the pullback of {lean}`p` to the CW approximation of
{lean}`B`. Its spectral sequence is {name}`TopCat.Hom.arbitraryBaseSerreSpectralSequence`, and its
abutment in degree $`-n` is $`H_n(E; R)` ({forward}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso`).
-/
abbrev arbitraryBaseSerreSpectralObject :=
  TauCeti.TopCat.serreSpectralObject (univ : Set (TauCeti.sigmaCWApproximation B))
    (TopCat.pullbackFst (TauCeti.sigmaCWApproximationMap B) p) R

/-- *The filtration of the abutment of the Serre spectral sequence over an arbitrary base starts at
$`0`*: its pieces $`F_b H_n(E; R)` vanish for $`b < 0`. -/
theorem isZero_arbitraryBaseSerreSpectralObject_abutmentFiltration {b : ℤ} (hb : b < 0)
    (n : ℤ) : IsZero ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltration b n) :=
  TauCeti.TopCat.isZero_serreSpectralObject_abutmentFiltration _ R univ hb n

end TopCat.Hom

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} (hp : serreFibrations p) (R : Type u) [Ring R]

include hp

section Pullback

variable {B' : _root_.TopCat.{u}} [T2Space B'] {C D : Set B'} [RelCWComplex C D]

variable (C) in
/-- *The abutment of the Serre spectral sequence of a base change along a weak homotopy
equivalence.* Let $`p : E \longrightarrow B` be a Serre fibration, $`g : B' \longrightarrow B` a
weak homotopy equivalence and $`C \subseteq B'` a relative CW complex. The abutment in degree $`-n`
of the Serre spectral sequence over {lean}`C` of the base change $`B' \times_B E \longrightarrow B'`
is $`H_n(E; R)`: it is $`H_n(B' \times_B E; R)`, followed by the isomorphism induced by the
projection $`B' \times_B E \longrightarrow E`. -/
def serreSpectralObjectPullbackAbutmentIso {g : B' ⟶ B} (hg : g.hom.IsWeakHomotopyEquivalence)
    (n : ℕ) :
    (serreSpectralObject C (_root_.TopCat.pullbackFst g p) R).abutment (-n) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj E :=
  -- The projection `B' ×_B E ⟶ E` is a weak homotopy equivalence, since `g` is one.
  haveI := (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap
    (ModuleCat.of R R) n
  -- The isomorphism is elaborated on its own, so that its source is the singular homology of the
  -- pullback in the form of the instance above rather than the homology of its chains.
  chainFiltrationAbutmentIso (singularChains R) (monotone_preimageSkeleton _) n ≪≫
    (asIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (_root_.TopCat.pullbackSnd g p)) :)

/-- The isomorphism {name}`TauCeti.TopCat.serreSpectralObjectPullbackAbutmentIso` is the abutment
isomorphism of the spectral sequence of the base change, followed by the map induced by the
projection $`B' \times_B E \longrightarrow E`. -/
@[simp]
lemma serreSpectralObjectPullbackAbutmentIso_hom {g : B' ⟶ B}
    (hg : g.hom.IsWeakHomotopyEquivalence) (n : ℕ) :
    (serreSpectralObjectPullbackAbutmentIso hp R C hg n).hom =
      (chainFiltrationAbutmentIso (singularChains R) (monotone_preimageSkeleton _) n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (_root_.TopCat.pullbackSnd g p) :=
  (rfl)

variable (C) in
/-- *The first page of the Serre spectral sequence of a base change.* Let $`p : E \longrightarrow B`
be a Serre fibration, $`g : B' \longrightarrow B` a map and $`C \subseteq B'` a relative CW complex.
The object of the first page (numbered $`2`) of the Serre spectral sequence over {lean}`C` of the
base change $`B' \times_B E \longrightarrow B'` at {lean}`pq` $`= (a, b)`, with $`b = k - 1` and
$`a + b = -(q + k)`, is $`\bigoplus_j H_q(p^{-1}(g(\chi_j(0))); R)`, the sum running over the
{lean}`k`-cells $`j` of {lean}`C`. The terms are the homology of fibres of {lean}`p` itself, over
the images under {lean}`g` of the centres of the cells. -/
def serreSpectralSequencePullbackFirstPageXIsoSigma (g : B' ⟶ B) (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((serreSpectralSequence C (_root_.TopCat.pullbackFst g p) R).page 2).X pq ≅
      ∐ fun j : cell C k ↦
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).obj (p.fiber (g (map k j 0))) :=
  serreSpectralSequenceFirstPageXIsoSigma C (mem_serreFibrations_pullbackFst hp g) R k q pq hb
      ha ≪≫
    Sigma.mapIso fun j ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).mapIso (p.fiberPullbackFstIso g (map k j 0))

/-- On the summand of the {lean}`k`-cell {lean}`j`, the inverse of
{name}`TauCeti.TopCat.serreSpectralSequencePullbackFirstPageXIsoSigma` identifies the fibre of
{lean}`p` over $`g(\chi_j(0))` with the fibre of the base change over $`\chi_j(0)`, then includes it
by the inverse of {name}`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma`. -/
@[reassoc (attr := simp)]
lemma ι_serreSpectralSequencePullbackFirstPageXIsoSigma_inv (g : B' ⟶ B) (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) (j : cell C k) :
    Sigma.ι _ j ≫ (serreSpectralSequencePullbackFirstPageXIsoSigma hp R C g k q pq hb ha).inv =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).map (p.fiberPullbackFstIso g (map k j 0)).inv ≫
        Sigma.ι (fun j : cell C k ↦
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
            (ModuleCat.of R R)).obj ((_root_.TopCat.pullbackFst g p).fiber (map k j 0))) j ≫
        (serreSpectralSequenceFirstPageXIsoSigma C (mem_serreFibrations_pullbackFst hp g) R k q
          pq hb ha).inv := by
  rw [serreSpectralSequencePullbackFirstPageXIsoSigma, Iso.trans_inv, Sigma.ι_mapIso_inv_assoc,
    Functor.mapIso_inv]

/-- The isomorphism {name}`TauCeti.TopCat.serreSpectralSequencePullbackFirstPageXIsoSigma` is the
identification {name}`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma` of the first page of
the base change, followed on the summand of each {lean}`k`-cell $`j` by the identification of the
fibre of the base change over $`\chi_j(0)` with the fibre of {lean}`p` over $`g(\chi_j(0))`. -/
lemma serreSpectralSequencePullbackFirstPageXIsoSigma_hom (g : B' ⟶ B) (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    (serreSpectralSequencePullbackFirstPageXIsoSigma hp R C g k q pq hb ha).hom =
      (serreSpectralSequenceFirstPageXIsoSigma C (mem_serreFibrations_pullbackFst hp g) R k q
          pq hb ha).hom ≫
        Limits.Sigma.map fun j ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
          q).obj (ModuleCat.of R R)).map (p.fiberPullbackFstIso g (map k j 0)).hom := by
  unfold serreSpectralSequencePullbackFirstPageXIsoSigma
  refine (Iso.trans_hom _ _).trans (whisker_eq _ ?_)
  ext j
  rw [Sigma.ι_mapIso_hom, Sigma.ι_map, Functor.mapIso_hom]

end Pullback

/-- *The abutment of the Serre spectral sequence over an arbitrary base* in degree $`-n` is the
singular homology $`H_n(E; R)` of the total space: the abutment $`H_n(\Gamma B \times_B E; R)` of
the spectral sequence of the pullback to the CW approximation, followed by the isomorphism induced
by the projection $`\Gamma B \times_B E \longrightarrow E`. -/
def arbitraryBaseSerreAbutmentIso (n : ℕ) :
    (p.arbitraryBaseSerreSpectralObject R).abutment (-n) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj E :=
  serreSpectralObjectPullbackAbutmentIso hp R univ
    (isWeakHomotopyEquivalence_sigmaCWApproximationMap B) n

/-- The isomorphism {name}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso` is the abutment isomorphism
of the spectral sequence of the pullback, followed by the map induced by the projection
$`\Gamma B \times_B E \longrightarrow E`. -/
@[simp]
lemma arbitraryBaseSerreAbutmentIso_hom (n : ℕ) :
    (arbitraryBaseSerreAbutmentIso hp R n).hom =
      (chainFiltrationAbutmentIso (singularChains R) (monotone_preimageSkeleton _) n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p) :=
  serreSpectralObjectPullbackAbutmentIso_hom ..

/-- *The first page of the Serre spectral sequence over an arbitrary base.* For a Serre fibration
$`p : E \longrightarrow B`, the object of the first page (numbered $`2`) at {lean}`pq` $`= (a, b)`,
with $`b = k - 1` and $`a + b = -(q + k)`, is the direct sum
$`\bigoplus_j H_q(p^{-1}(f(\chi_j(0))); R)` over the {lean}`k`-cells $`j` of the CW approximation
$`\Gamma B`, where $`f : \Gamma B \longrightarrow B` is the approximation map and $`\chi_j(0)` the
centre of the cell $`j`. In the classical indexing this is $`E^1_{k,q}`. -/
def arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((p.arbitraryBaseSerreSpectralSequence R).page 2).X pq ≅
      ∐ fun j : cell (univ : Set (sigmaCWApproximation B)) k ↦
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).obj (p.fiber (sigmaCWApproximationMap B (map k j 0))) :=
  serreSpectralSequencePullbackFirstPageXIsoSigma hp R univ (sigmaCWApproximationMap B) k q pq hb
    ha

/-- On the summand of the {lean}`k`-cell {lean}`j`, the inverse of
{name}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma` identifies the fibre of
{lean}`p` over $`f(\chi_j(0))` with the fibre of the pullback over $`\chi_j(0)`, then includes it by
the inverse of {name}`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma`. -/
@[reassoc (attr := simp)]
lemma ι_arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma_inv (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ))
    (j : cell (univ : Set (sigmaCWApproximation B)) k) :
    Sigma.ι _ j ≫ (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp R k q pq hb ha).inv =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).map
          (p.fiberPullbackFstIso (sigmaCWApproximationMap B) (map k j 0)).inv ≫
        Sigma.ι (fun j : cell (univ : Set (sigmaCWApproximation B)) k ↦
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
            (ModuleCat.of R R)).obj
            ((_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p).fiber (map k j 0))) j ≫
        (serreSpectralSequenceFirstPageXIsoSigma univ
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) R k q pq hb ha).inv :=
  ι_serreSpectralSequencePullbackFirstPageXIsoSigma_inv ..

/-- The isomorphism {name}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma` is
the identification {name}`TauCeti.TopCat.serreSpectralSequenceFirstPageXIsoSigma` of the first page
of the pullback, followed on the summand of each {lean}`k`-cell $`j` by the identification of the
fibre of the pullback over $`\chi_j(0)` with the fibre of {lean}`p` over $`f(\chi_j(0))`. -/
lemma arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma_hom (k q : ℕ) (pq : ℤ × ℤ)
    (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp R k q pq hb ha).hom =
      (serreSpectralSequenceFirstPageXIsoSigma univ
          (mem_serreFibrations_pullbackFst hp (sigmaCWApproximationMap B)) R k q pq hb ha).hom ≫
        Limits.Sigma.map fun j ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
          q).obj (ModuleCat.of R R)).map
            (p.fiberPullbackFstIso (sigmaCWApproximationMap B) (map k j 0)).hom :=
  serreSpectralSequencePullbackFirstPageXIsoSigma_hom ..

/-- *The Serre spectral sequence over an arbitrary base is a first-quadrant spectral sequence.* The
object at {lean}`pq` $`= (a, b)` of the first page (numbered $`2`) vanishes when $`0 \le a + 2b`,
which is $`E^1_{k,q} = 0` for $`q < 0` in the classical indexing. -/
theorem isZero_arbitraryBaseSerreSpectralSequence_page_two_X (pq : ℤ × ℤ)
    (h : 0 ≤ pq.1 + 2 * pq.2) :
    IsZero (((p.arbitraryBaseSerreSpectralSequence R).page 2).X pq) :=
  isZero_serreSpectralSequence_page_two_X
    (mem_serreFibrations_pullbackFst hp _) R univ pq h

/-- *The filtration of the abutment of the Serre spectral sequence over an arbitrary base reaches
everything in finitely many steps.* In degree {lean}`n`, every piece $`F_b H_n(E; R)` with
$`n \le b` of the filtration of the abutment is everything. -/
theorem isIso_arbitraryBaseSerreSpectralObject_abutmentFiltrationι (n : ℕ) {b : ℤ}
    (hb : n ≤ b) :
    IsIso ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationι b (-n)) :=
  isIso_serreSpectralObject_abutmentFiltrationι
    (mem_serreFibrations_pullbackFst hp _) R univ (subset_univ _) n hb

/-- *Strong convergence of the Serre spectral sequence over an arbitrary base.* Let
$`p : E \longrightarrow B` be a Serre fibration, with no hypothesis on {lean}`B`. On every page
$`r \ge 2` with $`b + 3 \le r` and $`2 - a - 2b \le r`, the object at {lean}`pq` $`= (a, b)` is the
graded piece $`F_{b+1} H / F_b H` of the filtration of the abutment in degree $`a + b`, which is
$`H_{-(a+b)}(E; R)` by {name}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso`. -/
def arbitraryBaseSerreSpectralSequencePageXIsoGraded (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 + 3 ≤ r) (hrb : 2 - pq.1 - 2 * pq.2 ≤ r) :
    ((p.arbitraryBaseSerreSpectralSequence R).page r).X pq ≅
      cokernel ((p.arbitraryBaseSerreSpectralObject R).abutmentFiltrationMap pq.2
        (pq.1 + pq.2)) :=
  serreSpectralSequencePageXIsoGraded (mem_serreFibrations_pullbackFst hp _)
    R (subset_univ _) r hr pq hra hrb

end TopCat

end TauCeti

namespace TauCeti

namespace TopCat

section MapOver

variable {E E' B : _root_.TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {f : E ⟶ E'} (R : Type u) [Ring R]

/-- *The morphism of Serre spectral sequences over an arbitrary base induced by a map over
{lean}`B`.* A map $`f : E \longrightarrow E'` with $`f \gg p' = p` induces the map
$`\Gamma B \times_B E \longrightarrow \Gamma B \times_B E'` over the CW approximation $`\Gamma B` of
{lean}`B` ({name}`TopCat.pullbackMapOfCompEq`), hence a morphism of the Serre spectral sequences
over $`\Gamma B` ({name}`TauCeti.TopCat.serreSpectralSequenceMapOver`). No fibration hypothesis is
needed to define it. -/
abbrev arbitraryBaseSerreSpectralSequenceMapOver (hf : f ≫ p' = p) :
    p.arbitraryBaseSerreSpectralSequence R ⟶ p'.arbitraryBaseSerreSpectralSequence R :=
  serreSpectralSequenceMapOver univ R
    (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (sigmaCWApproximationMap B) hf)

/-- *The morphism of spectral objects of the Serre spectral sequences over an arbitrary base induced
by a map over {lean}`B`*: the morphism of spectral objects of the filtrations of
$`\Gamma B \times_B E` and $`\Gamma B \times_B E'` by the preimages of the skeleta of $`\Gamma B`,
induced by the map $`\Gamma B \times_B E \longrightarrow \Gamma B \times_B E'`. Its spectral
sequence morphism is {name}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceMapOver`
({forward}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceMapOver_eq`), and on the abutments it is
the map $`H_n(f)` ({forward}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso_hom_naturality`). -/
abbrev arbitraryBaseSerreSpectralObjectMapOver (hf : f ≫ p' = p) :
    p.arbitraryBaseSerreSpectralObject R ⟶ p'.arbitraryBaseSerreSpectralObject R :=
  CochainComplex.spectralObjectMap (chainFiltrationMap (𝟙 _) (monotone_preimageSkeleton _)
    (monotone_preimageSkeleton _) (_root_.TopCat.pullbackMapOfCompEq (sigmaCWApproximationMap B) hf)
    (mapsTo_preimageSkeleton _ fun x ↦ ConcreteCategory.congr_hom
      (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (sigmaCWApproximationMap B) hf) x))

/-- The morphism of Serre spectral sequences over an arbitrary base induced by a map over {lean}`B`
is the morphism of spectral sequences of
{name}`TauCeti.TopCat.arbitraryBaseSerreSpectralObjectMapOver`. -/
lemma arbitraryBaseSerreSpectralSequenceMapOver_eq (hf : f ≫ p' = p) :
    arbitraryBaseSerreSpectralSequenceMapOver R hf =
      Abelian.SpectralObject.spectralSequenceMap Abelian.SpectralObject.coreE₂Cohomological
        (arbitraryBaseSerreSpectralObjectMapOver R hf) :=
  filteredSpaceSpectralSequenceMap_def ..

/-- The identity of {lean}`E` induces the identity of the Serre spectral sequence over an arbitrary
base. -/
@[simp]
lemma arbitraryBaseSerreSpectralSequenceMapOver_id :
    arbitraryBaseSerreSpectralSequenceMapOver R (f := 𝟙 E) (Category.id_comp p) = 𝟙 _ := by
  simp only [arbitraryBaseSerreSpectralSequenceMapOver, serreSpectralSequenceMapOver,
    serreSpectralSequenceMap, _root_.TopCat.pullbackMapOfCompEq_id,
    filteredSpaceSpectralSequenceMap_id]

/-- Composites of maps over {lean}`B` induce composites of morphisms of Serre spectral sequences
over an arbitrary base. -/
@[reassoc]
lemma arbitraryBaseSerreSpectralSequenceMapOver_comp {E'' : _root_.TopCat.{u}} {p'' : E'' ⟶ B}
    {f' : E' ⟶ E''} (hf : f ≫ p' = p) (hf' : f' ≫ p'' = p') :
    arbitraryBaseSerreSpectralSequenceMapOver R (f := f ≫ f')
        (by rw [Category.assoc, hf', hf]) =
      arbitraryBaseSerreSpectralSequenceMapOver R hf ≫
        arbitraryBaseSerreSpectralSequenceMapOver R hf' := by
  simp only [arbitraryBaseSerreSpectralSequenceMapOver, serreSpectralSequenceMapOver,
    serreSpectralSequenceMap,
    ← _root_.TopCat.pullbackMapOfCompEq_comp_pullbackMapOfCompEq (sigmaCWApproximationMap B) hf hf']
  rw [filteredSpaceSpectralSequenceMap_comp]

/-- *The morphism of Serre spectral sequences over an arbitrary base on the abutment.* Let {lean}`f`
be a map over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`. Under the identifications
{name}`TauCeti.TopCat.arbitraryBaseSerreAbutmentIso` of the abutments in degree $`-n` with
$`H_n(E; R)` and $`H_n(E'; R)`, the morphism of spectral objects induced by {lean}`f` is the map
$`H_n(f)`. -/
@[reassoc]
theorem arbitraryBaseSerreAbutmentIso_hom_naturality (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p) (n : ℕ) :
    ((arbitraryBaseSerreSpectralObjectMapOver R hf).hom (-n)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (arbitraryBaseSerreAbutmentIso hp' R n).hom =
      (arbitraryBaseSerreAbutmentIso hp R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map f := by
  have e := chainFiltrationAbutmentIso_hom_naturality (𝟙 (singularChains R))
    (monotone_preimageSkeleton (C := univ)
      (_root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p))
    (monotone_preimageSkeleton _) (_root_.TopCat.pullbackMapOfCompEq (sigmaCWApproximationMap B) hf)
    (mapsTo_preimageSkeleton (f' := _root_.TopCat.pullbackFst (sigmaCWApproximationMap B) p') _
      fun x ↦ ConcreteCategory.congr_hom
        (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (sigmaCWApproximationMap B) hf) x) n
  rw [NatTrans.id_app, Category.comp_id] at e
  have e' : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
      (ModuleCat.of R R)).map (_root_.TopCat.pullbackMapOfCompEq (sigmaCWApproximationMap B) hf) ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p') =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (_root_.TopCat.pullbackSnd (sigmaCWApproximationMap B) p) ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map f := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      _root_.TopCat.pullbackMapOfCompEq_comp_pullbackSnd]
  rw [arbitraryBaseSerreAbutmentIso_hom, arbitraryBaseSerreAbutmentIso_hom]
  -- The homology of the singular chains and singular homology agree only up to unfolding
  -- (`singularHomologyFunctor_obj_map_eq_homologyMap`), so `rw` cannot combine `e` and `e'`; the
  -- square is assembled as a term.
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) e).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) e').trans (Category.assoc _ _ _).symm

/-- *The first page of the morphism of Serre spectral sequences over an arbitrary base.* For a map
{lean}`f` over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, the identifications
$`E^1_{k,q} \cong \bigoplus_j H_q(p^{-1}(f_0(\chi_j(0))); R)` of
{name}`TauCeti.TopCat.arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma`, where
$`f_0 : \Gamma B \longrightarrow B` is the CW approximation, intertwine the morphism of spectral
sequences induced by {lean}`f` with the sum, over the {lean}`k`-cells $`j` of $`\Gamma B`, of the
maps induced on $`H_q` by the restrictions
$`p^{-1}(f_0(\chi_j(0))) \longrightarrow p'^{-1}(f_0(\chi_j(0)))` of {lean}`f`. -/
@[reassoc]
theorem arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma_hom_naturality
    (hp : serreFibrations p) (hp' : serreFibrations p') (hf : f ≫ p' = p) (k q : ℕ)
    (pq : ℤ × ℤ) (hb : pq.2 = k - 1) (ha : pq.1 + pq.2 = -(q + k : ℕ)) :
    ((arbitraryBaseSerreSpectralSequenceMapOver R hf).hom 2 le_rfl).f pq ≫
        (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp' R k q pq hb ha).hom =
      (arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma hp R k q pq hb ha).hom ≫
        Limits.Sigma.map fun j ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R)
          q).obj (ModuleCat.of R R)).map
            (f.preimageMap hf {sigmaCWApproximationMap B (map k j 0)}) := by
  -- On the summand of each cell, compare the fibres of the pullbacks with the fibres of `p`, `p'`.
  rw [arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma_hom,
    arbitraryBaseSerreSpectralSequenceFirstPageXIsoSigma_hom,
    serreSpectralSequenceFirstPageXIsoSigma_hom_naturality_assoc
      (mem_serreFibrations_pullbackFst hp _) (mem_serreFibrations_pullbackFst hp' _),
    Category.assoc, Limits.Sigma.map_comp_map, Limits.Sigma.map_comp_map]
  simp only [← Functor.map_comp,
    TopCat.Hom.preimageMap_pullbackMapOfCompEq_comp_fiberPullbackFstIso_hom]

/-- *The comparison theorem for maps of Serre fibrations over an arbitrary base.* Let {lean}`f` be a
map over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, with no hypothesis on
{lean}`B`. If for every point $`b` of {lean}`B` the restriction
$`p^{-1}(b) \longrightarrow p'^{-1}(b)` of {lean}`f` induces isomorphisms on the singular homology
$`H_q(-; R)` of the fibres in every degree $`q`, then the morphism of Serre spectral sequences over
an arbitrary base induced by {lean}`f` is an isomorphism of spectral sequences, so in particular on
every object of every page from the first on. -/
theorem isIso_arbitraryBaseSerreSpectralSequenceMapOver (hp : serreFibrations p)
    (hp' : serreFibrations p') (hf : f ≫ p' = p)
    (hfib : ∀ (b : B) (q : ℕ), IsIso (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).map (f.preimageMap hf {b}))) :
    IsIso (arbitraryBaseSerreSpectralSequenceMapOver R hf) := by
  refine isIso_serreSpectralSequenceMapOver (mem_serreFibrations_pullbackFst hp _)
    (mem_serreFibrations_pullbackFst hp' _) R _ fun k j q ↦ ?_
  -- The fibre map of the pullbacks at a cell centre identifies with the fibre map of `f` at
  -- its image in `B`.
  have := hfib (sigmaCWApproximationMap B (map k j 0)) q
  rw [TopCat.Hom.preimageMap_pullbackMapOfCompEq, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- *A fibre homotopy equivalence induces an isomorphism of Serre spectral sequences over an
arbitrary base.* For a fibre homotopy equivalence {lean}`Φ` over {lean}`B` between {lean}`p` and
{lean}`p'`, with no hypothesis on {lean}`B` and no fibration hypothesis, the morphism of Serre
spectral sequences over an arbitrary base induced by its forward map is an isomorphism of spectral
sequences, so in particular on every object of every page from the first on. -/
theorem _root_.TauCeti.FiberHomotopyEquiv.isIso_arbitraryBaseSerreSpectralSequenceMapOver
    (Φ : FiberHomotopyEquiv p.hom p'.hom) :
    IsIso (arbitraryBaseSerreSpectralSequenceMapOver R (f := _root_.TopCat.ofHom Φ.toFun)
      (_root_.TopCat.hom_ext Φ.comp_toFun)) := by
  -- The base change of `Φ` to `ΓB` is a fibre homotopy equivalence between the pullbacks.
  simpa only [Φ.ofHom_pullbackTopCat_toFun] using
    FiberHomotopyEquiv.isIso_serreSpectralSequenceMapOver (C := univ) R
      (Φ.pullbackTopCat (sigmaCWApproximationMap B))

end MapOver

end TopCat

end TauCeti
