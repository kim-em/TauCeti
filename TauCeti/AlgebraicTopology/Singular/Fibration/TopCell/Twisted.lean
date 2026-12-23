/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.LocalHomology.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.PuncturedBase.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.Skeleton.Twisted
public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple
import scripts.DocRoles

set_option doc.verso true

/-!
# The skeletal quotient over a single top cell, with local coefficients

Let $`p : E \longrightarrow B` be a Serre fibration and $`C \subseteq B` a relative CW complex with
skeleta $`X^n = \operatorname{skeletonLT}(C, n + 1)`, whose $`n`-skeleton is all of $`B` and which
has a single $`n`-cell $`j`, with centre $`b = \chi_j(0)` and fibre $`F = p^{-1}(b)`. This is the CW
model of a closed $`n`-manifold with one top cell. With constant coefficients, the pair
$`(E \setminus F, p^{-1}(X^{n-1}))` is acyclic
({name}`TauCeti.TopCat.isZero_singularHomology_complFiber_preimageSkeletonLT`), which identifies the
homology of $`E` relative to the part over $`X^{n-1}` with the local homology along $`F`. This file
proves the acyclicity with coefficients in an arbitrary local coefficient system
({forward}`TauCeti.TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT`), so the quotient
map of the triple $`(E, E \setminus F, p^{-1}(X^{n-1}))` is an isomorphism

$`H_k(E, p^{-1}(X^{n-1}); K) \cong H_k(E, E \setminus F; K)`

for every local coefficient system $`K` on $`E`
({name}`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`, which holds for any subspace
of the base missing $`b` whose preimage pair off the fibre is acyclic).

This is the form needed over a base which is not orientable. Such a base has a fundamental class
only with coefficients in its orientation system $`or_B`, and the total space carries the
pulled-back coefficients $`p\cdot or_B`. For a system $`K = p\cdot L` pulled back from the base and
a chart of dimension $`r` at $`b`, the local homology along $`F` is the shifted homology of the
fibre with coefficients in the fibre $`L_b` ({name}`TauCeti.TopCat.twistedHomologyComplFiberIso`),
so

$`H_m(E, p^{-1}(X^{n-1}); p^{*}L) \cong H_q(F; L_b)` for $`m = q + r`

({name}`TauCeti.TopCat.twistedHomologyPreimageFiberIso`). Barraud, Damian, Humilière and Oancea read
the shriek map of the inclusion of $`b` as the composite
$`H_m(E) \longrightarrow H_m(E, p^{-1}(X^{n-1})) \cong H_q(F)` (their Lemma 2.9); the isomorphism
above is its form with local coefficients. As with constant coefficients, a class lives over the
fundamental class at $`b` ({name}`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) exactly
when its image in $`H_k(E, p^{-1}(X^{n-1}); K)` is nonzero
({forward}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero`),
that is, exactly when it does not come from the part of $`E` over the $`(n - 1)`-skeleton
({forward}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`), and for
$`K = p\cdot L` exactly when its image in $`H_q(F; L_b)` is nonzero
({name (full := TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyPreimageFiberIso_hom_ne_zero)}`livesOverFundamentalClass_iff_twistedHomologyPreimageFiberIso_hom_ne_zero`,
in the namespace {name}`TauCeti.LocalCoefficientSystem`). This is the twisted form of the
equivalence of conditions (i) and (iii) of their Proposition 2.6.

## The proof

The argument is that of the constant case, with each acyclicity statement proved for every local
system. A Serre fibration pulls back a pair which deforms into its subspace, relative to that
subspace, to a pair with vanishing relative homology in every degree and with all local coefficients
({name}`TauCeti.TopCat.isZero_twistedHomology_preimage_of_homotopyRel`): the base pair is
$`\infty`-connected, so the preimage pair is too, and relative homology with local coefficients
vanishes below the connectivity of a pair
({name}`TauCeti.isZero_twistedHomology_ofSubset_of_relHomotopyGroup`). With a single $`n`-cell, the
punctured skeleton $`X^n \setminus \{b\}` deforms into a neighbourhood $`N` of $`X^{n-1}`, which
deforms onto $`X^{n-1}`, so the pair $`(E \setminus F, p^{-1}(X^{n-1}))` is acyclic with all local
coefficients ({forward}`TauCeti.TopCat.isZero_twistedHomology_preimage_skeletonDiffCenter`), and the
long exact sequence of the triple $`(E, E \setminus F, p^{-1}(X^{n-1}))` gives the isomorphism.

## Main results

* {forward}`TauCeti.TopCat.isZero_twistedHomology_preimage_skeletonDiffCenter`: with a single
  $`n`-cell, the pair $`(p^{-1}(X^n \setminus \{b\}), p^{-1}(X^{n-1}))` is acyclic with all local
  coefficients.
* {forward}`TauCeti.TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT`: over an
  $`n`-dimensional complex with a single $`n`-cell, the pair $`(E \setminus F, p^{-1}(X^{n-1}))` is
  acyclic with all local coefficients, so
  $`H_k(E, p^{-1}(X^{n-1}); K) \cong H_k(E, E \setminus F; K)`.
* {forward}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero`,
  {forward}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`: living over
  the fundamental class at the centre of the top cell through the skeletal quotient.
* {forward (full := TauCeti.LocalCoefficientSystem.livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero)}`livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero`,
  in the namespace {name}`TauCeti.LocalCoefficientSystem`: the same criterion for a base with
  boundary, for the classes of $`H_k(E, E \setminus p^{-1}(U); K)` living over the fundamental class
  relative to an interior $`U`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Definition 2.3, Proposition 2.6 and
  Lemma 2.9.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients, and the orientation local system of a manifold).
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Module Set Topology Topology.RelCWComplex
open TauCeti.LocalCoefficientSystem

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R]

/-! ### A single top cell -/

section SingleTopCell

variable [T2Space B] {C D : Set B} [RelCWComplex C D] {n : ℕ}

variable [Subsingleton (cell C n)] (j : cell C n) (hp : serreFibrations p)

include hp

/-- *The part of a Serre fibration over the skeleton punctured at the centre of its only top cell is
acyclic modulo the part over the lower skeleton, with local coefficients.* Let
$`p : E \longrightarrow B` be a Serre fibration and $`C \subseteq B` a relative CW complex with a
single {lean}`n`-cell {lean}`j`. Then
$`H_m(p^{-1}(X^n \setminus \{\chi_j(0)\}), p^{-1}(X^{n-1}); K) = 0` for every {lean}`m` and every
local coefficient system {lean}`K` on $`p^{-1}(X^n \setminus \{\chi_j(0)\})`. -/
theorem isZero_twistedHomology_preimage_skeletonDiffCenter (m : ℕ)
    (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (skeletonLT_subset_skeletonDiffCenter j))).fst) :
    IsZero ((TopPair.ofInclusion (X := E)
      (preimage_mono (f := p) (skeletonLT_subset_skeletonDiffCenter j))).twistedHomology.{_, _, u}
        K m) := by
  have hNS : skeletonNeighborhood C n ⊆ skeletonDiffCenter j :=
    skeletonDiffCore_eq_skeletonNeighborhood j ▸ skeletonDiffCore_subset_skeletonDiffCenter j
  -- The triple `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(N), p⁻¹(Xⁿ⁻¹))` for the neighbourhood `N` of `Xⁿ⁻¹`.
  let T := TopTriple.ofInclusions (X := E)
    (preimage_mono (f := p) (skeletonLT_subset_skeletonNeighborhood (C := C) n))
    (preimage_mono (f := p) hNS)
  -- The part over `N` is acyclic modulo the part over `Xⁿ⁻¹`.
  have hinner : IsZero ((TopTriple.innerPair.obj T).twistedHomology.{_, _, u}
      ((TopTriple.outerPair.obj T).subspaceSystem K) m) :=
    isZero_twistedHomology_preimage_of_homotopyRel hp
      (skeletonLT_subset_skeletonNeighborhood (C := C) n) (skeletonNeighborhoodHomotopyRel C n)
      (fun x ↦ skeletonNeighborhoodEndpoint_mem _ x.property) m _
  -- The part over `Xⁿ ∖ {b}` is acyclic modulo the part over `N`, which is the complement
  -- `skeletonDiffCore j` of the inner half of the cell. The isomorphism instance is passed
  -- explicitly: `K` is a system on the ambient space of the pair `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(Xⁿ⁻¹))`,
  -- which instance search does not unfold to that of `(p⁻¹(Xⁿ ∖ {b}), p⁻¹(N))`.
  have houter : IsZero ((TopTriple.outerPair.obj T).twistedHomology.{_, _, u} K m) :=
    (isZero_twistedHomology_preimage_of_homotopyRel hp
      (skeletonDiffCore_subset_skeletonDiffCenter j) (skeletonDiffCenterHomotopyRel j)
      (skeletonDiffCenterEndpoint_mem j) m _).of_iso
        (@asIso _ _ _ _ _ (isIso_relativeTwistedHomologyMap_of_isIso.{_, _, u}
          (Q := TopPair.ofInclusion (X := E) (preimage_mono (f := p) hNS)) K
          (eqToHom (TopPair.ofInclusion_congr
            (preimage_mono (f := p) (skeletonDiffCore_subset_skeletonDiffCenter j))
            (preimage_mono (f := p) hNS) (by rw [skeletonDiffCore_eq_skeletonNeighborhood j])
            rfl)) m)).symm
  exact (T.twistedHomology_exact_total K m).isZero_of_both_zeros
    (hinner.eq_of_src _ _) (houter.eq_of_tgt _ _)

variable {j} (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hB

/-- *The part of a Serre fibration off the fibre over the centre of the only top cell is acyclic
modulo the part over the lower skeleton, with local coefficients.* For a Serre fibration
$`p : E \longrightarrow B` and a relative CW complex $`C \subseteq B` whose {lean}`n`-skeleton
$`X^n = \operatorname{skeletonLT}(C, n + 1)` is all of {lean}`B` and which has a single
{lean}`n`-cell {lean}`j`, with centre $`b = \chi_j(0)`,
$`H_m(E \setminus p^{-1}(b), p^{-1}(X^{n-1}); K) = 0` for every {lean}`m` and every local
coefficient system {lean}`K`. So {name}`TauCeti.TopCat.isIso_twistedHomologyTotalToOuter_complFiber`
identifies $`H_k(E, p^{-1}(X^{n-1}); K)` with $`H_k(E, E \setminus p^{-1}(b); K)`, and
{name}`TauCeti.TopCat.twistedHomologyPreimageFiberIso` identifies $`H_m(E, p^{-1}(X^{n-1}); p^{*}L)`
with the shifted homology of the fibre. -/
theorem isZero_twistedHomology_complFiber_preimageSkeletonLT (m : ℕ)
    (K : LocalCoefficientSystem.{_, u, u} R (TopPair.ofInclusion (X := E)
      (preimage_subset_compl_fiber (p := p) (map_zero_notMem_skeletonLT j))).fst) :
    IsZero ((TopPair.ofInclusion (X := E) (preimage_subset_compl_fiber (p := p)
      (map_zero_notMem_skeletonLT j))).twistedHomology.{_, _, u} K m) :=
  (isZero_twistedHomology_preimage_skeletonDiffCenter j hp m _).of_iso
    (asIso (TopPair.twistedHomologyMap.{_, _, u} (eqToHom (TopPair.ofInclusion_congr
      (preimage_mono (f := p) (skeletonLT_subset_skeletonDiffCenter j))
      (preimage_subset_compl_fiber (p := p) (map_zero_notMem_skeletonLT j)) rfl
      (preimage_skeletonDiffCenter_eq hB))) K m)).symm

end SingleTopCell

end TopCat

/-! ### Living over the fundamental class through the skeletal quotient -/

namespace LocalCoefficientSystem

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R] [T2Space B] {C D : Set B}
  [RelCWComplex C D] {n : ℕ} [Subsingleton (cell C n)] {j : cell C n}
  (hp : TopCat.serreFibrations p) (hB : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hp hB

/-- *Living over the fundamental class through the skeletal quotient, with local coefficients*: the
nonvanishing criterion corresponding to Lemma 2.9 of Barraud–Damian–Humilière–Oancea over a base
which need not be orientable. For a Serre fibration $`p : E \longrightarrow B`, a relative CW
complex $`C \subseteq B` whose {lean}`n`-skeleton is all of {lean}`B` and which has a single
{lean}`n`-cell {lean}`j`, with centre $`b = \chi_j(0)`, and a local coefficient system {lean}`K` on
{lean}`E`, a class $`\alpha \in H_k(E; K)` lives over the fundamental class at $`b` exactly when its
image in $`H_k(E, p^{-1}(X^{n-1}); K)` is nonzero. -/
theorem livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p (map n j 0) α ↔
      ((TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).twistedHomologyπ.{_, _, u}
        K k).hom α ≠ 0 :=
  livesOverFundamentalClass_iff_twistedHomologyπ_ne_zero_of_isZero (map_zero_notMem_skeletonLT j)
    (TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB) K α

/-- *Living over the fundamental class and the skeletal filtration, with local coefficients*: the
skeletal-filtration form of Proposition 2.6 of Barraud–Damian–Humilière–Oancea over a base which
need not be orientable. For a Serre fibration $`p : E \longrightarrow B`, a relative CW complex
$`C \subseteq B` whose {lean}`n`-skeleton is all of {lean}`B` and which has a single {lean}`n`-cell
{lean}`j`, with centre $`b = \chi_j(0)`, and a local coefficient system {lean}`K` on {lean}`E`, a
class $`\alpha \in H_k(E; K)` lives over the fundamental class at $`b` exactly when it does not come
from the homology of the part of {lean}`E` over the $`(n - 1)`-skeleton, with coefficients in the
restriction of {lean}`K`. -/
theorem livesOverFundamentalClass_iff_notMem_range
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p (map n j 0) α ↔
      α ∉ LinearMap.range (twistedHomologyMap.{_, _, u}
        (TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).map K k).hom :=
  livesOverFundamentalClass_iff_notMem_range_of_isZero (map_zero_notMem_skeletonLT j)
    (TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB) K α

/-- *Living over the fundamental class of a base with boundary through the skeletal quotient, with
local coefficients*: the nonvanishing criterion corresponding to Lemma 2.9 of
Barraud–Damian–Humilière–Oancea for a base with boundary which need not be orientable. Let
$`p : E \longrightarrow B` be a Serre fibration and $`C \subseteq B` a relative CW complex whose
{lean}`n`-skeleton is all of {lean}`B` and which has a single {lean}`n`-cell {lean}`j`, with centre
$`b = \chi_j(0)`. Let {lean}`U` be a subset of {lean}`B` containing $`b` whose complement lies in
the $`(n - 1)`-skeleton $`X^{n-1}`, such as the complement of the base of {lean}`C`. For a local
coefficient system {lean}`K` on {lean}`E`, a class $`\alpha \in H_k(E, E \setminus p^{-1}(U); K)`
lives over the fundamental class at $`b` relative to {lean}`U` exactly when its image in
$`H_k(E, p^{-1}(X^{n-1}); K)` is nonzero. -/
theorem livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero
    (K : LocalCoefficientSystem.{_, u, u} R E) {U : Set B} (hU : Uᶜ ⊆ (skeletonLT C n : Set B))
    (hb : map n j 0 ∈ U) {k : ℕ} (α : K.twistedLocalHomology (p ⁻¹' U) k) :
    K.LivesOverFundamentalClassRel p hb α ↔
      ((TopTriple.ofSubset (X := E) (preimage_compl.symm.subset.trans (preimage_mono hU) :
        (p ⁻¹' U)ᶜ ⊆ p ⁻¹' (skeletonLT C n : Set B))).twistedHomologyTotalToOuter.{_, _, u}
          K k).hom α ≠ 0 :=
  livesOverFundamentalClassRel_iff_twistedHomologyTotalToOuter_ne_zero_of_isZero
    (map_zero_notMem_skeletonLT j)
    (TopCat.isZero_twistedHomology_complFiber_preimageSkeletonLT hp hB) K hb _ α

end LocalCoefficientSystem

end TauCeti
