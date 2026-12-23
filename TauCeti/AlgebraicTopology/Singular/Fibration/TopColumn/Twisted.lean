/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.TopCell.Twisted
public import TauCeti.AlgebraicTopology.Singular.Twisted.FilteredSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The top column of the Serre spectral sequence with local coefficients

Let $`p : E \longrightarrow B` be a map and $`C \subseteq B` a relative CW complex with skeleta
$`X^{\varphi}`, and let $`K` be a local coefficient system on $`E`. Filtering the twisted chains of
$`E` by those of the preimages $`E_q = p^{-1}(X^{\varphi})`, with the restrictions of $`K`, gives
the Serre spectral sequence of $`p` with coefficients in $`K`
({forward}`TauCeti.TopCat.twistedSerreSpectralObject`). Its abutment $`H_k(E; K)` is filtered by the
images $`F_q H_k(E; K)` of the $`H_k(E_q; K)`. If the $`n`-skeleton of $`C` is all of $`B`, then
$`E_n = E` and $`H_k(E; K)` projects onto the graded piece $`F_n H_k(E; K) / F_{n-1} H_k(E; K)`, the
object $`E^{\infty}_{n,k-n}` of the top column of the limit page
({forward}`TauCeti.TopCat.toTwistedSerreTopColumnEInfty`). Its kernel is the image of the twisted
homology of the part of $`E` over the $`(n - 1)`-skeleton
({forward}`TauCeti.TopCat.toTwistedSerreTopColumnEInfty_eq_zero_iff`).

Suppose moreover that $`p` is a Serre fibration and that $`C` has a single $`n`-cell $`j`, with
centre $`b = \chi_j(0)`, as for a closed $`n`-manifold with a CW structure having one top cell. Then
a class $`\alpha \in H_k(E; K)` lives over the fundamental class at $`b`
({name}`TauCeti.LocalCoefficientSystem.LivesOverFundamentalClass`) exactly when its image on the top
column is nonzero
({forward (full := TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero)}`LocalCoefficientSystem.livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero`).
This is the spectral-sequence reading of Proposition 2.6 of Barraud–Damian–Humilière–Oancea over a
base which need not be orientable. A nonorientable manifold base $`B` has a fundamental class only
in $`H_n(B; \mathrm{or}_B)`, and for $`K = p\cdot or_B` the classes of $`H_k(E; p^*\mathrm{or}_B)`
living over it are those detected on the top column of the Serre spectral sequence with these
coefficients. With constant coefficients this is
{name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.TopColumn")}`TauCeti.TopCat.livesOverFundamentalClass_iff_toSerreTopColumnEInfty_ne_zero`.

The proof combines the description of the kernel of the projection with the criterion that a class
lives over the fundamental class exactly when it does not come from the part of $`E` over the
$`(n - 1)`-skeleton
({name}`TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_notMem_range`).

The spectral sequences are indexed as in
{name (scope := "TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic")}`TauCeti.filteredSpaceSpectralSequence`:
the classical position $`(n, k - n)` is $`(a, b) = (1 - k - n, n - 1)`, so $`E^{\infty}_{n,k-n}` is
the limit object at $`b = n - 1` in degree $`a + b = -k`.

## Main definitions

* {forward}`TauCeti.TopCat.twistedSerreSpectralObject`: the Serre spectral object with coefficients
  in a local system on the total space.
* {forward}`TauCeti.TopCat.toTwistedSerreTopColumnEInfty`: the projection
  $`H_k(E; K) \longrightarrow E^{\infty}_{n,k-n}` onto the top column.

## Main results

* {forward}`TauCeti.TopCat.toTwistedSerreTopColumnEInfty_fac`: on the top piece of the filtration of
  the abutment, the projection is the quotient map onto the cokernel identified with
  $`E^{\infty}_{n,k-n}`.
* {forward}`TauCeti.TopCat.toTwistedSerreTopColumnEInfty_eq_zero_iff`: the kernel of the projection
  is the image of the twisted homology of the part of $`E` over the $`(n - 1)`-skeleton.
* {forward (full := TauCeti.LocalCoefficientSystem.livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero)}`LocalCoefficientSystem.livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero`:
  a class lives over the fundamental class at the centre of the top cell exactly when its image on
  the top column of the limit page is nonzero.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Proposition 2.6.
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Cambridge University Press, 2001,
  Chapter 5, the Serre spectral sequence with local coefficients.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H (homology with
  local coefficients, and the orientation local system of a manifold).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace TopCat

variable {E B : _root_.TopCat.{u}} [T2Space B] {R : Type*} [Ring R]

/-- *The Serre spectral object with local coefficients* of $`p : E \longrightarrow B` over a
relative CW complex $`C \subseteq B`, with coefficients in a local system {lean}`K` on {lean}`E`:
the spectral object of the filtration of the twisted chains of {lean}`E` by the twisted chains of
the preimages of the skeleta, with the restrictions of {lean}`K`. Its abutment in degree $`-n` is
$`H_n(E; K)` ({name}`TauCeti.LocalCoefficientSystem.twistedChainFiltrationAbutmentIso`). -/
abbrev twistedSerreSpectralObject (C : Set B) {D : Set B} [RelCWComplex C D] (p : E ⟶ B)
    (K : LocalCoefficientSystem.{_, u, u} R E) :=
  CochainComplex.spectralObject (CochainComplex.filtrationFunctor _
    (LocalCoefficientSystem.monotone_twistedChainFiltration K
      (monotone_preimageSkeleton (C := C) p)))

variable {p : E ⟶ B} {C D : Set B} [RelCWComplex C D] {n : ℕ}
  (K : LocalCoefficientSystem.{_, u, u} R E)
  (hC : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hC

variable (p) in
/-- *The projection onto the top column of the Serre spectral sequence with local coefficients.* Let
$`C \subseteq B` be a relative CW complex whose {lean}`n`-skeleton is all of {lean}`B`, and
{lean}`K` a local coefficient system on {lean}`E`. The twisted homology $`H_k(E; K)` is the top
piece $`F_n H_k(E; K)` of the filtration of the abutment of the Serre spectral sequence of
$`p : E \longrightarrow B` with coefficients in {lean}`K`, and this is its projection onto the
graded piece $`F_n H_k(E; K) / F_{n-1} H_k(E; K)`, the object $`E^{\infty}_{n,k-n}` of the limit
page at the classical position $`(n, k - n)`. -/
def toTwistedSerreTopColumnEInfty (k : ℕ) :
    K.twistedHomology k ⟶ (twistedSerreSpectralObject C p K).EInfty ((n : ℤ) - 1) (-k) :=
  K.twistedChainFiltrationToTopColumnEInfty (monotone_preimageSkeleton p)
    (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC) k

/-- The projection onto the top column of the Serre spectral sequence with local coefficients is
the projection {name}`TauCeti.LocalCoefficientSystem.twistedChainFiltrationToTopColumnEInfty` of the
skeletal filtration. -/
lemma toTwistedSerreTopColumnEInfty_def (k : ℕ) :
    toTwistedSerreTopColumnEInfty p K hC k =
      K.twistedChainFiltrationToTopColumnEInfty (monotone_preimageSkeleton p)
        (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC) k :=
  (rfl)

/-- *The defining property of the projection onto the top column.* On the top piece $`F_n H_k(E; K)`
of the filtration of the abutment, identified with $`H_k(E; K)`, the projection is the quotient map
onto the cokernel of $`F_{n-1} H_k(E; K) \longrightarrow F_n H_k(E; K)`, identified with
$`E^{\infty}_{n,k-n}`. -/
@[reassoc]
theorem toTwistedSerreTopColumnEInfty_fac (k : ℕ) :
    (twistedSerreSpectralObject C p K).abutmentFiltrationι ((n : ℤ) - 1 + 1) (-k) ≫
        (K.twistedChainFiltrationAbutmentIso (monotone_preimageSkeleton p) k).hom ≫
          toTwistedSerreTopColumnEInfty p K hC k =
      cokernel.π ((twistedSerreSpectralObject C p K).abutmentFiltrationMap ((n : ℤ) - 1) (-k)) ≫
        ((twistedSerreSpectralObject C p K).EInftyIsoCokernel ((n : ℤ) - 1) (-k)).inv :=
  K.twistedChainFiltrationToTopColumnEInfty_fac _
    (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC) k

instance (k : ℕ) : Epi (toTwistedSerreTopColumnEInfty p K hC k) := by
  rw [toTwistedSerreTopColumnEInfty_def]
  infer_instance

/-- The projection onto the top column vanishes on a class $`\alpha \in H_k(E; K)` exactly when
{lean}`α` comes from the twisted homology of the part of {lean}`E` over the $`(n - 1)`-skeleton,
with coefficients in the restriction of {lean}`K`. -/
theorem toTwistedSerreTopColumnEInfty_eq_zero_iff {k : ℕ} (α : K.twistedHomology k) :
    (toTwistedSerreTopColumnEInfty p K hC k).hom α = 0 ↔
      α ∈ LinearMap.range (LocalCoefficientSystem.twistedHomologyMap
        (TopPair.ofSubset (X := E) (p ⁻¹' (skeletonLT C n : Set B))).map K k).hom := by
  have h := K.twistedChainFiltrationToTopColumnEInfty_eq_zero_iff
    (monotone_preimageSkeleton (C := C) p) (preimageSkeleton_natCast_sub_one_add_one_eq_univ p hC)
    α
  rwa [preimageSkeleton_natCast_sub_one, ← TopPair.ofSubset_map] at h

end TopCat

namespace LocalCoefficientSystem

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {R : Type*} [Ring R] [T2Space B] {C D : Set B}
  [RelCWComplex C D] {n : ℕ} [Subsingleton (cell C n)] {j : cell C n}
  (hp : TopCat.serreFibrations p) (hC : (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B) = univ)
include hp hC

/-- *Classes living over the fundamental class are detected on the top column of the Serre spectral
sequence with local coefficients*: the spectral-sequence form of Proposition 2.6 of
Barraud–Damian–Humilière–Oancea over a base which need not be orientable. Let
$`p : E \longrightarrow B` be a Serre fibration, $`C \subseteq B` a relative CW complex whose
{lean}`n`-skeleton is all of {lean}`B` and which has a single {lean}`n`-cell {lean}`j`, with centre
$`b = \chi_j(0)`, and {lean}`K` a local coefficient system on {lean}`E`. A class
$`\alpha \in H_k(E; K)` lives over the fundamental class at $`b` exactly when its image in the
object $`E^{\infty}_{n,k-n}` of the top column of the limit page of the Serre spectral sequence with
coefficients in {lean}`K` is nonzero. -/
theorem livesOverFundamentalClass_iff_toTwistedSerreTopColumnEInfty_ne_zero
    (K : LocalCoefficientSystem.{_, u, u} R E) {k : ℕ} (α : K.twistedHomology k) :
    K.LivesOverFundamentalClass p (map n j 0) α ↔
      (TopCat.toTwistedSerreTopColumnEInfty p K hC k).hom α ≠ 0 := by
  rw [livesOverFundamentalClass_iff_notMem_range hp hC K α, Ne,
    TopCat.toTwistedSerreTopColumnEInfty_eq_zero_iff K hC α]

end LocalCoefficientSystem

end TauCeti
