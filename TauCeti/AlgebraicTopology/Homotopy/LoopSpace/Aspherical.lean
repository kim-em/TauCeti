/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology
public import TauCeti.AlgebraicTopology.Singular.Homotopy.HomotopyDiscrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Acyclicity of loop spaces and aspherical spaces

For a pointed space $`(X, x)`, the loop-space shift identifies $`\pi_k(\Omega X)` with
$`\pi_{k+1}(X, x)` in every degree $`k \ge 0`, and therefore identifies $`\pi_k(\Omega^2X)` with
$`\pi_{k+2}(X, x)`. Combined with Eilenberg's based-cube retraction
({name}`TauCeti.isZero_homology_normalizedCubicalChainComplex_of_subsingleton_homotopyGroup`) and
the higher cubical Hurewicz isomorphism ({name}`HomotopyGroup.cubicalHurewiczAddEquiv` and
{name}`HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv`), this yields the homological
characterization of vanishing higher homotopy groups:

* A loop space $`\Omega X` (or $`\Omega^M X`) is path connected with vanishing positive-degree
  integral homology if and only if $`\pi_{n+1}(X, x)` is trivial for every $`n : \mathbb{N}`.
* A double loop space $`\Omega^2X` (or $`\Omega^M \Omega^M X`) is path connected with vanishing
  positive-degree integral homology if and only if $`\pi_{n+2}(X, x)` is trivial for every
  $`n : \mathbb{N}`.
* In particular, when $`X` is path connected, $`\Omega^2X` (or $`\Omega^M \Omega^M X`) has the
  integral homology of a point if and only if $`X` is aspherical ({name}`TauCeti.IsAspherical`),
  i.e., an Eilenberg--Mac Lane space $`K(\pi_1(X, x), 1)`
  ({name}`TauCeti.IsEilenbergMacLaneSpaceOne`). In the forward direction, the positive-degree
  homology of $`\Omega^2X` and $`\Omega^M \Omega^M X` vanishes with coefficients in any ring.
* If $`\pi_{n+2}(X, x)` is trivial for every $`n : \mathbb{N}`, the Moore loop space $`\Omega^M X`
  itself has no homology in positive degrees, with coefficients in any ring, although it need not be
  path connected: its path components are the elements of $`\pi_1(X, x)`, and each of them is weakly
  contractible.

Both the fixed-interval and Moore loop-space models, as well as simplicial singular chains and
normalized cubical chains, are treated.

The arbitrary-ring vanishing results allow $`X` in an arbitrary universe $`u` and a coefficient
ring $`R` in the same universe $`u`. The integral-homology characterizations use $`X` of type
{lean}`Type`: the chain functors {forward_lean (ns := TauCeti.MooreLoopSpace)}`singularChains` and
{forward_lean (ns := TauCeti.MooreLoopSpace)}`normalizedCubicalChainComplex` share the universe of
the space and coefficient ring, so their specializations to $`\mathbb{Z}` take small spaces. The
Hurewicz equivalences used here have the same scope.

## Main results

* {forward}`TauCeti.isZero_homology_normalizedCubicalChainComplex_doubleLoopSpace`,
  {forward}`TauCeti.isZero_homology_singularChains_doubleLoopSpace`,
  {forward}`TauCeti.MooreLoopSpace.isZero_homology_normalizedCubicalChainComplex_double`,
  {forward}`TauCeti.MooreLoopSpace.isZero_homology_singularChains_double`: vanishing of the
  positive-degree homology of $`\Omega^2X` and $`\Omega^M \Omega^M X` over any coefficient ring when
  $`\pi_{n+2}(X, x)` vanishes for all $`n`.
* {forward}`TauCeti.MooreLoopSpace.isZero_homology_normalizedCubicalChainComplex_of_forall_subsingleton`,
  {forward}`TauCeti.MooreLoopSpace.isZero_homology_singularChains_of_forall_subsingleton`: under the
  same hypothesis, vanishing of the positive-degree homology of $`\Omega^M X`.
* {forward}`TauCeti.pathConnectedSpace_doubleLoopSpace_and_forall_isZero_homology_singularChains_iff`,
  {forward}`TauCeti.MooreLoopSpace.pathConnectedSpace_double_and_forall_isZero_homology_singularChains_iff`:
  $`\Omega^2X` and $`\Omega^M \Omega^M X` have the integral homology of a point if and only if
  $`\pi_{n+2}(X, x)` vanishes for all $`n`.
* {forward}`TauCeti.isAspherical_iff_doubleLoopSpace_singularHomology`,
  {forward}`TauCeti.isAspherical_iff_doubleLoopSpace_cubicalHomology`,
  {forward}`TauCeti.MooreLoopSpace.isAspherical_iff_double_singularHomology`,
  {forward}`TauCeti.MooreLoopSpace.isAspherical_iff_double_cubicalHomology`: for path-connected
  $`X`, $`\Omega^2X` and $`\Omega^M \Omega^M X` have the integral homology of a point if and only if
  $`X` is aspherical / a $`K(\pi_1(X, x), 1)` (Barraud--Damian--Humilière--Oancea, Lemma 3.41).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Lemma 3.41.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, §4.1 and Theorem 4.32.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomotopyGroup
open scoped Topology Topology.Homotopy

namespace TauCeti

universe u

section ArbitraryRing

variable {X : Type u} [TopologicalSpace X] (R : Type u) [Ring R]

/-! ### Vanishing of positive-degree homology over an arbitrary coefficient ring -/

/-- If $`\pi_{n + 1} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree normalized
cubical homology of {lean}`Ω X x` vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_normalizedCubicalChainComplex_loopSpace {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((normalizedCubicalChainComplex R).obj (TopCat.of (Ω X x))).homology m) :=
  isZero_homology_normalizedCubicalChainComplex_of_subsingleton_homotopyGroup
    (x := Path.refl x)
    (fun k _ ↦ (forall_subsingleton_homotopyGroup_loopSpace_iff x).mpr hX k) R hm0
    (Nat.lt_succ_self m)

/-- If $`\pi_{n + 1} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree singular
homology of {lean}`Ω X x` vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_singularChains_loopSpace {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((singularChains R).obj (TopCat.of (Ω X x))).homology m) :=
  (isZero_homology_normalizedCubicalChainComplex_loopSpace R hX hm0).of_iso
    (singularCubicalHomologyIso R (TopCat.of (Ω X x)) m)

/-- If $`\pi_{n + 2} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree normalized
cubical homology of {lean}`Ω (Ω X x) (Path.refl x)` vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_normalizedCubicalChainComplex_doubleLoopSpace {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 2) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((normalizedCubicalChainComplex R).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology m) :=
  isZero_homology_normalizedCubicalChainComplex_loopSpace R
    (fun n ↦ (pathLoopSpaceMulEquiv (X := X) (x := x) n).toEquiv.subsingleton_congr.mpr (hX n)) hm0

/-- If $`\pi_{n + 2} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree singular
homology of {lean}`Ω (Ω X x) (Path.refl x)` vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_singularChains_doubleLoopSpace {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 2) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((singularChains R).obj (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology m) :=
  (isZero_homology_normalizedCubicalChainComplex_doubleLoopSpace R hX hm0).of_iso
    (singularCubicalHomologyIso R (TopCat.of (Ω (Ω X x) (Path.refl x))) m)

namespace MooreLoopSpace

/-- If $`\pi_{n + 1} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree normalized
cubical homology of {lean}`MooreLoopSpace X x` vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_normalizedCubicalChainComplex {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace X x))).homology m) :=
  isZero_homology_normalizedCubicalChainComplex_of_subsingleton_homotopyGroup
    (x := (1 : MooreLoopSpace X x))
    (fun k _ ↦ (forall_subsingleton_homotopyGroup_iff x).mpr hX k) R hm0 (Nat.lt_succ_self m)

/-- If $`\pi_{n + 1} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree singular
homology of {lean}`MooreLoopSpace X x` vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_singularChains {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 1) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((singularChains R).obj (TopCat.of (MooreLoopSpace X x))).homology m) :=
  (isZero_homology_normalizedCubicalChainComplex R hX hm0).of_iso
    (singularCubicalHomologyIso R (TopCat.of (MooreLoopSpace X x)) m)

/-- If $`\pi_{n + 2} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree normalized
cubical homology of the double Moore loop space vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_normalizedCubicalChainComplex_double {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 2) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((normalizedCubicalChainComplex R).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology m) :=
  isZero_homology_normalizedCubicalChainComplex R
    (fun n ↦ (homotopyGroupMulEquiv x n).toEquiv.subsingleton_congr.mpr (hX n)) hm0

/-- If $`\pi_{n + 2} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree singular
homology of the double Moore loop space vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_singularChains_double {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 2) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((singularChains R).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology m) :=
  (isZero_homology_normalizedCubicalChainComplex_double R hX hm0).of_iso
    (singularCubicalHomologyIso R (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1)) m)

/-- *The Moore loop space of an aspherical space has no homology in positive degrees.* If
$`\pi_{n + 2} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree normalized cubical
homology of {lean}`MooreLoopSpace X x` vanishes over any coefficient ring {lean}`R`. The loop space
need not be path connected: its path components are the elements of $`\pi_1(X, x)`, and each of them
is weakly contractible. -/
theorem isZero_homology_normalizedCubicalChainComplex_of_forall_subsingleton {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 2) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((normalizedCubicalChainComplex R).obj (TopCat.of (MooreLoopSpace X x))).homology m) :=
  TauCeti.isZero_homology_normalizedCubicalChainComplex_of_forall_subsingleton_homotopyGroup R
    (fun n γ ↦ (subsingleton_homotopyGroup_succ_iff γ n).2 (hX n)) hm0

/-- *The Moore loop space of an aspherical space has no singular homology in positive degrees.* If
$`\pi_{n + 2} X x` vanishes for all $`n : \mathbb{N}`, then the positive-degree singular homology of
{lean}`MooreLoopSpace X x` vanishes over any coefficient ring {lean}`R`. -/
theorem isZero_homology_singularChains_of_forall_subsingleton {x : X}
    (hX : ∀ n : ℕ, Subsingleton (π_ (n + 2) X x)) {m : ℕ} (hm0 : m ≠ 0) :
    IsZero (((singularChains R).obj (TopCat.of (MooreLoopSpace X x))).homology m) :=
  (isZero_homology_normalizedCubicalChainComplex_of_forall_subsingleton R hX hm0).of_iso
    (singularCubicalHomologyIso R (TopCat.of (MooreLoopSpace X x)) m)

end MooreLoopSpace

end ArbitraryRing

/-! ### Homological characterization via the Hurewicz isomorphism -/

section IntegralHomology

variable {X : Type} [TopologicalSpace X]

/-- The fixed-interval loop space {lean}`Ω X x` is path connected with vanishing positive-degree
integral singular homology if and only if $`\pi_{n + 1} X x` is trivial for every $`n : \mathbb{N}`.
-/
theorem pathConnectedSpace_loopSpace_and_forall_isZero_homology_singularChains_iff (x : X) :
    (PathConnectedSpace (Ω X x) ∧
        ∀ m ≠ 0, IsZero (((singularChains ℤ).obj (TopCat.of (Ω X x))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 1) X x) := by
  constructor
  · rintro ⟨hpc, hH⟩
    let hHomology : Subsingleton (((singularChains ℤ).obj (TopCat.of (Ω X x))).homology 1) :=
      ModuleCat.subsingleton_of_isZero (hH 1 one_ne_zero)
    let hPiTwo : Subsingleton (π_ 2 X x) :=
      (Additive.ofMul.trans
        (pathLoopSpaceFirstHomologyAddEquiv x).toEquiv).subsingleton_congr.mpr hHomology
    let hLoopPiOne : Subsingleton (π_ 1 (Ω X x) (Path.refl x)) :=
      (pathLoopSpaceMulEquiv (X := X) (x := x) 0).toEquiv.subsingleton_congr.mpr hPiTwo
    exact (forall_subsingleton_homotopyGroup_loopSpace_iff x).mp
      (subsingleton_homotopyGroup_of_isZero_homology_singularChains (Path.refl x)
        fun n ↦ hH (n + 2) (Nat.succ_ne_zero _))
  · intro hX
    exact ⟨(pathConnectedSpace_loopSpace_iff_subsingleton_pi1 x).mpr (hX 0),
      fun _ hm0 ↦ isZero_homology_singularChains_loopSpace ℤ hX hm0⟩

/-- The fixed-interval loop space {lean}`Ω X x` is path connected with vanishing positive-degree
integral normalized cubical homology if and only if $`\pi_{n + 1} X x` is trivial for every
$`n : \mathbb{N}`. -/
theorem pathConnectedSpace_loopSpace_and_forall_isZero_homology_normalizedCubicalChainComplex_iff
    (x : X) :
    (PathConnectedSpace (Ω X x) ∧
        ∀ m ≠ 0,
          IsZero (((normalizedCubicalChainComplex ℤ).obj (TopCat.of (Ω X x))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 1) X x) := by
  rw [← pathConnectedSpace_loopSpace_and_forall_isZero_homology_singularChains_iff x]
  refine and_congr_right' (forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_)
  exact (singularCubicalHomologyIso ℤ (TopCat.of (Ω X x)) m).isZero_iff.symm

/-- The fixed-interval double loop space {lean}`Ω (Ω X x) (Path.refl x)` is path connected with
vanishing positive-degree integral singular homology if and only if $`\pi_{n + 2} X x` is trivial
for every $`n : \mathbb{N}`. -/
theorem pathConnectedSpace_doubleLoopSpace_and_forall_isZero_homology_singularChains_iff (x : X) :
    (PathConnectedSpace (Ω (Ω X x) (Path.refl x)) ∧
        ∀ m ≠ 0,
          IsZero (((singularChains ℤ).obj (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 2) X x) :=
  (pathConnectedSpace_loopSpace_and_forall_isZero_homology_singularChains_iff (Path.refl x)).trans
    (forall_congr' fun n ↦
      (pathLoopSpaceMulEquiv (X := X) (x := x) n).toEquiv.subsingleton_congr)

/-- The fixed-interval double loop space {lean}`Ω (Ω X x) (Path.refl x)` is path connected with
vanishing positive-degree integral normalized cubical homology if and only if $`\pi_{n + 2} X x` is
trivial for every $`n : \mathbb{N}`. -/
theorem
    pathConnectedSpace_doubleLoopSpace_and_forall_isZero_homology_normalizedCubicalChainComplex_iff
    (x : X) :
    (PathConnectedSpace (Ω (Ω X x) (Path.refl x)) ∧
        ∀ m ≠ 0, IsZero (((normalizedCubicalChainComplex ℤ).obj
          (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 2) X x) :=
  (pathConnectedSpace_loopSpace_and_forall_isZero_homology_normalizedCubicalChainComplex_iff
    (Path.refl x)).trans
    (forall_congr' fun n ↦
      (pathLoopSpaceMulEquiv (X := X) (x := x) n).toEquiv.subsingleton_congr)

/-- *Barraud--Damian--Humilière--Oancea, Lemma 3.41 (fixed-interval singular homology).* A
path-connected space {lean}`X` is aspherical if and only if its double loop space
{lean}`Ω (Ω X x) (Path.refl x)` is path connected with vanishing positive-degree integral singular
homology. -/
theorem isAspherical_iff_doubleLoopSpace_singularHomology (x : X) [PathConnectedSpace X] :
    IsAspherical X x ↔
      PathConnectedSpace (Ω (Ω X x) (Path.refl x)) ∧
        ∀ m ≠ 0,
          IsZero (((singularChains ℤ).obj (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology m) := by
  rw [isAspherical_iff,
    pathConnectedSpace_doubleLoopSpace_and_forall_isZero_homology_singularChains_iff]
  exact and_iff_right inferInstance

/-- *Barraud--Damian--Humilière--Oancea, Lemma 3.41 (fixed-interval cubical homology).* A
path-connected space {lean}`X` is aspherical if and only if its double loop space
{lean}`Ω (Ω X x) (Path.refl x)` is path connected with vanishing positive-degree integral normalized
cubical homology. -/
theorem isAspherical_iff_doubleLoopSpace_cubicalHomology (x : X) [PathConnectedSpace X] :
    IsAspherical X x ↔
      PathConnectedSpace (Ω (Ω X x) (Path.refl x)) ∧
        ∀ m ≠ 0, IsZero (((normalizedCubicalChainComplex ℤ).obj
          (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology m) := by
  rw [isAspherical_iff,
    pathConnectedSpace_doubleLoopSpace_and_forall_isZero_homology_normalizedCubicalChainComplex_iff]
  exact and_iff_right inferInstance

namespace MooreLoopSpace

/-- The Moore loop space {lean}`MooreLoopSpace X x` is path connected with vanishing positive-degree
integral singular homology if and only if $`\pi_{n + 1} X x` is trivial for every $`n : \mathbb{N}`.
-/
theorem pathConnectedSpace_and_forall_isZero_homology_singularChains_iff (x : X) :
    (PathConnectedSpace (MooreLoopSpace X x) ∧
        ∀ m ≠ 0, IsZero (((singularChains ℤ).obj (TopCat.of (MooreLoopSpace X x))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 1) X x) := by
  rw [← pathConnectedSpace_loopSpace_and_forall_isZero_homology_singularChains_iff x]
  refine and_congr
    ((pathConnectedSpace_iff_subsingleton_pi1 x).trans
      (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 x).symm)
    (forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_)
  exact ((homotopyEquivPath x).singularHomologyIso (ModuleCat.of ℤ ℤ) m).isZero_iff

/-- The Moore loop space {lean}`MooreLoopSpace X x` is path connected with vanishing positive-degree
integral normalized cubical homology if and only if $`\pi_{n + 1} X x` is trivial for every
$`n : \mathbb{N}`. -/
theorem pathConnectedSpace_and_forall_isZero_homology_normalizedCubicalChainComplex_iff (x : X) :
    (PathConnectedSpace (MooreLoopSpace X x) ∧
        ∀ m ≠ 0, IsZero (((normalizedCubicalChainComplex ℤ).obj
          (TopCat.of (MooreLoopSpace X x))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 1) X x) := by
  rw [← pathConnectedSpace_and_forall_isZero_homology_singularChains_iff x]
  refine and_congr_right' (forall_congr' fun m ↦ imp_congr_right fun _ ↦ ?_)
  exact (singularCubicalHomologyIso ℤ (TopCat.of (MooreLoopSpace X x)) m).isZero_iff.symm

/-- The double Moore loop space {lean}`MooreLoopSpace (MooreLoopSpace X x) 1` is path connected with
vanishing positive-degree integral singular homology if and only if $`\pi_{n + 2} X x` is trivial
for every $`n : \mathbb{N}`. -/
theorem pathConnectedSpace_double_and_forall_isZero_homology_singularChains_iff (x : X) :
    (PathConnectedSpace (MooreLoopSpace (MooreLoopSpace X x) 1) ∧
        ∀ m ≠ 0, IsZero (((singularChains ℤ).obj
          (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 2) X x) :=
  (pathConnectedSpace_and_forall_isZero_homology_singularChains_iff
    (1 : MooreLoopSpace X x)).trans
    (forall_congr' fun n ↦ (homotopyGroupMulEquiv x n).toEquiv.subsingleton_congr)

/-- The double Moore loop space {lean}`MooreLoopSpace (MooreLoopSpace X x) 1` is path connected with
vanishing positive-degree integral normalized cubical homology if and only if $`\pi_{n + 2} X x` is
trivial for every $`n : \mathbb{N}`. -/
theorem pathConnectedSpace_double_and_forall_isZero_homology_normalizedCubicalChainComplex_iff
    (x : X) :
    (PathConnectedSpace (MooreLoopSpace (MooreLoopSpace X x) 1) ∧
        ∀ m ≠ 0, IsZero (((normalizedCubicalChainComplex ℤ).obj
          (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology m)) ↔
      ∀ n : ℕ, Subsingleton (π_ (n + 2) X x) :=
  (pathConnectedSpace_and_forall_isZero_homology_normalizedCubicalChainComplex_iff
    (1 : MooreLoopSpace X x)).trans
    (forall_congr' fun n ↦ (homotopyGroupMulEquiv x n).toEquiv.subsingleton_congr)

/-- *Barraud--Damian--Humilière--Oancea, Lemma 3.41 (Moore singular homology).* A path-connected
space {lean}`X` is aspherical if and only if its double Moore loop space is path connected with
vanishing positive-degree integral singular homology. -/
theorem isAspherical_iff_double_singularHomology (x : X) [PathConnectedSpace X] :
    IsAspherical X x ↔
      PathConnectedSpace (MooreLoopSpace (MooreLoopSpace X x) 1) ∧
        ∀ m ≠ 0, IsZero (((singularChains ℤ).obj
          (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology m) := by
  rw [isAspherical_iff, pathConnectedSpace_double_and_forall_isZero_homology_singularChains_iff]
  exact and_iff_right inferInstance

/-- *Barraud--Damian--Humilière--Oancea, Lemma 3.41 (Moore cubical homology).* A path-connected
space {lean}`X` is aspherical if and only if its double Moore loop space is path connected with
vanishing positive-degree integral normalized cubical homology. -/
theorem isAspherical_iff_double_cubicalHomology (x : X) [PathConnectedSpace X] :
    IsAspherical X x ↔
      PathConnectedSpace (MooreLoopSpace (MooreLoopSpace X x) 1) ∧
        ∀ m ≠ 0, IsZero (((normalizedCubicalChainComplex ℤ).obj
          (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology m) := by
  rw [isAspherical_iff,
    pathConnectedSpace_double_and_forall_isZero_homology_normalizedCubicalChainComplex_iff]
  exact and_iff_right inferInstance

end MooreLoopSpace

end IntegralHomology

end TauCeti
