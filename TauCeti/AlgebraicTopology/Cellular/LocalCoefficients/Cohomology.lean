/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains
import scripts.DocRoles

set_option doc.verso true

/-!
# Cellular cochains with values in a local system and the skeleta relative to the base

Let $`C \subseteq X` be a relative CW complex with skeleta $`X^n` and base $`X^{-1}`, and let $`L`
be a local coefficient system on $`C`. The cellular cochain complex
{name}`TauCeti.directCellularCochainComplex` of $`C` and $`L` has the groups
$`H^n(X^n, X^{n-1}; L)`, and its coboundary is the connecting morphism of the triple
$`(X^{n+1}, X^n, X^{n-1})`. This file rewrites the coboundary through the triples
$`(X^{n+1}, X^n, X^{-1})`, whose middle pairs $`(X^n, X^{-1})` are the skeleta relative to the base,
dually to the first part of
{module -checked}`TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology` for the cellular
chains.

* The cellular coboundary factors as the map $`H^n(X^n, X^{n-1}; L) \to H^n(X^n, X^{-1}; L)`
  ({forward}`TauCeti.directCellularOpcyclesπ`) followed by the connecting morphism
  $`H^n(X^n, X^{-1}; L) \to H^{n+1}(X^{n+1}, X^n; L)` of the triple $`(X^{n+1}, X^n, X^{-1})`
  ({forward}`TauCeti.directSkeletonBaseTripleδ`):
  {forward}`TauCeti.directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ`.
* The sequence of that triple is exact at $`H^{n+1}(X^{n+1}, X^n; L)`, through the connecting
  morphism and {forward}`TauCeti.directCellularOpcyclesπ`
  ({forward}`TauCeti.skeletonBaseTriple_directCohomology_exact_outer`), and at
  $`H^n(X^n, X^{-1}; L)`, through the restriction $`H^n(X^{n+1}, X^{-1}; L) \to H^n(X^n, X^{-1}; L)`
  ({forward}`TauCeti.directCohomologySkeletonBasePairRestrict`) and the connecting morphism
  ({forward}`TauCeti.skeletonBaseTriple_directCohomology_exact_inner`).

These are the two exactness statements from which the cellular cohomology is computed once the
relative cohomology of consecutive skeleta is known to vanish outside the degree of their cells,
$`H^k(X^n, X^{n-1}; K) = 0` for $`k \ne n`, the cohomological counterpart of
{name (scope := "TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Basic")}`TauCeti.isZero_twistedHomology_skeletonPair_of_ne`.
Granting that vanishing, {forward}`TauCeti.directCellularOpcyclesπ` is an epimorphism and the
restriction is a monomorphism, so the cokernel of the coboundary into degree $`n` is
$`H^n(X^n, X^{-1}; L)` and the cellular cohomology in degree $`n` is $`H^n(X^{n+1}, X^{-1}; L)`, as
for cellular homology
({name (scope := "TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology")}`TauCeti.twistedCellularHomologyIso`).
Neither the vanishing nor that computation is made here. Everything in this file holds for every
relative CW complex and every local system.

The base $`X^{-1}` is $`\operatorname{skeletonLT}(C, 0)`, as in {name}`TauCeti.skeletonBasePair`. In
degree $`0` the pairs $`(X^0, X^{-1})` of {name}`TauCeti.skeletonBasePair` and
{name}`TauCeti.skeletonPair` coincide, and {forward}`TauCeti.directCellularOpcyclesπ` is the
identity there.

## Main definitions

* {forward}`TauCeti.directCellularOpcyclesπ`: $`H^n(X^n, X^{n-1}; L) \to H^n(X^n, X^{-1}; L)`.
* {forward}`TauCeti.directSkeletonBaseTripleδ`: the connecting morphism
  $`H^n(X^n, X^{-1}; L) \to H^{n+1}(X^{n+1}, X^n; L)`.
* {forward}`TauCeti.directCohomologySkeletonBasePairRestrict`:
  $`H^k(X^{n+1}, X^{-1}; L) \to H^k(X^n, X^{-1}; L)`.

## Main results

* {forward}`TauCeti.directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ`:
  the cellular coboundary factors through $`H^n(X^n, X^{-1}; L)`.
* {forward}`TauCeti.skeletonBaseTriple_directCohomology_exact_outer`,
  {forward}`TauCeti.skeletonBaseTriple_directCohomology_exact_inner`: the two exactness statements.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.1 (cellular cohomology, Theorem 3.5) and
  Section 3.H.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapter VI.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe w v u

namespace TauCeti

variable {R : Type u} [Ring R] {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-! ### The maps of the triples $`(X^{n+1}, X^n, X^{-1})` -/

/-- The map $`H^n(X^n, X^{n-1}; L) \to H^n(X^n, X^{-1}; L)` induced by the identity of $`X^n`, the
cohomological counterpart of
{name (scope := "TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Homology")}`TauCeti.twistedCellularCyclesι`.
For $`n = 0` the two pairs are $`(X^0, X^{-1})` and the map is the identity. -/
def directCellularOpcyclesπ : (n : ℕ) →
    (directCellularCochainGroup C L n ⟶
      (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) n)
  | 0 => 𝟙 _
  | n + 1 => (skeletonBaseTriple C n).directCohomologyTotalToOuter
      (skeletonSystem C L (n + 1 + 1)) (n + 1)

/-- In degree $`0`, {name}`TauCeti.directCellularOpcyclesπ` is the identity. -/
@[simp]
lemma directCellularOpcyclesπ_zero : directCellularOpcyclesπ C L 0 = 𝟙 _ := (rfl)

/-- In degree $`n + 1`, {name}`TauCeti.directCellularOpcyclesπ` is the map from the outer pair to
the total pair of the triple $`(X^{n+1}, X^n, X^{-1})`. -/
lemma directCellularOpcyclesπ_succ (n : ℕ) :
    directCellularOpcyclesπ C L (n + 1) = (skeletonBaseTriple C n).directCohomologyTotalToOuter
      (skeletonSystem C L (n + 1 + 1)) (n + 1) :=
  (rfl)

/-- The connecting morphism $`H^n(X^n, X^{-1}; L) \to H^{n+1}(X^{n+1}, X^n; L)` of the triple
$`(X^{n+1}, X^n, X^{-1})`, after the coefficient identification
{name}`TauCeti.skeletonPairSubspaceSystemIso`. -/
def directSkeletonBaseTripleδ (n : ℕ) :
    (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) n ⟶
      directCellularCochainGroup C L (n + 1) :=
  (skeletonBasePair C n).directCohomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C L (n + 1)).inv n ≫
    (skeletonBaseTriple C n).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1)

/-- {name}`TauCeti.directSkeletonBaseTripleδ` is the coefficient identification followed by the
connecting morphism of the triple. -/
lemma directSkeletonBaseTripleδ_def (n : ℕ) :
    directSkeletonBaseTripleδ C L n =
      (skeletonBasePair C n).directCohomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).inv n ≫
        (skeletonBaseTriple C n).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1) :=
  (rfl)

/-- The coefficient identification {name}`TauCeti.skeletonPairSubspaceSystemIso` followed by
{name}`TauCeti.directSkeletonBaseTripleδ` is the connecting morphism of the triple
$`(X^{n+1}, X^n, X^{-1})`. -/
@[reassoc (attr := simp)]
lemma directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ (n : ℕ) :
    (skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n ≫ directSkeletonBaseTripleδ C L n =
      (skeletonBaseTriple C n).directCohomologyδ (skeletonSystem C L (n + 1 + 1)) n (n + 1) :=
  TopPair.directCohomologyCoefficientMap_hom_inv_id_assoc (skeletonBasePair C n)
    (skeletonPairSubspaceSystemIso C L (n + 1)) n _

/-- The restriction $`H^k(X^{n+1}, X^{-1}; L) \to H^k(X^n, X^{-1}; L)` along the inclusion of pairs,
followed by the coefficient identification {name}`TauCeti.skeletonPairSubspaceSystemIso`. -/
def directCohomologySkeletonBasePairRestrict (n k : ℕ) :
    (skeletonBasePair C (n + 1)).directCohomology (skeletonSystem C L (n + 1 + 1)) k ⟶
      (skeletonBasePair C n).directCohomology (skeletonSystem C L (n + 1)) k :=
  TopPair.directCohomologyMap (TopTriple.innerToTotal.app (skeletonBaseTriple C n))
      (skeletonSystem C L (n + 1 + 1)) k ≫
    (skeletonBasePair C n).directCohomologyCoefficientMap
      (skeletonPairSubspaceSystemIso C L (n + 1)).hom k

/-- {name}`TauCeti.directCohomologySkeletonBasePairRestrict` is the restriction along the inclusion
of pairs followed by the coefficient identification. -/
lemma directCohomologySkeletonBasePairRestrict_def (n k : ℕ) :
    directCohomologySkeletonBasePairRestrict C L n k =
      TopPair.directCohomologyMap (TopTriple.innerToTotal.app (skeletonBaseTriple C n))
          (skeletonSystem C L (n + 1 + 1)) k ≫
        (skeletonBasePair C n).directCohomologyCoefficientMap
          (skeletonPairSubspaceSystemIso C L (n + 1)).hom k :=
  (rfl)

/-- The restriction $`H^n(X^{n+1}, X^{-1}; L) \to H^n(X^n, X^{-1}; L)` followed by the connecting
morphism of the triple $`(X^{n+1}, X^n, X^{-1})` is zero. -/
@[reassoc (attr := simp)]
lemma directCohomologySkeletonBasePairRestrict_comp_directSkeletonBaseTripleδ (n : ℕ) :
    directCohomologySkeletonBasePairRestrict C L n n ≫ directSkeletonBaseTripleδ C L n = 0 := by
  rw [directCohomologySkeletonBasePairRestrict]
  -- The restriction ends in the triple's inner pair, which is `skeletonBasePair C n` only up to
  -- unfolding the pair constructors, so the cancellation is applied as a term rather than by `rw`.
  refine (Category.assoc _ _ _).trans ((_ ≫=
    directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ C L n).trans ?_)
  exact (skeletonBaseTriple C n).directCohomologyMap_innerToTotal_comp_directCohomologyδ _ n (n + 1)

/-- The connecting morphism of the triple $`(X^{n+1}, X^n, X^{-1})` followed by the map
$`H^{n+1}(X^{n+1}, X^n; L) \to H^{n+1}(X^{n+1}, X^{-1}; L)` is zero. -/
@[reassoc (attr := simp)]
lemma directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ (n : ℕ) :
    directSkeletonBaseTripleδ C L n ≫ directCellularOpcyclesπ C L (n + 1) = 0 := by
  rw [directSkeletonBaseTripleδ, directCellularOpcyclesπ_succ]
  refine (Category.assoc _ _ _).trans ?_
  -- `directCohomologyδ_comp_directCohomologyTotalToOuter` is stated for the triple's own pairs;
  -- `erw` matches them.
  erw [(skeletonBaseTriple C n).directCohomologyδ_comp_directCohomologyTotalToOuter _ n (n + 1),
    comp_zero]

/-- {name}`TauCeti.directCellularOpcyclesπ` followed by the map
$`H^n(X^n, X^{-1}; L) \to H^n(X^n; L)` is the map $`H^n(X^n, X^{n-1}; L) \to H^n(X^n; L)`. -/
@[reassoc (attr := simp)]
lemma directCellularOpcyclesπ_comp_directCohomologyπ (n : ℕ) :
    directCellularOpcyclesπ C L n ≫
        (skeletonBasePair C n).directCohomologyπ (skeletonSystem C L (n + 1)) n =
      (skeletonPair C n).directCohomologyπ (skeletonSystem C L (n + 1)) n := by
  cases n with
  | zero => exact Category.id_comp _
  | succ n =>
    exact (skeletonBaseTriple C n).directCohomologyTotalToOuter_comp_directCohomologyπ _ (n + 1)

/-- *The cellular coboundary factors through the base pair*: it is the map
$`H^n(X^n, X^{n-1}; L) \to H^n(X^n, X^{-1}; L)` followed by the connecting morphism
$`H^n(X^n, X^{-1}; L) \to H^{n+1}(X^{n+1}, X^n; L)` of the triple $`(X^{n+1}, X^n, X^{-1})`. -/
lemma directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ
    (n : ℕ) :
    directCellularCoboundary C L n =
      directCellularOpcyclesπ C L n ≫ directSkeletonBaseTripleδ C L n := by
  rw [directCellularCoboundary_def, directSkeletonBaseTripleδ,
    (skeletonBaseTriple C n).directCohomologyδ_eq_directCohomologyπ_comp_directCohomologyδ _ n
      (n + 1) rfl]
  -- Both sides end with the connecting morphism of the pair `(Xⁿ⁺¹, Xⁿ)`. The inner pair of the
  -- triple is `skeletonBasePair C n` only after unfolding the pair constructors, so the naturality
  -- square is applied with `erw`.
  rw [← directCellularOpcyclesπ_comp_directCohomologyπ]
  simp only [Category.assoc]
  erw [TopPair.directCohomologyπ_naturality_coefficient_assoc]

/-- Exactness at $`H^n(X^n, X^{-1}; L)` in the sequence of the triple $`(X^{n+1}, X^n, X^{-1})`: the
classes of $`H^n(X^n, X^{-1}; L)` killed by the connecting morphism are the restrictions from
$`H^n(X^{n+1}, X^{-1}; L)`. -/
lemma skeletonBaseTriple_directCohomology_exact_inner (n : ℕ) :
    (ShortComplex.mk _ _
      (directCohomologySkeletonBasePairRestrict_comp_directSkeletonBaseTripleδ C L n)).Exact :=
  ShortComplex.exact_of_iso
    (S₁ := ShortComplex.mk _ _
      ((skeletonBaseTriple C n).directCohomologyMap_innerToTotal_comp_directCohomologyδ
        (skeletonSystem C L (n + 1 + 1)) n (n + 1) rfl))
    -- `(· :)` elaborates the coefficient isomorphism on its own: against the expected type, the
    -- cohomology of the triple's inner pair, instance search does not find its `IsIso` instance.
    (ShortComplex.isoMk (Iso.refl _) (asIso ((skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n) :) (Iso.refl _)
      ((Category.id_comp _).trans (directCohomologySkeletonBasePairRestrict_def C L n n))
      ((directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ C L n).trans
        (Category.comp_id _).symm))
    ((skeletonBaseTriple C n).directCohomology_exact_inner _ n (n + 1) rfl)

/-- The cellular coboundary out of degree {lean}`n` followed by the map
$`H^{n+1}(X^{n+1}, X^n; L) \to H^{n+1}(X^{n+1}, X^{-1}; L)` is zero. -/
@[reassoc (attr := simp)]
lemma directCellularCoboundary_comp_directCellularOpcyclesπ (n : ℕ) :
    directCellularCoboundary C L n ≫ directCellularOpcyclesπ C L (n + 1) = 0 := by
  rw [directCellularCoboundary_eq_directCellularOpcyclesπ_comp_directSkeletonBaseTripleδ,
    Category.assoc, directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ, comp_zero]

/-- Exactness at $`H^{n+1}(X^{n+1}, X^n; L)` in the sequence of the triple
$`(X^{n+1}, X^n, X^{-1})`: the cellular cochains of degree $`n + 1` vanishing in
$`H^{n+1}(X^{n+1}, X^{-1}; L)` are the images of the connecting morphism. -/
lemma skeletonBaseTriple_directCohomology_exact_outer (n : ℕ) :
    (ShortComplex.mk _ _ (directSkeletonBaseTripleδ_comp_directCellularOpcyclesπ C L n)).Exact :=
  ShortComplex.exact_of_iso
    (S₁ := ShortComplex.mk _ _
      ((skeletonBaseTriple C n).directCohomologyδ_comp_directCohomologyTotalToOuter
        (skeletonSystem C L (n + 1 + 1)) n (n + 1) rfl))
    (ShortComplex.isoMk (asIso ((skeletonBasePair C n).directCohomologyCoefficientMap
        (skeletonPairSubspaceSystemIso C L (n + 1)).hom n)) (Iso.refl _) (Iso.refl _)
      ((directCohomologyCoefficientMap_hom_comp_directSkeletonBaseTripleδ C L n).trans
        (Category.comp_id _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))
    ((skeletonBaseTriple C n).directCohomology_exact_outer _ n (n + 1) rfl)

end TauCeti
