/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
public import TauCeti.AlgebraicTopology.Singular.Twisted.CompactSupport.Relative
public import TauCeti.Topology.VectorBundle.MayerVietoris.Twisted
public import TauCeti.Topology.VectorBundle.ZeroSection
import TauCeti.Topology.FiberBundle.Trivialization
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted homology of the Thom pair over finite trivializing unions

Let $`E \to B` be a fibre bundle whose fibres have a zero, with Thom pair $`(E, E_0)`, $`E_0` the
complement of the zero section, and let $`L` be a local coefficient system on the total space. Every
compact subset of the total space projects into finitely many of the chosen trivializing open sets
({name}`IsCompact.exists_finset_subset_preimage_biUnion_baseSet`). So the relative homology
$`H_k(E, E_0; L)` with coefficients in $`L` is the filtered colimit, over finite sets $`s` of base
points, of the relative homology of the Thom pairs $`(E|_W, E_0|_W)` over the unions $`W` of the
trivializing sets at the points of $`s`
({forward}`TauCeti.isColimitThomPairFiniteTrivializingUnionTwistedHomologyCocone`), with $`L`
restricted to each.

This is the local-coefficient form of the constant-coefficient colimit presentation
{name (scope := "TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion")}`TauCeti.isColimitMapCoconeSingularHomologyThomPairFiniteTrivializingUnion`:
the passage from finite unions of trivializing sets to an arbitrary base in Milnor and Stasheff's
proof of the Thom isomorphism, for homology with local coefficients.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10, the proof of Theorem 10.4 (finite trivializing unions and directed unions
  of chains).
* A. Hatcher, _Algebraic Topology_, Section 3.H (homology with local coefficients).
-/

public noncomputable section

open Bundle CategoryTheory Set

universe u w w'

namespace TauCeti

section Comparison

variable {B : Type w} {F : Type*} {E : B → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, w, max w w'} R (TopCat.of (TotalSpace F E)))

/-- Comparing {name}`TauCeti.thomPairOverTwistedHomologyMap` with
{name}`TopPair.restrictPreimagePairTwistedChainComplexMap` in homology along the equality of
coefficient systems. -/
@[reassoc]
theorem thomPairOverTwistedHomologyMap_comp_eqToHom {W W' : Set B} (h : W ⊆ W') (n : ℕ) :
    thomPairOverTwistedHomologyMap L h n ≫
        (thomPairOver F E W').twistedHomologyCoefficientMap
          (eqToHom (TopPair.pullback_subtypeVal_eq_pullback_restrictPreimagePairMap
            (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E) L (π F E) W')) n =
      (thomPairOver F E W).twistedHomologyCoefficientMap
          (eqToHom (TopPair.pullback_subtypeVal_eq_pullback_restrictPreimagePairMap
            (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E) L (π F E) W)) n ≫
        HomologicalComplex.homologyMap (TopPair.restrictPreimagePairTwistedChainComplexMap
          (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E) L (π F E) h) n := by
  rw [thomPairOverTwistedHomologyMap_def]
  exact TopPair.subsetPairTwistedHomologyMap_comp_eqToHom (X := TopCat.of (TotalSpace F E))
    (zeroSectionCompl F E) L (π F E) h n

/-- The twisted homology of the Thom pair over {name}`Set.univ`, as a pair of subsets of the total
space, is isomorphic to the twisted homology of the Thom pair $`(E, E_0)`. -/
def thomPairOverTwistedHomologyUnivIso (n : ℕ) :
    thomPairOverTwistedHomology L univ n ≅ (thomPair F E).twistedHomology L n :=
  have := TopCat.isIso_restrictPreimagePairMap (X := TopCat.of (TotalSpace F E)) (π F E)
    (zeroSectionCompl F E) (S := univ) fun _ ↦ trivial
  have := LocalCoefficientSystem.isIso_relativeTwistedHomologyMap_of_isIso L
    (TopCat.restrictPreimagePairMap (X := TopCat.of (TotalSpace F E)) (π F E)
      (zeroSectionCompl F E) univ) n
  (thomPairOver F E univ).twistedHomologyCoefficientIso
      (eqToIso (TopPair.pullback_subtypeVal_eq_pullback_restrictPreimagePairMap
        (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E) L (π F E) univ)) n ≪≫
    asIso (TopPair.twistedHomologyMap (TopCat.restrictPreimagePairMap
      (X := TopCat.of (TotalSpace F E)) (π F E) (zeroSectionCompl F E) univ) L n)

/-- The forward morphism of {name}`TauCeti.thomPairOverTwistedHomologyUnivIso` is the coefficient
transport followed by the homology map of {name}`TopCat.restrictPreimagePairMap`. -/
@[simp]
theorem thomPairOverTwistedHomologyUnivIso_hom (n : ℕ) :
    (thomPairOverTwistedHomologyUnivIso L n).hom =
      (thomPairOver F E univ).twistedHomologyCoefficientMap
          (eqToHom (TopPair.pullback_subtypeVal_eq_pullback_restrictPreimagePairMap
            (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E) L (π F E) univ)) n ≫
        TopPair.twistedHomologyMap (TopCat.restrictPreimagePairMap
          (X := TopCat.of (TotalSpace F E)) (π F E) (zeroSectionCompl F E) univ) L n := by
  rw [thomPairOverTwistedHomologyUnivIso, Iso.trans_hom, asIso_hom]
  -- `erw`: `(thomPairOver F E univ).fst` matches `TopCat.of ↥(π F E ⁻¹' univ)` after unfolding.
  erw [TopPair.twistedHomologyCoefficientIso_hom, eqToIso.hom]

/-- Restriction from {lean}`W` to {name}`Set.univ`, followed by
{name}`TauCeti.thomPairOverTwistedHomologyUnivIso`, is the inclusion of the pair over {lean}`W` into
$`(E, E_0)` up to coefficient transport. -/
@[reassoc]
theorem thomPairOverTwistedHomologyMap_subset_univ_comp_thomPairOverTwistedHomologyUnivIso_hom
    (W : Set B) (n : ℕ) :
    thomPairOverTwistedHomologyMap L (subset_univ W) n ≫
        (thomPairOverTwistedHomologyUnivIso L n).hom =
      (thomPairOver F E W).twistedHomologyCoefficientMap
          (eqToHom (TopPair.pullback_subtypeVal_eq_pullback_restrictPreimagePairMap
            (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E) L (π F E) W)) n ≫
        TopPair.twistedHomologyMap (TopCat.restrictPreimagePairMap
          (X := TopCat.of (TotalSpace F E)) (π F E) (zeroSectionCompl F E) W) L n := by
  rw [thomPairOverTwistedHomologyUnivIso_hom, ← Category.assoc,
    thomPairOverTwistedHomologyMap_comp_eqToHom, Category.assoc]
  congr 1
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n)
      (TopPair.restrictPreimagePairTwistedChainComplexMap_comp_twistedChainComplexMap
        (X := TopCat.of (TotalSpace F E)) (zeroSectionCompl F E) L (π F E) (subset_univ W)))

end Comparison

variable {B : Type w} [TopologicalSpace B] {F : Type w} [TopologicalSpace F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, w, max w w'} R (TopCat.of (TotalSpace F E)))
  (k : ℕ)

/-- *Twisted homology of the Thom pair over finite trivializing unions.* For a local coefficient
system {lean}`L` on the total space, $`H_k(E, E_0; L)` is the filtered colimit of the groups
$`H_k(E|_W, E_0|_W; L)` over the unions $`W` of the trivializing sets at the points of finite
subsets of the base, with {lean}`L` restricted to each. -/
def isColimitThomPairFiniteTrivializingUnionTwistedHomologyCocone :
    Limits.IsColimit (TopPair.restrictPreimagePairTwistedHomologyCocone (zeroSectionCompl F E) L
      (π F E) (S := fun s : Finset B ↦ ⋃ b ∈ s, (trivializationAt F E b).baseSet)
      (fun _ _ h ↦ biUnion_subset_biUnion_left h) k) :=
  TopPair.isColimitRestrictPreimagePairTwistedHomologyCocone _ L _ _ k
    fun _ hK ↦ hK.exists_finset_subset_preimage_biUnion_baseSet

end TauCeti
