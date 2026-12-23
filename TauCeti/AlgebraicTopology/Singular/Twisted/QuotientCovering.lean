/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Coordinates
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Relative
public import TauCeti.AlgebraicTopology.Singular.Twisted.EquivariantMap
public import TauCeti.AlgebraicTopology.Singular.Twisted.Functoriality
public import TauCeti.RepresentationTheory.Homological.CoinvariantsTensor
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative twisted chains of the base of a quotient cover of pairs

Let a group $`G` act on both spaces of a topological pair $`(E, E_0)`, with an equivariant
embedding, and let a map of pairs $`(E, E_0) \longrightarrow (B, A)` restrict to quotient covering
maps $`E \longrightarrow B` and $`E_0 \longrightarrow A` of the two actions, in the sense of
Mathlib's {name}`IsQuotientCoveringMap`. For a commutative ring $`k` and a representation $`D` of
$`G`, let $`L_D` be the local system on $`B` associated to $`D`
({name}`IsQuotientCoveringMap.associatedLocalSystem`), whose fibre over $`x` is
$`(D \otimes k[p^{-1} x])_G`.

The relative singular chains of $`(E, E_0)` form a complex of representations of $`G`
({name}`TopPair.singularChainsRep`), and this file identifies its tensor coinvariants with the
relative chains of $`(B, A)` twisted by $`L_D`:

$`(D \otimes C(E, E_0; k))_G \cong C(B, A; L_D)`

({forward}`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`). This is the relative form of
{name}`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`, and it is compatible
with it through the quotient maps from the chains of $`E` and of $`B`
({forward}`TopPair.singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom`). Tensor
coinvariants preserve cokernels ({name}`Rep.preservesColimits_coinvariantsTensor_obj`), and the
absolute identifications for $`E \longrightarrow B` and $`E_0 \longrightarrow A` are compatible with
the inclusions
({name}`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over`),
up to the comparison of $`L_D` restricted to $`A` with the local system associated to $`D` on $`A`,
which is an isomorphism ({name}`IsQuotientCoveringMap.isIso_associatedLocalSystemMapOver_id`).

The relative identification is natural in the same way as the absolute one. Let
$`f : E \longrightarrow F` be equivariant along $`\theta : G \to_{*} H`
to a second quotient cover of pairs $`(F, F_0) \longrightarrow (C, A')`, lying over a map of pairs
$`b : (B, A) \longrightarrow (C, A')`, and let
$`\xi : D \longrightarrow \operatorname{Res}(\theta)(D')` be a compatible coefficient map. Then any
equivariant chain map $`C(E, E_0; k) \longrightarrow \operatorname{Res}(\theta)(C(F, F_0; k))`
pushing the classes of chains forward along $`f` induces on tensor coinvariants the change of
coefficients $`L_D \longrightarrow b^* L_{D'}` followed by the relative pushforward along $`b`
({forward}`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over`).

With the trivial representation $`k` as coefficients, $`L_k` is the constant system $`k`, and the
class $`[1 \otimes x]` in $`(k \otimes C(E, E_0; k))_G` is the push-forward of $`x` along
$`(E, E_0) \longrightarrow (B, A)`
({forward}`TopPair.coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom`,
and its absolute form in the namespace {name}`IsQuotientCoveringMap` for a single space). Since
$`x \mapsto [1 \otimes x]` is onto, so is the push-forward: every relative chain of $`(B, A)` lifts
to $`(E, E_0)` ({forward}`TopPair.epi_singularChainComplexMap_of_isQuotientCoveringMap`).

The identification lets equivariant chain maps compute twisted homology. The action on $`E` is free,
so the relative chains are projective representations
({name}`TopPair.projective_singularChainsRep_X`), and a quasi-isomorphism between
$`\mathbb{N}`-graded complexes of projectives is a chain homotopy equivalence
({name}`ChainComplex.quasiIso_iff_of_projective`), which every additive functor preserves: the
tensor coinvariants of an equivariant quasi-isomorphism $`C(E, E_0; k) \longrightarrow K` to a
complex of projective representations are a chain homotopy equivalence
({forward}`TopPair.homotopyEquivalences_coinvariantsTensor_map`). So an equivariant
quasi-isomorphism $`C(E, E_0; k) \longrightarrow K` to a complex of projective representations
identifies the relative twisted homology $`H_n(B, A; L_D)` with the homology of $`(D \otimes K)_G`
({forward}`TopPair.twistedHomologyIsoHomologyCoinvariantsTensorObj`).

## Main definitions

* {forward}`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`: the isomorphism
  $`(D \otimes C(E, E_0; k))_G \cong C(B, A; L_D)`, natural in equivariant maps of quotient covers
  of pairs along group homomorphisms
  ({forward}`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over`).
* {forward}`TopPair.twistedHomologyIsoHomologyCoinvariantsTensorObj`: an equivariant
  quasi-isomorphism from the relative chains to a complex of projective representations computes the
  relative twisted homology of the base.

## Main results

* {forward}`TopPair.coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom`:
  with trivial coefficients, the class of $`1 \otimes x` is the push-forward of $`x`.
* {forward}`TopPair.epi_singularChainComplexMap_of_isQuotientCoveringMap`: the push-forward along a
  quotient cover of pairs is onto on relative chains.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Sections II.4 and III.1.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace IsQuotientCoveringMap

variable {E B : TopCat.{u}} {p : E ⟶ B} {G : Type u} [Group G] [MulAction G E]
  (hG : IsQuotientCoveringMap p G) (k : Type u) [CommRing k]

/-- *The class of $`1 \otimes x` is the push-forward of $`x`.* For a quotient cover
$`p : E \longrightarrow B`, the class $`[1 \otimes x]` in the tensor coinvariants
$`(k \otimes C(E; k))_G`, read as a chain of {lean}`B` with coefficients in the local system of the
trivial representation and then as an ordinary chain of {lean}`B`, is the push-forward $`p_* x`. -/
theorem coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom :
    haveI := hG.toContinuousConstSMul
    (singularChainsRep k E G).coinvariantsTensorMkChainMap ≫
        (hG.coinvariantsTensorSingularChainsRepIsoTwisted k (Rep.trivial k G k)).hom ≫
        twistedChainComplexCoefficientMap (hG.associatedLocalSystemTrivialIso k k).hom ≫
        (twistedChainComplexConstantIso B (ModuleCat.of k k)).hom =
      (singularChainsRepForget₂Iso k E G).hom ≫ (singularChains k).map p := by
  have := hG.toContinuousConstSMul
  rw [← hG.singularChainsRepCoinvariantsTensorIso_hom_eq_twisted k]
  ext n : 1
  simp only [HomologicalComplex.comp_f, singularChainsRepForget₂Iso_hom_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  -- `c` lies in `((singularChains k).obj E).X n`, which agrees with the carrier of
  -- `(singularChainsRep k E G).X n` only up to unfolding, so chain the evaluations with `Eq.trans`.
  exact (LinearMap.comp_apply _ _ _).trans
    ((congrArg ((hG.singularChainsRepCoinvariantsTensorIso k).hom.f n).hom
      (HomologicalComplex.coinvariantsTensorMkChainMap_f_hom_apply
        (singularChainsRep k E G) n c)).trans
      ((hG.singularChainsRepCoinvariantsTensorIso_hom_f_coinvariantsTensorMk k n 1 c).trans
        (one_smul k _)))

end IsQuotientCoveringMap

namespace TopPair

variable (P' : TopPair.{u}) {P : TopPair.{u}} {k : Type u} [CommRing k] {G : Type u} [Group G]
  [MulAction G P'.fst] [MulAction G P'.snd] {φ : P' ⟶ P}
  (hfst : IsQuotientCoveringMap (Hom.fst φ) G) (hsnd : IsQuotientCoveringMap (Hom.snd φ) G)
  (hP : ∀ (g : G) x, P'.map (g • x) = g • P'.map x)

variable (k) (D : Rep.{u} k G)

/-- The comparison of the restriction of $`L_D` to the subspace with the local system associated to
{lean}`D` on the subspace, as an isomorphism of twisted chain complexes. -/
private def subspaceTwistedChainComplexIso :
    LocalCoefficientSystem.twistedChainComplex.{u, u, u} (hsnd.associatedLocalSystem k D) ≅
      LocalCoefficientSystem.twistedChainComplex.{u, u, u}
        (P.subspaceSystem (hfst.associatedLocalSystem k D)) :=
  haveI : IsIso (hsnd.associatedLocalSystemMapOver k hfst (φ := MonoidHom.id G) P'.map hP P.map
      (Hom.w φ) (𝟙 D)) :=
    hsnd.isIso_associatedLocalSystemMapOver_id k hfst P'.map hP P.map (Hom.w φ) D
  asIso (LocalCoefficientSystem.twistedChainComplexCoefficientMap
    (hsnd.associatedLocalSystemMapOver k hfst (φ := MonoidHom.id G) P'.map hP P.map (Hom.w φ)
      (𝟙 D)))

/-- The tensor coinvariants of the inclusion of the chains of $`E_0` into those of $`E` are the
inclusion of the twisted chains of $`A` into those of $`B`, through the absolute identifications. -/
private theorem coinvariantsTensor_map_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
        (P'.singularChainsRepι k G hP) ≫
      (hfst.coinvariantsTensorSingularChainsRepIsoTwisted k D).hom =
    ((hsnd.coinvariantsTensorSingularChainsRepIsoTwisted k D) ≪≫
        subspaceTwistedChainComplexIso P' k hfst hsnd hP D).hom ≫
      LocalCoefficientSystem.twistedChainComplexMap P.map (hfst.associatedLocalSystem k D) := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  -- Through the identity of `G`, the inclusion `E₀ ⟶ E` is a map of quotient covers over `A ⟶ B`.
  refine Eq.trans ?_
    ((IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over hsnd
      hfst k (φ := MonoidHom.id G) P'.map hP P.map (Hom.w φ) (𝟙 D)).trans ?_)
  · rw [singularChainsRepι_def]
    exact congrArg (· ≫ _) (MonoidHom.coinvariantsTensorChainMap_id (A := D) _).symm
  · rw [IsQuotientCoveringMap.associatedTwistedChainMap_def, Iso.trans_hom, Category.assoc,
      subspaceTwistedChainComplexIso, asIso_hom]

/-- *Relative twisted chains of the base of a quotient cover of pairs are coinvariant chains.* Let
{lean}`G` act on a pair $`(E, E_0)` with an equivariant embedding, and let a map of pairs
$`(E, E_0) \longrightarrow (B, A)` restrict to quotient covering maps $`E \longrightarrow B` and
$`E_0 \longrightarrow A`. For a representation {lean}`D` of {lean}`G`, the tensor coinvariants
$`(D \otimes C(E, E_0; k))_G` of the relative singular chains are the relative chains of $`(B, A)`
twisted by the local system associated to {lean}`D`. -/
def coinvariantsTensorSingularChainsRepIsoTwisted :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    (P'.singularChainsRep k G hP).coinvariantsTensorObj D ≅
      P.twistedChainComplex (hfst.associatedLocalSystem k D) :=
  haveI := hfst.toContinuousConstSMul
  haveI := hsnd.toContinuousConstSMul
  (CokernelCofork.mapIsColimit _ (P'.isColimitCokernelCoforkSingularChainsRep k G hP)
      (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _)).coconePointUniqueUpToIso
      (cokernelIsCokernel _) ≪≫
    cokernel.mapIso _ _ _ _
      (coinvariantsTensor_map_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom P' k hfst hsnd
        hP D) ≪≫
    (cokernelIsCokernel _).coconePointUniqueUpToIso
      (P.isColimitCokernelCoforkTwistedChainComplexπ (hfst.associatedLocalSystem k D))

/-- The relative identification is the absolute identification for $`E \longrightarrow B`, read
through the quotient maps from the chains of $`E` and of $`B`. -/
@[reassoc]
theorem singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
        (P'.singularChainsRepπ k G hP) ≫
      (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).hom =
    (hfst.coinvariantsTensorSingularChainsRepIsoTwisted k D).hom ≫
      P.twistedChainComplexπ (hfst.associatedLocalSystem k D) := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  -- The two colimit comparisons send the quotient maps to the quotient maps.
  have h₁ : (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
        (P'.singularChainsRepπ k G hP) ≫
      ((CokernelCofork.mapIsColimit _ (P'.isColimitCokernelCoforkSingularChainsRep k G hP)
        (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _)).coconePointUniqueUpToIso
          (cokernelIsCokernel _)).hom =
        cokernel.π ((((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
          (P'.singularChainsRepι k G hP)) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (CokernelCofork.mapIsColimit _
      (P'.isColimitCokernelCoforkSingularChainsRep k G hP)
        (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _)) (cokernelIsCokernel _)
          WalkingParallelPair.one
  have h₃ : cokernel.π (LocalCoefficientSystem.twistedChainComplexMap P.map
        (hfst.associatedLocalSystem k D)) ≫
      ((cokernelIsCokernel _).coconePointUniqueUpToIso
        (P.isColimitCokernelCoforkTwistedChainComplexπ (hfst.associatedLocalSystem k D))).hom =
        P.twistedChainComplexπ (hfst.associatedLocalSystem k D) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
      (P.isColimitCokernelCoforkTwistedChainComplexπ (hfst.associatedLocalSystem k D))
        WalkingParallelPair.one
  rw [coinvariantsTensorSingularChainsRepIsoTwisted, Iso.trans_hom, Iso.trans_hom, reassoc_of% h₁,
    cokernel.mapIso_hom, cokernel.π_desc_assoc, Category.assoc, h₃]

/-- *The class of $`1 \otimes x` is the push-forward of $`x`, on relative chains.* Let {lean}`G` act
on a pair $`(E, E_0)` with an equivariant embedding, and let a map of pairs
$`(E, E_0) \longrightarrow (B, A)` restrict to quotient covering maps $`E \longrightarrow B` and
$`E_0 \longrightarrow A`. The class $`[1 \otimes x]` in the tensor coinvariants
$`(k \otimes C(E, E_0; k))_G`, read as a relative chain of $`(B, A)` with coefficients in the local
system of the trivial representation and then as an ordinary relative chain, is the push-forward of
$`x`.
-/
theorem coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    (P'.singularChainsRep k G hP).coinvariantsTensorMkChainMap ≫
        (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP (Rep.trivial k G k)).hom ≫
        (P.twistedChainComplexCoefficientIso (hfst.associatedLocalSystemTrivialIso k k)).hom ≫
        (P.twistedChainComplexConstantIso (ModuleCat.of k k)).hom =
      (P'.singularChainsRepForget₂Iso k G hP).hom ≫
        singularChainComplexMap φ (ModuleCat.of k k) := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  -- Both sides descend from the absolute statement for `E ⟶ B` along the quotient maps.
  rw [← cancel_epi (((forget₂ (Rep.{u} k G) (ModuleCat.{u} k)).mapHomologicalComplex _).map
    (P'.singularChainsRepπ k G hP))]
  rw [← HomologicalComplex.coinvariantsTensorMkChainMap_naturality_assoc,
    singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom_assoc,
    twistedChainComplexCoefficientIso_hom,
    twistedChainComplexπ_comp_twistedChainComplexCoefficientMap_assoc,
    twistedChainComplexπ_comp_twistedChainComplexConstantIso_hom]
  simp only [reassoc_of% (P'.map_singularChainsRepπ_singularChainsRepForget₂Iso_hom k G hP)]
  -- Conclude with the absolute statement and the naturality of the quotient maps. The absolute
  -- statement ends at `singularChains k`, which is the source of `P.singularChainComplexπ` only up
  -- to unfolding, so `rw` cannot match it and the two steps are composed with `Eq.trans`.
  exact ((reassoc_of%
    (hfst.coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom k))
      _).trans (congrArg (_ ≫ ·) (singularChainComplexπ_pair_naturality φ _))

include hfst hsnd hP in
variable {P'} in
/-- *Every relative chain of the base of a quotient cover of pairs lifts.* Let {lean}`G` act on a
pair $`(E, E_0)` with an equivariant embedding, and let a map of pairs
$`(E, E_0) \longrightarrow (B, A)` restrict to quotient covering maps $`E \longrightarrow B` and
$`E_0 \longrightarrow A`. Then the push-forward $`C(E, E_0; k) \longrightarrow C(B, A; k)` is an
epimorphism: it is the quotient map $`x \mapsto [1 \otimes x]` onto the coinvariants of the relative
chains of $`(E, E_0)`, which are the relative chains of $`(B, A)`. -/
theorem epi_singularChainComplexMap_of_isQuotientCoveringMap :
    Epi (singularChainComplexMap φ (ModuleCat.of k k)) := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  have : Epi ((P'.singularChainsRepForget₂Iso k G hP).hom ≫
      singularChainComplexMap φ (ModuleCat.of k k)) := by
    rw [← P'.coinvariantsTensorMkChainMap_comp_coinvariantsTensorSingularChainsRepIsoTwisted_hom k
      hfst hsnd hP]
    infer_instance
  exact epi_of_epi (P'.singularChainsRepForget₂Iso k G hP).hom _

/-- *Tensor coinvariants of an equivariant quasi-isomorphism are a chain homotopy equivalence.* Let
{lean}`G` act on a pair $`(E, E_0)` with an equivariant embedding, and let a map of pairs
$`(E, E_0) \longrightarrow (B, A)` restrict to quotient covering maps $`E \longrightarrow B` and
$`E_0 \longrightarrow A`. If $`f : C(E, E_0; k) \longrightarrow K` is an equivariant
quasi-isomorphism to a complex of projective representations, then for every representation
{lean}`D` the induced map $`(D \otimes C(E, E_0; k))_G \longrightarrow (D \otimes K)_G` is a chain
homotopy equivalence: the action on $`E` is free, so {lean}`f` is a quasi-isomorphism between
complexes of projectives, hence a chain homotopy equivalence, which the additive functor of tensor
coinvariants preserves. -/
theorem homotopyEquivalences_coinvariantsTensor_map {K : ChainComplex (Rep.{u} k G) ℕ}
    [∀ n, Projective (K.X n)] (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶ K) [QuasiIso f] :
    HomologicalComplex.homotopyEquivalences _ _
      ((((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f) := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  have := hfst.isCancelSMul
  exact Functor.homotopyEquivalences_mapHomologicalComplex_map _ f
    ((ChainComplex.quasiIso_iff_of_projective f).1 ‹_›)

/-- *Equivariant quasi-isomorphisms compute relative twisted homology.* Let {lean}`G` act on a pair
$`(E, E_0)` with an equivariant embedding, and let a map of pairs $`(E, E_0) \longrightarrow (B, A)`
restrict to quotient covering maps $`E \longrightarrow B` and $`E_0 \longrightarrow A`. If
$`f : C(E, E_0; k) \longrightarrow K` is an equivariant quasi-isomorphism from the relative singular
chains to a complex of projective representations, then for every representation {lean}`D` the
homology of $`(D \otimes K)_G` is the relative homology of $`(B, A)` twisted by the local system
associated to {lean}`D`. -/
def twistedHomologyIsoHomologyCoinvariantsTensorObj {K : ChainComplex (Rep.{u} k G) ℕ}
    [∀ n, Projective (K.X n)] (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶ K) [QuasiIso f] (n : ℕ) :
    P.twistedHomology (hfst.associatedLocalSystem k D) n ≅ (K.coinvariantsTensorObj D).homology n :=
  haveI := hfst.toContinuousConstSMul
  haveI := hsnd.toContinuousConstSMul
  -- The tensor coinvariants of `f` are a chain homotopy equivalence, hence a quasi-isomorphism.
  haveI : QuasiIso ((((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (P'.homotopyEquivalences_coinvariantsTensor_map k hfst hsnd hP D f)
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).symm ≪≫
    asIso (HomologicalComplex.homologyMap
      ((((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f) n)

/-- The isomorphism {name}`twistedHomologyIsoHomologyCoinvariantsTensorObj` is induced by {lean}`f`
after the relative identification of $`(D \otimes C(E, E_0; k))_G` with $`C(B, A; L_D)`. -/
theorem twistedHomologyIsoHomologyCoinvariantsTensorObj_hom {K : ChainComplex (Rep.{u} k G) ℕ}
    [∀ n, Projective (K.X n)] (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶ K) [QuasiIso f] (n : ℕ) :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    (P'.twistedHomologyIsoHomologyCoinvariantsTensorObj k hfst hsnd hP D f n).hom =
      HomologicalComplex.homologyMap
          (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).inv n ≫
        HomologicalComplex.homologyMap
          ((((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f) n :=
  (rfl)

section Naturality

variable {P'} {Q' Q : TopPair.{u}} {H : Type u} [Group H] [MulAction H Q'.fst]
  [MulAction H Q'.snd] {ψ : Q' ⟶ Q} (hfst' : IsQuotientCoveringMap (Hom.fst ψ) H)
  (hsnd' : IsQuotientCoveringMap (Hom.snd ψ) H) (hQ : ∀ (h : H) x, Q'.map (h • x) = h • Q'.map x)
  {θ : G →* H} (f : P'.fst ⟶ Q'.fst) (hf : ∀ g x, f (g • x) = θ g • f x) (b : P ⟶ Q)
  (hb : Hom.fst φ ≫ Hom.fst b = f ≫ Hom.fst ψ) {D' : Rep.{u} k H} (ξ : D ⟶ Rep.res θ D')

/-- *The relative identification of twisted chains with coinvariant chains is natural.* Let
$`(E, E_0) \longrightarrow (B, A)` and $`(F, F_0) \longrightarrow (C, A')` be quotient covers of
pairs for actions of {lean}`G` and {lean}`H`, let $`f : E \longrightarrow F` be equivariant along
{lean}`θ : G →* H` and lie over a map of pairs $`b : (B, A) \longrightarrow (C, A')`, and let
$`\xi : D \longrightarrow \operatorname{Res}(\theta)(D')` be a compatible coefficient map. If an
equivariant chain map
$`\alpha : C(E, E_0; k) \longrightarrow \operatorname{Res}(\theta)(C(F, F_0; k))` pushes the classes
of chains forward along {lean}`f`, then through the identifications
$`(D \otimes C(E, E_0; k))_G \cong C(B, A; L_D)` and
$`(D' \otimes C(F, F_0; k))_H \cong C(C, A'; L_{D'})` the change of groups induced by {lean}`ξ` and
{lean}`α` is the change of coefficients $`L_D \longrightarrow b^* L_{D'}` followed by the relative
pushforward along {lean}`b`. This is the relative form of
{name}`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over`. -/
@[reassoc]
theorem coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over
    (α : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        ((Rep.resFunctor θ).mapHomologicalComplex _).obj (Q'.singularChainsRep k H hQ))
    (hα : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      P'.singularChainsRepπ k G hP ≫ α =
        singularChainsRepResMap k f hf ≫
          ((Rep.resFunctor θ).mapHomologicalComplex _).map (Q'.singularChainsRepπ k H hQ)) :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    haveI := hfst'.toContinuousConstSMul
    haveI := hsnd'.toContinuousConstSMul
    θ.coinvariantsTensorChainMap ξ α ≫
        (Q'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst' hsnd' hQ D').hom =
      (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).hom ≫
        P.twistedChainComplexCoefficientMap
          (hfst.associatedLocalSystemMapOver k hfst' f hf (Hom.fst b) hb ξ) ≫
        twistedChainComplexMap b (hfst'.associatedLocalSystem k D') := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  have := hfst'.toContinuousConstSMul
  have := hsnd'.toContinuousConstSMul
  rw [← cancel_epi ((((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
    (P'.singularChainsRepπ k G hP))]
  -- Both routes descend from the absolute naturality square for `E ⟶ F` over `B ⟶ C`.
  rw [θ.mapHomologicalComplex_map_comp_coinvariantsTensorChainMap_assoc, hα,
    ← θ.coinvariantsTensorChainMap_comp_mapHomologicalComplex_map_assoc,
    singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom,
    IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over_assoc
      hfst hfst' k f hf (Hom.fst b) hb ξ,
    singularChainsRepπ_coinvariantsTensorSingularChainsRepIsoTwisted_hom_assoc,
    twistedChainComplexπ_comp_twistedChainComplexCoefficientMap_assoc,
    twistedChainComplexπ_comp_twistedChainComplexMap,
    IsQuotientCoveringMap.associatedTwistedChainMap_def, Category.assoc]

end Naturality

end TopPair
