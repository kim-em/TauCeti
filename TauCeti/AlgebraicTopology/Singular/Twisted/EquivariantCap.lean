/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import TauCeti.Algebra.Homology.Embedding.LinearYoneda
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Relative
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Cap
public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Coordinates
public import TauCeti.AlgebraicTopology.Singular.Twisted.QuotientCovering
public import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor
import TauCeti.AlgebraicTopology.Singular.Twisted.Constant.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted homology of a quotient pair from an equivariant cap product

Let a group $`G` act on a pair $`(X, A)` with an equivariant embedding and on a space $`Y`, let
$`p_0 : X \longrightarrow Y` be equivariant, and let $`\varphi` be a relative cocycle of degree $`n`
of $`(X, A)` which is semi-invariant for a character $`\chi`, a monoid homomorphism from $`G` to
$`k^{\times}` ({name}`TopPair.IsSemiInvariantCocycle`). Capping with $`\varphi` and pushing forward
along $`p_0` is a chain map of complexes of representations

$`C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]`

({name}`TopPair.singularChainsRepCap`). Suppose that $`(X, A)` maps to a pair $`(Q, Q_0)` by
quotient covering maps $`X \longrightarrow Q` and $`A \longrightarrow Q_0`, and that
$`Y \longrightarrow Z` is a quotient covering map, all for the action of $`G`. This file shows that
any quasi-isomorphism $`C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` of complexes of
representations, such as the equivariant cap product when it is one, computes for every
representation $`D` of $`G` the homology of $`(Q, Q_0)` twisted by the local system $`L_D`
associated to $`D` as the homology of $`Z` twisted by the local system associated to
$`D \otimes k_{\chi}`, shifted by $`n`:

$`H_{q + n}(Q, Q_0; L_D) \cong H_q(Z; L_{D \otimes k_{\chi}})`

({forward}`TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`). For the trivial representation
$`D = k` the local system $`L_D` is the constant system $`k`, which gives
$`H_{q + n}(Q, Q_0; k) \cong H_q(Z; L_{k_{\chi}})`
({forward}`TopPair.singularHomologyIsoTwistedHomologyOfQuasiIso`).

Both come from one chain map. Applying the tensor coinvariants $`(D \otimes -)_G` to any chain map
$`f : C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` gives a chain map
$`C(Q, Q_0; L_D) \longrightarrow C(Z; L_{D \otimes k_{\chi}})[n]`
({forward}`TopPair.coinvariantsTwistedChainMap`). On the source the coinvariants are the relative
chains of $`(Q, Q_0)` twisted by $`L_D`
({name}`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`). On the target they commute with the
shift ({name}`HomologicalComplex.mapExtendIso`), and
$`(D \otimes (k_{\chi} \otimes C(Y; k)))_G \cong ((D \otimes k_{\chi}) \otimes C(Y; k))_G` by the
associator ({name}`Rep.tensorLeftCompCoinvariantsTensorObjIso`), which is the chain complex of $`Z`
twisted by the local system associated to $`D \otimes k_{\chi}`
({name}`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`). The free actions make
both complexes of representations projective, so when $`f` is a quasi-isomorphism its tensor
coinvariants are a chain homotopy equivalence
({name}`TopPair.homotopyEquivalences_coinvariantsTensor_map`), and so is the chain map
({forward}`TopPair.homotopyEquivalences_coinvariantsTwistedChainMap`). The isomorphisms in homology
are induced by it, followed by the removal of the shift
({name}`HomologicalComplex.extendHomologyIso`). Since $`\operatorname{Hom}(-, N)` preserves chain
homotopy equivalences, the same chain map also gives, for every $`k`-module $`N`, the isomorphism in
cohomology $`H^{p + n}(Q, Q_0; L_D, N) \cong H^p(Z; L_{D \otimes k_{\chi}}, N)`
({forward}`TopPair.twistedCohomologyIsoTwistedCohomologyOfQuasiIso`), with the shift removed by
{name}`ChainComplex.linearYonedaObjExtendHomologyIso`.

The intended use is the Thom pair of a vector bundle $`E' \to B'` pulled back to the orientation
double cover $`B'` of a real vector bundle $`E \to B`, with $`G = \mathbb{Z}^x` acting by the deck
involution, $`\chi` the sign character, $`p_0` the projection, and $`\varphi` a cocycle representing
a Thom class of $`E'` which the deck involution negates. The equivariant cap product with $`\varphi`
is then a quasi-isomorphism
({name (scope := "TauCeti.Topology.VectorBundle.Thom.EquivariantCap")}`TauCeti.quasiIso_singularChainsRepCap_thomPair`),
$`(Q, Q_0)` is the Thom pair of $`E` and $`Z` is $`B`, and the isomorphism here with $`D` trivial
identifies $`H_{q + r}(E, E_0; k)` with the homology of $`B` with coefficients in the local system
associated to the representation {name}`Representation.ofLinearCharacter` of the sign character
$`\chi`, bundled by {name}`Rep.of`, of $`\mathbb{Z}^x`. The orientation local system of $`E` is
the local system associated to the representation of $`\mathbb{Z}^{\times}` on $`k` given by its
multiplicative action
({name (scope := "TauCeti.Topology.VectorBundle.Orientation.Cover.SignRepresentation")}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemSignIso`),
so this becomes the Thom isomorphism of $`E` with orientation-twisted coefficients, over any
commutative ring, once these two sign representations are identified. Neither that identification
nor the production of such a cocycle $`\varphi` is done in this file.

## Main definitions

* {forward}`TopPair.coinvariantsTwistedChainMap`: a chain map
  $`C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` of complexes of representations gives
  a chain map $`C(Q, Q_0; L_D) \longrightarrow C(Z; L_{D \otimes k_{\chi}})[n]`, which is a chain
  homotopy equivalence when the first one is a quasi-isomorphism
  ({forward}`TopPair.homotopyEquivalences_coinvariantsTwistedChainMap`).
* {forward}`TopPair.coinvariantsTwistedChainMapHomotopy`: homotopic equivariant chain maps give
  homotopic twisted chain maps.
* {forward}`TopPair.coinvariantsTwistedChainMap_naturality`: the chain maps
  $`C(Q, Q_0; L_D) \longrightarrow C(Z; L_{D \otimes k_{\chi}})[n]` commute with the pushforwards
  along equivariant maps of the covers, when the equivariant chain maps they come from commute with
  the pushforwards.
* {forward}`TopPair.associatedLocalSystemTrivialIso_twistedChainComplex_inv_naturality_over`:
  reading relative chains with constant coefficients as chains twisted by the local system of a
  trivial representation commutes with the pushforwards along equivariant maps of the covers.
* {forward}`TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`: a quasi-isomorphism
  $`C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` identifies $`H_{q + n}(Q, Q_0; L_D)`
  with $`H_q(Z; L_{D \otimes k_{\chi}})`.
* {forward}`TopPair.singularHomologyIsoTwistedHomologyOfQuasiIso`: the case of the trivial
  representation, $`H_{q + n}(Q, Q_0; k) \cong H_q(Z; L_{k_{\chi}})`.
* {forward}`TopPair.twistedCohomologyIsoTwistedCohomologyOfQuasiIso`: a quasi-isomorphism
  $`C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` identifies
  $`H^{p + n}(Q, Q_0; L_D, N)` with $`H^p(Z; L_{D \otimes k_{\chi}}, N)` for every $`k`-module $`N`.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Sections II.4 and III.1.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.H.
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TauCeti TauCeti.LocalCoefficientSystem

universe u

namespace TopPair

variable {P' P : TopPair.{u}} {k : Type u} [CommRing k] {G : Type u} [Group G]
  [MulAction G P'.fst] [MulAction G P'.snd] {π : P' ⟶ P}
  (hfst : IsQuotientCoveringMap (Hom.fst π) G) (hsnd : IsQuotientCoveringMap (Hom.snd π) G)
  (hP : ∀ (g : G) x, P'.map (g • x) = g • P'.map x)
  {Y Z : TopCat.{u}} [MulAction G Y] {p : Y ⟶ Z} (hY : IsQuotientCoveringMap p G)
  (χ : G →* kˣ) {n : ℕ} (D : Rep.{u} k G)

/-- *The twisted chain map of a quotient pair induced by a shifted equivariant chain map.* Let
{lean}`G` act on a pair $`(X, A)` and on a space {lean}`Y`, let $`(X, A) \longrightarrow (Q, Q_0)`
restrict to quotient covering maps $`X \longrightarrow Q` and $`A \longrightarrow Q_0` and let
$`Y \longrightarrow Z` be a quotient covering map, all for the action of {lean}`G`. A chain map
$`f : C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` of complexes of representations, for
a character {lean}`χ : G →* kˣ`, gives for every representation {lean}`D` of {lean}`G` a chain map
$`C(Q, Q_0; L_D) \longrightarrow C(Z; L_{D \otimes k_{\chi}})[n]`, where $`L_D` and
$`L_{D \otimes k_{\chi}}` are the local systems associated to {lean}`D` and to
$`D \otimes k_{\chi}`. It is the tensor coinvariants $`(D \otimes f)_G`, read through the
identification of $`(D \otimes C(X, A; k))_G` with $`C(Q, Q_0; L_D)`
({name}`TopPair.coinvariantsTensorSingularChainsRepIsoTwisted`), the commutation of the coinvariants
with the shift ({name}`HomologicalComplex.mapExtendIso`), the associator
({name}`Rep.tensorLeftCompCoinvariantsTensorObjIso`) and the identification of
$`((D \otimes k_{\chi}) \otimes C(Y; k))_G` with $`C(Z; L_{D \otimes k_{\chi}})`
({name}`IsQuotientCoveringMap.coinvariantsTensorSingularChainsRepIsoTwisted`). The main example of
{lean}`f` is the equivariant cap product {name}`TopPair.singularChainsRepCap` with a semi-invariant
relative cocycle. -/
def coinvariantsTwistedChainMap
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n)) :
    P.twistedChainComplex (hfst.associatedLocalSystem k D) ⟶
      (LocalCoefficientSystem.twistedChainComplex
        (hY.associatedLocalSystem k (D ⊗ Rep.of (Representation.ofLinearCharacter χ)))).extend
        (ComplexShape.embeddingDownNatAdd n) :=
  haveI := hfst.toContinuousConstSMul
  haveI := hsnd.toContinuousConstSMul
  haveI := hY.toContinuousConstSMul
  (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).inv ≫
    (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f ≫
    (HomologicalComplex.mapExtendIso _ _ (ComplexShape.embeddingDownNatAdd n)).hom ≫
    ((ComplexShape.embeddingDownNatAdd n).extendFunctor _).map
      ((Functor.mapHomologicalComplexCompIso
          (Rep.tensorLeftCompCoinvariantsTensorObjIso D
            (Rep.of (Representation.ofLinearCharacter χ))) _).app
          (TauCeti.singularChainsRep k Y G) ≪≫
        hY.coinvariantsTensorSingularChainsRepIsoTwisted k
          (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom

/-- The chain map {name}`coinvariantsTwistedChainMap` is the tensor coinvariants $`(D \otimes f)_G`,
between the identification of $`(D \otimes C(X, A; k))_G` with $`C(Q, Q_0; L_D)` and the
identification of $`(D \otimes (k_{\chi} \otimes C(Y; k))[n])_G` with
$`C(Z; L_{D \otimes k_{\chi}})[n]`. -/
theorem coinvariantsTwistedChainMap_def
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n)) :
    haveI := hfst.toContinuousConstSMul
    haveI := hsnd.toContinuousConstSMul
    haveI := hY.toContinuousConstSMul
    coinvariantsTwistedChainMap hfst hsnd hP hY χ D f =
      (P'.coinvariantsTensorSingularChainsRepIsoTwisted k hfst hsnd hP D).inv ≫
        (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map f ≫
        (HomologicalComplex.mapExtendIso _ _ (ComplexShape.embeddingDownNatAdd n)).hom ≫
        ((ComplexShape.embeddingDownNatAdd n).extendFunctor _).map
          ((Functor.mapHomologicalComplexCompIso
              (Rep.tensorLeftCompCoinvariantsTensorObjIso D
                (Rep.of (Representation.ofLinearCharacter χ))) _).app
              (TauCeti.singularChainsRep k Y G) ≪≫
            hY.coinvariantsTensorSingularChainsRepIsoTwisted k
              (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom :=
  (rfl)

/-- *Equivariantly homotopic chain maps induce homotopic twisted chain maps.* Under the hypotheses
of {name}`TopPair.coinvariantsTwistedChainMap`, a homotopy between chain maps
$`f, f' : C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` of complexes of representations
gives a homotopy between the chain maps
$`C(Q, Q_0; L_D) \longrightarrow C(Z; L_{D \otimes k_{\chi}})[n]` they induce: the tensor
coinvariants are an additive functor. -/
def coinvariantsTwistedChainMapHomotopy
    {f f' : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n)}
    (h : _root_.Homotopy f f') :
    _root_.Homotopy (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f)
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f') :=
  ((((Rep.coinvariantsTensor k G).obj D).mapHomotopy h).compRight _).compLeft _

/-- *A shifted equivariant quasi-isomorphism induces a twisted chain homotopy equivalence.* Under
the hypotheses of {name}`TopPair.coinvariantsTwistedChainMap`, if {lean}`f` is a quasi-isomorphism
then the chain map $`C(Q, Q_0; L_D) \longrightarrow C(Z; L_{D \otimes k_{\chi}})[n]` is a chain
homotopy equivalence: the free actions make both complexes projective, so the tensor coinvariants of
{lean}`f` are a chain homotopy equivalence
({name}`TopPair.homotopyEquivalences_coinvariantsTensor_map`), and the other factors are
isomorphisms. -/
theorem homotopyEquivalences_coinvariantsTwistedChainMap
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] :
    HomologicalComplex.homotopyEquivalences _ _
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f) := by
  have := hY.toContinuousConstSMul
  have := hY.isCancelSMul
  exact MorphismProperty.comp_mem _ _ _ (.of_isIso _) <| MorphismProperty.comp_mem _ _ _
    (P'.homotopyEquivalences_coinvariantsTensor_map k hfst hsnd hP D f) <|
      MorphismProperty.comp_mem _ _ _ (.of_isIso _) (.of_isIso _)

/-- *Twisted homology of a quotient pair from a shifted twisted quasi-isomorphism.* Let {lean}`G`
act on a pair $`(X, A)` and on a space {lean}`Y`, let $`(X, A) \longrightarrow (Q, Q_0)` restrict to
quotient covering maps $`X \longrightarrow Q` and $`A \longrightarrow Q_0` and let
$`Y \longrightarrow Z` be a quotient covering map, all for the action of {lean}`G`. A
quasi-isomorphism $`f : C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` of complexes of
representations, for a character {lean}`χ : G →* kˣ`, gives for every representation {lean}`D` of
{lean}`G` $`H_{q + n}(Q, Q_0; L_D) \cong H_q(Z; L_{D \otimes k_{\chi}})`, where $`L_D` and
$`L_{D \otimes k_{\chi}}` are the local systems associated to {lean}`D` and to
$`D \otimes k_{\chi}`. It is induced by the chain homotopy equivalence
{name}`TopPair.coinvariantsTwistedChainMap`. The main example of {lean}`f` is the equivariant cap
product {name}`TopPair.singularChainsRepCap` with a semi-invariant relative cocycle. -/
def twistedHomologyIsoTwistedHomologyOfQuasiIso
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    P.twistedHomology (hfst.associatedLocalSystem k D) (q + n) ≅
      LocalCoefficientSystem.twistedHomology
        (hY.associatedLocalSystem k (D ⊗ Rep.of (Representation.ofLinearCharacter χ))) q :=
  haveI : QuasiIso (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (homotopyEquivalences_coinvariantsTwistedChainMap hfst hsnd hP hY χ D f)
  asIso (HomologicalComplex.homologyMap (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f)
      (q + n)) ≪≫
    HomologicalComplex.extendHomologyIso _ (ComplexShape.embeddingDownNatAdd n)
      (ComplexShape.embeddingDownNatAdd_f n q)

/-- The isomorphism {name}`twistedHomologyIsoTwistedHomologyOfQuasiIso` is the map induced in
homology by {name}`coinvariantsTwistedChainMap`, followed by the removal of the shift. -/
theorem twistedHomologyIsoTwistedHomologyOfQuasiIso_hom
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    (twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ D f q).hom =
      HomologicalComplex.homologyMap (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f) (q + n) ≫
        (HomologicalComplex.extendHomologyIso _ (ComplexShape.embeddingDownNatAdd n)
          (ComplexShape.embeddingDownNatAdd_f n q)).hom :=
  (rfl)

/-- *Homology of a quotient pair from a shifted twisted quasi-isomorphism.* Under the hypotheses of
{name}`TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`, the relative singular homology of
$`(Q, Q_0)` with coefficients in {lean}`k` is the homology of {lean}`Z` twisted by the local system
associated to the one-dimensional representation $`k_{\chi}`, shifted by {lean}`n`:
$`H_{q + n}(Q, Q_0; k) \cong H_q(Z; L_{k_{\chi}})`. It is the case of the trivial representation
$`D = k`, whose associated local system is the constant system {lean}`k`
({name}`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`). -/
def singularHomologyIsoTwistedHomologyOfQuasiIso
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    P.singularHomology (ModuleCat.of k k) (q + n) ≅
      LocalCoefficientSystem.twistedHomology
        (hY.associatedLocalSystem k (Rep.of (Representation.ofLinearCharacter χ))) q :=
  (P.twistedHomologyConstantIso (ModuleCat.of k k) (q + n)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ (q + n)).mapIso
      (P.twistedChainComplexCoefficientIso (hfst.associatedLocalSystemTrivialIso k k).symm) ≪≫
    twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ (Rep.trivial k G k) f q ≪≫
    (HomologicalComplex.homologyFunctor _ _ q).mapIso
      (LocalCoefficientSystem.twistedChainComplexCoefficientIso
        ((hY.associatedLocalSystemFunctor k).mapIso
          (λ_ (Rep.of (Representation.ofLinearCharacter χ)))))

/-- The isomorphism {name}`singularHomologyIsoTwistedHomologyOfQuasiIso` is
{name}`twistedHomologyIsoTwistedHomologyOfQuasiIso` for the trivial representation {lean}`k`,
between the identification of the constant system {lean}`k` with the local system associated to
{lean}`k` and the left unitor $`k \otimes k_{\chi} \cong k_{\chi}`. -/
theorem singularHomologyIsoTwistedHomologyOfQuasiIso_def
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (q : ℕ) :
    singularHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ f q =
      (P.twistedHomologyConstantIso (ModuleCat.of k k) (q + n)).symm ≪≫
        (HomologicalComplex.homologyFunctor _ _ (q + n)).mapIso
          (P.twistedChainComplexCoefficientIso (hfst.associatedLocalSystemTrivialIso k k).symm) ≪≫
        twistedHomologyIsoTwistedHomologyOfQuasiIso hfst hsnd hP hY χ (Rep.trivial k G k) f q ≪≫
        (HomologicalComplex.homologyFunctor _ _ q).mapIso
          (LocalCoefficientSystem.twistedChainComplexCoefficientIso
            ((hY.associatedLocalSystemFunctor k).mapIso
              (λ_ (Rep.of (Representation.ofLinearCharacter χ))))) :=
  (rfl)

/-- *Twisted cohomology of a quotient pair from a shifted twisted quasi-isomorphism.* Under the
hypotheses of {name}`TopPair.twistedHomologyIsoTwistedHomologyOfQuasiIso`, a quasi-isomorphism
$`f : C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` of complexes of representations
gives for every representation {lean}`D` of {lean}`G` and every {lean}`k`-module {lean}`N` the
isomorphism $`H^{p + n}(Q, Q_0; L_D, N) \cong H^p(Z; L_{D \otimes k_{\chi}}, N)` of cohomology with
values in {lean}`N`. The chain map {name}`TopPair.coinvariantsTwistedChainMap` is a chain homotopy
equivalence, and $`\operatorname{Hom}(-, N)` preserves chain homotopy equivalences, so no hypothesis
on {lean}`N` is needed; the shift is removed by
{name}`ChainComplex.linearYonedaObjExtendHomologyIso`. -/
def twistedCohomologyIsoTwistedCohomologyOfQuasiIso
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (N : ModuleCat.{u} k) (q : ℕ) :
    P.twistedCohomology (hfst.associatedLocalSystem k D) k N (q + n) ≅
      LocalCoefficientSystem.twistedCohomology k N
        (hY.associatedLocalSystem k (D ⊗ Rep.of (Representation.ofLinearCharacter χ))) q :=
  haveI : QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f).op) :=
    homotopyEquivalences_le_quasiIso _ _ _
      (TauCeti.ChainComplex.homotopyEquivalences_linearYonedaFunctor_map k N
        (homotopyEquivalences_coinvariantsTwistedChainMap hfst hsnd hP hY χ D f))
  (asIso (HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
      (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f).op) (q + n))).symm ≪≫
    _root_.ChainComplex.linearYonedaObjExtendHomologyIso N _ (ComplexShape.embeddingDownNatAdd n)
      (ComplexShape.embeddingDownNatAdd_f n q)

/-- The inverse of {name}`twistedCohomologyIsoTwistedCohomologyOfQuasiIso` is the removal of the
shift, followed by the map induced in cohomology by precomposition with
{name}`coinvariantsTwistedChainMap`. -/
theorem twistedCohomologyIsoTwistedCohomologyOfQuasiIso_inv
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    [QuasiIso f] (N : ModuleCat.{u} k) (q : ℕ) :
    (twistedCohomologyIsoTwistedCohomologyOfQuasiIso hfst hsnd hP hY χ D f N q).inv =
      (_root_.ChainComplex.linearYonedaObjExtendHomologyIso N _
        (ComplexShape.embeddingDownNatAdd n) (ComplexShape.embeddingDownNatAdd_f n q)).inv ≫
        HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k N).map
          (coinvariantsTwistedChainMap hfst hsnd hP hY χ D f).op) (q + n) :=
  (rfl)


section Naturality

variable {Q' Q : TopPair.{u}} [MulAction G Q'.fst] [MulAction G Q'.snd] {ψ : Q' ⟶ Q}
  (hfst' : IsQuotientCoveringMap (Hom.fst ψ) G) (hsnd' : IsQuotientCoveringMap (Hom.snd ψ) G)
  (hQ : ∀ (g : G) x, Q'.map (g • x) = g • Q'.map x)
  {Y' Z' : TopCat.{u}} [MulAction G Y'] {p' : Y' ⟶ Z'} (hY' : IsQuotientCoveringMap p' G)
  (e : P'.fst ⟶ Q'.fst) (he : ∀ (g : G) x, e (g • x) = g • e x) (b : P ⟶ Q)
  (hb : Hom.fst π ≫ Hom.fst b = e ≫ Hom.fst ψ)
  (y : Y ⟶ Y') (hy : ∀ (g : G) x, y (g • x) = g • y x) (z : Z ⟶ Z') (hz : p ≫ z = y ≫ p')
  (γ : haveI := hY.toContinuousConstSMul
    haveI := hY'.toContinuousConstSMul
    TauCeti.singularChainsRep k Y G ⟶ TauCeti.singularChainsRep k Y' G)
  (hγ : ∀ m c, (γ.f m).hom c = ((singularChains k).map y).f m c)

include hγ in
/-- On the shifted target of {name}`TopPair.coinvariantsTwistedChainMap`, the tensor coinvariants of
the equivariant pushforward along {lean}`y` read, through the associator and the identification of
coinvariant chains with twisted chains, as the twisted pushforward along {lean}`z`. -/
private theorem coinvariantsTensor_map_tensorLeft_map_comp_isoTwisted_hom :
    haveI := hY.toContinuousConstSMul
    haveI := hY'.toContinuousConstSMul
    (((Rep.coinvariantsTensor k G).obj D).mapHomologicalComplex _).map
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
          γ) ≫
        ((Functor.mapHomologicalComplexCompIso
            (Rep.tensorLeftCompCoinvariantsTensorObjIso D
              (Rep.of (Representation.ofLinearCharacter χ))) _).app
            (TauCeti.singularChainsRep k Y' G) ≪≫
          hY'.coinvariantsTensorSingularChainsRepIsoTwisted k
            (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom =
      ((Functor.mapHomologicalComplexCompIso
            (Rep.tensorLeftCompCoinvariantsTensorObjIso D
              (Rep.of (Representation.ofLinearCharacter χ))) _).app
            (TauCeti.singularChainsRep k Y G) ≪≫
          hY.coinvariantsTensorSingularChainsRepIsoTwisted k
            (D ⊗ Rep.of (Representation.ofLinearCharacter χ))).hom ≫
        hY.associatedTwistedChainMap hY' k (φ := MonoidHom.id G) y hy z hz
          (𝟙 (D ⊗ Rep.of (Representation.ofLinearCharacter χ))) := by
  have := hY.toContinuousConstSMul
  have := hY'.toContinuousConstSMul
  -- `γ` is the pushforward along `y`, read as a chain map along the identity of `G`.
  have hγ' : γ = singularChainsRepResMap k (φ := MonoidHom.id G) y hy :=
    HomologicalComplex.hom_ext _ _ fun m ↦ Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun c ↦ (hγ m c).trans (singularChainsRepResMap_f_hom_apply k y hy m c).symm))
  have h := hY.coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over hY' k
    (φ := MonoidHom.id G) y hy z hz (A := D ⊗ Rep.of (Representation.ofLinearCharacter χ))
    (D := D ⊗ Rep.of (Representation.ofLinearCharacter χ)) (𝟙 _)
  have hn := (Functor.mapHomologicalComplexCompIso (Rep.tensorLeftCompCoinvariantsTensorObjIso D
    (Rep.of (Representation.ofLinearCharacter χ))) (ComplexShape.down ℕ)).hom.naturality γ
  rw [Functor.comp_map] at hn
  -- The associator moves `γ` to the coinvariants for `D ⊗ k_χ`, which are the change of groups
  -- along the identity of `G`, where the naturality of the absolute identification applies.
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, reassoc_of% hn,
    ← MonoidHom.coinvariantsTensorChainMap_id γ, hγ', h, Category.assoc]

include hγ in
/-- *Naturality of the twisted chain map of a quotient pair.* Let
$`(X, A) \longrightarrow (B, B_0)`, $`(X', A') \longrightarrow (B', B'_0)`, $`Y \longrightarrow Z`
and $`Y' \longrightarrow Z'` be quotient covers for actions of {lean}`G`, let
$`e : X \longrightarrow X'` be equivariant and lie over a map of pairs
$`b : (B, B_0) \longrightarrow (B', B'_0)`, and let $`y : Y \longrightarrow Y'` be equivariant and
lie over $`z : Z \longrightarrow Z'`. Let $`\alpha : C(X, A; k) \longrightarrow C(X', A'; k)` and
$`\gamma : C(Y; k) \longrightarrow C(Y'; k)` be equivariant chain maps pushing the classes of chains
forward along {lean}`e` and along {lean}`y`, and let
$`f : C(X, A; k) \longrightarrow (k_{\chi} \otimes C(Y; k))[n]` and
$`f' : C(X', A'; k) \longrightarrow (k_{\chi} \otimes C(Y'; k))[n]` be chain maps of complexes of
representations with $`\alpha \gg f' = f \gg (k_{\chi} \otimes \gamma)[n]`, such as equivariant cap
products with cocycles related by pull-back along {lean}`e`. Then the twisted chain maps they induce
({name}`TopPair.coinvariantsTwistedChainMap`) commute with the pushforwards: the relative
pushforward $`C(B, B_0; L_D) \longrightarrow C(B', B'_0; L_D)` along {lean}`b` and the pushforward
$`C(Z; L_{D \otimes k_{\chi}})[n] \longrightarrow C(Z'; L_{D \otimes k_{\chi}})[n]` along {lean}`z`,
each after the comparison of the local system associated to $`D \otimes k_{\chi}` or {lean}`D` with
its pull-back ({name}`IsQuotientCoveringMap.associatedLocalSystemMapOver`). -/
@[reassoc]
theorem coinvariantsTwistedChainMap_naturality
    (f : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y G)).extend (ComplexShape.embeddingDownNatAdd n))
    (f' : haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      haveI := hY'.toContinuousConstSMul
      Q'.singularChainsRep k G hQ ⟶
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).obj
          (TauCeti.singularChainsRep k Y' G)).extend (ComplexShape.embeddingDownNatAdd n))
    (α : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      P'.singularChainsRep k G hP ⟶ Q'.singularChainsRep k G hQ)
    (hα : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      P'.singularChainsRepπ k G hP ≫ α =
        singularChainsRepResMap k (φ := MonoidHom.id G) e he ≫ Q'.singularChainsRepπ k G hQ)
    (hf : haveI := hfst.toContinuousConstSMul
      haveI := hsnd.toContinuousConstSMul
      haveI := hY.toContinuousConstSMul
      haveI := hfst'.toContinuousConstSMul
      haveI := hsnd'.toContinuousConstSMul
      haveI := hY'.toContinuousConstSMul
      α ≫ f' = f ≫ HomologicalComplex.extendMap
        (((tensorLeft (Rep.of (Representation.ofLinearCharacter χ))).mapHomologicalComplex _).map
          γ)
        (ComplexShape.embeddingDownNatAdd n)) :
    coinvariantsTwistedChainMap hfst hsnd hP hY χ D f ≫
        HomologicalComplex.extendMap
          (hY.associatedTwistedChainMap hY' k (φ := MonoidHom.id G) y hy z hz
            (𝟙 (D ⊗ Rep.of (Representation.ofLinearCharacter χ))))
          (ComplexShape.embeddingDownNatAdd n) =
      P.twistedChainComplexCoefficientMap
          (hfst.associatedLocalSystemMapOver k hfst' (φ := MonoidHom.id G) e he (Hom.fst b) hb
            (𝟙 D)) ≫
        twistedChainComplexMap b (hfst'.associatedLocalSystem k D) ≫
        coinvariantsTwistedChainMap hfst' hsnd' hQ hY' χ D f' := by
  have := hfst.toContinuousConstSMul
  have := hsnd.toContinuousConstSMul
  have := hY.toContinuousConstSMul
  have := hfst'.toContinuousConstSMul
  have := hsnd'.toContinuousConstSMul
  have := hY'.toContinuousConstSMul
  -- The relative identification carries the pushforward along `b` to the coinvariants of `α`.
  have hA := coinvariantsTensorSingularChainsRepIsoTwisted_hom_naturality_over k hfst hsnd hP D
    hfst' hsnd' hQ (θ := MonoidHom.id G) e he b hb (𝟙 D) α hα
  rw [MonoidHom.coinvariantsTensorChainMap_id] at hA
  rw [coinvariantsTwistedChainMap_def, coinvariantsTwistedChainMap_def,
    reassoc_of% (Iso.eq_inv_comp _).2 hA.symm, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    hf, Functor.map_comp_assoc, HomologicalComplex.mapExtendIso_hom_naturality_assoc,
    ComplexShape.Embedding.extendFunctor_map, ComplexShape.Embedding.extendFunctor_map]
  simp only [Category.assoc]
  rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
    coinvariantsTensor_map_tensorLeft_map_comp_isoTwisted_hom (hγ := hγ)]

omit [MulAction G P'.snd] [MulAction G Q'.snd] in
/-- *Naturality of the constant coefficients of a quotient pair as the local system of the trivial
representation.* Let $`(X, A) \longrightarrow (B, B_0)` and $`(X', A') \longrightarrow (B', B'_0)`
be quotient covers for actions of {lean}`G`, and let $`e : X \longrightarrow X'` be equivariant and
lie over a map of pairs $`b : (B, B_0) \longrightarrow (B', B'_0)`. Reading the relative chains of
$`(B', B'_0)` with coefficients in a {lean}`k`-module {lean}`M` as chains twisted by the local
system $`L_M` of the trivial representation on {lean}`M`
({name}`IsQuotientCoveringMap.associatedLocalSystemTrivialIso`), the push-forward along {lean}`b` is
the push-forward of twisted chains along {lean}`b`, after the comparison of $`L_M` on $`(B, B_0)`
with its pull-back along {lean}`b` induced by {lean}`e`
({name}`IsQuotientCoveringMap.associatedLocalSystemMapOver`). -/
@[reassoc]
theorem associatedLocalSystemTrivialIso_twistedChainComplex_inv_naturality_over
    (M : Type u) [AddCommGroup M] [Module k M] :
    singularChainComplexMap b (ModuleCat.of k M) ≫ (Q.twistedChainComplexConstantIso
        (ModuleCat.of k M)).inv ≫
      (Q.twistedChainComplexCoefficientIso (hfst'.associatedLocalSystemTrivialIso k M)).inv =
    (P.twistedChainComplexConstantIso (ModuleCat.of k M)).inv ≫
      (P.twistedChainComplexCoefficientIso (hfst.associatedLocalSystemTrivialIso k M)).inv ≫
      P.twistedChainComplexCoefficientMap (hfst.associatedLocalSystemMapOver k hfst'
        (φ := MonoidHom.id G) e he (Hom.fst b) hb (𝟙 (Rep.trivial k G M))) ≫
      twistedChainComplexMap b (hfst'.associatedLocalSystem k (Rep.trivial k G M)) := by
  rw [twistedChainComplexConstantIso_inv_pair_naturality_assoc,
    twistedChainComplexCoefficientIso_inv, twistedChainComplexCoefficientIso_inv,
    twistedChainComplexMap_naturality, ← twistedChainComplexCoefficientMap_comp_assoc,
    ← twistedChainComplexCoefficientMap_comp_assoc]
  refine congrArg (fun η ↦ _ ≫ P.twistedChainComplexCoefficientMap η ≫ _) ?_
  have h := hfst.associatedLocalSystemTrivialIso_hom_naturality_over k M hfst' (φ := MonoidHom.id G)
    e he (Hom.fst b) hb
  rw [IsQuotientCoveringMap.associatedLocalSystemBaseChangeIso_hom] at h
  rw [Iso.eq_inv_comp, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id]
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  -- The identities of `Rep.res (MonoidHom.id G) (Rep.trivial k G M)` and of `Rep.trivial k G M`
  -- agree by definition (`Rep.res_id`); `rw` cannot use that lemma, as the morphism's type
  -- depends on the object.
  rfl

end Naturality

end TopPair
