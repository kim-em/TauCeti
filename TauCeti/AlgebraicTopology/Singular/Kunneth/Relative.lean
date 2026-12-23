/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.Homology.Connecting
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Triple
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative cross product and the relative Künneth theorem for singular homology

Let $`X` and $`Y` be topological spaces and $`B \subseteq X`. The product pair $`(X, B) \times Y` is
$`(X \times Y, B \times Y)`; here $`B \times Y` is written as the preimage
$`\operatorname{fst}^{-1}(B)` of $`B` under the first projection, so that the pair is
{name}`TopPair.ofSubset` applied to $`\operatorname{fst}^{-1}(B)`. The shuffle map
$`C(X; R) \otimes C(Y; S) \longrightarrow C(X \times Y; R \otimes S)` ({name}`TopCat.shuffle`)
carries $`C(B; R) \otimes C(Y; S)` into the singular chains of $`\operatorname{fst}^{-1}(B)`, so it
descends to the *relative shuffle map* ({forward}`TopCat.shuffleRel`)

$`C(X, B; R) \otimes C(Y; S) \longrightarrow C(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`.

The inclusion $`C(B; R) \longrightarrow C(X; R)` splits in each degree, so tensoring on the right
with $`C(Y; S)` preserves the short exact sequence
$`C(B) \longrightarrow C(X) \longrightarrow C(X, B)`. The three shuffle maps form a morphism from
this tensored sequence to the sequence of the pair $`(X \times Y, \operatorname{fst}^{-1}(B))`
({forward}`TopCat.shuffleShortComplexMap`). The absolute shuffle maps are quasi-isomorphisms by the
Eilenberg–Zilber theorem, and $`B \times Y \longrightarrow \operatorname{fst}^{-1}(B)` is a
homeomorphism, so by the five lemma the relative shuffle map is a quasi-isomorphism
({forward}`TopCat.quasiIso_shuffleRel`). This is the *relative Eilenberg–Zilber theorem*, with the
pair in the first factor.

On homology this gives the *relative cross product* ({forward}`TopCat.singularHomologyCrossRel`)

$`H_p(X, B; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`,
for $`p + q = n`,

which is compatible with the absolute cross product: the image of $`a \times b` in relative homology
is the relative cross product of the image of $`a` with $`b`
({forward}`TopCat.singularHomologyCross_comp_singularHomologyπ`). It is also compatible with the
connecting morphisms of the long exact sequences of the pairs: the connecting morphism of
$`(X, B) \times Y` sends $`a \times b` to $`\delta a \times b`
({forward}`TopCat.singularHomologyCrossRel_comp_singularHomologyδ`), because the shuffle maps form a
morphism of short exact sequences and the connecting morphism of the tensored sequence is computed
by {name}`HomologicalComplex.homologyCross_comp_δ_right`.

The relative Künneth map
$`\bigoplus_{p + q = n} H_p(X, B; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`
({forward}`TopCat.singularHomologyKunnethRel`) is an isomorphism exactly when the algebraic Künneth
map of the chain complexes is ({forward}`TopCat.isIso_singularHomologyKunnethRel_iff`), for instance
over a commutative semisimple ring such as a field
({forward}`TopCat.isIso_singularHomologyKunnethRel`). Whenever the cycles of the two chain complexes
split off their terms, for instance for projective coefficients over a principal ideal domain, it is
a split monomorphism ({forward}`TopCat.isSplitMono_singularHomologyKunnethRel`), so the relative
cross product is injective ({forward}`TopCat.mono_singularHomologyCrossRel`).

The chain-level constructions and the relative cross product are stated for coefficients in any
abelian monoidal category with coproducts, as for the absolute Künneth map
({name}`TopCat.singularHomologyKunneth`); only the splitting results are specific to modules over a
commutative ring.

The pair is written with a subset rather than an arbitrary {name}`TopPair` because relative homology
modulo the complement of a fibre, which this cross product is used to compute, is stated for
pairs of the form {name}`TopPair.ofSubset`.

This adapts the relative cubical cross product
{name (scope := "TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Relative")}`TauCeti.cubicalCrossProductRel`
({module -checked}`TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Relative`), which has the pair
in the second factor, to the simplicial shuffle map, with the pair in the first factor.

## Main definitions

* {forward}`TopCat.shuffleRel`: the relative shuffle map
  $`C(X, B; R) \otimes C(Y; S) \longrightarrow C(X \times Y, \operatorname{fst}^{-1}(B))`.
* {forward}`TopCat.singularHomologyCrossRel`: the relative cross product in singular homology, and
  {forward}`TopCat.singularHomologyCrossRelOfInclusion`: its version for nested subspaces.
* {forward}`TopCat.singularHomologyKunnethRel`: the relative Künneth map, and
  {forward}`TopCat.singularHomologyKunnethRelIso`: the relative Künneth isomorphism when the cycles
  and the homology split off.

## Main results

* {forward}`TopCat.quasiIso_shuffleRel`: the relative Eilenberg–Zilber theorem.
* {forward}`TopCat.shuffleRel_naturality`, {forward}`TopCat.singularHomologyCrossRel_naturality`:
  naturality in maps of pairs $`(X, B) \longrightarrow (X', B')` and in maps
  $`Y \longrightarrow Y'`.
* {forward}`TopCat.singularHomologyCross_comp_singularHomologyπ`: the absolute cross product
  followed by the map to relative homology is the relative cross product of the image of the first
  factor.
* {forward}`TopCat.singularHomologyCrossRel_comp_singularHomologyδ`: the connecting morphism of the
  pair $`(X, B) \times Y` on a relative cross product.
* {forward}`TopCat.isIso_singularHomologyKunnethRel`: the relative Künneth theorem.
* {forward}`TopCat.isSplitMono_singularHomologyKunnethRel`,
  {forward}`TopCat.mono_singularHomologyCrossRel`: the relative Künneth map is a split monomorphism,
  and the relative cross product injective, when the cycles split off.
* {forward}`TopCat.isIso_singularHomologyCrossRel_of_isZero`: the relative cross product is an
  isomorphism when the cycles and the homology split off and the pair has relative homology in one
  degree only.
* {forward}`TopCat.whiskerRight_singularHomologyπ_comp_singularHomologyCrossRelOfInclusion`,
  {forward}`TopCat.singularHomologyCrossRelOfInclusion_comp_singularHomologyδ`,
  {forward}`TopCat.whiskerRight_singularHomologyδ_comp_singularHomologyCrossRelOfInclusion`: the
  relative cross product {forward}`TopCat.singularHomologyCrossRelOfInclusion` for nested subspaces
  $`s \subseteq t` of $`Y` and the subspaces of $`Y \times F` with the points of $`s \times F` and
  $`t \times F`, on absolute classes, and under the connecting maps of pairs and of triples.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.B, the relative cross product and the relative Künneth formula.
* E. H. Spanier, _Algebraic Topology_, Chapter 5, Section 3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomologicalComplex Limits
  AlgebraicTopology

universe w v u

namespace TopCat

section General

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y : TopCat.{w}) (B : Set X) (R S : C)

omit [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)] in
/-- Tensoring on the right with $`C(Y; S)` preserves the short exact sequence
$`C(B; R) \longrightarrow C(X; R) \longrightarrow C(X, B; R)` of singular chains of the pair
$`(X, B)`, since the inclusion of the singular chains of {lean}`B` splits in each degree. -/
theorem shortExact_tensorRightShortComplex_singularChainComplexShortComplex :
    (tensorRightShortComplex ((toSSet.obj Y).chainComplex S)
      ((TopPair.ofSubset B).singularChainComplexShortComplex R)).ShortExact :=
  shortExact_tensorRightShortComplex _ _
    ((TopPair.ofSubset B).shortExact_singularChainComplexShortComplex R)

/-- On $`C(B; R) \otimes C(Y; S)` the shuffle map is the shuffle map of {lean}`B` and {lean}`Y`
followed by the map induced by $`B \times Y \cong \operatorname{fst}^{-1}(B)` and the inclusion of
$`\operatorname{fst}^{-1}(B)` into $`X \times Y`. -/
@[reassoc]
theorem chainComplexMap_tensorHom_id_shuffle :
    (SSet.chainComplexMap (toSSet.map (TopPair.ofSubset B).map) R ⊗ₘ
        𝟙 ((toSSet.obj Y).chainComplex S)) ≫ shuffle X Y R S =
      shuffle (TopPair.ofSubset B).snd Y R S ≫
        SSet.chainComplexMap (toSSet.map (prodPreimageFstIso X Y B).hom) (R ⊗ S) ≫
          SSet.chainComplexMap
            (toSSet.map (TopPair.ofSubset (fst X Y ⁻¹' B)).map) (R ⊗ S) := by
  have h := shuffle_naturality (TopPair.ofSubset B).map (𝟙 Y) R S
  simp only [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg (_ ≫ ·) ?_)
  simp only [← CategoryTheory.Functor.map_comp, prodPreimageFstIso_hom_comp_map]
  rfl

/-- The shuffle map carries $`C(B; R) \otimes C(Y; S)` into the chains of
$`\operatorname{fst}^{-1}(B)`, which vanish in the relative chains of
$`(X \times Y, \operatorname{fst}^{-1}(B))`. -/
private theorem shuffle_cokernel_condition :
    (SSet.chainComplexMap (toSSet.map (TopPair.ofSubset B).map) R ⊗ₘ
        𝟙 ((toSSet.obj Y).chainComplex S)) ≫ shuffle X Y R S ≫
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularChainComplexπ (R ⊗ S) = 0 := by
  -- The composite factors through the singular chains of `fst⁻¹(B)`, which `π` kills. The
  -- composites are reassociated by hand: the singular chains of `X × Y` appear both as those of
  -- the ambient space of the pair and as `(toSSet.obj (X ⊗ Y)).chainComplex`, which agree only up
  -- to unfolding `TopPair.ofSubset`, so `rw [Category.assoc]` does not apply.
  refine (Category.assoc _ _ _).symm.trans
    ((chainComplexMap_tensorHom_id_shuffle X Y B R S =≫ _).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (TopPair.chainComplexMap_comp_singularChainComplexπ _ _)).trans
        comp_zero))).trans comp_zero)))

/-- *The relative shuffle map*
$`C(X, B; R) \otimes C(Y; S) \longrightarrow C(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`,
induced by the shuffle map $`C(X; R) \otimes C(Y; S) \longrightarrow C(X \times Y; R \otimes S)` on
the cokernels; it is characterized by
{forward}`TopCat.singularChainComplexπ_tensorHom_id_shuffleRel`. -/
def shuffleRel :
    (TopPair.ofSubset B).singularChainComplex R ⊗ (toSSet.obj Y).chainComplex S ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularChainComplex (R ⊗ S) :=
  have hS := shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B R S
  have := hS.epi_g
  hS.exact.gIsCokernel.desc (CokernelCofork.ofπ _ (shuffle_cokernel_condition X Y B R S))

/-- The relative shuffle map is induced by the shuffle map: on $`C(X; R) \otimes C(Y; S)` it is the
shuffle map followed by the projection to the relative chains of
$`(X \times Y, \operatorname{fst}^{-1}(B))`. -/
@[reassoc (attr := simp)]
theorem singularChainComplexπ_tensorHom_id_shuffleRel :
    ((TopPair.ofSubset B).singularChainComplexπ R ⊗ₘ
        𝟙 ((toSSet.obj Y).chainComplex S)) ≫ shuffleRel X Y B R S =
      shuffle X Y R S ≫
        (TopPair.ofSubset (fst X Y ⁻¹' B)).singularChainComplexπ (R ⊗ S) :=
  have hS := shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B R S
  have := hS.epi_g
  hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

/-- *Naturality of the relative shuffle map* in maps of pairs $`(X, B) \longrightarrow (X', B')` and
in maps $`Y \longrightarrow Y'`. -/
@[reassoc]
theorem shuffleRel_naturality {X' Y' : TopCat.{w}} {B' : Set X'} (f : X ⟶ X')
    (hf : Set.MapsTo f B B') (g : Y ⟶ Y') :
    (TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hf) R ⊗ₘ
        SSet.chainComplexMap (toSSet.map g) S) ≫ shuffleRel X' Y' B' R S =
      shuffleRel X Y B R S ≫ TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_fst f g hf)) (R ⊗ S) := by
  have hS := shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B R S
  have : Epi ((TopPair.ofSubset B).singularChainComplexπ R ⊗ₘ
      𝟙 ((toSSet.obj Y).chainComplex S)) := hS.epi_g
  refine (cancel_epi ((TopPair.ofSubset B).singularChainComplexπ R ⊗ₘ
      𝟙 ((toSSet.obj Y).chainComplex S))).1 ?_
  -- Both sides are the shuffle map followed by the map of pairs induced by `f × g`.
  have hπ := TopPair.singularChainComplexπ_pair_naturality (TopPair.ofSubsetMap f hf) R
  simp only [TopPair.ofSubsetMap_fst] at hπ
  have h₁ : ((TopPair.ofSubset B).singularChainComplexπ R ⊗ₘ
        𝟙 ((toSSet.obj Y).chainComplex S)) ≫
          (TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hf) R ⊗ₘ
            SSet.chainComplexMap (toSSet.map g) S) =
      (SSet.chainComplexMap (toSSet.map f) R ⊗ₘ SSet.chainComplexMap (toSSet.map g) S) ≫
        ((TopPair.ofSubset B').singularChainComplexπ R ⊗ₘ
          𝟙 ((toSSet.obj Y').chainComplex S)) :=
    -- The tensor product of chain complexes is `mapBifunctorMap`, which is bifunctorial; the full
    -- monoidal structure on chain complexes is not available over a general `C`.
    (mapBifunctorMap_comp _ _ _ _ _ _).symm.trans <| (congrArg₂ (· ⊗ₘ ·)
      hπ.symm ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (mapBifunctorMap_comp _ _ _ _ _ _)
  have h₂ := TopPair.singularChainComplexπ_pair_naturality
    (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_fst f g hf)) (R ⊗ S)
  have hfst := TopPair.ofSubsetMap_fst (B := fst X Y ⁻¹' B) (B' := fst X' Y' ⁻¹' B') (f ⊗ₘ g)
    (mapsTo_tensorHom_preimage_fst f g hf)
  -- `rw [Category.assoc]` does not see through the wrappers: the chain complexes of the pairs
  -- appear both as `TopPair.singularChainComplex` and as the singular chain complexes of their
  -- ambient spaces, which agree only up to unfolding, so the composites are reassociated by `calc`.
  calc _ = (SSet.chainComplexMap (toSSet.map f) R ⊗ₘ SSet.chainComplexMap (toSSet.map g) S) ≫
        ((TopPair.ofSubset B').singularChainComplexπ R ⊗ₘ
          𝟙 ((toSSet.obj Y').chainComplex S)) ≫ shuffleRel X' Y' B' R S :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))
    _ = shuffle X Y R S ≫ SSet.chainComplexMap (toSSet.map (f ⊗ₘ g)) (R ⊗ S) ≫
        (TopPair.ofSubset (fst X' Y' ⁻¹' B')).singularChainComplexπ (R ⊗ S) :=
        (congrArg (_ ≫ ·) (singularChainComplexπ_tensorHom_id_shuffleRel X' Y' B' R S)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
            (shuffle_naturality f g R S)).trans (Category.assoc _ _ _)))
    _ = _ := (congrArg (fun φ ↦ shuffle X Y R S ≫ SSet.chainComplexMap (toSSet.map φ) (R ⊗ S) ≫
        (TopPair.ofSubset (fst X' Y' ⁻¹' B')).singularChainComplexπ (R ⊗ S)) hfst.symm).trans <|
      (congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (singularChainComplexπ_tensorHom_id_shuffleRel X Y B R S).symm).trans
          (Category.assoc _ _ _)))

/-- The morphism of short exact sequences from
$`(C(B) \longrightarrow C(X) \longrightarrow C(X, B)) \otimes C(Y)` to
$`C(\operatorname{fst}^{-1}(B)) \longrightarrow C(X \times Y) \longrightarrow C(X \times Y, \operatorname{fst}^{-1}(B))`
given by the shuffle maps, the first one followed by the map induced by
$`B \times Y \cong \operatorname{fst}^{-1}(B)`. -/
def shuffleShortComplexMap :
    tensorRightShortComplex ((toSSet.obj Y).chainComplex S)
        ((TopPair.ofSubset B).singularChainComplexShortComplex R) ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularChainComplexShortComplex
        (R ⊗ S) where
  τ₁ := shuffle (TopPair.ofSubset B).snd Y R S ≫
    SSet.chainComplexMap (toSSet.map (prodPreimageFstIso X Y B).hom) (R ⊗ S)
  τ₂ := shuffle X Y R S
  τ₃ := shuffleRel X Y B R S
  comm₁₂ := ((chainComplexMap_tensorHom_id_shuffle X Y B R S).trans
    (Category.assoc _ _ _).symm).symm
  comm₂₃ := (singularChainComplexπ_tensorHom_id_shuffleRel X Y B R S).symm

@[simp]
theorem shuffleShortComplexMap_τ₁ :
    (shuffleShortComplexMap X Y B R S).τ₁ = shuffle (TopPair.ofSubset B).snd Y R S ≫
      SSet.chainComplexMap (toSSet.map (prodPreimageFstIso X Y B).hom) (R ⊗ S) :=
  (rfl)

@[simp]
theorem shuffleShortComplexMap_τ₂ : (shuffleShortComplexMap X Y B R S).τ₂ = shuffle X Y R S :=
  (rfl)

@[simp]
theorem shuffleShortComplexMap_τ₃ :
    (shuffleShortComplexMap X Y B R S).τ₃ = shuffleRel X Y B R S :=
  (rfl)

/-- *The relative Eilenberg–Zilber theorem*: the relative shuffle map
$`C(X, B; R) \otimes C(Y; S) \longrightarrow C(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`
is a quasi-isomorphism. By the five lemma, this follows from the absolute Eilenberg–Zilber theorem
for $`B \times Y` and $`X \times Y`. -/
instance quasiIso_shuffleRel : QuasiIso (shuffleRel X Y B R S) :=
  HomologySequence.quasiIso_τ₃ (shuffleShortComplexMap X Y B R S)
    (shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B R S)
    ((TopPair.ofSubset (fst X Y ⁻¹' B)).shortExact_singularChainComplexShortComplex (R ⊗ S))
    (inferInstanceAs (QuasiIso (shuffle (TopPair.ofSubset B).snd Y R S ≫
      SSet.chainComplexMap (toSSet.map (prodPreimageFstIso X Y B).hom) (R ⊗ S))))
    (inferInstanceAs (QuasiIso (shuffle X Y R S)))

section Cross

variable (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- *The relative cross product*
$`H_p(X, B; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`
for $`p + q = n`: the cross product of the chain complexes $`C(X, B; R)` and $`C(Y; S)` followed by
the map induced by the relative shuffle map. -/
def singularHomologyCrossRel :
    (TopPair.ofSubset B).singularHomology R p ⊗ ((singularHomologyFunctor _ q).obj S).obj Y ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  homologyCross ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
    p q n h ≫ homologyMap (shuffleRel X Y B R S) n

/-- The relative cross product is the cross product of the chain complexes followed by the map
induced by the relative shuffle map. -/
theorem singularHomologyCrossRel_def :
    singularHomologyCrossRel X Y B R S p q n h =
      homologyCross ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
        p q n h ≫ homologyMap (shuffleRel X Y B R S) n :=
  (rfl)

/-- *Naturality of the relative cross product* in maps of pairs $`(X, B) \longrightarrow (X', B')`
and in maps $`Y \longrightarrow Y'`: $`f_* a \times g_* b = (f \times g)_* (a \times b)`. -/
@[reassoc]
theorem singularHomologyCrossRel_naturality {X' Y' : TopCat.{w}} {B' : Set X'} (f : X ⟶ X')
    (hf : Set.MapsTo f B B') (g : Y ⟶ Y')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B').singularChainComplex R).homology p))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y').chainComplex S).cycles q))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj Y').chainComplex S).X ((ComplexShape.down ℕ).prev q)))] :
    (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) R p ⊗ₘ
        ((singularHomologyFunctor _ q).obj S).map g) ≫
          singularHomologyCrossRel X' Y' B' R S p q n h =
      singularHomologyCrossRel X Y B R S p q n h ≫ TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (f ⊗ₘ g) (mapsTo_tensorHom_preimage_fst f g hf)) (R ⊗ S) n :=
  -- The relative and absolute singular homology maps are by definition the maps induced on the
  -- homology of the singular chain complexes, so the algebraic naturality applies; as above, the
  -- composites are reassociated by hand.
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ homologyMap (shuffleRel X' Y' B' R S) n)
      (homologyCross_naturality (TopPair.singularChainComplexMap (TopPair.ofSubsetMap f hf) R)
        (SSet.chainComplexMap (toSSet.map g) S) p q n h)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((homologyMap_comp _ _ n).symm.trans
      ((congrArg (homologyMap · n) (shuffleRel_naturality X Y B R S f hf g)).trans
        (homologyMap_comp _ _ n)))).trans (Category.assoc _ _ _).symm

/-- *The relative cross product of an absolute class.* Mapping the cross product $`a \times b` of
$`a \in H_p(X; R)` and $`b \in H_q(Y; S)` to the relative homology of
$`(X \times Y, \operatorname{fst}^{-1}(B))` gives the relative cross product of the image of $`a` in
$`H_p(X, B; R)` with $`b`. -/
@[reassoc]
theorem singularHomologyCross_comp_singularHomologyπ
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj X).chainComplex R).homology p))] :
    singularHomologyCross X Y R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyπ (R ⊗ S) n =
      ((TopPair.ofSubset B).singularHomologyπ R p ▷ ((singularHomologyFunctor _ q).obj S).obj Y) ≫
        singularHomologyCrossRel X Y B R S p q n h := by
  -- Naturality of the algebraic cross product along `π ⊗ 𝟙`, and the defining property of the
  -- relative shuffle map; the singular homology maps are by definition maps on homology.
  have hn := homologyCross_naturality (K := (toSSet.obj X).chainComplex R)
    ((TopPair.ofSubset B).singularChainComplexπ R) (𝟙 ((toSSet.obj Y).chainComplex S)) p q n h
  rw [homologyMap_id, tensorHom_id] at hn
  refine (congrArg (· ≫ _) (singularHomologyCross_def X Y R S p q n h)).trans ?_
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (homologyMap_comp _ _ n).symm).trans <|
    (congrArg (fun φ ↦ _ ≫ homologyMap φ n)
      (singularChainComplexπ_tensorHom_id_shuffleRel X Y B R S).symm).trans <|
    (congrArg (_ ≫ ·) (homologyMap_comp _ _ n)).trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ homologyMap (shuffleRel X Y B R S) n) hn.symm).trans (Category.assoc _ _ _)

/-- *The connecting morphism on a relative cross product.* The connecting morphism
$`H_n(X \times Y, \operatorname{fst}^{-1}(B)) \longrightarrow H_{n-1}(\operatorname{fst}^{-1}(B))`
of the pair $`(X, B) \times Y` sends the relative cross product $`a \times b` of
$`a \in H_p(X, B; R)` and $`b \in H_q(Y; S)` to $`\delta a \times b`, where
$`\delta a \in H_{p-1}(B; R)` is the connecting morphism of $`(X, B)` and
$`\delta a \times b \in H_{n-1}(B \times Y; R \otimes S)` is carried to
$`\operatorname{fst}^{-1}(B)` by $`B \times Y \cong \operatorname{fst}^{-1}(B)`. There is no sign,
since the pair is the first factor.
-/
@[reassoc]
theorem singularHomologyCrossRel_comp_singularHomologyδ {p' n' : ℕ} (hp : p' + 1 = p)
    (h' : p' + q = n')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex R).homology p'))] :
    singularHomologyCrossRel X Y B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyδ (R ⊗ S) n n' (by omega) =
      ((TopPair.ofSubset B).singularHomologyδ R p p' hp ▷
          ((singularHomologyFunctor _ q).obj S).obj Y) ≫
        singularHomologyCross (TopPair.ofSubset B).snd Y R S p' q n' h' ≫
          ((singularHomologyFunctor C n').obj (R ⊗ S)).map (prodPreimageFstIso X Y B).hom := by
  have hS := (TopPair.ofSubset B).shortExact_singularChainComplexShortComplex R
  have hSK := shortExact_tensorRightShortComplex_singularChainComplexShortComplex X Y B R S
  have hrel : (ComplexShape.down ℕ).Rel p p' := by simp [hp]
  -- the shuffle maps form a morphism of short exact sequences, so they commute with the
  -- connecting morphisms; on the tensored sequence the connecting morphism is computed by
  -- `HomologicalComplex.homologyCross_comp_δ_right`
  have hδ := HomologySequence.δ_naturality (shuffleShortComplexMap X Y B R S) hSK
    ((TopPair.ofSubset (fst X Y ⁻¹' B)).shortExact_singularChainComplexShortComplex (R ⊗ S)) n n'
    (by simp; omega)
  -- the instances on the terms of the short exact sequence, which instance search does not
  -- identify with those on the singular chain complexes
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplexShortComplex R).X₃.homology p)) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))›
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((TopPair.ofSubset B).singularChainComplexShortComplex R).X₁.homology p')) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorLeft (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex R).homology p'))›
  have hc := homologyCross_comp_δ_right ((toSSet.obj Y).chainComplex S) hS hSK hrel h h'
  have key : homologyMap (shuffleRel X Y B R S) n ≫
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyδ (R ⊗ S) n n' (by omega) =
        hSK.δ n n' (by simp; omega) ≫ homologyMap (shuffleShortComplexMap X Y B R S).τ₁ n' :=
    hδ.symm
  rw [singularHomologyCrossRel_def, singularHomologyCross_def]
  refine (Category.assoc _ _ _).trans ?_
  rw [key]
  -- the objects here are the singular complexes, which agree with the terms of the short exact
  -- sequences only up to unfolding, so `hc` and `homologyMap_comp` are applied as terms
  exact ((reassoc_of% hc) _).trans <| congrArg (_ ≫ ·) <|
    (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n')).trans
      (Category.assoc _ _ _).symm

end Cross

section Kunneth

variable (n : ℕ)
  [∀ p, PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles q))]
  [∀ q, PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- *The relative Künneth map*
$`\bigoplus_{p + q = n} H_p(X, B; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`:
the algebraic Künneth map of the chain complexes $`C(X, B; R)` and $`C(Y; S)` followed by the map
induced by the relative shuffle map. -/
def singularHomologyKunnethRel :
    GradedObject.Monoidal.tensorObj (fun p ↦ (TopPair.ofSubset B).singularHomology R p)
        (fun q ↦ ((singularHomologyFunctor _ q).obj S).obj Y) n ⟶
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  homologyKunneth ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
    n ≫ homologyMap (shuffleRel X Y B R S) n

/-- The relative Künneth map is the algebraic Künneth map followed by the map induced by the
relative shuffle map. -/
theorem singularHomologyKunnethRel_def :
    singularHomologyKunnethRel X Y B R S n =
      homologyKunneth ((TopPair.ofSubset B).singularChainComplex R)
        ((toSSet.obj Y).chainComplex S) n ≫ homologyMap (shuffleRel X Y B R S) n :=
  (rfl)

/-- The relative Künneth map restricts to the relative cross product on each summand. -/
@[reassoc (attr := simp)]
theorem ι_singularHomologyKunnethRel (p q : ℕ) (h : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (TopPair.ofSubset B).singularHomology R p)
        (fun q ↦ ((singularHomologyFunctor _ q).obj S).obj Y) p q n h ≫
      singularHomologyKunnethRel X Y B R S n = singularHomologyCrossRel X Y B R S p q n h :=
  ι_homologyKunneth_assoc ((TopPair.ofSubset B).singularChainComplex R)
    ((toSSet.obj Y).chainComplex S) n p q h _

/-- The relative Künneth map is an isomorphism exactly when the algebraic Künneth map of the
chain complexes $`C(X, B; R)` and $`C(Y; S)` is, since the relative shuffle map is a
quasi-isomorphism. -/
theorem isIso_singularHomologyKunnethRel_iff :
    IsIso (singularHomologyKunnethRel X Y B R S n) ↔
      IsIso (homologyKunneth ((TopPair.ofSubset B).singularChainComplex R)
        ((toSSet.obj Y).chainComplex S) n) :=
  have := (quasiIsoAt_iff_isIso_homologyMap (shuffleRel X Y B R S) n).1 inferInstance
  isIso_comp_right_iff _ (homologyMap (shuffleRel X Y B R S) n)

end Kunneth

end General

section Split

variable {k : Type w} [CommRing k] (X Y : TopCat.{w}) (B : Set X) (R S : ModuleCat.{w} k)

/-- *The relative Künneth theorem*: if the cycles of $`C(X, B; R)` and $`C(Y; S)` split off their
terms and their homology splits off their cycles, the relative Künneth map
$`\bigoplus_{p + q = n} H_p(X, B; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`
is an isomorphism. This holds for all coefficient modules over a commutative semisimple ring, for
instance a field. -/
instance isIso_singularHomologyKunnethRel
    [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (n : ℕ) :
    IsIso (singularHomologyKunnethRel X Y B R S n) :=
  (isIso_singularHomologyKunnethRel_iff X Y B R S n).2 inferInstance

/-- *The relative Künneth isomorphism*
$`\bigoplus_{p + q = n} H_p(X, B; R) \otimes H_q(Y; S) \cong H_n(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`
when the cycles and the homology of $`C(X, B; R)` and $`C(Y; S)` split off, for instance over a
field. -/
def singularHomologyKunnethRelIso
    [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (n : ℕ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (TopPair.ofSubset B).singularHomology R p)
        (fun q ↦ ((singularHomologyFunctor _ q).obj S).obj Y) n ≅
      (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomology (R ⊗ S) n :=
  asIso (singularHomologyKunnethRel X Y B R S n)

@[simp]
theorem singularHomologyKunnethRelIso_hom
    [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (n : ℕ) :
    (singularHomologyKunnethRelIso X Y B R S n).hom = singularHomologyKunnethRel X Y B R S n :=
  (rfl)

variable [∀ p, IsSplitMono (((TopPair.ofSubset B).singularChainComplex R).iCycles p)]
  [∀ q, IsSplitMono (((toSSet.obj Y).chainComplex S).iCycles q)]

/-- *The relative Künneth map is a split monomorphism* when the cycles of $`C(X, B; R)` and
$`C(Y; S)` split off their terms, for instance for projective coefficient modules over a principal
ideal domain. The retraction depends on chosen splittings of the cycles and need not be natural. -/
theorem isSplitMono_singularHomologyKunnethRel (n : ℕ) :
    IsSplitMono (singularHomologyKunnethRel X Y B R S n) :=
  have := isSplitMono_homologyKunneth ((TopPair.ofSubset B).singularChainComplex R)
    ((toSSet.obj Y).chainComplex S) n
  have := (quasiIsoAt_iff_isIso_homologyMap (shuffleRel X Y B R S) n).1 inferInstance
  inferInstanceAs (IsSplitMono (homologyKunneth _ _ n ≫ homologyMap (shuffleRel X Y B R S) n))

/-- When the cycles of $`C(X, B; R)` and $`C(Y; S)` split off their terms, for instance over a
commutative semisimple ring or for projective coefficients over a principal ideal domain, each
relative cross product
$`H_p(X, B; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y, \operatorname{fst}^{-1}(B))` is a
monomorphism: it is the inclusion of a summand followed by the relative Künneth map, a split
monomorphism. -/
instance mono_singularHomologyCrossRel (p q n : ℕ) (h : p + q = n) :
    Mono (singularHomologyCrossRel X Y B R S p q n h) :=
  have := isSplitMono_singularHomologyKunnethRel X Y B R S n
  ι_singularHomologyKunnethRel X Y B R S n p q h ▸ mono_comp _ _

/-- *A relative cross product that is the whole relative Künneth map.* If the cycles and the
homology of $`C(X, B; R)` and $`C(Y; S)` split off, for instance over a field, and $`(X, B)` has no
relative homology outside degree {lean}`p`, the relative cross product
$`H_p(X, B; R) \otimes H_q(Y; S) \longrightarrow H_n(X \times Y, \operatorname{fst}^{-1}(B); R \otimes S)`
is an isomorphism: it is the summand $`(p, q)` of the relative Künneth isomorphism, whose other
summands vanish. -/
theorem isIso_singularHomologyCrossRel_of_isZero
    [∀ p, IsSplitEpi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)]
    [∀ q, IsSplitEpi (((toSSet.obj Y).chainComplex S).homologyπ q)] (p q n : ℕ) (h : p + q = n)
    (hB : ∀ a ≠ p, IsZero ((TopPair.ofSubset B).singularHomology R a)) :
    IsIso (singularHomologyCrossRel X Y B R S p q n h) := by
  have := GradedObject.Monoidal.isIso_ιTensorObj_of_isZero_left
    (fun a ↦ (TopPair.ofSubset B).singularHomology R a)
    (fun b ↦ ((singularHomologyFunctor _ b).obj S).obj Y) hB q n h
  rw [← ι_singularHomologyKunnethRel]
  infer_instance

end Split

/-! ### The relative cross product for nested subspaces

For nested subsets $`s \subseteq t` of a space $`Y` and subsets $`s' \subseteq t'` of $`Y \times F`
with the same points as $`s \times F` and $`t \times F`, the relative cross product of the pair
$`(t, s)` with $`F` lands in the relative homology of $`(t', s')`. -/

section OfInclusion

variable {k : Type w} [CommRing k] {Y F : TopCat.{w}} {s t r : Set Y} {s' t' r' : Set ↑(Y ⊗ F)}
  (R S : ModuleCat.{w} k)

/-- *The relative cross product for nested subspaces*
$`H_a(t, s; R) \otimes H_b(F; S) \longrightarrow H_n(t', s'; R \otimes S)`: the relative cross
product {name}`TopCat.singularHomologyCrossRel` of the pair $`(t, s)` with {lean}`F`, transported
along the identifications of $`(t, s)` with the pair of {lean}`t` and the preimage of {lean}`s`
({name}`TopPair.ofSubsetPreimageValIso`), and of the product pair with $`(t', s')`
({name}`TopCat.prodSubspacePairIso`). -/
def singularHomologyCrossRelOfInclusion (hst : s ⊆ t) (hst' : s' ⊆ t')
    (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s) (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (a b n : ℕ)
    (h : a + b = n) :
    (TopPair.ofInclusion hst).singularHomology R a ⊗ ((singularHomologyFunctor _ b).obj S).obj F ⟶
      (TopPair.ofInclusion hst').singularHomology (R ⊗ S) n :=
  (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hst).inv _ a ▷ _) ≫
    singularHomologyCrossRel (TopCat.of t) F (Subtype.val ⁻¹' s) R S a b n h ≫
    TopPair.singularHomologyMap (prodSubspacePairIso hst' hs ht).hom _ n

/-- The relative cross product for nested subspaces is the relative cross product
{name}`TopCat.singularHomologyCrossRel` of $`(t, s)` with {lean}`F`, transported along the
identifications of the pairs. -/
theorem singularHomologyCrossRelOfInclusion_def (hst : s ⊆ t) (hst' : s' ⊆ t')
    (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s) (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (a b n : ℕ)
    (h : a + b = n) :
    singularHomologyCrossRelOfInclusion R S hst hst' hs ht a b n h =
      (TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hst).inv _ a ▷ _) ≫
        singularHomologyCrossRel (TopCat.of t) F (Subtype.val ⁻¹' s) R S a b n h ≫
        TopPair.singularHomologyMap (prodSubspacePairIso hst' hs ht).hom _ n :=
  (rfl)

/-- *The relative cross product for nested subspaces of an absolute class.* The relative cross
product of the image in $`H_a(t, s; R)` of a class of $`H_a(t; R)` is the image in relative homology
of the absolute cross product, carried to {lean}`t'` by {name}`TopCat.prodSubspaceMap`. -/
@[reassoc]
theorem whiskerRight_singularHomologyπ_comp_singularHomologyCrossRelOfInclusion (hst : s ⊆ t)
    (hst' : s' ⊆ t') (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s) (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t)
    (a b n : ℕ) (h : a + b = n) :
    ((TopPair.ofInclusion hst).singularHomologyπ R a ▷
        ((singularHomologyFunctor _ b).obj S).obj F) ≫
      singularHomologyCrossRelOfInclusion R S hst hst' hs ht a b n h =
    singularHomologyCross (TopCat.of t) F R S a b n h ≫
      ((singularHomologyFunctor _ n).obj _).map (prodSubspaceMap F ht) ≫
        (TopPair.ofInclusion hst').singularHomologyπ _ n := by
  have h₁ : (TopPair.ofInclusion hst).singularHomologyπ R a ≫
      TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hst).inv _ a =
        (TopPair.ofSubset (X := TopCat.of t) (Subtype.val ⁻¹' s)).singularHomologyπ _ a := by
    exact (HomologicalComplex.homologyMap_comp _ _ a).symm.trans
      (congrArg (HomologicalComplex.homologyMap · a)
        (TopPair.singularChainComplexπ_comp_singularChainComplexMap_of_fst_eq_id _
          (TopPair.ofSubsetPreimageValIso hst).inv TopPair.ofSubsetPreimageValIso_inv_fst))
  have h₂ := singularHomologyCross_comp_singularHomologyπ (TopCat.of t) F (Subtype.val ⁻¹' s) R S
    a b n h
  have h₃ := TopPair.singularHomologyπ_naturality (prodSubspacePairIso hst' hs ht).hom (R ⊗ S) n
  rw [prodSubspacePairIso_hom_fst] at h₃
  unfold singularHomologyCrossRelOfInclusion
  rw [← comp_whiskerRight_assoc, h₁]
  exact ((reassoc_of% h₂) _).symm.trans (congrArg (_ ≫ ·) h₃.symm)

/-- *The connecting map of a pair on a relative cross product for nested subspaces.* The connecting
map of the pair $`(r', t')` sends the relative cross product $`a \times b` to the absolute cross
product $`\partial a \times b`, carried to {lean}`t'` by {name}`TopCat.prodSubspaceMap`. -/
@[reassoc]
theorem singularHomologyCrossRelOfInclusion_comp_singularHomologyδ (htr : t ⊆ r)
    (htr' : t' ⊆ r') (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (hr : ∀ x, x ∈ r' ↔ fst Y F x ∈ r)
    (a b n : ℕ) (h : a + b = n) :
    singularHomologyCrossRelOfInclusion R S htr htr' ht hr (a + 1) b (n + 1) (by omega) ≫
        (TopPair.ofInclusion htr').singularHomologyδ (R ⊗ S) (n + 1) n =
      ((TopPair.ofInclusion htr).singularHomologyδ R (a + 1) a ▷
          ((singularHomologyFunctor _ b).obj S).obj F) ≫
        singularHomologyCross (TopCat.of t) F R S a b n h ≫
        ((singularHomologyFunctor _ n).obj _).map (prodSubspaceMap F ht) := by
  have h₁ := TopPair.singularHomologyδ_naturality (R ⊗ S) (prodSubspacePairIso htr' ht hr).hom
    (n + 1) n
  have h₂ := singularHomologyCrossRel_comp_singularHomologyδ (TopCat.of r) F
    (Subtype.val ⁻¹' t) R S (a + 1) b (n + 1) (by omega) (p' := a) rfl h
  have h₃ := TopPair.singularHomologyδ_naturality R (TopPair.ofSubsetPreimageValIso htr).inv
    (a + 1) a
  have h₄ := singularHomologyCross_naturality
    (TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv) (𝟙 F) R S a b n h
  rw [CategoryTheory.Functor.map_id, tensorHom_id] at h₄
  -- The composite of `t × F ⟶ t₀ × F ⟶ fst⁻¹(t₀) ⟶ t'`, where `t₀` is the preimage of `t` in
  -- `r`, is the map `(x, y) ↦ (x, y)`.
  have h₅ : (TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv ▷ F) ≫
      (prodPreimageFstIso (TopCat.of r) F (Subtype.val ⁻¹' t)).hom ≫
        TopPair.Hom.snd (prodSubspacePairIso htr' ht hr).hom = prodSubspaceMap F ht := by
    ext x
    have hP : ((prodPreimageFstIso (TopCat.of r) F (Subtype.val ⁻¹' t)).hom
        ((TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv ▷ F) x)).val =
          ((TopPair.Hom.snd (TopPair.ofSubsetPreimageValIso htr).inv x.1).val, x.2) :=
      ConcreteCategory.congr_hom (prodPreimageFstIso_hom_comp_map (TopCat.of r) F
        (Subtype.val ⁻¹' t)) _
    have hi := TopPair.ofSubsetPreimageValIso_inv_snd_apply (hst := htr) x.1
    refine Subtype.ext (((prodSubspacePairIso_hom_snd_apply htr' ht hr _).trans ?_).trans
      (prodSubspaceMap_apply ht x).symm)
    exact Prod.ext ((congrArg (fun z ↦ (fst (TopCat.of r) F z).val) hP).trans
      (congrArg Subtype.val hi)) (congrArg (snd (TopCat.of r) F) hP)
  -- The connecting maps are moved from the pair `(r', t')` to the product pair (`h₁`), across the
  -- relative cross product (`h₂`), and to the pair `(r, t)` (`h₃`); the cross product is then
  -- natural in the subspace (`h₄`). The composites mix the two descriptions of absolute homology,
  -- as the homology of a subobject of a pair and as singular homology, which agree only up to
  -- unfolding, so they are assembled as terms.
  unfold singularHomologyCrossRelOfInclusion
  simp only [Category.assoc]
  refine (congrArg (_ ≫ _ ≫ ·) h₁.symm).trans ?_
  refine (congrArg (_ ≫ ·) (((reassoc_of% h₂) _).trans (Category.assoc _ _ _))).trans ?_
  refine (comp_whiskerRight_assoc (C := ModuleCat.{w} k) _ _ _ _).symm.trans ?_
  refine (congrArg (fun f ↦ MonoidalCategory.whiskerRight (C := ModuleCat.{w} k) f _ ≫ _)
    h₃.symm).trans ?_
  refine (comp_whiskerRight_assoc (C := ModuleCat.{w} k) _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((reassoc_of% h₄) _))).trans ?_
  refine congrArg (_ ≫ _ ≫ ·) ?_
  exact (congrArg (_ ≫ ·) (((singularHomologyFunctor _ n).obj (R ⊗ S)).map_comp _ _).symm).trans
    ((((singularHomologyFunctor _ n).obj _).map_comp _ _).symm.trans (congrArg _ h₅))

/-- *The relative cross product for nested subspaces commutes with the connecting maps of triples.*
For nested subsets $`s \subseteq t \subseteq r` and the corresponding subsets
$`s' \subseteq t' \subseteq r'` of $`Y \times F`, the connecting map
$`H_{n+1}(r', t') \longrightarrow H_n(t', s')` of the triple sends $`a \times b` to
$`\partial a \times b`, where $`\partial` is the connecting map of the triple $`(r, t, s)`. -/
theorem whiskerRight_singularHomologyδ_comp_singularHomologyCrossRelOfInclusion (hst : s ⊆ t)
    (htr : t ⊆ r) (hst' : s' ⊆ t') (htr' : t' ⊆ r') (hs : ∀ x, x ∈ s' ↔ fst Y F x ∈ s)
    (ht : ∀ x, x ∈ t' ↔ fst Y F x ∈ t) (hr : ∀ x, x ∈ r' ↔ fst Y F x ∈ r) (a b n : ℕ)
    (h : a + b = n) :
    ((TauCeti.TopTriple.ofInclusions hst htr).singularHomologyδ R (a + 1) a ▷
        ((singularHomologyFunctor _ b).obj S).obj F) ≫
      singularHomologyCrossRelOfInclusion R S hst hst' hs ht a b n h =
    singularHomologyCrossRelOfInclusion R S htr htr' ht hr (a + 1) b (n + 1) (by omega) ≫
      (TauCeti.TopTriple.ofInclusions hst' htr').singularHomologyδ _ (n + 1) n := by
  rw [TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ _ (a + 1) a,
    TauCeti.TopTriple.singularHomologyδ_eq_comp_singularHomologyπ _ _ (n + 1) n]
  -- The homology of `t` is the source of `π` as the subspace of the inner pair and the target of
  -- `δ` as the subspace of the outer pair; these agree only up to unfolding, so
  -- `rw [comp_whiskerRight_assoc]` gives an ill-typed motive and the steps are composed as terms.
  refine (comp_whiskerRight_assoc (C := ModuleCat.{w} k) _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·)
    (whiskerRight_singularHomologyπ_comp_singularHomologyCrossRelOfInclusion R S hst hst' hs ht
      a b n h)).trans ?_
  refine Eq.symm (((reassoc_of% (singularHomologyCrossRelOfInclusion_comp_singularHomologyδ R S
    htr htr' ht hr a b n h)) _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))

end OfInclusion

end TopCat
