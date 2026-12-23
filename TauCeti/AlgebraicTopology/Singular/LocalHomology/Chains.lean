/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative singular chains supported along closed sets

For a subset $`S` of a space $`M`, the relative singular chain complex $`C(M, M \setminus S)`
({forward}`TauCeti.localChainComplex`) is the chain-level form of the local homology
$`H_k(M, M \setminus S)` ({name}`TauCeti.localHomology`). For $`S \subseteq T` the identity of $`M`
induces the restriction chain map $`C(M, M \setminus T) \longrightarrow C(M, M \setminus S)`
({forward}`TauCeti.localChainRestriction`), so $`S \mapsto C(M, M \setminus S)` is contravariant in
$`S`. In Pardon's construction of virtual fundamental classes, these complexes on the closed, or
compact, subsets of a space are the basic example of a homotopy K-sheaf: the partial virtual
complexes of an implicit atlas are relative chains of this form on its deformation spaces, and the
duality between the relative homology $`H_{n-\cdot}(M, M \setminus Z)` of a manifold and the
compactly supported Čech cohomology of the orientation sheaf on a closed set $`Z` is proved from
these properties. This file proves the three properties (Pardon, Lemma A.6.3), all at the level of
chain complexes and for an arbitrary space $`M`:

* *The empty set.* $`C(M, M \setminus \emptyset) = C(M, M)` is zero, in particular acyclic
  ({forward}`TauCeti.isZero_localChainComplex_empty`).
* *Mayer–Vietoris.* For closed sets $`S` and $`T`, the sequence
  $`C(M, M \setminus (S \cup T)) \longrightarrow C(M, M \setminus S) \oplus C(M, M \setminus T) \longrightarrow C(M, M \setminus (S \cap T))`,
  with first map $`(\operatorname{res}, -\operatorname{res})` and second map
  $`\operatorname{res} + \operatorname{res}`, has monomorphic first map
  ({forward}`TauCeti.mono_localChainMayerVietorisToBiprod`, for any $`S` and $`T`), and the second
  map induces a quasi-isomorphism from the cokernel of the first
  ({forward}`TauCeti.quasiIso_cokernelDesc_localChainMayerVietorisFromBiprod`). So the total complex
  of this three-term complex is acyclic. This is the relative Mayer–Vietoris sequence of the open
  sets $`M \setminus S` and $`M \setminus T` on chains
  ({name}`TopCat.quasiIso_cokernelDesc_relativeMayerVietorisChainFromBiprod`).
* *Continuity.* For a directed decreasing family of closed sets $`K i`, the complex
  $`C(M, M \setminus \bigcap i, K i)` is the colimit of the complexes $`C(M, M \setminus K i)` along
  the restriction maps
  ({forward}`TauCeti.isColimitMapCoconeSingularChainComplexComplPairCoconeIInter`): a singular
  simplex of $`M \setminus \bigcap i, K i` has compact image, which misses some $`K i`. This is an
  isomorphism of chain complexes, stronger than the quasi-isomorphism Pardon's axiom asks for. More
  generally the same holds for sets $`K j \supseteq S` over any filtered category, getting smaller
  along its morphisms, such that every compact set disjoint from $`S` misses some $`K j`
  ({forward}`TauCeti.isColimitMapCoconeSingularChainComplexComplPairCocone`); in a Hausdorff space
  the neighbourhoods of $`S` form such a family.

## Main definitions

* {forward}`TauCeti.localChainComplex` applied to $`R` and $`S`: the relative singular chains
  $`C(M, M \setminus S)`.
* {forward}`TauCeti.localChainRestriction` applied to $`R` and $`h`: the restriction
  $`C(M, M \setminus T) \longrightarrow C(M, M \setminus S)` for $`S \subseteq T`.
* {forward}`TauCeti.localChainMayerVietorisToBiprod` applied to $`R`, $`S` and $`T`,
  {forward}`TauCeti.localChainMayerVietorisFromBiprod` applied to $`R`, $`S` and $`T`: the maps
  $`C(M, M \setminus (S \cup T)) \longrightarrow C(M, M \setminus S) \oplus C(M, M \setminus T) \longrightarrow C(M, M \setminus (S \cap T))`.
* {forward}`TauCeti.complPairDiagram` applied to a hypothesis $`hK`,
  {forward}`TauCeti.complPairCocone` applied to hypotheses $`hK` and $`hSK`: the pairs
  $`(M, M \setminus K j)` of sets $`K j` over a category, getting smaller along its morphisms, and
  their cocone over the pair $`(M, M \setminus S)` for $`S \subseteq K j`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Definition A.2.5 (homotopy K-sheaves) and
  Lemma A.6.3 (relative singular chains).
* A. Hatcher, _Algebraic Topology_, Section 2.2, the relative Mayer–Vietoris sequence.
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M]

/-! ### The chain complexes and their restriction maps -/

/-- The relative singular chain complex $`C(M, M \setminus S)` of {lean}`M` modulo the complement of
{lean}`S`, whose homology is the local homology $`H_k(M, M \setminus S)`
({name}`TauCeti.localHomology`). -/
abbrev localChainComplex (S : Set M) : ChainComplex A ℕ :=
  (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularChainComplex R

/-- For $`S \subseteq T`, the chain map $`C(M, M \setminus T) \longrightarrow C(M, M \setminus S)`
on relative singular chains induced by the identity of {lean}`M`. -/
def localChainRestriction {S T : Set M} (h : S ⊆ T) :
    localChainComplex R T ⟶ localChainComplex R S :=
  TopPair.singularChainComplexMap
    (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 h)) R

lemma localChainRestriction_def {S T : Set M} (h : S ⊆ T) :
    localChainRestriction R h = TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (compl_subset_compl.2 h)) R :=
  (rfl)

@[simp]
lemma localChainRestriction_refl (S : Set M) :
    localChainRestriction R (subset_refl S) = 𝟙 _ :=
  (congrArg (TopPair.singularChainComplexMap · R) (TopPair.ofSubsetMap_id _)).trans
    (TopPair.singularChainComplexMap_id _ R)

@[reassoc (attr := simp)]
lemma localChainRestriction_comp {S T W : Set M} (h₁ : S ⊆ T) (h₂ : T ⊆ W) :
    localChainRestriction R h₂ ≫ localChainRestriction R h₁ =
      localChainRestriction R (h₁.trans h₂) := by
  rw [localChainRestriction, localChainRestriction, localChainRestriction,
    ← TopPair.singularChainComplexMap_comp]
  exact congrArg (TopPair.singularChainComplexMap · R)
    (TopPair.ofSubsetMap_comp (𝟙 (TopCat.of M)) (𝟙 (TopCat.of M)) _ _ _).symm

/-- On homology, the restriction of relative singular chains is the restriction of local
homology. -/
@[simp]
lemma homologyMap_localChainRestriction {S T : Set M} (h : S ⊆ T) (k : ℕ) :
    HomologicalComplex.homologyMap (localChainRestriction R h) k =
      localHomologyRestriction R h k := by
  rw [localHomologyRestriction_def, localChainRestriction_def]

/-! ### The empty set -/

/-- *The relative chains along the empty set vanish*: $`C(M, M \setminus \emptyset) = C(M, M) = 0`.
-/
theorem isZero_localChainComplex_empty : IsZero (localChainComplex R (∅ : Set M)) :=
  TopPair.isZero_singularChainComplex_of_surjective_map _ R <|
    Set.range_eq_univ.1 (TopPair.range_ofSubset_map.trans compl_empty)

/-! ### Mayer–Vietoris -/

section MayerVietoris

variable (S T : Set M)

/-- The first map
$`C(M, M \setminus (S \cup T)) \longrightarrow C(M, M \setminus S) \oplus C(M, M \setminus T)` of
the Mayer–Vietoris sequence of relative singular chains, with components the restriction and minus
the restriction. -/
abbrev localChainMayerVietorisToBiprod :
    localChainComplex R (S ∪ T) ⟶ localChainComplex R S ⊞ localChainComplex R T :=
  biprod.lift (localChainRestriction R subset_union_left)
    (-localChainRestriction R subset_union_right)

/-- The second map
$`C(M, M \setminus S) \oplus C(M, M \setminus T) \longrightarrow C(M, M \setminus (S \cap T))` of
the Mayer–Vietoris sequence of relative singular chains, the sum of the restrictions. -/
abbrev localChainMayerVietorisFromBiprod :
    localChainComplex R S ⊞ localChainComplex R T ⟶ localChainComplex R (S ∩ T) :=
  biprod.desc (localChainRestriction R inter_subset_left)
    (localChainRestriction R inter_subset_right)

/-- The two maps
$`C(M, M \setminus (S \cup T)) \longrightarrow C(M, M \setminus S) \oplus C(M, M \setminus T) \longrightarrow C(M, M \setminus (S \cap T))`
of the Mayer–Vietoris sequence of relative singular chains compose to zero. -/
@[reassoc]
lemma localChainMayerVietorisToBiprod_fromBiprod :
    localChainMayerVietorisToBiprod R S T ≫ localChainMayerVietorisFromBiprod R S T = 0 :=
  TopCat.relativeMayerVietorisChainToBiprod_fromBiprod R (X := TopCat.of M)
    (U := Sᶜ) (V := Tᶜ) (compl_subset_compl.2 subset_union_left)
    (compl_subset_compl.2 subset_union_right) (compl_subset_compl.2 inter_subset_left)
    (compl_subset_compl.2 inter_subset_right)

/-- The first map
$`C(M, M \setminus (S \cup T)) \longrightarrow C(M, M \setminus S) \oplus C(M, M \setminus T)` of
the Mayer–Vietoris sequence of relative singular chains, with components the restriction and minus
the restriction, is a monomorphism, for any sets {lean}`S` and {lean}`T`. -/
theorem mono_localChainMayerVietorisToBiprod : Mono (localChainMayerVietorisToBiprod R S T) :=
  TopCat.mono_relativeMayerVietorisChainToBiprod R (X := TopCat.of M) (U := Sᶜ) (V := Tᶜ)
    (compl_subset_compl.2 subset_union_left) (compl_subset_compl.2 subset_union_right)
    (compl_union S T).ge

variable {S T} in
/-- *Mayer–Vietoris for relative singular chains along closed sets.* For closed sets {lean}`S` and
{lean}`T`, the second map
$`C(M, M \setminus S) \oplus C(M, M \setminus T) \longrightarrow C(M, M \setminus (S \cap T))`, the
sum of the restrictions, induces a quasi-isomorphism from the cokernel of the first map
$`C(M, M \setminus (S \cup T)) \longrightarrow C(M, M \setminus S) \oplus C(M, M \setminus T)`,
which is a monomorphism ({name}`TauCeti.mono_localChainMayerVietorisToBiprod`). So the total complex
of the three-term complex
$`C(M, M \setminus (S \cup T)) \longrightarrow C(M, M \setminus S) \oplus C(M, M \setminus T) \longrightarrow C(M, M \setminus (S \cap T))`
is acyclic. -/
theorem quasiIso_cokernelDesc_localChainMayerVietorisFromBiprod (hS : IsClosed S)
    (hT : IsClosed T) :
    QuasiIso (cokernel.desc _ _ (localChainMayerVietorisToBiprod_fromBiprod R S T)) :=
  TopCat.quasiIso_cokernelDesc_relativeMayerVietorisChainFromBiprod R (X := TopCat.of M)
    hS.isOpen_compl hT.isOpen_compl (compl_subset_compl.2 subset_union_left)
    (compl_subset_compl.2 subset_union_right) (compl_subset_compl.2 inter_subset_left)
    (compl_subset_compl.2 inter_subset_right) (compl_union S T).ge (compl_inter S T).le

end MayerVietoris

/-! ### Continuity along decreasing families -/

section Family

variable {J : Type*} [Category J] {S : Set M} {K : J → Set M} (hK : ∀ ⦃i j⦄, (i ⟶ j) → K j ⊆ K i)
  (hSK : ∀ j, S ⊆ K j)

-- The bodies of the diagram and its cocone are exposed so that their values and maps are
-- definitionally the pairs `(M, M ∖ K j)` and the maps induced by the identity of `M`: modules
-- identifying their singular homology with local homology groups, such as
-- `LocalHomology/KSheaf.lean`, compare them componentwise by `Iso.refl`.
/-- The pairs $`(M, M \setminus K j)` over a category {lean}`J` of sets $`K j`, getting smaller
along its morphisms, with the maps induced by the identity of {lean}`M`. -/
@[expose, simps]
def complPairDiagram : J ⥤ TopPair.{w} where
  obj j := TopPair.ofSubset ((K j)ᶜ : Set (TopCat.of M))
  map f := TopPair.ofSubsetMap (𝟙 _) (compl_subset_compl.2 (hK f))
  map_id _ := TopPair.ofSubsetMap_id _
  map_comp _ _ := TopPair.ofSubsetMap_comp (𝟙 _) (𝟙 _) _ _ _

/-- The cocone of the pairs $`(M, M \setminus K j)` over the pair $`(M, M \setminus S)`, for sets
$`K j \supseteq S`, with the maps induced by the identity of {lean}`M`. -/
@[expose, simps]
def complPairCocone : Cocone (complPairDiagram hK) where
  pt := TopPair.ofSubset (Sᶜ : Set (TopCat.of M))
  ι := { app j := TopPair.ofSubsetMap (𝟙 _) (compl_subset_compl.2 (hSK j))
         naturality _ _ _ :=
           (TopPair.ofSubsetMap_comp (𝟙 _) (𝟙 _) _ _ _).symm.trans (Category.comp_id _).symm }

variable [IsFiltered J] [HasColimitsOfShape J (Type w)]
  (hcpt : ∀ T : Set M, IsCompact T → Disjoint T S → ∃ j, Disjoint T (K j))
include hcpt

/-- *Relative singular chains along a set are the colimit along larger sets.* Let $`K j \supseteq S`
be sets over a filtered category {lean}`J`, getting smaller along its morphisms, such that every
compact set disjoint from {lean}`S` misses some $`K j`. Then the relative singular chain complex
$`C(M, M \setminus S)` is the colimit of the complexes $`C(M, M \setminus K j)`: on the ambient
spaces the maps are identities, and a compact subset of $`M \setminus S` lies in some
$`M \setminus K j`. -/
def isColimitMapCoconeSingularChainComplexComplPairCocone :
    IsColimit (((TopPair.singularChainComplexFunctor A).obj R).mapCocone
      (complPairCocone hK hSK)) := by
  have hfst (j : J) : TopPair.Hom.fst ((complPairCocone hK hSK).ι.app j) = 𝟙 (TopCat.of M) :=
    TopPair.ofSubsetMap_fst _ _
  refine TopPair.isColimitMapCoconeSingularChainComplex R _ (fun j ↦ ?_) (fun T _ ↦ ?_)
    fun T hT ↦ ?_
  · rw [hfst]
    exact Topology.IsEmbedding.id
  · refine ⟨IsFiltered.nonempty.some, fun x _ ↦ ⟨x, ?_⟩⟩
    rw [hfst]
    rfl
  · obtain ⟨j, hj⟩ := hcpt _ (hT.image continuous_subtypeVal)
      (disjoint_left.2 fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property)
    exact ⟨j, fun x hx ↦ ⟨⟨x.val, disjoint_left.1 hj ⟨x, hx, rfl⟩⟩,
      Subtype.ext (TopPair.ofSubsetMap_snd_apply _ _ _)⟩⟩

end Family

variable {ι : Type w} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] {K : ι → Set M}
  (hK : Antitone K) (hKc : ∀ i, IsClosed (K i))

/-- *Relative singular chains along an intersection of closed sets.* For a directed decreasing
family of closed sets $`K i`, the relative singular chain complex
$`C(M, M \setminus \bigcap i, K i)` is the colimit of the complexes $`C(M, M \setminus K i)`: a
compact set disjoint from {lean}`⋂ i, K i` is disjoint from some $`K i`. -/
def isColimitMapCoconeSingularChainComplexComplPairCoconeIInter :
    IsColimit (((TopPair.singularChainComplexFunctor A).obj R).mapCocone
      (complPairCocone (fun _ _ f ↦ hK f.le) (iInter_subset K))) :=
  isColimitMapCoconeSingularChainComplexComplPairCocone R (fun _ _ f ↦ hK f.le) (iInter_subset K)
    fun _ hT hTK ↦ hT.elim_directed_family_closed K hKc hTK
      (directed_of_isDirected_le fun _ _ h ↦ hK h)

end TauCeti
