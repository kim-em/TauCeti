/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence
public import TauCeti.AlgebraicTopology.Singular.Twisted.Excision
public import TauCeti.AlgebraicTopology.Singular.Twisted.Triple
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairs with trivial relative homology with local coefficients

This file collects criteria, read off the long exact sequences of pairs and triples, for the
relative singular homology $`H_n(X, A; L)` with coefficients in a local system $`L` to vanish or to
agree with the relative homology of another pair.

Let $`U` and $`V` be open subsets of $`X` such that $`X` is acyclic modulo $`U` and modulo $`V`:
$`H_n(X, U; L) = H_n(X, V; L) = 0` for all $`n`. Then
$`H_{n+1}(X, U \cup V; L) \cong H_n(X, U \cap V; L)`
({forward}`TopPair.twistedHomologyOfSubsetUnionIso`) and $`H_0(X, U \cup V; L) = 0`
({forward}`TopPair.isZero_twistedHomology_ofSubset_union_zero`). This is what the relative
Mayer–Vietoris sequence gives for constant coefficients. Here it is obtained from the long exact
sequences of the triples $`(X, U \cup V, U)` and $`(X, V, U \cap V)` and excision of the pair
$`(V, U \cap V) \longrightarrow (U \cup V, U)`
({forward}`TopPair.isIso_twistedHomologyMap_unionExcisionMap`):
$`H_{n+1}(X, U \cup V) \cong H_n(U \cup V, U) \cong H_n(V, U \cap V) \cong H_n(X, U \cap V)`.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.1 (the long exact sequences of a pair and of a
  triple, and excision) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits

universe u v w

namespace TopPair

open TauCeti

variable {R : Type u} [Ring R] {X : TopCat.{v}}
  (L : LocalCoefficientSystem.{u, v, max v w} R X)

/-- The total pair $`(X, B)` of the triple $`(X, A, B)` of nested subsets $`B \subseteq A` of
{lean}`X` has the twisted homology of the pair {lean}`TopPair.ofSubset B`. -/
def twistedHomologyTotalPairOfSubsetIso {A B : Set X} (h : B ⊆ A) (n : ℕ) :
    (TopTriple.totalPair.obj (TopTriple.ofSubset h)).twistedHomology L n ≅
      (ofSubset B).twistedHomology L n :=
  -- The pairs are named explicitly: inferring them from the twisted homology map runs out of
  -- time.
  have hiso := LocalCoefficientSystem.isIso_relativeTwistedHomologyMap_of_homotopyInverse
    (P := TopTriple.totalPair.obj (TopTriple.ofSubset h)) (Q := ofSubset B) L
    (TopTriple.ofSubsetTotalPairIso h).inv (TopTriple.ofSubsetTotalPairIso h).hom
    (by rw [Iso.inv_hom_id]; exact ⟨Homotopy.refl _⟩)
    (by rw [Iso.hom_inv_id]; exact ⟨Homotopy.refl _⟩) n
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((TopTriple.totalPair.obj (TopTriple.ofSubset h)).twistedChainComplexCoefficientIso
      ((LocalCoefficientSystem.pullbackIdIso X).app L).symm) ≪≫
  @asIso _ _ _ _ (twistedHomologyMap (P := TopTriple.totalPair.obj (TopTriple.ofSubset h))
    (Q := ofSubset B) (TopTriple.ofSubsetTotalPairIso h).inv L n) hiso

section Union

variable {U V : Set X}

/-- The inclusion of pairs $`(V, U \cap V) \longrightarrow (U \cup V, U)`, from the inner pair of
the triple $`(X, V, U \cap V)` to the inner pair of the triple $`(X, U \cup V, U)`. -/
def unionExcisionMap :
    TopTriple.innerPair.obj (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)) ⟶
      TopTriple.innerPair.obj (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)) :=
  ofHom (TopCat.ofHom (ContinuousMap.inclusion Set.subset_union_right))
    (TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)) rfl

/-- The total-space component of {name}`TopPair.unionExcisionMap` is the inclusion
$`V \subseteq U \cup V`. -/
@[simp]
lemma unionExcisionMap_fst :
    Hom.fst (unionExcisionMap (U := U) (V := V)) =
      TopCat.ofHom (ContinuousMap.inclusion Set.subset_union_right) :=
  (rfl)

/-- The subspace component of {name}`TopPair.unionExcisionMap` is the inclusion
$`U \cap V \subseteq U`. -/
@[simp]
lemma unionExcisionMap_snd :
    Hom.snd (unionExcisionMap (U := U) (V := V)) =
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left) :=
  (rfl)

/-- *Excision of $`U \setminus V`.* For open sets {lean}`U` and {lean}`V`, the inclusion of pairs
$`(V, U \cap V) \longrightarrow (U \cup V, U)` induces isomorphisms on twisted homology. -/
theorem isIso_twistedHomologyMap_unionExcisionMap (hU : IsOpen U) (hV : IsOpen V)
    (L : LocalCoefficientSystem.{u, v, max v w} R
      (TopTriple.innerPair.obj (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V))).fst)
    (n : ℕ) :
    IsIso (twistedHomologyMap (P := TopTriple.innerPair.obj
      (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)))
      (Q := TopTriple.innerPair.obj (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)))
      unionExcisionMap L n) := by
  -- `U ∪ V` is covered by its open subsets `U`, the subspace of the target pair, and `V`, the
  -- image of the source pair.
  refine isIso_twistedHomologyMap_of_open_cover (P := TopTriple.innerPair.obj
      (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)))
      (P' := TopTriple.innerPair.obj (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)))
      unionExcisionMap L (Topology.IsEmbedding.inclusion Set.subset_union_right) ?_
      (fun b : Bool ↦ bif b then {x | x.val ∈ U} else {x | x.val ∈ V}) ?_ ?_ ?_ n
  · rintro x ⟨y, hy⟩
    exact ⟨⟨x.val, (congrArg Subtype.val hy).symm ▸ y.property, x.property⟩, rfl⟩
  · rintro (_ | _)
    exacts [hV.preimage continuous_subtypeVal, hU.preimage continuous_subtypeVal]
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
    rcases x.property with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · rintro (_ | _)
    exacts [Or.inr fun x hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, Or.inl fun x hx ↦ ⟨⟨x.val, hx⟩, rfl⟩]

/-- The two restrictions of {lean}`L` to the pair $`(V, U \cap V)`: along $`V \longrightarrow X`,
and along $`V \longrightarrow U \cup V \longrightarrow X`. -/
private def unionExcisionCoefficientIso :
    (LocalCoefficientSystem.pullback (Hom.fst (TopTriple.innerToTotal.app
      (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)))).hom).obj L ≅
    (LocalCoefficientSystem.pullback (Hom.fst (unionExcisionMap (U := U) (V := V))).hom).obj
      ((TopTriple.outerPair.obj
        (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V))).subspaceSystem L) :=
  (LocalCoefficientSystem.pullbackCompIso (Hom.fst (unionExcisionMap (U := U) (V := V))).hom
    (ofSubset (U ∪ V)).map.hom).app L

variable {L} (hU₀ : ∀ n, IsZero ((ofSubset U).twistedHomology L n))
include hU₀

/-- If {lean}`X` is acyclic modulo {lean}`U`, the connecting map
$`H_{n+1}(X, U \cup V) \longrightarrow H_n(U \cup V, U)` of the triple $`(X, U \cup V, U)` is an
isomorphism. -/
private theorem isIso_twistedHomologyδ_ofSubset_union (n : ℕ) :
    IsIso ((TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)).twistedHomologyδ L
      (n + 1) n) :=
  TopTriple.isIso_twistedHomologyδ_of_isZero
    (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)) L (n + 1) n
    ((hU₀ (n + 1)).of_iso (twistedHomologyTotalPairOfSubsetIso L Set.subset_union_left (n + 1)))
    ((hU₀ n).of_iso (twistedHomologyTotalPairOfSubsetIso L Set.subset_union_left n))

/-- *Degree zero.* If {lean}`X` is acyclic modulo {lean}`U`, then $`H_0(X, U \cup V; L) = 0`. -/
theorem isZero_twistedHomology_ofSubset_union_zero :
    IsZero ((ofSubset (U ∪ V)).twistedHomology L 0) := by
  let T := TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)
  have h₀ : IsZero ((TopTriple.totalPair.obj T).twistedHomology L 0) :=
    (hU₀ 0).of_iso (twistedHomologyTotalPairOfSubsetIso L Set.subset_union_left 0)
  -- The instance argument is passed explicitly: searching for it runs out of time.
  exact @IsZero.of_epi _ _ _ _ _ (T.twistedHomologyTotalToOuter L 0)
    (TopTriple.epi_twistedHomologyTotalToOuter_zero T L) h₀

variable (hU : IsOpen U) (hV : IsOpen V) (hV₀ : ∀ n, IsZero ((ofSubset V).twistedHomology L n))
include hU hV hV₀

/-- *The relative homology modulo a union of two acyclic open sets.* If {lean}`U` and {lean}`V` are
open and {lean}`X` is acyclic modulo each of them, with coefficients in {lean}`L`, then
$`H_{n+1}(X, U \cup V; L) \cong H_n(X, U \cap V; L)`. The isomorphism is the connecting map of the
triple $`(X, U \cup V, U)`, followed by the inverse of the excision
$`(V, U \cap V) \longrightarrow (U \cup V, U)` and the inclusion
$`(V, U \cap V) \longrightarrow (X, U \cap V)`. -/
def twistedHomologyOfSubsetUnionIso (n : ℕ) :
    (ofSubset (U ∪ V)).twistedHomology L (n + 1) ≅ (ofSubset (U ∩ V)).twistedHomology L n :=
  have h₁ := isIso_twistedHomologyδ_ofSubset_union (V := V) hU₀ n
  have h₂ := isIso_twistedHomologyMap_unionExcisionMap hU hV
    ((TopTriple.outerPair.obj
      (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V))).subspaceSystem L) n
  have h₃ := TopTriple.isIso_twistedHomologyMap_innerToTotal_of_isZero
    (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)) L n (hV₀ n) (hV₀ (n + 1))
  -- The maps are named explicitly, with their instances: inferring them runs out of time.
  @asIso _ _ _ _ ((TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)).twistedHomologyδ L
    (n + 1) n rfl) h₁ ≪≫
  (@asIso _ _ _ _ (twistedHomologyMap (P := TopTriple.innerPair.obj
      (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)))
      (Q := TopTriple.innerPair.obj (TopTriple.ofSubset (Set.subset_union_left : U ⊆ U ∪ V)))
      unionExcisionMap _ n) h₂).symm ≪≫
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((TopTriple.innerPair.obj (TopTriple.ofSubset
      (Set.inter_subset_right : U ∩ V ⊆ V))).twistedChainComplexCoefficientIso
        (unionExcisionCoefficientIso L).symm) ≪≫
  @asIso _ _ _ _ (twistedHomologyMap (P := TopTriple.innerPair.obj
      (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)))
      (Q := TopTriple.totalPair.obj (TopTriple.ofSubset (Set.inter_subset_right : U ∩ V ⊆ V)))
      (TopTriple.innerToTotal.app _) L n) h₃ ≪≫
  twistedHomologyTotalPairOfSubsetIso L Set.inter_subset_right n

end Union

end TopPair
