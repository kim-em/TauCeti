/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.AlgebraicTopology.Singular.Excision
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative homology of a union of disjoint closed sets

Let $`L` be a subset of a topological space and let $`D(j)`, for $`j` in a finite type, be pairwise
disjoint closed subsets. Write $`Z = L \cup \bigcup j, D j`. Then, in every degree and with
coefficients in any abelian category with coproducts, the relative singular homology $`H_n(Z, L)` is
the coproduct of the groups $`H_n(L \cup D j, L)`, with the maps induced by the inclusions as the
coproduct inclusions ({forward}`TopPair.isColimitCofanSingularHomologyOfDisjointClosed`). The sets
$`D(j)` may meet $`L`, and they need not be attached along any particular subspace: only their
closedness and disjointness enter. This is how the relative homology across a critical level of a
function splits over the critical sets on that level, when these are compact and disjoint.

The proof compares $`H_n(Z, L)` with the groups $`H_n(Z, T_j)`, where
$`T_j = L \cup (Z \setminus D j)`. Excision of the closed sets $`D(k)`, $`k \ne j`, identifies
$`H_n(L \cup D j, L)` with $`H_n(Z, T_j)`, and the inclusion of $`L \cup D k` into $`Z` carries
$`L \cup D k` into $`T_j` for $`k \ne j`, so it induces zero into $`H_n(Z, T_j)`. Finally $`L` is
the intersection of the $`T_j`, and any two of the $`T_j` have interiors covering $`Z`; so a
morphism into $`H_n(Z, L)` is determined by its images in the $`H_n(Z, T_j)`
({name}`TopPair.singularHomology_iInter_hom_ext`). Together these make the maps
$`H_n(L \cup D j, L) \longrightarrow H_n(Z, L)` and the projections through the excision
isomorphisms a biproduct.

## Main results

* {forward}`TopPair.isColimitCofanSingularHomologyOfDisjointClosed`:
  $`H_n(L \cup \bigcup j, D j, L)` is the coproduct of the $`H_n(L \cup D j, L)` for finitely many
  pairwise disjoint closed sets $`D(j)`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 2.1, Theorem 2.20
  (excision).
-/

public section

noncomputable section

open CategoryTheory Function Limits Set Topology

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

section DisjointClosed

variable {Y : TopCat.{w}} {ι : Type*} {L : Set Y} {D : ι → Set Y}

/-- The inclusion of pairs {lean}`(L ∪ D j, L) ⟶ (L ∪ ⋃ k, D k, L)`. -/
private abbrev unionMap (j : ι) :
    ofInclusion (subset_union_left : L ⊆ L ∪ D j) ⟶
      ofInclusion (subset_union_left : L ⊆ L ∪ ⋃ k, D k) :=
  ofInclusionMap _ _ (ContinuousMap.inclusion (union_subset_union_right L (subset_iUnion D j)))
    fun _ hx ↦ hx

/-- The subset $`T_j = L \cup (Z \setminus D j)` of $`Z = L \cup \bigcup k, D k`. -/
private abbrev complPiece (L : Set Y) (D : ι → Set Y) (j : ι) : Set Y :=
  L ∪ ((L ∪ ⋃ k, D k) \ D j)

private lemma complPiece_subset (L : Set Y) (D : ι → Set Y) (j : ι) :
    complPiece L D j ⊆ L ∪ ⋃ k, D k :=
  union_subset subset_union_left sdiff_subset

private lemma mem_complPiece_of_mem {x : Y} (j : ι) (hx : x ∈ L) : x ∈ complPiece L D j :=
  Or.inl hx

/-- The map of pairs $`(Z, L) \longrightarrow (Z, T_j)` given by the identity of
$`Z = L \cup \bigcup k, D k`. -/
private abbrev toCompl (j : ι) :
    ofInclusion (subset_union_left : L ⊆ L ∪ ⋃ k, D k) ⟶ ofInclusion (complPiece_subset L D j) :=
  ofInclusionMap _ _ (ContinuousMap.id _) fun _ hx ↦ mem_complPiece_of_mem j hx

/-- The inclusion of pairs $`(L \cup D j, L) \longrightarrow (Z, T_j)`. -/
private abbrev unionToCompl (j k : ι) :
    ofInclusion (subset_union_left : L ⊆ L ∪ D k) ⟶ ofInclusion (complPiece_subset L D j) :=
  ofInclusionMap _ _ (ContinuousMap.inclusion (union_subset_union_right L (subset_iUnion D k)))
    fun _ hx ↦ mem_complPiece_of_mem j hx

private lemma unionMap_comp_toCompl (j k : ι) :
    unionMap (L := L) (D := D) k ≫ toCompl j = unionToCompl j k :=
  (ofInclusionMap_comp ..).symm

variable (hD : ∀ j, IsClosed (D j)) (hd : Pairwise (Disjoint on D))

include hD in
/-- The interior of $`T_j` in $`Z` contains the complement of {lean}`D j`. -/
private lemma preimage_compl_subset_interior_complPiece (j : ι) :
    Subtype.val ⁻¹' (D j)ᶜ ⊆
      interior (Subtype.val ⁻¹' complPiece L D j : Set (L ∪ ⋃ k, D k : Set Y)) :=
  interior_maximal (fun x hx ↦ Or.inr ⟨x.property, hx⟩)
    ((hD j).isOpen_compl.preimage continuous_subtypeVal)

include hD hd in
/-- *Excision of the other closed sets.* The inclusion $`(L \cup D j, L) \longrightarrow (Z, T_j)`
induces isomorphisms on relative singular homology. -/
private lemma isIso_singularHomologyMap_unionToCompl [Finite ι] (j : ι) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (unionToCompl (L := L) (D := D) j j) R n) := by
  -- In `Z`, this is the excision map for `A = L ∪ D j` and `B = Tⱼ`, since `A ∩ B = L`.
  let A : Set (TopCat.of (L ∪ ⋃ k, D k : Set Y)) := Subtype.val ⁻¹' (L ∪ D j)
  let B : Set (TopCat.of (L ∪ ⋃ k, D k : Set Y)) := Subtype.val ⁻¹' complPiece L D j
  -- The interior of `A` contains the open complement of `⋃ k ≠ j, D k`, and the interior of `B`
  -- contains the complement of `D j`.
  have hcover : interior A ∪ interior B = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    by_cases hzj : (z : Y) ∈ D j
    · refine Or.inl (interior_maximal (fun x hx ↦ ?_) (((toFinite {k | k ≠ j}).isClosed_biUnion
        fun k _ ↦ hD k).isOpen_compl.preimage continuous_subtypeVal) ?_)
      · obtain hxL | hxD := x.property
        · exact Or.inl hxL
        · obtain ⟨k, hxk⟩ := mem_iUnion.1 hxD
          by_cases hkj : k = j
          · exact Or.inr (hkj ▸ hxk)
          · exact absurd (mem_biUnion hkj hxk) hx
      · simp only [mem_preimage, mem_compl_iff, mem_iUnion₂, not_exists]
        exact fun k hk hzk ↦ (hd hk).ne_of_mem hzk hzj rfl
    · exact Or.inr (preimage_compl_subset_interior_complPiece hD j hzj)
  -- The pair `(L ∪ D j, L)` is the pair `(A, A ∩ B)`.
  let φ₁ : C((L ∪ D j : Set Y), A) :=
    ⟨fun x ↦ ⟨⟨x.val, union_subset_union_right L (subset_iUnion D j) x.property⟩, x.property⟩,
        by fun_prop⟩
  let φ₂ : C(L, (Subtype.val ⁻¹' B : Set A)) :=
    ⟨fun x ↦ ⟨⟨⟨x.val, Or.inl x.property⟩, Or.inl x.property⟩, Or.inl x.property⟩, by fun_prop⟩
  let φ : ofInclusion (subset_union_left : L ⊆ L ∪ D j) ⟶ interPair A B :=
    ofHom (TopCat.ofHom φ₁) (TopCat.ofHom φ₂)
  have : IsIso (Hom.fst φ) :=
    ⟨TopCat.ofHom ⟨fun x ↦ ⟨x.val.val, x.property⟩, by fun_prop⟩, by ext; rfl, by ext; rfl⟩
  -- A point of `L ∪ D j` lying in `Tⱼ` lies in `L`.
  have : IsIso φ := isIso_of_isIso_fst_of_surjective_snd φ fun ⟨⟨⟨x, _⟩, hxA⟩, hxB⟩ ↦
    ⟨⟨x, hxA.elim id fun hxj ↦ hxB.resolve_right fun h ↦ h.2 hxj⟩, rfl⟩
  have := isIso_singularHomologyMap_excisionMap R A B hcover n
  have hfac : φ ≫ excisionMap A B ≫ (ofSubsetPreimageValIso (complPiece_subset L D j)).hom =
      unionToCompl j j := by
    refine hom_ext_of_fst _ ?_
    rw [Hom.fst_comp, Hom.fst_comp, ofSubsetPreimageValIso_hom_fst, ofInclusionMap_fst]
    ext x
    exact excisionMap_fst_apply A B (φ₁ x)
  rw [← hfac, singularHomologyMap_comp, singularHomologyMap_comp]
  infer_instance

include hd in
/-- The inclusion $`(L \cup D k, L) \longrightarrow (Z, T_j)` induces zero for $`k \ne j`, since it
sends all of {lean}`L ∪ D k` into $`T_j`. -/
private lemma singularHomologyMap_unionToCompl_eq_zero {j k : ι} (hjk : k ≠ j) (n : ℕ) :
    TopPair.singularHomologyMap (unionToCompl (L := L) (D := D) j k) R n = 0 := by
  have hsub : L ∪ D k ⊆ complPiece L D j := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ⟨Or.inr (mem_iUnion_of_mem k hx), fun hxj ↦ (hd hjk).ne_of_mem hx hxj rfl⟩
  refine singularHomologyMap_eq_zero_of_fac _ R (TopCat.ofHom (ContinuousMap.inclusion hsub)) ?_ n
  rw [ofInclusionMap_fst]
  ext; rfl

include hD hd in
/-- The projection $`H_n(Z, L) \longrightarrow H_n(Z, T_j) \cong H_n(L \cup D j, L)`. -/
private noncomputable def proj [Finite ι] (j : ι) (n : ℕ) :
    (ofInclusion (subset_union_left : L ⊆ L ∪ ⋃ k, D k)).singularHomology R n ⟶
      (ofInclusion (subset_union_left : L ⊆ L ∪ D j)).singularHomology R n :=
  haveI := isIso_singularHomologyMap_unionToCompl (L := L) R hD hd j n
  TopPair.singularHomologyMap (toCompl (L := L) (D := D) j) R n ≫
    inv (TopPair.singularHomologyMap (unionToCompl (L := L) (D := D) j j) R n)

open scoped Classical in
/-- The inclusions and projections satisfy the relations of a biproduct. -/
private lemma singularHomologyMap_unionMap_comp_proj [Finite ι] (j k : ι) (n : ℕ) :
    TopPair.singularHomologyMap (unionMap (L := L) (D := D) k) R n ≫ proj R hD hd j n =
      if h : k = j then eqToHom (congrArg (fun j ↦
        (ofInclusion (subset_union_left : L ⊆ L ∪ D j)).singularHomology R n) h) else 0 := by
  have := isIso_singularHomologyMap_unionToCompl (L := L) R hD hd j n
  rw [proj, ← Category.assoc, ← singularHomologyMap_comp, unionMap_comp_toCompl]
  split_ifs with hkj
  · subst hkj
    rw [IsIso.hom_inv_id, eqToHom_refl]
  · rw [singularHomologyMap_unionToCompl_eq_zero R hd hkj, zero_comp]

/-- The sum of the composites of the projections with the inclusions is the identity of
$`H_n(Z, L)`. -/
private lemma sum_proj_comp_singularHomologyMap_unionMap [Fintype ι] (n : ℕ) :
    ∑ j, proj R hD hd j n ≫ TopPair.singularHomologyMap (unionMap (L := L) (D := D) j) R n =
      𝟙 _ := by
  classical
  -- Both sides are detected on the pairs `(Z, Tⱼ)`, read in the ambient space `Z`.
  let e := ofSubsetPreimageValIso (subset_union_left : L ⊆ L ∪ ⋃ j, D j)
  rw [← cancel_mono (TopPair.singularHomologyMap e.inv R n)]
  refine singularHomology_iInter_hom_ext R
    (U := fun j ↦ Subtype.val ⁻¹' complPiece L D j) (fun j k hjk ↦ ?_) ?_ n fun j hj ↦ ?_
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hxj : (x : Y) ∈ D j
    · exact Or.inr (preimage_compl_subset_interior_complPiece hD k fun hxk ↦
        (hd hjk).ne_of_mem hxj hxk rfl)
    · exact Or.inl (preimage_compl_subset_interior_complPiece hD j hxj)
  · ext ⟨x, hx⟩
    simp only [mem_preimage, mem_iInter]
    refine ⟨fun hxL _ ↦ Or.inl hxL, fun hxT ↦ ?_⟩
    rcases hx with hx | hx
    · exact hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact (hxT j).resolve_right fun h ↦ h.2 hj
  · -- Read in `Z`, the map `(Z, L) ⟶ (Z, Tⱼ)` is the identity of `Z`.
    have hsq : e.inv ≫ ofSubsetMap (𝟙 _) hj =
        toCompl j ≫ (ofSubsetPreimageValIso (complPiece_subset L D j)).inv := by
      refine hom_ext_of_fst _ ?_
      rw [Hom.fst_comp, Hom.fst_comp, ofSubsetPreimageValIso_inv_fst, ofSubsetMap_fst,
        ofInclusionMap_fst, ofSubsetPreimageValIso_inv_fst]
      ext; rfl
    rw [Category.assoc, Category.assoc, ← singularHomologyMap_comp, hsq,
      singularHomologyMap_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    have := isIso_singularHomologyMap_unionToCompl (L := L) R hD hd j n
    rw [Category.id_comp, Preadditive.sum_comp, Finset.sum_eq_single j]
    · rw [proj, Category.assoc, Category.assoc, ← singularHomologyMap_comp,
        unionMap_comp_toCompl, IsIso.inv_hom_id, Category.comp_id]
    · intro k _ hkj
      rw [Category.assoc, ← singularHomologyMap_comp, unionMap_comp_toCompl,
        singularHomologyMap_unionToCompl_eq_zero R hd hkj, comp_zero]
    · exact fun h ↦ absurd (Finset.mem_univ j) h

include hD hd in
/-- *Relative homology of a union of disjoint closed sets.* Let {lean}`L` be a subset of a
topological space and let $`D(j)`, for {name}`j` in a finite type, be pairwise disjoint closed
subsets. Then, in every degree and with coefficients in any abelian category with coproducts,
$`H_n(L \cup \bigcup j, D j, L)` is the coproduct of the $`H_n(L \cup D j, L)`, with the maps
induced by the inclusions of pairs as the coproduct inclusions. -/
def isColimitCofanSingularHomologyOfDisjointClosed [Finite ι] (n : ℕ) :
    IsColimit (Cofan.mk
      ((ofInclusion (subset_union_left : L ⊆ L ∪ ⋃ j, D j)).singularHomology R n)
      fun j ↦ TopPair.singularHomologyMap (ofInclusionMap subset_union_left subset_union_left
        (ContinuousMap.inclusion (union_subset_union_right L (subset_iUnion D j)))
        fun _ hx ↦ hx) R n) :=
  have := Fintype.ofFinite ι
  let b : Bicone fun j ↦ (ofInclusion (subset_union_left : L ⊆ L ∪ D j)).singularHomology R n :=
    { pt := (ofInclusion (subset_union_left : L ⊆ L ∪ ⋃ j, D j)).singularHomology R n
      π := fun j ↦ proj R hD hd j n
      ι := fun j ↦ TopPair.singularHomologyMap (unionMap j) R n
      ι_π := fun k j ↦ singularHomologyMap_unionMap_comp_proj R hD hd j k n }
  IsColimit.ofIsoColimit
    (isBilimitOfTotal b (sum_proj_comp_singularHomologyMap_unionMap R hD hd n)).isColimit
    (Cofan.ext (Iso.refl _) fun _ ↦ Category.comp_id _)

end DisjointClosed

end TopPair
