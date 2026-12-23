/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.LocalHomeomorph
public import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.MayerVietoris
import TauCeti.Topology.IsLocalHomeomorph.Lifting
import scripts.DocRoles

set_option doc.verso true

/-!
# Local homology along a fibre of two points of a local homeomorphism

Let $`\pi : M \longrightarrow N` be a local homeomorphism between $`T_1` spaces, such as a double
covering, and let $`L` be a local coefficient system on $`N`. If the fibre of $`\pi` over
$`b = \pi x` is a pair of points $`\{x, x'\}`, then $`\pi` maps the pair
$`(M, M \setminus \{x, x'\})` to $`(N, N \setminus \{b\})`, and so induces a map

$`\pi_* : H_k(M, M \setminus \{x, x'\}; \pi^*L) \to H_k(N, N \setminus \{b\}; L)`.

This file splits it into the contributions of the two sheets
({forward}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_eq_add_of_preimage_subset_pair`):
$`\pi_*` is the sum, over $`y \in \{x, x'\}`, of the restriction to the local homology
$`H_k(M, M \setminus \{y\}; \pi^*L)` at $`y` followed by the identification of that group with
$`H_k(N, N \setminus \{b\}; L)` given by the sheet through $`y`
({name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`).

By the Mayer–Vietoris sequence of local homology, the local homology along $`\{x, x'\}` is
determined by its restrictions to the two points
({name}`TauCeti.LocalCoefficientSystem.twistedLocalHomology_hom_ext_of_union`). A class supported on
a neighbourhood $`U` of $`x` that misses $`x'` restricts to zero at $`x'`, and on such a
neighbourhood on which $`\pi` is an open embedding, $`\pi_*` is the identification of the sheet
through $`x`.

For the orientation double cover of a manifold this separates the readings of the two sheets of a
class living over the fundamental class
({name (scope := "TauCeti.Geometry.Manifold.Orientation.Cover.PullbackClass")}`TauCeti.Manifold.OrientationCover.sheetReading_pullbackCoverFundamentalClass`).

## Main results

* {forward}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyMap_eq_add_of_preimage_subset_pair`:
  along a fibre $`\{x, x'\}` of a local homeomorphism, the map of local homology induced by $`\pi`
  is the sum of the readings of the two sheets.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (local homology, Lemma 3.27) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology
open TopCat (subsetInclusion)

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {M N : TopCat.{v}} [T1Space M] [T1Space N] {π : M ⟶ N}
  (L : LocalCoefficientSystem.{u, v, max v w} R N)

variable {L} in
/-- *The contribution of one sheet.* Let {lean}`U` be an open neighbourhood of {lean}`y` that misses
{lean}`y'`, on which {lean}`π` is an open embedding. The local homology of {lean}`U` at {lean}`y`
maps into the local homology of {lean}`M` along {lean}`({y, y'} : Set M)`; restricted to {lean}`y`
this is excision, restricted to {lean}`y'` it vanishes, and followed by $`\pi_*` it is excision
followed by the identification of the sheet through {lean}`y`. -/
private lemma sheet_spec (hπ : IsLocalHomeomorph π) {y y' : M} {S : Set M} (hS : S = {y, y'})
    {T : Set N} (hfib : π ⁻¹' T ⊆ S) (hT : T ⊆ {π y}) {U : Set M} (hU : IsOpen U) (hyU : y ∈ U)
    (hy'U : y' ∉ U) (hπU : IsOpenEmbedding (subsetInclusion U ≫ π)) (k : ℕ) :
    ∃ J : ((pullback (subsetInclusion U).hom).obj ((pullback π.hom).obj L)).twistedLocalHomology
        {(⟨y, hyU⟩ : U)} k ⟶ ((pullback π.hom).obj L).twistedLocalHomology S k,
      J ≫ ((pullback π.hom).obj L).twistedHomologyComplRestriction
          (hS ▸ singleton_subset_iff.2 (mem_insert y {y'}) : {y} ⊆ S) k =
        (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
          (j := subsetInclusion U) hU.isOpenEmbedding_subtypeVal ⟨y, hyU⟩ k).hom ∧
      J ≫ ((pullback π.hom).obj L).twistedHomologyComplRestriction
          (hS ▸ subset_insert y {y'} : {y'} ⊆ S) k = 0 ∧
      J ≫ L.twistedLocalHomologyMap π hfib k =
        (((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
          (j := subsetInclusion U) hU.isOpenEmbedding_subtypeVal ⟨y, hyU⟩ k).hom ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ y k).hom ≫
            L.twistedHomologyComplRestriction hT k := by
  subst hS
  have h :=
    twistedLocalHomologyIsoOfIsOpenEmbedding_hom_comp_twistedLocalHomologyIsoOfIsLocalHomeomorph_hom
      L hπ hU.isOpenEmbedding_subtypeVal hπU ⟨y, hyU⟩ k
  have hJ : subsetInclusion U ⁻¹' {y, y'} ⊆ {(⟨y, hyU⟩ : U)} := by
    rintro ⟨z, hz⟩ (rfl | rfl)
    · rfl
    · exact absurd hz hy'U
  refine ⟨((pullback π.hom).obj L).twistedLocalHomologyMap (subsetInclusion U) hJ k, ?_, ?_, ?_⟩
  · rw [twistedLocalHomologyIsoOfIsOpenEmbedding_hom]
    exact twistedLocalHomologyMap_comp_twistedHomologyComplRestriction ((pullback π.hom).obj L)
      (subsetInclusion U) _ _ k
  · -- Restricted to `y'`, the map factors through the local homology of `U` along `∅`, which is
    -- zero.
    have hempty : subsetInclusion U ⁻¹' {y'} ⊆ (∅ : Set U) := fun z hz ↦ hy'U (hz ▸ z.property)
    rw [twistedLocalHomologyMap_comp_twistedHomologyComplRestriction,
      ← twistedHomologyComplRestriction_comp_twistedLocalHomologyMap _ _ (empty_subset _) hempty]
    exact ((isZero_twistedHomology_ofSubset_compl_empty _ k).eq_of_tgt _ 0 =≫ _).trans
      zero_comp
  · -- Followed by `π_*`, the map is the map induced by `U ⟶ N`, which is also excision into `U`
    -- followed by the isomorphism of the sheet through `y`, restricted to `T`.
    rw [twistedLocalHomologyMap_comp, ← Category.assoc]
    -- The target of `h` is the local homology at `subsetInclusion U ⟨y, hyU⟩`, which is `y` only
    -- up to unfolding, so `h` is rewritten with `erw`.
    erw [h]
    rw [Category.assoc, twistedLocalHomologyIsoOfIsOpenEmbedding_hom,
      twistedLocalHomologyMap_comp_twistedHomologyComplRestriction]

/-- *The map of local homology along a fibre of two points is the sum over the sheets.* Let
$`\pi : M \longrightarrow N` be a local homeomorphism between $`T_1` spaces whose fibre over
{lean}`π x` is contained in $`\{x, x'\}`, with $`x \ne x'` and {lean}`π x' = π x`. Then the map
$`H_k(M, M \setminus \{x, x'\}; \pi^*L) \to H_k(N, N \setminus \{\pi(x)\}; L)` induced by {lean}`π`
is the sum of the restrictions to the local homology at {lean}`x` and at {lean}`x'`, each followed
by the identification of the sheet through that point with the local homology of {lean}`N` at
{lean}`π x` ({name}`TauCeti.LocalCoefficientSystem.twistedLocalHomologyIsoOfIsLocalHomeomorph`). -/
theorem twistedLocalHomologyMap_eq_add_of_preimage_subset_pair (hπ : IsLocalHomeomorph π)
    {x x' : M} (hxx' : x ≠ x') (hx' : π x' = π x) (hfib : π ⁻¹' {π x} ⊆ {x, x'}) (k : ℕ) :
    L.twistedLocalHomologyMap π hfib k =
      ((pullback π.hom).obj L).twistedHomologyComplRestriction
            (singleton_subset_iff.2 (mem_insert x {x'})) k ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x k).hom +
        ((pullback π.hom).obj L).twistedHomologyComplRestriction (subset_insert x {x'}) k ≫
          (L.twistedLocalHomologyIsoOfIsLocalHomeomorph hπ x' k).hom ≫
            L.twistedHomologyComplRestriction
              (singleton_subset_singleton.2 hx'.symm : ({π x} : Set N) ⊆ {π x'}) k := by
  -- On an open neighbourhood of each point of the fibre that misses the other point, `π` is an
  -- open embedding.
  have hπZ : IsLocalHomeomorphOn π ({x, x'} : Set M) := hπ.isLocalHomeomorphOn
  obtain ⟨U, hU, hxU, hUZ, hπU⟩ :=
    hπZ.exists_isOpen_isOpenEmbedding_domRestrict (toFinite _) (mem_insert x {x'})
  obtain ⟨U', hU', hx'U', hU'Z, hπU'⟩ :=
    hπZ.exists_isOpen_isOpenEmbedding_domRestrict (toFinite _) (mem_insert_of_mem x rfl)
  have hx'U : x' ∉ U := fun h ↦ hxx' (hUZ x' h (mem_insert_of_mem x rfl)).symm
  have hxU' : x ∉ U' := fun h ↦ hxx' (hU'Z x h (mem_insert x {x'}))
  obtain ⟨J, hJx, hJx', hJπ⟩ := sheet_spec (L := L) hπ rfl hfib subset_rfl hU hxU hx'U hπU k
  obtain ⟨J', hJ'x', hJ'x, hJ'π⟩ := sheet_spec (L := L) (y := x') (y' := x) hπ (pair_comm x x') hfib
    (singleton_subset_singleton.2 hx'.symm) hU' hx'U' hxU' hπU' k
  set ε := ((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := subsetInclusion U) hU.isOpenEmbedding_subtypeVal ⟨x, hxU⟩ k
  set ε' := ((pullback π.hom).obj L).twistedLocalHomologyIsoOfIsOpenEmbedding
    (j := subsetInclusion U') hU'.isOpenEmbedding_subtypeVal ⟨x', hx'U'⟩ k
  set r := ((pullback π.hom).obj L).twistedHomologyComplRestriction
    (singleton_subset_iff.2 (mem_insert x {x'}) : ({x} : Set M) ⊆ {x, x'}) k with hr
  set r' := ((pullback π.hom).obj L).twistedHomologyComplRestriction
    (subset_insert x {x'} : ({x'} : Set M) ⊆ {x, x'}) k with hr'
  -- Every class along `{x, x'}` is the sum of a class supported near `x` and one supported near
  -- `x'`, by the Mayer–Vietoris sequence of the two points.
  have hsplit : 𝟙 _ = r ≫ ε.inv ≫ J + r' ≫ ε'.inv ≫ J' := by
    have hzero : IsZero ((TopPair.ofSubset (({x} : Set M) ∩ {x'})ᶜ).twistedHomology
        ((pullback π.hom).obj L) (k + 1)) :=
      (singleton_inter_eq_empty.2 fun h : x ∈ ({x'} : Set M) ↦ hxx' h).symm ▸
        isZero_twistedHomology_ofSubset_compl_empty _ _
    refine twistedLocalHomology_hom_ext_of_eq_union _ isClosed_singleton isClosed_singleton
      (insert_eq x {x'}) (singleton_subset_iff.2 (mem_insert x {x'})) (subset_insert x {x'})
      hzero ?_ ?_
    · rw [← hr]
      simp only [Category.id_comp, Preadditive.add_comp, Category.assoc, hJx, hJ'x,
        Iso.inv_hom_id, Category.comp_id, comp_zero, add_zero]
    · rw [← hr']
      simp only [Category.id_comp, Preadditive.add_comp, Category.assoc, hJx', hJ'x',
        Iso.inv_hom_id, Category.comp_id, comp_zero, zero_add]
  rw [← Category.id_comp (L.twistedLocalHomologyMap π hfib k), hsplit, Preadditive.add_comp,
    Category.assoc, Category.assoc, hJπ, Category.assoc, Category.assoc, hJ'π,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, twistedHomologyComplRestriction_refl,
    Category.comp_id]

end TauCeti.LocalCoefficientSystem
