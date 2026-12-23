/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Topology.Separation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental chains of a disjoint union

Let $`X_1` and $`X_2` be spaces containing open subsets $`j_1(N_1)` and $`j_2(N_2)`, their
interiors, with boundaries $`\partial X_i = X_i \setminus j_i(N_i)`. The disjoint union
$`X_1 \sqcup X_2` has interior the image of $`N_1 \sqcup N_2` under {forward_lean}`Sum.map j₁ j₂`,
whose complement is $`\partial X_1 \sqcup \partial X_2`, and the two inclusions are maps of pairs
$`(X_i, \partial X_i) \longrightarrow (X_1 \sqcup X_2, \partial X_1 \sqcup \partial X_2)`
({forward}`TopPair.sumInlMap`, {forward}`TopPair.sumInrMap`).

If classes $`\mu_i` of the relative cubical homology $`H_n(X_i, \partial X_i; k)` generate the local
homology at every interior point of $`X_i`, as fundamental classes relative to the boundary do, then
so does the sum $`\mu_1 + \mu_2` of their images in
$`H_n(X_1 \sqcup X_2, \partial X_1 \sqcup \partial X_2; k)`
({forward}`TauCeti.span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top`). At a point of
$`X_1`, the image of $`\mu_1` generates because the inclusion is an open embedding
({name}`TauCeti.span_homologyMap_cubicalChainComplexMap_eq_top`), and the image of $`\mu_2` vanishes
because the inclusion of $`X_2` misses the point, so the map of pairs factors through $`(X_2, X_2)`,
which has no relative homology. A chain representing $`\mu_1 + \mu_2` is the sum of the images of
chains representing $`\mu_1` and $`\mu_2`
({forward}`TauCeti.isCubicalRepresentative_sumInlMap_add_sumInrMap`): the fundamental chain of a
disjoint union relative to its boundary is the sum of the fundamental chains of its parts. For
instance $`[0, 1] \sqcup S^1` has fundamental chain the sum of the interval and a loop.

## Main definitions

* {forward}`TopPair.sumInlMap`, {forward}`TopPair.sumInrMap`: the inclusions
  $`(X_i, \partial X_i) \longrightarrow (X_1 \sqcup X_2, \partial X_1 \sqcup \partial X_2)`.

## Main results

* {forward}`TauCeti.span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top`: the sum of
  classes generating the local homology at the interior points of the parts generates the local
  homology at the interior points of the disjoint union.
* {forward}`TauCeti.isCubicalRepresentative_sumInlMap_add_sumInrMap`: it is represented by the sum
  of the images of representing chains of the parts.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology TopPair HomologicalComplex

universe u

variable {X₁ X₂ : TopCat.{u}} {N₁ N₂ : Type u} {j₁ : N₁ → X₁} {j₂ : N₂ → X₂}

namespace TopPair

/-- The first inclusion maps the boundary $`X_1 \setminus j_1(N_1)` into the boundary of the
disjoint union. -/
theorem mapsTo_inl_compl_range_sumMap :
    MapsTo (TopCat.ofHom (X := X₁) (Y := TopCat.of (X₁ ⊕ X₂)) ⟨Sum.inl, continuous_inl⟩)
      (range j₁)ᶜ (range (Sum.map j₁ j₂))ᶜ := by
  rintro x hx ⟨r | r, hr⟩
  · exact hx ⟨r, Sum.inl_injective hr⟩
  · exact Sum.inr_ne_inl hr

/-- The second inclusion maps the boundary $`X_2 \setminus j_2(N_2)` into the boundary of the
disjoint union. -/
theorem mapsTo_inr_compl_range_sumMap :
    MapsTo (TopCat.ofHom (X := X₂) (Y := TopCat.of (X₁ ⊕ X₂)) ⟨Sum.inr, continuous_inr⟩)
      (range j₂)ᶜ (range (Sum.map j₁ j₂))ᶜ := by
  rintro x hx ⟨r | r, hr⟩
  · exact Sum.inl_ne_inr hr
  · exact hx ⟨r, Sum.inr_injective hr⟩

variable (j₁ j₂)

/-- The first inclusion
$`(X_1, X_1 \setminus j_1(N_1)) \longrightarrow (X_1 \sqcup X_2, X_1 \sqcup X_2 \setminus (j_1(N_1) \sqcup j_2(N_2)))`
as a map of pairs. -/
def sumInlMap :
    ofSubset (range j₁)ᶜ ⟶ ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ :=
  ofSubsetMap _ mapsTo_inl_compl_range_sumMap

/-- The second inclusion
$`(X_2, X_2 \setminus j_2(N_2)) \longrightarrow (X_1 \sqcup X_2, X_1 \sqcup X_2 \setminus (j_1(N_1) \sqcup j_2(N_2)))`
as a map of pairs. -/
def sumInrMap :
    ofSubset (range j₂)ᶜ ⟶ ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ :=
  ofSubsetMap _ mapsTo_inr_compl_range_sumMap

/-- The map of ambient spaces of {name}`TopPair.sumInlMap` is the first inclusion. -/
@[simp]
theorem sumInlMap_fst :
    Hom.fst (sumInlMap j₁ j₂) = TopCat.ofHom (X := X₁) (Y := TopCat.of (X₁ ⊕ X₂))
      ⟨Sum.inl, continuous_inl⟩ :=
  ofSubsetMap_fst _ _

/-- The map of ambient spaces of {name}`TopPair.sumInrMap` is the second inclusion. -/
@[simp]
theorem sumInrMap_fst :
    Hom.fst (sumInrMap j₁ j₂) = TopCat.ofHom (X := X₂) (Y := TopCat.of (X₁ ⊕ X₂))
      ⟨Sum.inr, continuous_inr⟩ :=
  ofSubsetMap_fst _ _

end TopPair

namespace TauCeti

variable {k : Type u} [Ring k]

/-- *The local class of a sum, at a point of the first summand.* Let
$`\mu \in H_n(X, X \setminus j(N); k)` generate the local homology of {name}`X` at {lean}`j r`, for
an open embedding {name}`j` into a $`T_1` space. Let $`g : X \to Y` be a map into a $`T_1` space
with $`g \circ j` an open embedding, sending $`X \setminus j(N)` into $`Y \setminus B` for a set
{lean}`B` containing {lean}`g (j r)`, and let $`g' : X' \to Y` send $`X' \setminus j'(N')` into
$`Y \setminus B` and miss {lean}`g (j r)`. Then for every
$`\mu' \in H_n(X', X' \setminus j'(N'); k)` the sum $`g_* \mu + g'_* \mu'` generates the local
homology of {lean}`Y` at {lean}`g (j r)`: the local class of $`g_* \mu` generates, and that of
$`g'_* \mu'` vanishes. -/
private theorem span_localHomologyRestriction_add_eq_top {X X' : TopCat.{u}} {Y : Type u}
    [TopologicalSpace Y] [T1Space X] [T1Space Y] {N N' : Type u} [TopologicalSpace N] {j : N → X}
    {j' : N' → X'} (hj : IsOpenEmbedding j) {B : Set Y} {g : X ⟶ TopCat.of Y}
    {g' : X' ⟶ TopCat.of Y} (hg : MapsTo g (range j)ᶜ Bᶜ)
    (hg' : MapsTo g' (range j')ᶜ Bᶜ) (hgj : IsOpenEmbedding (g ∘ j)) {r : N} (hr : g (j r) ∈ B)
    (hg'r : ∀ x, g' x ≠ g (j r)) {n : ℕ}
    (μ : ((ofSubset (range j)ᶜ).cubicalChainComplex k).homology n)
    (μ' : ((ofSubset (range j')ᶜ).cubicalChainComplex k).homology n)
    (hμ : (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) n
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j)ᶜ) n).inv.hom μ)) = ⊤) :
    (k ∙ localHomologyRestriction (ModuleCat.of k k) (singleton_subset_iff.2 hr) n
      ((TopPair.singularCubicalHomologyIso k (ofSubset (X := TopCat.of Y) Bᶜ) n).inv.hom
        ((homologyMap (cubicalChainComplexMap k (ofSubsetMap g hg)) n).hom μ +
          (homologyMap (cubicalChainComplexMap k (ofSubsetMap g' hg')) n).hom μ'))) = ⊤ := by
  have h : MapsTo g (range j)ᶜ {g (j r)}ᶜ := fun x hx hxy ↦
    hg hx (by rwa [mem_singleton_iff.1 hxy])
  -- The local class of `g'_* μ'` vanishes, `g'` missing `g (j r)`.
  have h' : g'.hom ⁻¹' B ⊆ range j' := fun x hx ↦ not_not.1 fun hx' ↦ hg' hx' hx
  have hz : localHomologyRestriction (ModuleCat.of k k) (singleton_subset_iff.2 hr) n
      ((TopPair.singularCubicalHomologyIso k (ofSubset (X := TopCat.of Y) Bᶜ) n).inv.hom
        ((homologyMap (cubicalChainComplexMap k (ofSubsetMap g' hg')) n).hom μ')) = 0 := by
    have h0 := ConcreteCategory.congr_hom
      (localHomologyMap_comp_localHomologyRestriction_eq_zero_of_notMem_range (ModuleCat.of k k)
        g'.hom h' hr (fun ⟨x, hx⟩ ↦ hg'r x hx) n)
      ((TopPair.singularCubicalHomologyIso k (ofSubset (range j')ᶜ) n).inv.hom μ')
    rw [ConcreteCategory.comp_apply, localHomologyMap_def] at h0
    rw [← ModuleCat.comp_apply (homologyMap (cubicalChainComplexMap k (ofSubsetMap g' hg')) n),
      singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply]
    -- `h0` maps out of `TopCat.of X'` by `TopCat.ofHom g'.hom`, which are `X'` and `g'` up to
    -- structure eta.
    exact h0
  rw [map_add, map_add, hz, add_zero]
  -- The restriction to the local homology at `g (j r)`, read in cubical homology, is induced by
  -- the identity map of pairs, and composing it with `g` gives its map into the local pair.
  rw [localHomologyRestriction_def, ← ModuleCat.comp_apply,
    ← singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply]
  -- The goal applies the restriction through the `ConcreteCategory` coercion, at the identity of
  -- `↧(TopCat.of Y)` and with the `MapsTo` proof given as `Bᶜ ⊆ {g (j r)}ᶜ`, while the lemma
  -- applies it through `ModuleCat.Hom.hom` at `𝟙 (TopCat.of Y)`: they agree only up to unfolding.
  erw [homologyMap_cubicalChainComplexMap_ofSubsetMap_apply_of_comp_eq hg _ h (Category.comp_id _)]
  rw [ModuleCat.span_singleton_apply_eq_top_iff]
  exact span_homologyMap_cubicalChainComplexMap_eq_top hj μ g.hom hgj r hμ h

/-- *The fundamental chains of a disjoint union are the sums of those of its parts.* Let
$`j_1 : N_1 \to X_1` and $`j_2 : N_2 \to X_2` be open embeddings into $`T_1` spaces, and let
$`\mu_i \in H_n(X_i, X_i \setminus j_i(N_i); k)` generate the local homology of $`X_i` at the image
of every point of $`N_i`. Then the sum $`\mu_1 + \mu_2` of their images in the disjoint union
$`H_n(X_1 \sqcup X_2, X_1 \sqcup X_2 \setminus (j_1(N_1) \sqcup j_2(N_2)); k)` generates its local
homology at the image of every point of $`N_1 \sqcup N_2`. -/
theorem span_localHomologyRestriction_sumInlMap_add_sumInrMap_eq_top [T1Space X₁] [T1Space X₂]
    [TopologicalSpace N₁] [TopologicalSpace N₂] (hj₁ : IsOpenEmbedding j₁)
    (hj₂ : IsOpenEmbedding j₂) {n : ℕ}
    {μ₁ : ((ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology n}
    {μ₂ : ((ofSubset (range j₂)ᶜ).cubicalChainComplex k).homology n}
    (hμ₁ : ∀ r : N₁, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) n
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j₁)ᶜ) n).inv.hom μ₁)) = ⊤)
    (hμ₂ : ∀ r : N₂, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) n
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j₂)ᶜ) n).inv.hom μ₂)) = ⊤)
    (r : N₁ ⊕ N₂) :
    (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self (f := Sum.map j₁ j₂) r)) n
        ((TopPair.singularCubicalHomologyIso k
          (ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ) n).inv.hom
          ((homologyMap (cubicalChainComplexMap k (sumInlMap j₁ j₂)) n).hom μ₁ +
            (homologyMap (cubicalChainComplexMap k (sumInrMap j₁ j₂)) n).hom μ₂))) = ⊤ := by
  rcases r with r | r
  · exact span_localHomologyRestriction_add_eq_top hj₁ mapsTo_inl_compl_range_sumMap
      mapsTo_inr_compl_range_sumMap (IsOpenEmbedding.inl.comp hj₁)
      (mem_range_self (f := Sum.map j₁ j₂) (Sum.inl r)) (fun _ ↦ Sum.inr_ne_inl) μ₁ μ₂ (hμ₁ r)
  · rw [add_comm]
    exact span_localHomologyRestriction_add_eq_top hj₂ mapsTo_inr_compl_range_sumMap
      mapsTo_inl_compl_range_sumMap (IsOpenEmbedding.inr.comp hj₂)
      (mem_range_self (f := Sum.map j₁ j₂) (Sum.inr r)) (fun _ ↦ Sum.inl_ne_inr) μ₂ μ₁ (hμ₂ r)

/-- *Fundamental chains of a disjoint union are sums.* If $`c_i` represents $`\mu_i` in
$`H_n(X_i, X_i \setminus j_i(N_i); k)`, then the sum of the images of {lean}`c₁` and {lean}`c₂` in
the disjoint union represents the sum of the images of {lean}`μ₁` and {lean}`μ₂`. -/
theorem isCubicalRepresentative_sumInlMap_add_sumInrMap {n : ℕ}
    {c₁ : NormalizedCubicalChain X₁ k n} {c₂ : NormalizedCubicalChain X₂ k n}
    {μ₁ : ((ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology n}
    {μ₂ : ((ofSubset (range j₂)ᶜ).cubicalChainComplex k).homology n}
    (h₁ : (ofSubset (range j₁)ᶜ).IsCubicalRepresentative k c₁ μ₁)
    (h₂ : (ofSubset (range j₂)ᶜ).IsCubicalRepresentative k c₂ μ₂) :
    (ofSubset (X := TopCat.of (X₁ ⊕ X₂)) (range (Sum.map j₁ j₂))ᶜ).IsCubicalRepresentative k
      (NormalizedCubicalChain.map k ⟨Sum.inl, continuous_inl⟩ n c₁ +
        NormalizedCubicalChain.map k ⟨Sum.inr, continuous_inr⟩ n c₂)
      ((homologyMap (cubicalChainComplexMap k (sumInlMap j₁ j₂)) n).hom μ₁ +
        (homologyMap (cubicalChainComplexMap k (sumInrMap j₁ j₂)) n).hom μ₂) := by
  have h₁' := h₁.map (sumInlMap j₁ j₂)
  have h₂' := h₂.map (sumInrMap j₁ j₂)
  rw [sumInlMap_fst] at h₁'
  rw [sumInrMap_fst] at h₂'
  exact h₁'.add h₂'

end TauCeti
