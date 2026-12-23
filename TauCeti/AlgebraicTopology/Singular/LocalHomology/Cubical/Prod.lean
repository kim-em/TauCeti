/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Pair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental chains of a product

Let $`X_1` and $`X_2` be spaces containing open subsets $`j_1(N_1)` and $`j_2(N_2)`, their
interiors, with boundaries $`\partial X_i = X_i \setminus j_i(N_i)`. The product $`X_1 \times X_2`
has interior the image of $`N_1 \times N_2` under {forward_lean}`Prod.map j₁ j₂`, whose complement
is $`\partial X_1 \times X_2 \cup X_1 \times \partial X_2`. This is the second space of the product
of the pairs $`(X_1, \partial X_1)` and $`(X_2, \partial X_2)` of the cubical Künneth theorem
({name}`TauCeti.cubicalHomologyKunnethPair`), so the identity of $`X_1 \times X_2` is a map of pairs
from that product pair to $`(X_1 \times X_2, X_1 \times X_2 \setminus j_1(N_1) \times j_2(N_2))`
({forward}`TopPair.prodPairMap`).

If classes $`\mu_1 \in H_p(X_1, \partial X_1; k)` and $`\mu_2 \in H_q(X_2, \partial X_2; k)` of
relative cubical homology generate the local homology at every interior point, as fundamental
classes relative to the boundary do, and $`N_1` is a manifold of dimension $`p`, then so does their
cross product, read in
$`H_{p+q}(X_1 \times X_2, X_1 \times X_2 \setminus j_1(N_1) \times j_2(N_2); k)`
({forward}`TauCeti.span_localHomologyRestriction_prodPairMap_eq_top`). A chain representing it is
the cross product of chains representing $`\mu_1` and $`\mu_2`
({forward}`TauCeti.isCubicalRepresentative_prodPairMap_crossProduct`). So the cross product
$`a \times b` of fundamental chains relative to the boundary is a fundamental chain of the product
relative to its boundary, on the nose, and its boundary is given by the Leibniz rule
$`\partial(a \times b) = \partial a \times b + (-1)^p \cdot a \times \partial b`
({name}`TauCeti.NormalizedCubicalChain.boundary_crossProduct`). That $`\partial a` and $`\partial b`
are in turn fundamental chains of the faces $`\partial X_1` and $`\partial X_2` is the intended
reading for manifolds with corners, but it is not proved here. This is how the fundamental chains of
products of compactified trajectory spaces are written as cross products. For instance, the identity
square of $`[0, 1] \times [0, 1]` is the cross product of two copies of the interval, so it is a
fundamental chain of the square relative to its boundary, and its boundary is the signed sum of its
four edges.

## Main definitions

* {forward}`TopPair.prodPairMap`: the identity of $`X_1 \times X_2`, as a map of pairs from the
  product of the pairs $`(X_i, X_i \setminus j_i(N_i))` to
  $`(X_1 \times X_2, X_1 \times X_2 \setminus j_1(N_1) \times j_2(N_2))`.

## Main results

* {forward}`TauCeti.span_localHomologyRestriction_prodPairMap_eq_top`: the cross product of classes
  generating the local homology at the interior points of the factors generates the local homology
  at the interior points of the product.
* {forward}`TauCeti.isCubicalRepresentative_prodPairMap_crossProduct`: it is represented by the
  cross product of representing chains of the factors.

## References

* J.-F. Barraud, O. Cornea, _Lagrangian intersections and the Serre spectral sequence_, Ann. of
  Math. (2) 166 (2007), 657–722, Lemma 2.2 (fundamental chains of products of trajectory spaces).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6.
-/

public section

noncomputable section

open CategoryTheory Limits Module Set Topology TopPair HomologicalComplex MonoidalCategory
open scoped TensorProduct

universe u

variable {X₁ X₂ : TopCat.{u}} {N₁ N₂ : Type u} {j₁ : N₁ → X₁} {j₂ : N₂ → X₂}

namespace TopPair

/-- The boundary $`\partial X_1 \times X_2 \cup X_1 \times \partial X_2` of the product of the pairs
$`(X_i, X_i \setminus j_i(N_i))` lies in the complement of the interior $`j_1(N_1) \times j_2(N_2)`
of the product. -/
theorem mapsTo_prodSubspace_compl_range_prodMap :
    MapsTo (TopCat.ofHom (X := ↑((ofSubset (range j₁)ᶜ).fst ⊗ (ofSubset (range j₂)ᶜ).fst))
        (Y := TopCat.of (X₁ × X₂)) (ContinuousMap.id (X₁ × X₂)))
      ((ofSubset (range j₁)ᶜ).prodSubspace (ofSubset (range j₂)ᶜ)) (range (Prod.map j₁ j₂))ᶜ := by
  rintro z hz ⟨r, rfl⟩
  rw [prodSubspace, range_ofSubset_map, range_ofSubset_map] at hz
  rcases hz with hz | hz
  · exact hz ⟨r.1, rfl⟩
  · exact hz ⟨r.2, rfl⟩

variable (j₁ j₂)

/-- The identity of $`X_1 \times X_2`, as a map of pairs from the product of the pairs
$`(X_i, X_i \setminus j_i(N_i))`, whose second space is
$`\partial X_1 \times X_2 \cup X_1 \times \partial X_2`, to the pair
$`(X_1 \times X_2, X_1 \times X_2 \setminus j_1(N_1) \times j_2(N_2))`. -/
def prodPairMap :
    ofSubset ((ofSubset (range j₁)ᶜ).prodSubspace (ofSubset (range j₂)ᶜ)) ⟶
      ofSubset (X := TopCat.of (X₁ × X₂)) (range (Prod.map j₁ j₂))ᶜ :=
  ofSubsetMap _ mapsTo_prodSubspace_compl_range_prodMap

/-- The map of ambient spaces of {name}`TopPair.prodPairMap` is the identity of $`X_1 \times X_2`.
-/
@[simp]
theorem prodPairMap_fst :
    Hom.fst (prodPairMap j₁ j₂) =
      TopCat.ofHom (X := ↑((ofSubset (range j₁)ᶜ).fst ⊗ (ofSubset (range j₂)ᶜ).fst))
        (Y := TopCat.of (X₁ × X₂)) (ContinuousMap.id (X₁ × X₂)) :=
  ofSubsetMap_fst _ _

end TopPair

namespace TauCeti

variable {k : Type u} [CommRing k]

/-- *The cross product of fundamental classes is a fundamental class of the product.* Let
$`j_1 : N_1 \to X_1` and $`j_2 : N_2 \to X_2` be open embeddings into $`T_1` spaces, with {lean}`N₁`
a manifold of dimension {lean}`p`, and let $`\mu_1 \in H_p(X_1, X_1 \setminus j_1(N_1); k)` and
$`\mu_2 \in H_q(X_2, X_2 \setminus j_2(N_2); k)` generate the local homology of $`X_i` at the image
of every point of $`N_i`. Then the image of their cross product in
$`H_{p+q}(X_1 \times X_2, X_1 \times X_2 \setminus j_1(N_1) \times j_2(N_2); k)` generates the local
homology of $`X_1 \times X_2` at the image of every point of $`N_1 \times N_2`.
-/
theorem span_localHomologyRestriction_prodPairMap_eq_top [T1Space X₁] [T1Space X₂]
    [TopologicalSpace N₁] [TopologicalSpace N₂] (hj₁ : IsOpenEmbedding j₁)
    (hj₂ : IsOpenEmbedding j₂) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F N₁] {p q n : ℕ} (hp : finrank ℝ F = p)
    (hpq : p + q = n) {μ₁ : ((ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology p}
    {μ₂ : ((ofSubset (range j₂)ᶜ).cubicalChainComplex k).homology q}
    (hμ₁ : ∀ r : N₁, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) p
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j₁)ᶜ) p).inv.hom μ₁)) = ⊤)
    (hμ₂ : ∀ r : N₂, (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self r)) q
        ((TopPair.singularCubicalHomologyIso k (ofSubset (range j₂)ᶜ) q).inv.hom μ₂)) = ⊤)
    (r : N₁ × N₂) :
    (k ∙ localHomologyRestriction (ModuleCat.of k k)
      (singleton_subset_iff.2 (mem_range_self (f := Prod.map j₁ j₂) r)) n
        ((TopPair.singularCubicalHomologyIso k
          (ofSubset (X := TopCat.of (X₁ × X₂)) (range (Prod.map j₁ j₂))ᶜ) n).inv.hom
          ((homologyMap (cubicalChainComplexMap k (prodPairMap j₁ j₂)) n).hom
            ((homologyMap ((ofSubset (range j₁)ᶜ).cubicalChainComplexProdComparison k
              (ofSubset (range j₂)ᶜ)) n).hom
              ((GradedObject.Monoidal.ιTensorObj _ _ p q n hpq ≫
                cubicalHomologyKunnethPair k _ _ n).hom (μ₁ ⊗ₜ μ₂)))))) = ⊤ := by
  have h : MapsTo (TopCat.ofHom (X := ↑((ofSubset (range j₁)ᶜ).fst ⊗ (ofSubset (range j₂)ᶜ).fst))
      (Y := TopCat.of (X₁ × X₂)) (ContinuousMap.id (X₁ × X₂)))
      ((ofSubset (range j₁)ᶜ).prodSubspace (ofSubset (range j₂)ᶜ))
      {ContinuousMap.id (X₁ × X₂) (j₁ r.1, j₂ r.2)}ᶜ := fun z hz hzr ↦
    mapsTo_prodSubspace_compl_range_prodMap hz ⟨r, (mem_singleton_iff.1 hzr).symm⟩
  -- The cross product, carried to the local pair at the point, generates its homology.
  have hgen := span_homologyMap_cubicalChainComplexMap_cubicalHomologyKunnethPair_eq_top hj₁ hj₂
    hp hpq μ₁ μ₂ (ContinuousMap.id (X₁ × X₂)) (hj₁.prodMap hj₂) r (hμ₁ r.1) (hμ₂ r.2) h
  -- The restriction to the local homology at the point, read in cubical homology, is induced by
  -- the identity map of pairs, and composing it with `TopPair.prodPairMap` gives the map into the
  -- local pair.
  rw [localHomologyRestriction_def, ← ModuleCat.comp_apply,
    ← singularCubicalHomologyIso_inv_naturality, ModuleCat.comp_apply,
    ModuleCat.span_singleton_apply_eq_top_iff]
  -- The goal composes the two maps of pairs at the identity of `TopCat.of (X₁ × X₂)`, while the
  -- lemma composes them at the identity of its underlying space: they agree only up to unfolding.
  erw [homologyMap_cubicalChainComplexMap_ofSubsetMap_apply_of_comp_eq
    mapsTo_prodSubspace_compl_range_prodMap _ h (Category.comp_id _)]
  exact hgen

/-- *The cross product of representing chains represents the cross product class.* If {lean}`a`
represents {lean}`μ₁` in $`H_p(X_1, X_1 \setminus j_1(N_1); k)` and {lean}`b` represents {lean}`μ₂`
in $`H_q(X_2, X_2 \setminus j_2(N_2); k)`, then the cross product $`a \times b` represents the image
of the cross product of {lean}`μ₁` and {lean}`μ₂` in
$`H_{p+q}(X_1 \times X_2, X_1 \times X_2 \setminus j_1(N_1) \times j_2(N_2); k)`. -/
theorem isCubicalRepresentative_prodPairMap_crossProduct {p q n : ℕ} (hpq : p + q = n)
    {a : NormalizedCubicalChain X₁ k p}
    {μ₁ : ((ofSubset (range j₁)ᶜ).cubicalChainComplex k).homology p}
    (ha : (ofSubset (range j₁)ᶜ).IsCubicalRepresentative k a μ₁)
    {b : NormalizedCubicalChain X₂ k q}
    {μ₂ : ((ofSubset (range j₂)ᶜ).cubicalChainComplex k).homology q}
    (hb : (ofSubset (range j₂)ᶜ).IsCubicalRepresentative k b μ₂) :
    (ofSubset (X := TopCat.of (X₁ × X₂)) (range (Prod.map j₁ j₂))ᶜ).IsCubicalRepresentative k
      (NormalizedCubicalChain.cast k hpq (NormalizedCubicalChain.crossProduct X₁ X₂ k p q a b))
      ((homologyMap (cubicalChainComplexMap k (prodPairMap j₁ j₂)) n).hom
        ((homologyMap ((ofSubset (range j₁)ᶜ).cubicalChainComplexProdComparison k
          (ofSubset (range j₂)ᶜ)) n).hom
          ((GradedObject.Monoidal.ιTensorObj _ _ p q n hpq ≫
            cubicalHomologyKunnethPair k _ _ n).hom (μ₁ ⊗ₜ μ₂)))) := by
  have h := (ha.crossProduct hpq hb).map (prodPairMap j₁ j₂)
  rw [prodPairMap_fst] at h
  -- The ambient map is the identity of `X₁ × X₂`, read on the carrier of `X₁ ⊗ X₂`, the ambient
  -- space of the product pair: the two topologies agree only up to unfolding.
  erw [NormalizedCubicalChain.map_id] at h
  exact h

end TauCeti
