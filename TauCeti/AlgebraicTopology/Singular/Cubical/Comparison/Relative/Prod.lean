/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Relative
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative cubical chains of a product of pairs

For topological pairs $`P = (X, A)` and $`Q = (Y, B)`, the relative cubical chains of the product
pair $`P \times Q = (X \times Y, A \times Y \cup X \times B)` are the chains of $`X \times Y` modulo
the chains supported in $`A \times Y` or in $`X \times B`:

$`N(P \times Q) = N(X \times Y) / (N(A \times Y) + N(X \times B))`.

We realize this complex ({forward}`TopPair.cubicalChainComplexProd`) as the cokernel of the map
$`N(A \times Y, A \times B) \longrightarrow N(X \times Y, X \times B)` of relative chains induced by
the inclusion of pairs. This map is a monomorphism
({forward}`TopPair.mono_cubicalChainComplexMap_prodLeftMap`): a normalized chain of $`X \times Y`
supported both in $`A \times Y` and in $`X \times B` is supported in their intersection
$`A \times B` ({name}`TauCeti.NormalizedCubicalChain.supportedIn_inter`). So the sequence

$`0 \longrightarrow N(A \times Y, A \times B) \longrightarrow N(X \times Y, X \times B) \longrightarrow N(P \times Q) \longrightarrow 0`

is short exact ({forward}`TopPair.shortExact_cubicalChainComplexProdShortComplex`). The complex is
functorial in both pairs ({forward}`TopPair.cubicalChainComplexProdMap`).

No hypothesis is placed on the subspaces. When $`A \times Y` and $`X \times B` form an excisive
couple, for instance when $`A` and $`B` are open, the homology of $`N(P \times Q)` is the relative
homology of $`(X \times Y, A \times Y \cup X \times B)`
({name (scope := "TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Excisive")}`TopPair.quasiIso_cubicalChainComplexProdComparison_of_isIso`,
in {module -checked}`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Excisive`). When
$`A` and $`B` are open, this is the relative singular homology of
$`(X \times Y, A \times Y \cup X \times B)`
({name (scope := "TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Excisive")}`TauCeti.quasiIso_cubicalChainComplexProdToSingular`,
in {module -checked}`TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Excisive`).

## Main definitions

* {forward}`TauCeti.TopPair.cubicalChainComplexProd` applied to $`k`, $`P` and $`Q`: the relative
  cubical chains $`N(P \times Q)` of a product of pairs.
* {forward}`TauCeti.TopPair.cubicalChainComplexProdShortComplex` applied to $`k`, $`P` and $`Q`: the
  sequence
  $`N(A \times Y, A \times B) \longrightarrow N(X \times Y, X \times B) \longrightarrow N(P \times Q)`.
* {forward}`TauCeti.TopPair.cubicalChainComplexProdMap` applied to $`k`, $`P`, $`Q`, $`f` and $`g`:
  the map induced by maps of pairs $`f` and $`g`.

## Main results

* {forward}`TopPair.mono_cubicalChainComplexMap_prodLeftMap`:
  $`N(A \times Y, A \times B) \longrightarrow N(X \times Y, X \times B)` is a monomorphism.
* {forward}`TopPair.shortExact_cubicalChainComplexProdShortComplex`: the sequence above is short
  exact.

## References

* W. S. Massey, _Singular Homology Theory_, GTM 70, Springer, 1980, Chapter VII.
* A. Hatcher, _Algebraic Topology_, Section 3.B.
-/

public section

noncomputable section

open CategoryTheory HomologicalComplex Limits

universe u

namespace TopPair

open TauCeti

variable (k : Type u) [Ring k] (P Q : TopPair.{u})

/-- A point of $`X \times Y` lies in the images of both $`A \times Y` and $`X \times B` exactly when
it lies in the image of $`A \times B`. -/
private theorem range_inter_range :
    Set.range (Hom.fst (prodLeftMap (𝟙 Q) P.map)) ∩ Set.range (Q.prodLeft P.fst).map =
      Set.range (Hom.fst (prodLeftMap (𝟙 Q) P.map) ∘ (Q.prodLeft P.snd).map) := by
  -- `prodLeft` and `prodLeftMap` are abbreviations for `TopPair.of (X ◁ P.map)` and
  -- `TopPair.ofHom (g ⊗ₘ Hom.fst f) _ _`, and on points `◁` and `⊗ₘ` in `TopCat` are `Prod.map`
  -- by definition (`TopCat.whiskerLeft_apply`, `TopCat.tensor_apply`). Mathlib has no evaluation
  -- lemmas for the maps of `TopPair.of` and `TopPair.ofHom`, which are built with
  -- `MorphismProperty.Arrow.mk` and `MorphismProperty.Arrow.homMk`, so `simp` cannot reach those
  -- lemmas, and we unfold the three maps to `Prod.map` directly.
  change Set.range (Prod.map P.map id) ∩ Set.range (Prod.map id Q.map) =
    Set.range (Prod.map P.map Q.map)
  simp only [Set.range_prodMap, Set.range_id, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]

/-- The inclusion of pairs $`(A \times Y, A \times B) \longrightarrow (X \times Y, X \times B)`
induces a monomorphism of relative cubical chains: a chain of $`A \times Y` whose image in
$`X \times Y` is supported in $`X \times B` is supported in $`A \times B`. -/
instance mono_cubicalChainComplexMap_prodLeftMap :
    Mono (cubicalChainComplexMap k (prodLeftMap (𝟙 Q) P.map)) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2 ?_
  have h₁ := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    ((Q.prodLeft P.snd).shortExact_cubicalChainComplexShortComplex k) n
  have h₂ := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    ((Q.prodLeft P.fst).shortExact_cubicalChainComplexShortComplex k) n
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 h₁.epi_g x
  set f := Hom.fst (prodLeftMap (𝟙 Q) P.map)
  have hf : Topology.IsEmbedding f := P.isEmbedding_map.prodMap Topology.IsEmbedding.id
  have hz := π_cubicalChainComplexMap_f_apply k (prodLeftMap (𝟙 Q) P.map) n z
  -- The image of `z` in the chains of `X × Y` is supported in `X × B` and in `A × Y`.
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 h₂.exact _ (hz.symm.trans hx)
  have hz₁ : NormalizedCubicalChain.map k f.hom n z ∈
      NormalizedCubicalChain.supportedIn k (Set.range f) n := by
    rw [← NormalizedCubicalChain.range_map_eq_supportedIn_range k hf.isInducing n]
    exact LinearMap.mem_range_self _ z
  have hz₂ : NormalizedCubicalChain.map k f.hom n z ∈
      NormalizedCubicalChain.supportedIn k (Set.range (Q.prodLeft P.fst).map) n := by
    rw [← NormalizedCubicalChain.range_map_eq_supportedIn_range k
      (Q.prodLeft P.fst).isEmbedding_map.isInducing n]
    exact ⟨w, hw⟩
  have hz₃ := Submodule.mem_inf.2 ⟨hz₁, hz₂⟩
  rw [← NormalizedCubicalChain.supportedIn_inter, range_inter_range] at hz₃
  -- So it comes from `A × B`, and `z` itself comes from `A × B`.
  obtain ⟨u, hu⟩ := (NormalizedCubicalChain.range_map_eq_supportedIn_range k
    (f := f.hom.comp (Q.prodLeft P.snd).map.hom)
    (hf.isInducing.comp (Q.prodLeft P.snd).isEmbedding_map.isInducing) n).symm ▸ hz₃
  rw [NormalizedCubicalChain.map_comp, LinearMap.comp_apply] at hu
  obtain rfl := NormalizedCubicalChain.map_injective k _ hf.injective n hu
  exact ConcreteCategory.congr_hom (cubicalChainComplex_condition_f k (Q.prodLeft P.snd) n) u

/-- The *relative cubical chains of a product of pairs*
$`P \times Q = (X \times Y, A \times Y \cup X \times B)`, for $`P = (X, A)` and $`Q = (Y, B)`: the
chains of $`X \times Y` modulo those supported in $`A \times Y` or in $`X \times B`, realized as the
cokernel of $`N(A \times Y, A \times B) \longrightarrow N(X \times Y, X \times B)`. -/
abbrev cubicalChainComplexProd : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel (cubicalChainComplexMap k (prodLeftMap (𝟙 Q) P.map))

/-- The sequence
$`N(A \times Y, A \times B) \longrightarrow N(X \times Y, X \times B) \longrightarrow N(P \times Q)`
of relative cubical chains. -/
abbrev cubicalChainComplexProdShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition (cubicalChainComplexMap k (prodLeftMap (𝟙 Q) P.map)))

/-- The sequence
$`0 \longrightarrow N(A \times Y, A \times B) \longrightarrow N(X \times Y, X \times B) \longrightarrow N(P \times Q) \longrightarrow 0`
is short exact. -/
theorem shortExact_cubicalChainComplexProdShortComplex :
    (P.cubicalChainComplexProdShortComplex k Q).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (mono_cubicalChainComplexMap_prodLeftMap k P Q) (by dsimp; infer_instance)

/-- A map of pairs $`(A \times Y, A \times B) \longrightarrow (X \times Y, X \times B)` followed by
a product of maps of pairs is the product of maps of pairs followed by the inclusion
$`(A' \times Y', A' \times B') \longrightarrow (X' \times Y', X' \times B')`. -/
private theorem cubicalChainComplexMap_prodLeftMap_comm {P' Q' : TopPair.{u}} (f : P ⟶ P')
    (g : Q ⟶ Q') :
    cubicalChainComplexMap k (prodLeftMap (𝟙 Q) P.map) ≫
        cubicalChainComplexMap k (prodLeftMap g (Hom.fst f)) =
      cubicalChainComplexMap k (prodLeftMap g (Hom.snd f)) ≫
        cubicalChainComplexMap k (prodLeftMap (𝟙 Q') P'.map) := by
  rw [← cubicalChainComplexMap_comp, ← cubicalChainComplexMap_comp, ← prodLeftMap_comp,
    ← prodLeftMap_comp, Category.id_comp, Category.comp_id, Hom.w]

/-- The map of relative cubical chains of products of pairs
$`N(P \times Q) \longrightarrow N(P' \times Q')` induced by maps of pairs
$`f : P \longrightarrow P'` and $`g : Q \longrightarrow Q'`. -/
def cubicalChainComplexProdMap {P' Q' : TopPair.{u}} (f : P ⟶ P') (g : Q ⟶ Q') :
    P.cubicalChainComplexProd k Q ⟶ P'.cubicalChainComplexProd k Q' :=
  cokernel.map _ _ (cubicalChainComplexMap k (prodLeftMap g (Hom.snd f)))
    (cubicalChainComplexMap k (prodLeftMap g (Hom.fst f)))
    (cubicalChainComplexMap_prodLeftMap_comm k P Q f g).symm

/-- The map of chains of products of pairs is induced by the map of relative chains
$`N(X \times Y, X \times B) \longrightarrow N(X' \times Y', X' \times B')`. -/
@[reassoc (attr := simp)]
theorem π_cubicalChainComplexProdMap {P' Q' : TopPair.{u}} (f : P ⟶ P') (g : Q ⟶ Q') :
    cokernel.π _ ≫ cubicalChainComplexProdMap k P Q f g =
      cubicalChainComplexMap k (prodLeftMap g (Hom.fst f)) ≫ cokernel.π _ := by
  simp [cubicalChainComplexProdMap]

/-- The identity maps of pairs induce the identity. -/
@[simp]
theorem cubicalChainComplexProdMap_id :
    cubicalChainComplexProdMap k P Q (𝟙 P) (𝟙 Q) = 𝟙 (P.cubicalChainComplexProd k Q) :=
  coequalizer.hom_ext (by simp)

/-- The induced maps of chains of products of pairs are functorial. -/
@[simp]
theorem cubicalChainComplexProdMap_comp {P' Q' P'' Q'' : TopPair.{u}} (f : P ⟶ P') (g : Q ⟶ Q')
    (f' : P' ⟶ P'') (g' : Q' ⟶ Q'') :
    cubicalChainComplexProdMap k P Q (f ≫ f') (g ≫ g') =
      cubicalChainComplexProdMap k P Q f g ≫ cubicalChainComplexProdMap k P' Q' f' g' :=
  coequalizer.hom_ext (by simp)

end TopPair
