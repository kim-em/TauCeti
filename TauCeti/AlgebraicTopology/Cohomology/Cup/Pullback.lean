/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.AlgebraicTopology.Cohomology.Point
import scripts.DocRoles

set_option doc.verso true

/-!
# The cup product with a relative class after pulling back

Let $`P = (X, A)` be a topological pair, $`g : X \longrightarrow Z` a map and $`u \in H^n(X, A; K)`
a relative class with coefficients in a commutative ring $`K`. This file defines the map

$`H^p(Z; M) \longrightarrow H^m(X, A; M)`,  $`a \mapsto g^*a \smile u`,  $`p + n = m`,

({forward}`TopPair.pullbackCup`), the pull-back along $`g` followed by the cup product of absolute
and relative cohomology ({name}`TopPair.singularCup`), for any $`K`-module of coefficients $`M`, and
proves that it is natural in maps of pairs ({forward}`TopPair.pullbackCup_naturality`). It sends the
unit $`1 \in H^0(Z; K)` to $`u` ({forward}`TopPair.pullbackCup_one`), the map of a class
$`g^*c \smile v` is that of $`v` composed with the cup product with $`c`
({forward}`TopPair.pullbackCup_pullbackCup`), and its bijectivity is invariant under isomorphisms
({forward}`TopPair.bijective_pullbackCup_iff_of_isIso`). When the subspace $`A` is empty and $`g` is
an isomorphism, it is bijective for every class $`u \in H^0(X, \emptyset; K)` whose image in
$`H^0(X; K)` has a unit value at every point ({forward}`TopPair.bijective_pullbackCup_of_isEmpty`):
this is the Thom isomorphism in rank zero, where a vector bundle has no nonzero vectors. For the
Thom pair $`(E, E_0)` of a vector bundle and its projection, it is the Thom map
{name (scope := "TauCeti.Topology.VectorBundle.Thom.Isomorphism")}`TauCeti.thomMap`, which the Thom
isomorphism asserts to be bijective when $`u` is a Thom class.

For a map $`\pi : X \longrightarrow Y`, a subset $`Z \subseteq X` and a subset $`S \subseteq Y`,
restricting $`u \in H^n(X, Z)` to the pair $`(\pi^{-1} S, \pi^{-1} S \cap Z)` and $`\pi` to
$`\pi^{-1} S \longrightarrow S` gives the map over $`S` ({forward}`TopCat.pullbackCupRestrict`). It
is natural in $`S` ({forward}`TopCat.pullbackCupRestrict_naturality`), over the empty subset it is
trivially bijective ({forward}`TopCat.bijective_pullbackCupRestrict_empty`), and over the whole base
it is bijective exactly when $`a \mapsto \pi^*a \smile u` is
({forward}`TopCat.bijective_pullbackCupRestrict_univ_iff`). For a vector bundle and $`Z` its nonzero
vectors, this pair is the Thom pair $`(E|_S, E_0|_S)` of the restriction of the bundle to $`S`.

## Main definitions and results

* {forward}`TopPair.pullbackCup`: the map $`a \mapsto g^*a \smile u`, bilinear in $`u` and $`a`.
* {forward}`TopPair.pullbackCup_naturality`: its naturality in maps of pairs.
* {forward}`TopPair.pullbackCup_one`: $`1 \mapsto u`.
* {forward}`TopPair.pullbackCup_pullbackCup`: the map of $`g^*c \smile v` is that of $`v` after
  $`a \mapsto a \smile c`.
* {forward}`TopPair.bijective_pullbackCup_iff_of_isIso`: invariance of bijectivity under
  isomorphisms.
* {forward}`TopPair.bijective_pullbackCup_of_isEmpty`: bijectivity for an empty subspace, an
  isomorphism $`g` and a degree-zero class with unit values.
* {forward}`TopCat.pullbackCupRestrict`: the map over a subset of the base.
* {forward}`TopCat.pullbackCupRestrict_naturality`: its naturality in the subset.
* {forward}`TopCat.bijective_pullbackCupRestrict_empty`: over the empty subset it is bijective.
* {forward}`TopCat.bijective_pullbackCupRestrict_univ_iff`: over the whole base it is
  $`a \mapsto \pi^*a \smile u`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe w

namespace TopPair

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- For a pair $`P = (X, A)`, a map $`g : X \longrightarrow Z` and a class $`u \in H^n(X, A; K)`,
the map $`H^p(Z; M) \longrightarrow H^m(X, A; M)`, $`a \mapsto g^*a \smile u`, $`p + n = m`, as a
{lean}`K`-bilinear map of $`u` and $`a`. The chain coefficients are {lean}`K`, and the pairing of
values is the right unitor $`M \otimes K \cong M`. -/
def pullbackCup (P : TopPair.{w}) {Z : TopCat.{w}} (g : P.fst ⟶ Z) (n p m : ℕ) (h : p + n = m) :
    P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n →ₗ[K]
      Z.singularCohomology (ModuleCat.of K K) K M p →ₗ[K]
        P.singularCohomology (ModuleCat.of K K) K M m :=
  (P.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p n m h ∘ₗ
    (TopCat.singularCohomologyMap g p).hom).flip

variable {M}

/-- The map $`a \mapsto g^*a \smile u` is the cup product of the pull-back of {lean}`a` with
{lean}`u`. -/
theorem pullbackCup_apply (P : TopPair.{w}) {Z : TopCat.{w}} (g : P.fst ⟶ Z) {n p m : ℕ}
    (h : p + n = m) (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : Z.singularCohomology (ModuleCat.of K K) K M p) :
    P.pullbackCup M g n p m h u a =
      P.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p n m h
        (TopCat.singularCohomologyMap g p a) u :=
  (rfl)

/-- *Naturality of $`a \mapsto g^*a \smile u`.* For a map of pairs $`\varphi : P \longrightarrow P'`
and maps {lean}`g : P.fst ⟶ Z`, {lean}`g' : P'.fst ⟶ Z'` and $`f : Z \longrightarrow Z'` with
$`\varphi \gg g' = g \gg f` on the ambient spaces,
$`g^*(f^*a) \smile \varphi^*u = \varphi^*(g'^*a \smile u)`. -/
theorem pullbackCup_naturality {P P' : TopPair.{w}} (φ : P ⟶ P') {Z Z' : TopCat.{w}}
    (g : P.fst ⟶ Z) (g' : P'.fst ⟶ Z') (f : Z ⟶ Z') (hg : Hom.fst φ ≫ g' = g ≫ f) {n p m : ℕ}
    (h : p + n = m) (u : P'.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : Z'.singularCohomology (ModuleCat.of K K) K M p) :
    P.pullbackCup M g n p m h (TopPair.singularCohomologyMap φ n u)
        (TopCat.singularCohomologyMap f p a) =
      TopPair.singularCohomologyMap φ m (P'.pullbackCup M g' n p m h u a) := by
  rw [pullbackCup_apply, pullbackCup_apply, ← TopPair.singularCup_naturality,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← hg,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  -- The two sides agree up to how the module morphisms are coerced to functions.
  rfl

/-- *$`a \mapsto g^*a \smile u` sends $`1` to {lean}`u`*: the image of the class of the constant
$`0`-cocycle with value $`1 \in K` is {lean}`u`. -/
@[simp]
theorem pullbackCup_one (P : TopPair.{w}) {Z : TopCat.{w}} (g : P.fst ⟶ Z) {n : ℕ}
    (h : 0 + n = n) (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    P.pullbackCup (ModuleCat.of K K) g n 0 n h u
        ((Z.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ 0
          (Z.constSingularCocycle K (𝟙 (ModuleCat.of K K)))) = u := by
  rw [pullbackCup_apply]
  refine (congrArg (fun x ↦ P.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
    (ρ_ (ModuleCat.of K K)).hom 0 n n h x u)
    (TopCat.singularCohomologyMap_homologyπ_constSingularCocycle g K
      (𝟙 (ModuleCat.of K K)))).trans ?_
  exact P.singularCup_constSingularCocycle_left K (η := 𝟙 _) (by monoidal) (by monoidal) h u

/-- *$`a \mapsto g^*a \smile u` for a product of classes*: the map of the class $`g^*c \smile v`
sends {lean}`a` to the map of {lean}`v` at $`a \smile c`, that is
$`g^*a \smile (g^*c \smile v) = g^*(a \smile c) \smile v`. -/
theorem pullbackCup_pullbackCup (P : TopPair.{w}) {Z : TopCat.{w}} (g : P.fst ⟶ Z) {p q n r s m : ℕ}
    (hpq : p + q = n) (hqr : q + r = s) (h : p + s = m) (h' : n + r = m)
    (v : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (c : Z.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q)
    (a : Z.singularCohomology (ModuleCat.of K K) K M p) :
    P.pullbackCup M g s p m h (P.pullbackCup (ModuleCat.of K K) g r q s hqr v c) a =
      P.pullbackCup M g r n m h' v
        (Z.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p q n hpq a c) := by
  rw [pullbackCup_apply, pullbackCup_apply, pullbackCup_apply, ← TopCat.singularCup_naturality,
    TopPair.singularCup_assoc K _ (u₁₂ := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
      (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (u₂₃ := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
      (u' := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (μ₁₂ := (ρ_ M).hom) (μ := (ρ_ M).hom)
      (μ₂₃ := (ρ_ (ModuleCat.of K K)).hom) (μ' := (ρ_ M).hom) (by monoidal) (by monoidal)
      hpq h' hqr h]
  -- The middle class `g^*c ⌣ v` is typed with coefficients `𝟙_ (ModuleCat K)` by
  -- `singularCup_assoc` and with `ModuleCat.of K K` by `pullbackCup`; the two coefficient objects,
  -- and the instance paths reaching them, agree only after unfolding `𝟙_`.
  rfl

/-- Bijectivity of $`a \mapsto g^*a \smile u` is invariant under isomorphisms
$`\varphi : P \longrightarrow P'` of pairs and $`f : Z \longrightarrow Z'` of targets with
$`\varphi \gg g' = g \gg f` on the ambient spaces. -/
theorem bijective_pullbackCup_iff_of_isIso {P P' : TopPair.{w}} (φ : P ⟶ P') {Z Z' : TopCat.{w}}
    {g : P.fst ⟶ Z} {g' : P'.fst ⟶ Z'} (f : Z ⟶ Z') [IsIso φ] [IsIso f]
    (hg : Hom.fst φ ≫ g' = g ≫ f) {n p m : ℕ} (h : p + n = m)
    (u : P'.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    Function.Bijective (P.pullbackCup M g n p m h (TopPair.singularCohomologyMap φ n u)) ↔
      Function.Bijective (P'.pullbackCup M g' n p m h u) := by
  have hf : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) f p) :=
    ((TauCeti.singularCohomologyFunctor _ K _ p).mapIso (asIso f).op).toLinearEquiv.bijective
  have hφ : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := M) φ m) :=
    ((TopPair.singularCohomologyFunctor _ K _ m).mapIso (asIso φ).op).toLinearEquiv.bijective
  have hc : ⇑(P.pullbackCup M g n p m h (TopPair.singularCohomologyMap φ n u)) ∘
      TopCat.singularCohomologyMap f p =
        TopPair.singularCohomologyMap φ m ∘ P'.pullbackCup M g' n p m h u :=
    funext fun a ↦ pullbackCup_naturality φ g g' f hg h u a
  constructor
  · intro h'
    have := h'.comp hf
    rw [hc] at this
    exact (Function.Bijective.of_comp_iff' hφ _).1 this
  · intro h'
    have := hφ.comp h'
    rw [← hc] at this
    exact (Function.Bijective.of_comp_iff _ hf).1 this

/-- *$`a \mapsto g^*a \smile u` for a pair with empty subspace.* Let $`P = (X, \emptyset)`, let
$`g : X \longrightarrow Z` be an isomorphism, and let the image of $`u \in H^0(X, \emptyset; K)` in
$`H^0(X; K)` have a unit value at every point. Then $`a \mapsto g^*a \smile u` is a bijection
$`H^p(Z; M) \cong H^p(X, \emptyset; M)` for every {lean}`K`-module {lean}`M` and every degree
{lean}`p`. -/
theorem bijective_pullbackCup_of_isEmpty (P : TopPair.{w}) [IsEmpty P.snd] {Z : TopCat.{w}}
    (g : P.fst ⟶ Z) [IsIso g] (u : P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0)
    (hu : ∀ x, IsUnit (TauCeti.singularCohomologyZeroEval x
      (P.singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) 0 u)))
    (M : ModuleCat.{w} K) {p m : ℕ} (h : p + 0 = m) :
    Function.Bijective (P.pullbackCup M g 0 p m h u) := by
  obtain rfl : p = m := h
  -- After `Hᵖ(X, ∅) ≅ Hᵖ(X)`, the map is the pull-back along the isomorphism `g` followed by the
  -- cup product with the image of `u`, whose values are units.
  have hcup := TauCeti.bijective_singularCup_left_of_forall_isUnit M
    (P.singularCohomologyπ _ K _ 0 u) hu p
  have hπ := ConcreteCategory.bijective_of_isIso (P.singularCohomologyπ (ModuleCat.of K K) K M p)
  have hpull := ConcreteCategory.bijective_of_isIso
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K M p).map g.op)
  have e : ⇑(P.singularCohomologyπ (ModuleCat.of K K) K M p) ∘
      ⇑(P.pullbackCup M g 0 p p (add_zero p) u) =
      (fun a ↦ P.fst.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p 0 p rfl a
        (P.singularCohomologyπ _ K _ 0 u)) ∘ ⇑(TopCat.singularCohomologyMap g p) := by
    funext a
    rw [Function.comp_apply, pullbackCup_apply, singularCohomologyπ_singularCup]
    -- The two sides differ only in the proof of `p + 0 = p`.
    rfl
  rw [← Function.Bijective.of_comp_iff' hπ, e]
  exact hcup.comp hpull

end TopPair

namespace TopCat

variable {K : Type w} [CommRing K] {X Y : TopCat.{w}} (π : X ⟶ Y) (Z : Set X)
  (M : ModuleCat.{w} K)

/-- The map $`a \mapsto \pi^*a \smile u` over a subset {lean}`S` of the base: the map
{name}`TopPair.pullbackCup` of the restriction of $`u \in H^n(X, Z)` to the pair
$`(\pi^{-1} S, \pi^{-1} S \cap Z)` and of the restriction $`\pi^{-1} S \longrightarrow S` of
{lean}`π`, from $`H^p(S; M)` to $`H^m(\pi^{-1} S, \pi^{-1} S \cap Z; M)`. -/
def pullbackCupRestrict (S : Set Y) (n p m : ℕ) (h : p + n = m) :
    (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n →ₗ[K]
      (of S).singularCohomology (ModuleCat.of K K) K M p →ₗ[K]
        (TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)).singularCohomology
          (ModuleCat.of K K) K M m :=
  (TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)).pullbackCup M
      (ofHom (π.hom.restrictPreimage S)) n p m h ∘ₗ
    (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z S) n).hom

/-- The map over {lean}`S` is {name}`TopPair.pullbackCup` composed with the restriction to the pair
over {lean}`S`. -/
theorem pullbackCupRestrict_def (S : Set Y) (n p m : ℕ) (h : p + n = m) :
    pullbackCupRestrict π Z M S n p m h =
      (TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)).pullbackCup M
          (ofHom (π.hom.restrictPreimage S)) n p m h ∘ₗ
        (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z S) n).hom :=
  (rfl)

/-- The map over {lean}`S` of {lean}`u` is {name}`TopPair.pullbackCup` of the restriction of
{lean}`u` to the pair over {lean}`S`. -/
theorem pullbackCupRestrict_apply (S : Set Y) {n p m : ℕ} (h : p + n = m)
    (u : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    pullbackCupRestrict π Z M S n p m h u =
      (TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S)).pullbackCup M
        (ofHom (π.hom.restrictPreimage S)) n p m h
        (TopPair.singularCohomologyMap (restrictPreimagePairMap π Z S) n u) :=
  (rfl)

/-- *Naturality of the map over a subset of the base in the subset.* For $`S \subseteq T`, the map
over {lean}`S` of {lean}`u` at the restriction of $`a \in H^p(T; M)` to {lean}`S` is the restriction
to the pair over {lean}`S` of the map over {lean}`T` of {lean}`u` at {lean}`a`. -/
theorem pullbackCupRestrict_naturality {S T : Set Y} (hST : S ⊆ T) {n p m : ℕ} (h : p + n = m)
    (u : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : (of T).singularCohomology (ModuleCat.of K K) K M p) :
    pullbackCupRestrict π Z M S n p m h u
        (TopCat.singularCohomologyMap (ofHom (ContinuousMap.inclusion hST)) p a) =
      TopPair.singularCohomologyMap (TopPair.ofInclusionMap
        (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S) Set.inter_subset_left
        (ContinuousMap.inclusion (Set.preimage_mono hST)) fun _ hx ↦ ⟨hST hx.1, hx.2⟩) m
        (pullbackCupRestrict π Z M T n p m h u a) := by
  have hg : TopPair.Hom.fst (TopPair.ofInclusionMap
      (Set.inter_subset_left : π ⁻¹' S ∩ Z ⊆ π ⁻¹' S) Set.inter_subset_left
      (ContinuousMap.inclusion (Set.preimage_mono hST)) fun _ hx ↦ ⟨hST hx.1, hx.2⟩) ≫
        ofHom (π.hom.restrictPreimage T) =
      ofHom (π.hom.restrictPreimage S) ≫ ofHom (ContinuousMap.inclusion hST) :=
    TopCat.ext fun x ↦ Subtype.ext (congrArg (fun y : ↥(π ⁻¹' T) ↦ π y.val)
      (TopPair.ofInclusionMap_fst_apply _ _ x))
  rw [pullbackCupRestrict_apply, pullbackCupRestrict_apply,
    ← ofInclusionMap_inclusion_comp_restrictPreimagePairMap π Z hST,
    TopPair.singularCohomologyMap_comp_apply, TopPair.pullbackCup_naturality _ _ _ _ hg]

/-- *The empty base case for {name}`TopCat.pullbackCupRestrict`*: over the empty subset
$`\emptyset \subseteq Y`, both $`H^p(\emptyset; M)` and
$`H^m(\pi^{-1} \emptyset, \pi^{-1} \emptyset \cap Z; M)` vanish, so
{name}`TopCat.pullbackCupRestrict` is bijective in every degree. -/
theorem bijective_pullbackCupRestrict_empty {n p m : ℕ} (h : p + n = m)
    (u : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    Function.Bijective (pullbackCupRestrict π Z M (∅ : Set Y) n p m h u) := by
  let P := TopPair.ofInclusion (Set.inter_subset_left : π ⁻¹' (∅ : Set Y) ∩ Z ⊆ π ⁻¹' (∅ : Set Y))
  have : IsEmpty P.fst := ⟨fun x ↦ x.property⟩
  have : IsEmpty P.snd := ⟨fun x ↦ x.property.1⟩
  have : Subsingleton ((of (∅ : Set Y)).singularCohomology (ModuleCat.of K K) K M p) :=
    ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of K K) K M (of (∅ : Set Y)) p)
  have : Subsingleton (P.singularCohomology (ModuleCat.of K K) K M m) :=
    ModuleCat.subsingleton_of_isZero
      ((TauCeti.isZero_singularCohomology_of_isEmpty (ModuleCat.of K K) K M P.fst m).of_iso
        (asIso (P.singularCohomologyπ (ModuleCat.of K K) K M m)))
  exact Function.bijective_of_subsingleton' _

/-- Over the whole base, the map over $`S` of {lean}`u` is bijective exactly when
$`a \mapsto \pi^*a \smile u` is.
-/
theorem bijective_pullbackCupRestrict_univ_iff {n p m : ℕ} (h : p + n = m)
    (u : (TopPair.ofSubset Z).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n) :
    Function.Bijective (pullbackCupRestrict π Z M Set.univ n p m h u) ↔
      Function.Bijective ((TopPair.ofSubset Z).pullbackCup M π n p m h u) := by
  have := isIso_restrictPreimagePairMap π Z (S := Set.univ) fun _ ↦ Set.mem_univ _
  rw [pullbackCupRestrict_apply]
  exact TopPair.bijective_pullbackCup_iff_of_isIso (restrictPreimagePairMap π Z Set.univ)
    (isoOfHomeo (Homeomorph.Set.univ Y)).hom
    (TopCat.ext fun x ↦ congrArg π (restrictPreimagePairMap_fst_apply π Z Set.univ x)) h u

end TopCat
