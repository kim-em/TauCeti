/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Line
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Sphere
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Thom isomorphism for a product bundle

Let $`B` be a topological space and $`F` a finite-dimensional real normed space of dimension
$`r = \operatorname{finrank}(\mathbb{R}, F) \ge 0`. The product bundle $`B \times F \to B` has Thom
pair $`(B \times F, B \times (F \setminus \{0\}))` ({name}`TauCeti.prodThomPair`) and projection
$`\pi : B \times F \to B` ({name}`TauCeti.prodThomPairProj`). For a class
$`u \in H^r(B \times F, B \times (F \setminus \{0\}); K)` with coefficients in a commutative ring
$`K`, the map

$`H^p(B; M) \to H^{p+r}(B \times F, B \times (F \setminus \{0\}); M)`, $`a \mapsto \pi^* a \smile u`

({name}`TopPair.pullbackCup`) is the Thom map of $`u`. This file proves that it is bijective in
every degree and for every module of coefficients $`M` as soon as $`u` restricts on the fibre pair
$`(F, F \setminus \{0\})` over every point to a generator of $`H^r(F, F \setminus \{0\}; K) \cong K`
({forward}`TauCeti.bijective_pullbackCup_prodThomPair`), bundled as the $`K`-linear equivalence
{forward}`TauCeti.prodThomPairPullbackCupEquiv`. This is the Thom isomorphism over a single
trivializing open set, the case that the Mayer–Vietoris step
{name (scope := "TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.PullbackCup")}`TopCat.bijective_pullbackCupRestrict_union`
extends to unions of trivializing open sets.

For positive rank $`r = d + 1 \ge 1`, the proof first treats the class $`\delta \sigma`, where
$`\sigma \in H^d(B \times (F \setminus \{0\}); K)` is pulled back from the standard top class of
$`S^d` ({name}`TauCeti.prodThomPairPuncturedClass`) and $`\delta` is the connecting morphism of the
pair. The connecting morphism is linear over the cohomology of $`B \times F` up to sign
({name}`TopPair.singularCohomologyδ_singularCup`), and the cup product is graded commutative
({name}`TopCat.singularCup_gradedComm`), so

$`\pi^* a \smile \delta \sigma = (-1)^{p r} \delta(\sigma \smile \pi^* a)`

for $`a` of degree $`p`, and for a class $`\sigma` of any degree
({forward}`TauCeti.pullbackCup_prodThomPair_singularCohomologyδ`). The right-hand side is, up to
that sign, the equivalence {name}`TauCeti.prodThomPairSingularCohomologySphereEquiv` computed from
the cohomology of $`S^d \times B`, so the Thom map of $`\delta \sigma` is bijective. The same
identity applies in rank one to the class $`\sigma \in H^0(B \times (F \setminus \{0\}); K)` of the
positive side ({name}`TauCeti.prodThomPairPuncturedLineClass`), and identifies its Thom map with the
equivalence {name}`TauCeti.prodThomPairSingularCohomologyLineEquiv` computed from the two sides
({forward}`TauCeti.pullbackCup_prodThomPair_singularCohomologyδ_prodThomPairPuncturedLineClass`).
For rank $`0` ({forward_lean}`Subsingleton F`), $`B \times (F \setminus \{0\})` is empty and the
projection $`\pi : B \times F \to B` is a homeomorphism, so the preimage of
$`1 \in H^0(B \times F; K)` has bijective Thom map
({name}`TopPair.bijective_pullbackCup_of_isEmpty`).

A general class $`u` is then $`\pi^* c \smile v` for a unique $`c \in H^0(B; K)` and our model class
$`v`. Restricted to the fibre over $`b`, it is the value $`c(b)` times the restriction of $`v`;
since $`H^r(F, F \setminus \{0\}; K)` is one copy of $`K`, it can only generate if $`c(b)` is a
unit. A degree-zero class whose values are units is a unit for the cup product
({name}`TauCeti.exists_singularCup_eq_one`), and the Thom map of $`u` is that of $`v` composed with
the cup product by $`c`, which is then bijective
({name}`TauCeti.bijective_singularCup_left_of_singularCup_eq_one`).

## Main definitions and results

* {forward}`TauCeti.pullbackCup_prodThomPair_singularCohomologyδ`: the Thom map of $`\delta \sigma`
  is, up to the sign $`(-1)^{p r}`, the equivalence
  {name}`TauCeti.prodThomPairSingularCohomologySphereEquiv` (all positive ranks $`r = d + 1 \ge 1`).
* {forward}`TauCeti.pullbackCup_prodThomPair_singularCohomologyδ_prodThomPairPuncturedLineClass`: in
  rank one, the Thom map of $`\delta \sigma` for the class $`\sigma` of the positive side is, up to
  the sign $`(-1)^p`, the equivalence {name}`TauCeti.prodThomPairSingularCohomologyLineEquiv`.
* {forward}`TauCeti.bijective_pullbackCup_prodThomPair`: *the Thom isomorphism for a product bundle*
  of arbitrary finite rank $`r \ge 0`.
* {forward}`TauCeti.bijective_pullbackCup_prodThomPair_snd`:
  $`a \mapsto \pi^* a \smile \operatorname{pr}_2^* g` is bijective for any generator $`g` of
  $`H^r(F, F \setminus \{0\}; K)`.
* {forward}`TauCeti.prodThomPairPullbackCupEquiv`: the $`K`-linear equivalence
  $`H^p(B; M) \simeq_{K} H^m(B \times F, B \times (F \setminus \{0\}); M)` given by
  $`a \mapsto \pi^* a \smile u`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §10, Lemma 10.3 and Theorem 10.4.
* A. Hatcher, _Algebraic Topology_, Section 4.D, Theorem 4D.10.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module

universe w

namespace TauCeti

variable {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
  {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### The Thom map of $`\delta \sigma` -/

omit [NormedSpace ℝ F] in
/-- For any class $`\sigma \in H^q(B \times (F \setminus \{0\}); K)` with $`q + 1 = r`, the Thom map
$`a \mapsto \pi^* a \smile \delta \sigma` of the product bundle sends $`a \in H^p(B; M)` to
$`(-1)^{p r} \delta(\sigma \smile \pi^* a)`: the connecting morphism moves the cup product with
$`\pi^* a` past $`\delta`, and graded commutativity exchanges $`\pi^* a` and {lean}`σ`.
-/
private theorem pullbackCup_prodThomPair_singularCohomologyδ_eq_smul {q r : ℕ} (hq : q + 1 = r)
    {p n m : ℕ} (hn : q + p = n) (h : p + r = m)
    (σ : (prodThomPair B F).snd.singularCohomology (𝟙_ (ModuleCat.{w} K)) K
      (𝟙_ (ModuleCat.{w} K)) q)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (prodThomPair B F).pullbackCup M (prodThomPairProj B F) r p m h
        (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
          q r hq) σ) a =
      ((-1 : ℤ) ^ (p * r)) •
        ((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K M n m (by lia))
          ((prodThomPair B F).snd.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom
            q p n hn σ (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) p a)) := by
  subst hq
  -- The connecting morphism moves the cup product with `π^*a` past `δ`, up to `(-1)ᵖ`.
  have hδ := TopPair.singularCohomologyδ_singularCup K (prodThomPair B F)
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom (p := p) (q := q) (n := n) (q' := q + 1) (m := m)
    (by lia) rfl (by lia) h
    (TopCat.singularCohomologyMap (prodThomPairProj B F) p a) σ
  -- Graded commutativity exchanges `π^*a` and `σ`, up to `(-1)^(p q)`.
  have hcomm := TopCat.singularCup_gradedComm (prodThomPair B F).snd K
    (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (u' := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    (μ := (ρ_ M).hom) (μ' := (λ_ M).hom) (braiding_leftUnitor M) (p := p) (q := q)
    (n := n) (by lia)
    (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) p a) σ
  rw [← map_comp_prodThomPairProj, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    at hcomm ⊢
  rw [hcomm, map_zsmul, hδ, smul_smul, TopPair.pullbackCup_apply]
  -- The signs combine to `(-1)^(p (q + 1))` twice, which cancel.
  rw [smul_smul, mul_assoc, ← pow_add, show p * q + p = p * (q + 1) by ring, mul_smul,
    neg_one_pow_smul_neg_one_pow_smul]

omit [NormedSpace ℝ F] in
/-- The Thom map of $`\delta \sigma` is bijective in every degree as soon as
$`a \mapsto \delta(\sigma \smile \pi^* a)` is a linear equivalence {lean}`L`, since the Thom map is
{lean}`L` up to a sign. -/
private theorem bijective_pullbackCup_prodThomPair_singularCohomologyδ {q r : ℕ}
    (hq : q + 1 = r) {p n m : ℕ} (hn : q + p = n) (h : p + r = m)
    (σ : (prodThomPair B F).snd.singularCohomology (𝟙_ (ModuleCat.{w} K)) K
      (𝟙_ (ModuleCat.{w} K)) q)
    (L : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} K)) K M p ≃ₗ[K]
      (prodThomPair B F).singularCohomology (𝟙_ (ModuleCat.{w} K)) K M m)
    (hL : ∀ a, L a = ((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K M n m
      (by lia)) ((prodThomPair B F).snd.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ M).hom
        q p n hn σ (TopCat.singularCohomologyMap (prodThomPairPuncturedProj B F) p a))) :
    Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) r p m h
      (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
        q r hq) σ)) := by
  have hcomp : ⇑((prodThomPair B F).pullbackCup M (prodThomPairProj B F) r p m h
      (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
        q r hq) σ)) = (((-1 : ℤ) ^ (p * r)) • ·) ∘ L :=
    funext fun a ↦ (pullbackCup_prodThomPair_singularCohomologyδ_eq_smul M hq hn h σ a).trans
      (by rw [Function.comp_apply, hL])
  rw [hcomp]
  exact Function.Involutive.bijective (neg_one_pow_smul_neg_one_pow_smul _) |>.comp L.bijective

/-! ### The Thom map of the class pulled back from the sphere -/

section Sphere

variable {d : ℕ}

/-- *The Thom map of $`\delta \sigma`.* For a continuous linear equivalence
$`e : F \to \mathbb{R}^{d+1}` and the class {forward_lean}`σ = TauCeti.prodThomPairPuncturedClass`
of $`B \times (F \setminus \{0\})`, the Thom map $`a \mapsto \pi^* a \smile \delta \sigma` of the
product bundle sends $`a \in H^p(B; M)` to $`(-1)^{p (d + 1)} \delta(\sigma \smile \pi^* a)`, the
image of {lean}`a` under the equivalence {name}`TauCeti.prodThomPairSingularCohomologySphereEquiv`
up to that sign. -/
theorem pullbackCup_prodThomPair_singularCohomologyδ (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    {p m : ℕ} (h : p + (d + 1) = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (prodThomPair B F).pullbackCup M (prodThomPairProj B F) (d + 1) p m h
        (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
          d (d + 1)) (prodThomPairPuncturedClass K B e)) a =
      ((-1 : ℤ) ^ (p * (d + 1))) •
        prodThomPairSingularCohomologySphereEquiv M B e p m (by lia) a := by
  rw [prodThomPairSingularCohomologySphereEquiv_apply]
  exact pullbackCup_prodThomPair_singularCohomologyδ_eq_smul M rfl rfl h _ a

end Sphere

/-! ### The Thom map of the class of the positive side in rank one -/

section Line

/-- *The Thom map of $`\delta \sigma` in rank one.* For a continuous linear equivalence
$`e : F \to \mathbb{R}^1` and the class {forward_lean}`σ = TauCeti.prodThomPairPuncturedLineClass`
of the positive side of $`B \times (F \setminus \{0\})`, the Thom map
$`a \mapsto \pi^* a \smile \delta \sigma` of the product line bundle sends $`a \in H^p(B; M)` to
$`(-1)^p \delta(\sigma \smile \pi^* a)`, the image of {lean}`a` under the equivalence
{name}`TauCeti.prodThomPairSingularCohomologyLineEquiv` up to that sign. -/
theorem pullbackCup_prodThomPair_singularCohomologyδ_prodThomPairPuncturedLineClass
    (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) {p m : ℕ} (h : p + 1 = m)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (prodThomPair B F).pullbackCup M (prodThomPairProj B F) 1 p m h
        (((prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K))
          0 1) (prodThomPairPuncturedLineClass K B e)) a =
      ((-1 : ℤ) ^ p) • prodThomPairSingularCohomologyLineEquiv M B e p m h a := by
  rw [pullbackCup_prodThomPair_singularCohomologyδ_eq_smul M (zero_add 1) (zero_add p) h, mul_one,
    prodThomPairSingularCohomologyLineEquiv_apply]

end Line

/-! ### Rank zero -/

section RankZero

omit [NormedSpace ℝ F] in
/-- In rank $`0` ({lean}`Subsingleton F`), $`B \times (F \setminus \{0\})` is empty, so the class in
$`H^0(B \times F, \emptyset; K)` corresponding to $`1 \in H^0(B \times F; K)` has a bijective Thom
map in every degree and for every module of coefficients. -/
private theorem exists_forall_bijective_pullbackCup_prodThomPair_of_subsingleton [Subsingleton F] :
    ∃ v : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0,
      ∀ (M : ModuleCat.{w} K) (p m : ℕ) (h : p + 0 = m),
        Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) 0 p m h v) := by
  have : IsEmpty (prodThomPair B F).snd := ⟨fun x ↦ x.property (Subsingleton.elim _ _)⟩
  have hπ : ⇑(prodThomPairProj B F) = Prod.fst := funext (prodThomPairProj_apply F)
  have : IsIso (prodThomPairProj B F) := TopCat.isIso_of_bijective_of_isOpenMap _
    (hπ ▸ ⟨fun x y hxy ↦ Prod.ext hxy (Subsingleton.elim _ _), fun b ↦ ⟨(b, 0), rfl⟩⟩)
    (hπ ▸ isOpenMap_fst)
  refine ⟨inv ((prodThomPair B F).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K
      (𝟙_ (ModuleCat.{w} K)) 0) (prodThomPair B F).fst.singularCohomologyZeroOne,
    fun M p m h ↦ TopPair.bijective_pullbackCup_of_isEmpty _ _ _ (fun x ↦ ?_) M h⟩
  rw [IsIso.inv_hom_id_apply, singularCohomologyZeroEval_singularCohomologyZeroOne]
  exact isUnit_one

end RankZero

/-! ### The Thom map of a general class -/

omit [NormedSpace ℝ F] in
/-- On the fibre over {lean}`b`, the class $`\pi^* c \smile v` restricts to the value of {lean}`c`
at {lean}`b` times the restriction of {lean}`v`. -/
private theorem singularCohomologyMap_prodThomPairFiberMap_pullbackCup {r : ℕ} (b : B)
    (v : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)
    (c : (TopCat.of B).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 0) :
    TopPair.singularCohomologyMap (prodThomPairFiberMap F b) r
        ((prodThomPair B F).pullbackCup (ModuleCat.of K K) (prodThomPairProj B F) r 0 r
          (zero_add r) v c) =
      singularCohomologyZeroEval b c •
        TopPair.singularCohomologyMap (prodThomPairFiberMap F b) r v := by
  have hg : TopPair.Hom.fst (prodThomPairFiberMap F b) ≫ prodThomPairProj B F =
      TopCat.const (X := (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).fst)
        (Y := TopCat.of B) b ≫ 𝟙 _ :=
    TopCat.ext fun x ↦
      (congrArg (prodThomPairProj B F) (prodThomPairFiberMap_fst_apply F b x)).trans
        (prodThomPairProj_apply F (b, x))
  rw [← TopPair.pullbackCup_naturality (prodThomPairFiberMap F b) _ (prodThomPairProj B F) (𝟙 _)
      hg, TopCat.singularCohomologyMap_id,
    ConcreteCategory.id_apply, TopPair.pullbackCup_apply,
    singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul, map_smul,
    LinearMap.smul_apply, TopCat.singularCohomologyZeroOne_def,
    TopPair.singularCup_constSingularCocycle_left K _ (η := 𝟙 _) (by monoidal) (by monoidal)]

/-- For every finite rank $`r \ge 0`, the product bundle has a class whose Thom map is bijective in
every degree and for every module of coefficients ($`1` for $`r = 0`, and $`\delta \sigma` for
$`r = d + 1`). -/
private theorem exists_forall_bijective_pullbackCup_prodThomPair [FiniteDimensional ℝ F] :
    ∃ v : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
        (finrank ℝ F),
      ∀ (M : ModuleCat.{w} K) (p m : ℕ) (h : p + finrank ℝ F = m),
        Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h v) := by
  generalize hr : finrank ℝ F = r
  rcases r with _ | d
  · have : Subsingleton F := Module.finrank_zero_iff.1 hr
    exact exists_forall_bijective_pullbackCup_prodThomPair_of_subsingleton
  · obtain ⟨e⟩ : Nonempty (F ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :=
      ⟨ContinuousLinearEquiv.ofFinrankEq (hr.trans finrank_euclideanSpace_fin.symm)⟩
    exact ⟨_, fun M p m h ↦ bijective_pullbackCup_prodThomPair_singularCohomologyδ M rfl rfl h _
      (prodThomPairSingularCohomologySphereEquiv M B e p m (by lia))
      (prodThomPairSingularCohomologySphereEquiv_apply M e p m (by lia))⟩

/-- *The Thom isomorphism for a product bundle.* Let {lean}`F` be a finite-dimensional real normed
space of dimension $`r = \operatorname{finrank}(\mathbb{R}, F) \ge 0`, and let
$`u \in H^r(B \times F, B \times (F \setminus \{0\}); K)` restrict on the fibre pair
$`(F, F \setminus \{0\})` over every point of {lean}`B` to a generator of the {lean}`K`-module
$`H^r(F, F \setminus \{0\}; K)`. Then for every {lean}`K`-module {lean}`M` and every degree
{lean}`p`, the Thom map $`H^p(B; M) \to H^{p+r}(B \times F, B \times (F \setminus \{0\}); M)`,
$`a \mapsto \pi^* a \smile u`, is bijective. -/
theorem bijective_pullbackCup_prodThomPair [FiniteDimensional ℝ F]
    (u : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F))
    (hu : ∀ b, Submodule.span K
      {TopPair.singularCohomologyMap (prodThomPairFiberMap F b) (finrank ℝ F) u} = ⊤)
    {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h u) := by
  obtain ⟨v, hv⟩ := exists_forall_bijective_pullbackCup_prodThomPair (B := B) (F := F) (K := K)
  -- `u = π^*c ⌣ v` for a degree-zero class `c`, since the Thom map of `v` is onto in degree `0`.
  obtain ⟨c, rfl⟩ := (hv (ModuleCat.of K K) 0 _ (zero_add _)).2 u
  -- The values of `c` are units: on the fibre over `b`, `u` is `c(b)` times the restriction of
  -- `v`, and generates the local cohomology `Hʳ(F, F ∖ {0}; K) ≅ K`.
  have hc (b : B) : IsUnit (singularCohomologyZeroEval b c) := by
    have hb := congrArg (Submodule.map (singularCohomologyComplSingletonFinrankEquivSelf
      (ModuleCat.of K K) (OpenPartialHomeomorph.refl F) (Set.mem_univ 0)).toLinearMap) (hu b)
    rw [Submodule.map_span, Set.image_singleton,
      singularCohomologyMap_prodThomPairFiberMap_pullbackCup, LinearEquiv.coe_toLinearMap,
      map_smul, Submodule.map_top, LinearEquiv.range] at hb
    exact isUnit_of_mul_isUnit_left (Ideal.span_singleton_eq_top.1 hb)
  obtain ⟨c', hcc', -⟩ := exists_singularCup_eq_one c hc
  -- So the Thom map of `u` is that of `v` after the bijective cup product with `c`.
  have hcomp : ⇑((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h
      ((prodThomPair B F).pullbackCup (ModuleCat.of K K) (prodThomPairProj B F) _ 0 _
        (zero_add _) v c)) =
      ⇑((prodThomPair B F).pullbackCup M (prodThomPairProj B F) _ p m h v) ∘ fun a ↦
        (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p 0 p rfl a c :=
    funext (TopPair.pullbackCup_pullbackCup _ _ (add_zero p) (zero_add _) h h v c)
  rw [hcomp]
  exact (hv M p m h).comp (bijective_singularCup_left_of_singularCup_eq_one hcc' M p)

/-- *The Thom map of $`\operatorname{pr}_2^* g` on a product bundle is bijective.* For any generator
{lean}`g` of $`H^r(F, F \setminus \{0\}; K)`, $`r = \operatorname{finrank}(\mathbb{R}, F)`, the map
$`a \mapsto \pi^* a \smile \operatorname{pr}_2^* g` is bijective from $`H^p(B; M)` to
$`H^m(B \times F, B \times (F \setminus \{0\}); M)` whenever $`p + r = m`. -/
theorem bijective_pullbackCup_prodThomPair_snd [FiniteDimensional ℝ F]
    {g : (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ F)} (hg : Submodule.span K {g} = ⊤)
    {p m : ℕ} (h : p + finrank ℝ F = m) :
    Function.Bijective ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) (finrank ℝ F) p m h
      (TopPair.singularCohomologyMap (prodThomPairSnd B F) (finrank ℝ F) g)) :=
  bijective_pullbackCup_prodThomPair M _ (fun b ↦ by
    rw [← TopPair.singularCohomologyMap_comp_apply, prodThomPairFiberMap_comp_prodThomPairSnd,
      TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply]
    exact hg) h

variable (B F) in
/-- *The Thom isomorphism for a product bundle*, bundled as a {lean}`K`-linear equivalence
$`H^p(B; M) \simeq_{K} H^m(B \times F, B \times (F \setminus \{0\}); M)`,
$`a \mapsto \pi^* a \smile u`, for any fibrewise-generating class
$`u \in H^r(B \times F, B \times (F \setminus \{0\}); K)`
($`r = \operatorname{finrank}(\mathbb{R}, F)`). -/
def prodThomPairPullbackCupEquiv [FiniteDimensional ℝ F]
    (p m : ℕ) (h : p + finrank ℝ F = m := by lia)
    (u : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F))
    (hu : ∀ b : B, Submodule.span K
      {TopPair.singularCohomologyMap (prodThomPairFiberMap F b) (finrank ℝ F) u} = ⊤) :
    (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p ≃ₗ[K]
      (prodThomPair B F).singularCohomology (ModuleCat.of K K) K M m :=
  LinearEquiv.ofBijective
    ((prodThomPair B F).pullbackCup M (prodThomPairProj B F) (finrank ℝ F) p m h u)
    (bijective_pullbackCup_prodThomPair M u hu h)

/-- {name}`TauCeti.prodThomPairPullbackCupEquiv` applies {name}`TopPair.pullbackCup` along
{name}`TauCeti.prodThomPairProj`. -/
@[simp]
theorem prodThomPairPullbackCupEquiv_apply [FiniteDimensional ℝ F]
    (p m : ℕ) (h : p + finrank ℝ F = m)
    (u : (prodThomPair B F).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (finrank ℝ F))
    (hu : ∀ b : B, Submodule.span K
      {TopPair.singularCohomologyMap (prodThomPairFiberMap F b) (finrank ℝ F) u} = ⊤)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    prodThomPairPullbackCupEquiv M B F p m h u hu a =
      (prodThomPair B F).pullbackCup M (prodThomPairProj B F) (finrank ℝ F) p m h u a :=
  (rfl)

end TauCeti
