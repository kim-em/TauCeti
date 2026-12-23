/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Nerve
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Nerve
import TauCeti.AlgebraicTopology.SimplicialSet.Discrete
import TauCeti.CategoryTheory.ComposableArrows.Basic
import TauCeti.CategoryTheory.FiberedCategory.HomLift
import scripts.DocRoles

set_option doc.verso true

/-!
# Nerves of categories of operators are $`\infty`-operads

A functor $`F : E \to \mathrm{Fin}_*` to the category {name}`TauCeti.FinPointed` of finite pointed
sets gives a map of nerves $`\operatorname{nerveMap}(F) : N(E) \longrightarrow N(\mathrm{Fin}_*)`.
This file gives conditions on $`F` under which this map is an $`\infty`-operad
({forward}`SSet.InfinityOperad.of_nerveMap`). They apply to the categories of operators of the
associative operad and of the operad $`\mathrm{LM}` of left modules
({module -checked}`TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Assoc` and
{module -checked}`TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.LM`).

The conditions on $`F` are the ordinary counterparts of the axioms of an $`\infty`-operad:

1. every inert map $`F(x) \longrightarrow n` lifts to a strongly coCartesian morphism with source
   $`x`;
2. every family of objects $`c_i` over $`\langle1\rangle` is the family of targets of strongly
   coCartesian lifts $`y \longrightarrow c_i` of the inert projections
   $`\rho i : \langle n\rangle \longrightarrow \langle1\rangle`;
3. for every family $`\varphi_i : y \longrightarrow c_i` of strongly coCartesian lifts of the
   projections $`\rho i`, every object $`x` and every map $`e : F(x) \longrightarrow F(y)`,
   postcomposition with the $`\varphi_i` is a bijection from the morphisms $`x \longrightarrow y`
   over $`e` to the families of morphisms $`x \longrightarrow c_i` over $`e \gg \rho i`.

The nerve of a category is an $`\infty`-category whose right mapping spaces are discrete
({name}`SSet.rightMappingSpace.constEdgeIso`), so the Segal maps of $`\operatorname{nerveMap}(F)`
are maps between discrete simplicial sets, and they are isomorphisms as soon as they are bijective
on vertices, which is condition 3. Strongly coCartesian morphisms give coCartesian edges of the
nerve ({name}`CategoryTheory.nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian`), which gives the
lifts. Conversely, coCartesian edges of a nerve give strongly coCartesian morphisms
({name}`CategoryTheory.nerve.isStronglyCocartesian_of_isCoCartesian_edgeMk`), so condition 3 applies
to every family of coCartesian projection lifts in the operad axiom.

## Main results

* {forward}`SSet.InfinityOperad.of_nerveMap`: a functor to $`\mathrm{Fin}_*` satisfying the three
  conditions above has an $`\infty`-operad as its nerve.
* {forward}`CategoryTheory.nerve.isCoCartesian_of_inert`: if the morphisms over inert maps are
  strongly coCartesian, then the edges of the nerve over inert maps are coCartesian.

## References

* J. Lurie, _Higher Algebra_, §2.1.1 (the nerve of the category of operators of a colored operad
  is an $`\infty`-operad).
-/

public section

universe u

open CategoryTheory Functor Limits HomotopicalAlgebra Opposite Simplicial TauCeti

namespace SSet

variable {E : Type u} [SmallCategory E]

/-! ### The criterion -/

namespace InfinityOperad

variable (F : E ⥤ FinPointed.{u})

/-- On vertices, the Segal map of the nerve of {lean}`F` is postcomposition of morphisms of
{lean}`E` with the lifts of the inert projections, so it is bijective when that postcomposition is.
-/
private lemma bijective_segalMap_app_zero {x y : (nerve E) _⦋0⦌}
    (L : InertProjectionLifts.{u} (nerveMap F) (F.obj (nerveEquiv y)) y)
    (e : Edge ((nerveMap F).app _ x) ((nerveMap F).app _ y))
    (segal : ∃ Φ : {g : nerveEquiv x ⟶ nerveEquiv y // F.IsHomLift (nerve.homEquiv e) g} ≃
      ∀ i, {h : nerveEquiv x ⟶ nerveEquiv (L.color i) //
        F.IsHomLift (nerve.homEquiv e ≫ FinPointed.ρ i) h},
      ∀ g i, (Φ g i).val = g.val ≫ nerve.homEquiv (L.edge i)) :
    Function.Bijective ((L.segalMap x e).app (op ⦋0⦌)) := by
  let φ (i : Fin (F.obj (nerveEquiv y)).len) := nerve.homEquiv (L.edge i)
  have ht (i : Fin (F.obj (nerveEquiv y)).len) :
      nerve.homEquiv (nerve.homEquiv.symm (nerve.homEquiv e ≫
        nerve.homEquiv ((L.edge i).map (nerveMap F)))) = nerve.homEquiv e ≫ F.map (φ i) := by
    rw [Equiv.apply_symm_apply, nerve.homEquiv_map_nerveMap]
    -- `φ i` is `nerve.homEquiv (L.edge i)` by definition.
    rfl
  let M (i : Fin (F.obj (nerveEquiv y)).len) : SSet.{u} := rightMappingSpaceOver (nerveMap F)
    (nerve.homEquiv.symm (nerve.homEquiv e ≫ nerve.homEquiv ((L.edge i).map (nerveMap F))))
  -- The vertices of the product are the families of vertices of the factors.
  have hπ : Function.Bijective fun (w : (∏ᶜ M) _⦋0⦌) i ↦ (Pi.π M i).app _ w := by
    convert (piObjIso M (op ⦋0⦌) ≪≫ Types.productIso.{0, u} _).toEquiv.bijective using 1
    funext w i
    rw [← piObjIso_hom_comp_π M (op ⦋0⦌) i, ← Types.productIso_hom_comp_eval.{0, u}]
    rfl
  refine (Function.Bijective.of_comp_iff' ((Equiv.piCongrRight fun i ↦
    rightMappingSpaceOver.obj₀EquivNerve F _).bijective.comp hπ) _).1 ?_
  -- Read on morphisms of `E`, the Segal map is postcomposition with the `φ i`.
  have hvert : (fun (w : (∏ᶜ M) _⦋0⦌) i ↦ rightMappingSpaceOver.obj₀EquivNerve F _
      ((Pi.π M i).app _ w)) ∘ (L.segalMap x e).app _ =
      (fun g i ↦ ⟨g.val ≫ φ i,
        ((F.map_comp _ _).trans (congrArg (· ≫ F.map (φ i)) g.property)).trans (ht i).symm⟩) ∘
        rightMappingSpaceOver.obj₀EquivNerve F e := by
    funext v
    refine funext fun i ↦ Subtype.ext ?_
    dsimp only [Function.comp_apply]
    rw [← NatTrans.comp_app_apply, InertProjectionLifts.segalMap_π]
    exact rightMappingSpaceOver.obj₀EquivNerve_postcomp F _ _ _
  obtain ⟨Φ, hΦ⟩ := segal
  let Ψ := ((Equiv.subtypeEquivRight fun g ↦ isHomLift_iff_map_eq.symm).trans Φ).trans
    (Equiv.piCongrRight fun i ↦ Equiv.subtypeEquivRight fun h ↦
      (isHomLift_comp_iff_map_eq ((F.isHomLift_nerveHomEquiv_iff _ _).2 (L.map_edge i))).trans
        (Iff.of_eq (congrArg (F.map h = ·) (ht i).symm)))
  have hΨ : ⇑Ψ = fun g i ↦ ⟨g.val ≫ φ i,
      ((F.map_comp _ _).trans (congrArg (· ≫ F.map (φ i)) g.property)).trans (ht i).symm⟩ :=
    funext fun g ↦ funext fun i ↦ Subtype.ext (hΦ _ i)
  exact (congrArg Function.Bijective hvert).mpr
    (hΨ ▸ Ψ.bijective.comp (rightMappingSpaceOver.obj₀EquivNerve F e).bijective)

/-- *The nerve of a category of operators is an $`\infty`-operad.* Let $`F : E \to \mathrm{Fin}_*`
be a functor such that inert maps lift to strongly coCartesian morphisms with any given source
({lean}`lift`), every family of objects over $`\langle1\rangle` is the family of targets of strongly
coCartesian lifts of the inert projections from one object ({lean}`tuple`), and, for every family of
strongly coCartesian lifts $`\varphi i : y \longrightarrow c i` of the inert projections $`\rho i`,
postcomposition with the $`\varphi i` is a bijection from the morphisms $`x \longrightarrow y` over
a map $`e` to the families of morphisms $`x \longrightarrow c i` over $`e \gg \rho i`
({lean}`segal`). Then the map of nerves
$`\operatorname{nerveMap}(F) : N(E) \longrightarrow N(\mathrm{Fin}_*)` is an $`\infty`-operad. -/
theorem of_nerveMap
    (lift : ∀ {x : E} {n : FinPointed.{u}} (g : F.obj x ⟶ n), g.IsInert →
      ∃ (y : E) (φ : x ⟶ y), F.IsStronglyCocartesian g φ)
    (tuple : ∀ (n : FinPointed.{u}) (c : Fin n.len → E), (∀ i, F.obj (c i) = FinPointed.mk 1) →
      ∃ (y : E) (φ : ∀ i, y ⟶ c i), F.obj y = n ∧
        ∀ i, F.IsStronglyCocartesian (FinPointed.ρ i) (φ i))
    (segal : ∀ {x y : E} {c : Fin (F.obj y).len → E} (φ : ∀ i, y ⟶ c i),
      (∀ i, F.IsStronglyCocartesian (FinPointed.ρ i) (φ i)) → ∀ e : F.obj x ⟶ F.obj y,
        ∃ Φ : {g : x ⟶ y // F.IsHomLift e g} ≃
          ∀ i, {h : x ⟶ c i // F.IsHomLift (e ≫ FinPointed.ρ i) h},
          ∀ g i, (Φ g i).val = g.val ≫ φ i) :
    InfinityOperad.{u} (nerveMap F) where
  exists_isCoCartesian_lift_of_inert {x t} e he := by
    -- The morphism of `e` is `e.edge.hom` up to the identification of its endpoints.
    have hinert : (nerve.homEquiv e).IsInert := by
      obtain ⟨hX, hY, h⟩ := (Arrow.mk_eq_mk_iff _ _).1
        (ComposableArrows.mk₁_eq_mk₁_iff.1 (nerve.mk₁_homEquiv_apply e))
      exact (FinPointed.inert_iff _).1 (FinPointed.inert.of_eq he hX.symm hY.symm h)
    obtain ⟨y, φ, _⟩ := lift (x := nerveEquiv x) (n := nerveEquiv t) (nerve.homEquiv e) hinert
    exact nerve.exists_isCoCartesian_lift_of_isStronglyCocartesian F e φ
  exists_inertProjectionLifts n c hc := by
    obtain ⟨y, φ, hy, hφ⟩ := tuple n (fun i ↦ nerveEquiv (c i)) fun i ↦
      (congrArg nerveEquiv (hc i)).trans (Equiv.apply_symm_apply _ _)
    refine ⟨nerveEquiv.symm y,
      { app_eq := by rw [nerveMap_app_nerveEquiv_symm, hy]
        color := c
        edge i := nerve.homEquiv.symm (φ i)
        isCoCartesian i :=
          (nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian F (FinPointed.ρ i) (φ i)).of_edge_eq
            rfl
        map_edge i := (Edge.map_edge _ _).trans ((nerveMap_app_mk₁ F (φ i)).trans
          (ComposableArrows.mk₁_eq_mk₁_iff.2 (isHomLift_iff_arrow_mk_eq.1 inferInstance))) }, rfl⟩
  weakEquivalence_segalMap {n y} L x e := by
    -- The vertex `y` lies over `⟨n⟩`.
    obtain rfl : F.obj (nerveEquiv y) = n :=
      (congrArg nerveEquiv L.app_eq).trans (Equiv.apply_symm_apply _ _)
    -- The Segal map is a map of discrete simplicial sets, hence an isomorphism as soon as it is
    -- bijective on vertices.
    have hdisc (z : (nerve E) _⦋0⦌) (s) (n : ℕ) := Subcomplex.surjective_map_const
      (A := rightMappingSpaceOver (nerveMap F) (x := x) (y := z) s)
      (rightMappingSpace.surjective_map_const_of_isStrictSegal) n
    have := isIso_of_bijective_app_zero (L.segalMap x e) (hdisc _ _)
      (surjective_piObj_map_const _ fun _ ↦ hdisc _ _)
      (bijective_segalMap_app_zero F L e (segal _ (fun i ↦ by
        have := (F.isHomLift_nerveHomEquiv_iff _ _).2 (L.map_edge i)
        exact nerve.isStronglyCocartesian_of_isCoCartesian_edgeMk F _ _
          ((L.isCoCartesian i).of_edge_eq (by
            exact congrArg Edge.edge (nerve.homEquiv.symm_apply_apply (L.edge i)).symm))) _))
    infer_instance

end InfinityOperad

end SSet

namespace CategoryTheory.nerve

variable {E : Type u} [SmallCategory E]

/-- *Edges over inert maps are coCartesian.* If every morphism of {lean}`E` over an inert map is
strongly coCartesian for $`F : E \to \mathrm{Fin}_*`, then every edge of $`N(E)` over an inert map
is coCartesian for {lean}`nerveMap F`. -/
theorem isCoCartesian_of_inert (F : E ⥤ FinPointed.{u})
    (hF : ∀ {a b : E} (φ : a ⟶ b), (F.map φ).IsInert → F.IsStronglyCocartesian (F.map φ) φ)
    {x y : (nerve E) _⦋0⦌} (e : SSet.Edge x y)
    (he : FinPointed.inert (e.map (nerveMap F)).edge.hom) : e.IsCoCartesian (nerveMap F) := by
  -- The image of `e` in `N(Fin_*)` is the edge of the image of the morphism of `e`.
  rw [nerve.edge_map_nerveMap, FinPointed.inert_iff] at he
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk] at he
  have := hF φ he
  exact isCoCartesian_edgeMk_of_isStronglyCocartesian F (F.map φ) φ

end CategoryTheory.nerve
