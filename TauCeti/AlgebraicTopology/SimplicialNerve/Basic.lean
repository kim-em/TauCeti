/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import TauCeti.AlgebraicTopology.SimplicialNerve.SimplicialThickening
public import TauCeti.CategoryTheory.Enriched.EnrichedCat
import scripts.DocRoles

set_option doc.verso true

/-!
# The simplicial nerve as a functor, and its low-dimensional simplices

This file makes Mathlib's simplicial (homotopy coherent) nerve
{name (full := CategoryTheory.SimplicialNerve)}`SimplicialNerve` $`C` of a simplicial category $`C`
functorial in simplicial functors, and identifies its vertices and edges.

A functor $`G \colon J \to C` out of a linear order induces a simplicial functor
{name (full := CategoryTheory.SimplicialThickening.ofFunctor)}`SimplicialThickening.ofFunctor` $`G`
from {name (full := CategoryTheory.SimplicialThickening)}`SimplicialThickening` $`J`
(written $`\mathfrak{C}[\Delta^J]`) to $`C`, which sends every chain of paths from $`i` to $`j`
to the image of the unique morphism $`i \longrightarrow j` (see
{module}`TauCeti.AlgebraicTopology.SimplicialNerve.SimplicialThickening`). Applied to
{forward_lean}`J = Fin (n + 1)` this gives a map of simplicial sets
{forward (full := CategoryTheory.SimplicialNerve.fromNerve)}`SimplicialNerve.fromNerve` $`C` from
the ordinary nerve {name (full := CategoryTheory.nerve)}`nerve` $`C` of the underlying category to
{name (full := CategoryTheory.SimplicialNerve)}`SimplicialNerve` $`C`. When no element of $`J` lies
strictly between two others, every poset of paths is a subsingleton and
{name (full := CategoryTheory.SimplicialThickening.ofFunctor)}`ofFunctor` is a bijection
({name (full := CategoryTheory.SimplicialThickening.functorEquiv)}`SimplicialThickening.functorEquiv`).
Hence {forward (full := CategoryTheory.SimplicialNerve.fromNerve)}`fromNerve` $`C` is bijective in
degrees $`0` and $`1`: the vertices of
{name (full := CategoryTheory.SimplicialNerve)}`SimplicialNerve` $`C` are the objects of $`C` and
its edges are the morphisms of $`C`. In higher degrees
{forward (full := CategoryTheory.SimplicialNerve.fromNerve)}`fromNerve` $`C` need not be surjective:
a $`2`-simplex of {name (full := CategoryTheory.SimplicialNerve)}`SimplicialNerve` $`C` with edges
$`f`, $`g` and long edge $`h` records an edge from $`h` to $`g \circ f` in a mapping simplicial set,
not an equality.

## Main declarations

* {forward}`CategoryTheory.simplicialNerveMap`: the map of simplicial nerves induced by a simplicial
  functor.
* {forward}`CategoryTheory.simplicialNerveFunctor`: the simplicial nerve as a functor from the
  category of small simplicial categories to simplicial sets.
* {forward}`CategoryTheory.SimplicialNerve.fromNerve`: the comparison map from the ordinary nerve of
  the underlying category, natural with respect to simplicial functors
  ({forward (full := CategoryTheory.SimplicialNerve.fromNerve_comp_simplicialNerveMap)}`fromNerve_comp_simplicialNerveMap`)
  and bijective in degrees at most one
  ({forward (full := CategoryTheory.SimplicialNerve.bijective_fromNerve_app)}`bijective_fromNerve_app`).
* {forward}`CategoryTheory.SimplicialNerve.map_apply`,
  {forward}`CategoryTheory.SimplicialNerve.map_apply_obj`: restriction in
  {name (full := CategoryTheory.SimplicialNerve)}`SimplicialNerve` $`C` as precomposition with
  {name (full := CategoryTheory.SimplicialThickening.functor)}`SimplicialThickening.functor`.
* {forward}`CategoryTheory.SimplicialNerve.vertexEquiv`: vertices of
  {name (full := CategoryTheory.SimplicialNerve)}`SimplicialNerve` $`C` are objects of $`C`.
* {forward}`CategoryTheory.SimplicialNerve.vertexEquiv_simplicialNerveMap_app`:
  {forward (full := CategoryTheory.simplicialNerveMap)}`simplicialNerveMap` $`F` acts on vertices by
  the object map of $`F`.
* {forward}`CategoryTheory.SimplicialNerve.homEquiv`: edges of
  {name (full := CategoryTheory.SimplicialNerve)}`SimplicialNerve` $`C` are morphisms of $`C`.
* {forward}`CategoryTheory.SimplicialNerve.edgeMk_map_simplicialNerveMap`,
  {forward}`CategoryTheory.SimplicialNerve.homEquiv_ofEq_map_simplicialNerveMap`:
  {forward (full := CategoryTheory.simplicialNerveMap)}`simplicialNerveMap` $`F` sends edges to the
  edges of the induced underlying morphisms.

## References

* {cite "LurieHTT"}[Jacob Lurie, _Higher Topos Theory_, Section 1.1.5]
-/

public section

open CategoryTheory EnrichedCategory Opposite Simplicial

universe v u

namespace CategoryTheory

section Functoriality

variable {C D E : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] [Category.{v} E] [SimplicialCategory E]

/-- The map of simplicial nerves induced by a simplicial functor, given by postcomposition. -/
def simplicialNerveMap (F : EnrichedFunctor SSet C D) : SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := ↾fun G ↦ G.comp SSet F
  naturality _ _ _ := by
    ext G
    exact EnrichedFunctor.comp_assoc (V := SSet) _ _ _

@[simp]
lemma simplicialNerveMap_app (F : EnrichedFunctor SSet C D) (n : SimplexCategoryᵒᵖ)
    (G : (SimplicialNerve C).obj n) :
    (simplicialNerveMap F).app n G = EnrichedFunctor.comp SSet G F :=
  (rfl)

@[simp]
lemma simplicialNerveMap_id : simplicialNerveMap (EnrichedFunctor.id SSet C) = 𝟙 _ := by
  ext n G
  exact EnrichedFunctor.comp_id (V := SSet) _

lemma simplicialNerveMap_comp (F : EnrichedFunctor SSet C D) (G : EnrichedFunctor SSet D E) :
    simplicialNerveMap (F.comp SSet G) = simplicialNerveMap F ≫ simplicialNerveMap G := by
  ext n H
  exact (EnrichedFunctor.comp_assoc (V := SSet) _ _ _).symm

/-- The simplicial nerve, as a functor from the category of simplicial categories and simplicial
functors to simplicial sets. -/
@[expose]
def simplicialNerveFunctor : EnrichedCat.{v, v + 1, u} SSet.{v} ⥤ SSet.{max u v} where
  obj C := SimplicialNerve (ForgetEnrichment SSet C)
  map F := simplicialNerveMap F
  map_id _ := simplicialNerveMap_id
  map_comp {X Y Z} F G := simplicialNerveMap_comp (C := ForgetEnrichment SSet X)
    (D := ForgetEnrichment SSet Y) (E := ForgetEnrichment SSet Z) F G

@[simp]
lemma simplicialNerveFunctor_obj (C : EnrichedCat.{v, v + 1, u} SSet.{v}) :
    simplicialNerveFunctor.obj C = SimplicialNerve (ForgetEnrichment SSet C) :=
  rfl

@[simp]
lemma simplicialNerveFunctor_map {C D : EnrichedCat.{v, v + 1, u} SSet.{v}} (F : C ⟶ D) :
    simplicialNerveFunctor.map F = simplicialNerveMap F :=
  rfl

end Functoriality

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace SimplicialNerve

variable (C)

/-- The comparison map from the ordinary nerve of the underlying category of a simplicial category
{lean}`C` to its simplicial nerve. An $`n`-simplex $`G \colon \operatorname{Fin}(n + 1) \to C` is
sent to the simplicial functor {name}`SimplicialThickening.ofFunctor` $`G`. -/
def fromNerve : nerve C ⟶ SimplicialNerve C where
  app n := ↾fun G ↦ SimplicialThickening.ofFunctor
    ((Monotone.functor (f := (ULift.down : ULift.{v} (Fin (n.unop.len + 1)) → _))
      fun _ _ h ↦ h) ⋙ G)
  naturality _ _ _ := by
    ext G
    refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ ?_
    ext k p
    rfl

lemma fromNerve_app_apply (n : SimplexCategoryᵒᵖ) (G : (nerve C).obj n) :
    (fromNerve C).app n G = SimplicialThickening.ofFunctor
      ((Monotone.functor (f := (ULift.down : ULift.{v} (Fin (n.unop.len + 1)) → _))
        fun _ _ h ↦ h) ⋙ G) :=
  (rfl)

/-- The comparison map from the ordinary nerve is bijective on vertices and on edges. -/
theorem bijective_fromNerve_app {n : SimplexCategoryᵒᵖ} (hn : n.unop.len ≤ 1) :
    Function.Bijective ((fromNerve C).app n) := by
  have (i j : ULift.{v} (Fin (n.unop.len + 1))) :
      Subsingleton (SimplicialThickening.Path i j) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun k hik hkj ↦ by
      have h₁ : i.down.val < k.down.val := hik
      have h₂ : k.down.val < j.down.val := hkj
      omega
  let U := Monotone.functor (f := (ULift.down : ULift.{v} (Fin (n.unop.len + 1)) → _))
    fun _ _ h ↦ h
  let U' := Monotone.functor (f := (ULift.up : Fin (n.unop.len + 1) → ULift.{v} _)) fun _ _ h ↦ h
  -- `ULift.up` and `ULift.down` are inverse order isomorphisms, so `U` and `U'` cancel.
  have hU'U : U' ⋙ U = 𝟭 _ := Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have hUU' : U ⋙ U' = 𝟭 _ := Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _
  have hU : Function.Bijective fun G : Fin (n.unop.len + 1) ⥤ C ↦ U ⋙ G :=
    Function.bijective_iff_has_inverse.2 ⟨fun G ↦ U' ⋙ G,
      fun G ↦ by dsimp only; rw [← Functor.assoc, hU'U, Functor.id_comp],
      fun F ↦ by dsimp only; rw [← Functor.assoc, hUU', Functor.id_comp]⟩
  have h : ⇑((fromNerve C).app n) = SimplicialThickening.functorEquiv ∘ fun G ↦ U ⋙ G :=
    funext fun G ↦ (fromNerve_app_apply C n G).trans
      (SimplicialThickening.functorEquiv_apply _).symm
  rw [h]
  exact SimplicialThickening.functorEquiv.bijective.comp hU

/-- The vertices of the simplicial nerve of {lean}`C` are the objects of {lean}`C`. -/
def vertexEquiv : SimplicialNerve C _⦋0⦌ ≃ C where
  toFun x := x.obj ⟨⟨0⟩⟩
  invFun x := (fromNerve C).app (op ⦋0⦌) (nerveEquiv.symm x)
  left_inv x := by
    obtain ⟨G, rfl⟩ := (bijective_fromNerve_app C (n := op ⦋0⦌) zero_le_one).2 x
    exact congrArg ((fromNerve C).app _) (nerveEquiv.left_inv G)
  right_inv _ := rfl

@[simp]
lemma vertexEquiv_apply (x : SimplicialNerve C _⦋0⦌) : vertexEquiv C x = x.obj ⟨⟨0⟩⟩ :=
  (rfl)

lemma vertexEquiv_symm_apply (x : C) :
    (vertexEquiv C).symm x = (fromNerve C).app (op ⦋0⦌) (nerveEquiv.symm x) :=
  (rfl)

/-- Restriction of simplices in {lean}`SimplicialNerve C` is precomposition with
{name}`SimplicialThickening.functor`. -/
lemma map_apply {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (G : (SimplicialNerve C).obj m) :
    (SimplicialNerve C).map f G =
      (SimplicialThickening.functor f.unop.toOrderHom.uliftMap).comp SSet G :=
  (rfl)

/-- Object projection of restriction in {lean}`SimplicialNerve C`. -/
@[simp]
lemma map_apply_obj {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (G : (SimplicialNerve C).obj m)
    (i : SimplicialThickening (ULift.{v} (Fin (n.unop.len + 1)))) :
    ((SimplicialNerve C).map f G).obj i = G.obj ⟨⟨f.unop i.as.down⟩⟩ :=
  (congrArg (·.obj i) (map_apply C f G)).trans (EnrichedFunctor.comp_obj _ _ _ _)

variable {C}

/-- {lean}`simplicialNerveMap F` acts on vertices by {lean}`F.obj`. -/
@[simp↓]
lemma vertexEquiv_simplicialNerveMap_app {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) (x : (SimplicialNerve C) _⦋0⦌) :
    vertexEquiv D ((simplicialNerveMap F).app (op ⦋0⦌) x) = F.obj (vertexEquiv C x) := by
  rw [vertexEquiv_apply, vertexEquiv_apply, simplicialNerveMap_app]
  exact EnrichedFunctor.comp_obj _ _ _ _

/-- The edge of the simplicial nerve given by a morphism of the underlying category. -/
def edgeMk {x y : C} (f : x ⟶ y) :
    (SimplicialNerve C).Edge ((vertexEquiv C).symm x) ((vertexEquiv C).symm y) :=
  (nerve.edgeMk f).map (fromNerve C)

@[simp]
lemma edgeMk_edge {x y : C} (f : x ⟶ y) :
    (edgeMk f).edge = (fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  (rfl)

/-- {lean}`simplicialNerveMap F` maps the vertex {lean}`(vertexEquiv C).symm x` to
{lean}`(vertexEquiv D).symm (F.obj x)`. -/
@[simp↓]
lemma simplicialNerveMap_app_vertexEquiv_symm {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) (x : C) :
    (simplicialNerveMap F).app (op ⦋0⦌) ((vertexEquiv C).symm x) =
      (vertexEquiv D).symm (F.obj x) :=
  (vertexEquiv D).injective (by simp)

/-- {name}`fromNerve` is natural with respect to simplicial functors, via the underlying ordinary
functor. -/
@[reassoc]
lemma fromNerve_comp_simplicialNerveMap {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) :
    fromNerve C ≫ simplicialNerveMap F =
      nerveMap (ForgetEnrichment.equivInverse SSet C ⋙ F.forget ⋙
        ForgetEnrichment.equivFunctor SSet D) ≫ fromNerve D := by
  ext n G
  dsimp
  rw [simplicialNerveMap_app, fromNerve_app_apply, SimplicialThickening.ofFunctor_comp,
    fromNerve_app_apply, nerveMap_app]
  exact congrArg SimplicialThickening.ofFunctor (Functor.assoc _ _ _)

/-- {lean}`simplicialNerveMap F` sends {lean}`edgeMk f` to the edge of the underlying morphism
induced by {lean}`F`, with endpoints identified by {name}`vertexEquiv_simplicialNerveMap_app`. -/
@[simp]
lemma edgeMk_map_simplicialNerveMap {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) {x y : C} (f : x ⟶ y) :
    (edgeMk f).map (simplicialNerveMap F) =
      (edgeMk ((eHomEquiv SSet).symm (eHomEquiv SSet f ≫ F.map x y))).ofEq
        (simplicialNerveMap_app_vertexEquiv_symm F x).symm
        (simplicialNerveMap_app_vertexEquiv_symm F y).symm := by
  refine SSet.Edge.ext ?_
  calc
    ((edgeMk f).map (simplicialNerveMap F)).edge
      = (simplicialNerveMap F).app (op ⦋1⦌)
          ((fromNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
          rw [SSet.Edge.map_edge, edgeMk_edge]
    _ = (fromNerve D).app (op ⦋1⦌)
          ((nerveMap (ForgetEnrichment.equivInverse SSet C ⋙ F.forget ⋙
            ForgetEnrichment.equivFunctor SSet D)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (fromNerve_comp_simplicialNerveMap F) (op ⦋1⦌))
            (ComposableArrows.mk₁ f)
    _ = (fromNerve D).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((eHomEquiv SSet).symm (eHomEquiv SSet f ≫ F.map x y))) := by
          rw [nerveMap_app_mk₁]
          -- `ForgetEnrichment.equivFunctor` and `equivInverse` act on morphisms by `eHomEquiv`.
          rfl
    _ = ((edgeMk ((eHomEquiv SSet).symm (eHomEquiv SSet f ≫ F.map x y))).ofEq
          (simplicialNerveMap_app_vertexEquiv_symm F x).symm
          (simplicialNerveMap_app_vertexEquiv_symm F y).symm).edge := by
          rw [← edgeMk_edge]
          exact (SSet.Edge.ofEq_edge _ _ _).symm

lemma edgeMk_injective {x y : C} : Function.Injective (edgeMk : (x ⟶ y) → _) := fun f g h ↦ by
  have := (bijective_fromNerve_app C (n := op ⦋1⦌) le_rfl).1 (congrArg SSet.Edge.edge h)
  have h' := congrArg nerve.homEquiv (SSet.Edge.ext this : nerve.edgeMk f = nerve.edgeMk g)
  rwa [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h'

lemma edgeMk_surjective {x y : C} : Function.Surjective (edgeMk : (x ⟶ y) → _) := fun e ↦ by
  have h₀ := (bijective_fromNerve_app C (n := op ⦋0⦌) zero_le_one).1
  obtain ⟨g, hg⟩ := (bijective_fromNerve_app C (n := op ⦋1⦌) le_rfl).2 e.edge
  have hsrc : (nerve C).δ 1 g = nerveEquiv.symm x :=
    h₀ (by rw [SSet.δ_naturality_apply, hg, e.src_eq]; rfl)
  have htgt : (nerve C).δ 0 g = nerveEquiv.symm y :=
    h₀ (by rw [SSet.δ_naturality_apply, hg, e.tgt_eq]; rfl)
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (SSet.Edge.mk g hsrc htgt)
  exact ⟨f, SSet.Edge.ext (by rw [edgeMk_edge, ← nerve.edgeMk_edge, hf]; exact hg)⟩

/-- The edges of the simplicial nerve between the vertices given by two objects are the
morphisms between these objects. -/
noncomputable def homEquiv {x y : C} :
    (SimplicialNerve C).Edge ((vertexEquiv C).symm x) ((vertexEquiv C).symm y) ≃ (x ⟶ y) :=
  (Equiv.ofBijective _ ⟨edgeMk_injective, edgeMk_surjective⟩).symm

@[simp]
lemma homEquiv_edgeMk {x y : C} (f : x ⟶ y) : homEquiv (edgeMk f) = f :=
  (Equiv.ofBijective _ ⟨edgeMk_injective, edgeMk_surjective⟩).symm_apply_apply f

@[simp]
lemma edgeMk_homEquiv {x y : C}
    (e : (SimplicialNerve C).Edge ((vertexEquiv C).symm x) ((vertexEquiv C).symm y)) :
    edgeMk (homEquiv e) = e :=
  (Equiv.ofBijective _ ⟨edgeMk_injective, edgeMk_surjective⟩).apply_symm_apply e

/-- {lean}`simplicialNerveMap F` acts on {name}`homEquiv` of an edge by postcomposing with
{lean}`F.map`, with endpoints aligned by {name}`simplicialNerveMap_app_vertexEquiv_symm`. -/
@[simp]
lemma homEquiv_ofEq_map_simplicialNerveMap {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D) {x y : C}
    (e : (SimplicialNerve C).Edge ((vertexEquiv C).symm x) ((vertexEquiv C).symm y)) :
    homEquiv ((e.map (simplicialNerveMap F)).ofEq
      (simplicialNerveMap_app_vertexEquiv_symm F x)
      (simplicialNerveMap_app_vertexEquiv_symm F y)) =
      (eHomEquiv SSet).symm (eHomEquiv SSet (homEquiv e) ≫ F.map x y) := by
  obtain ⟨f, rfl⟩ := edgeMk_surjective e
  rw [homEquiv_edgeMk, ← homEquiv_edgeMk ((eHomEquiv SSet).symm (eHomEquiv SSet f ≫ F.map x y))]
  refine congrArg homEquiv (SSet.Edge.ext ((SSet.Edge.ofEq_edge _ _ _).trans ?_))
  rw [edgeMk_map_simplicialNerveMap]
  exact SSet.Edge.ofEq_edge _ _ _

end SimplicialNerve

end CategoryTheory
