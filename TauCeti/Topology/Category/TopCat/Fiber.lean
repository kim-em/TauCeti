/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Topology.ContinuousMap.RestrictPreimage
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibres of morphisms in {name}`TopCat`

The fibre {forward_lean}`TopCat.Hom.fiber p b` of a morphism $`p : E \longrightarrow B` over a point
$`b` is the preimage {forward_lean}`p ⁻¹' {b}` with the subspace topology, and
{forward_lean}`TopCat.Hom.fiberι p b` is its inclusion into $`E`. A commutative square from $`p` to
$`p'`, such as a map of fibrations, induces maps between the fibres
({forward}`CategoryTheory.CommSq.fiberMap`), functorially in horizontal composition of squares. More
generally, a map $`f` over $`B` restricts to maps between the parts over any subset of $`B`
({forward}`TopCat.Hom.preimageMap`); if the part over a subset is everything, it is isomorphic to
$`E` ({forward}`TopCat.Hom.preimageIsoOfEqUniv`). A map over $`s : B' \longrightarrow B` restricts
to a map from the part over $`T` to the part over any subset into which $`s` maps $`T`
({forward}`TopCat.Hom.preimageMapOver`). For a continuous map $`p : E \to B` and a point $`y` of a
subset $`Y` of $`B`, {forward}`ContinuousMap.preimageInclusion` is the inclusion
$`p^{-1}(y) \to p^{-1}(Y)`, which is the fibre inclusion of the restriction $`p^{-1}(Y) \to Y`
({forward}`ContinuousMap.preimageInclusion_eq`) and is natural in maps over the base
({forward}`ContinuousMap.preimageInclusion_comp_ofHom_restrictPreimageMap`,
{forward}`TopCat.Hom.preimageMapOver_comp_preimageInclusion`).

The maps of a diagram of spaces $`F` are maps over the apex of any cocone $`c` over it. So for a
subset $`S` of the apex, the preimages of $`S` in the spaces of the diagram form a diagram
({forward}`CategoryTheory.Limits.Cocone.preimageFunctor`), and the restrictions of the legs of $`c`
to them form a cocone with apex $`S` ({forward}`CategoryTheory.Limits.Cocone.restrictPreimage`).

The names and the dot-notation shape follow Mathlib's scheme-theoretic fibres
{name (scope := "Mathlib.AlgebraicGeometry.Fiber")}`AlgebraicGeometry.Scheme.Hom.fiber` and
{name (scope := "Mathlib.AlgebraicGeometry.Fiber")}`AlgebraicGeometry.Scheme.Hom.fiberι`.
-/

public section

open CategoryTheory

universe u

namespace TopCat.Hom

variable {E B : TopCat.{u}}

/-- The fibre {lean}`p ⁻¹' {b}` of a morphism $`p : E \longrightarrow B` over a point {lean}`b`,
with the subspace topology. -/
abbrev fiber (p : E ⟶ B) (b : B) : TopCat.{u} := TopCat.of (p ⁻¹' {b})

/-- The inclusion of the fibre of {lean}`p` over {lean}`b` into {lean}`E`. -/
def fiberι (p : E ⟶ B) (b : B) : p.fiber b ⟶ E := TopCat.ofHom ⟨Subtype.val, by fun_prop⟩

@[simp]
lemma fiberι_apply (p : E ⟶ B) (b : B) (x : p.fiber b) : p.fiberι b x = x.val := (rfl)

/-- The morphism {lean}`p` sends every point of its fibre over {lean}`b` to {lean}`b`. -/
@[simp]
lemma apply_coe_fiber (p : E ⟶ B) (b : B) (x : p.fiber b) : p x.val = b :=
  x.property

@[reassoc (attr := simp)]
lemma fiberι_comp (p : E ⟶ B) (b : B) : p.fiberι b ≫ p = TopCat.const b := by
  ext x
  exact x.property

/-- The fibre of the identity of {lean}`B` over a point is a point. -/
instance uniqueFiberId (b : B) : Unique ((𝟙 B : B ⟶ B).fiber b) :=
  ⟨⟨⟨b, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩

/-- A map {lean}`f` over {lean}`B`, that is with $`f \gg p' = p`, carries the part of {lean}`E` over
a subset of {lean}`B` into the part of {lean}`E'` over it. -/
lemma mapsTo_preimage_of_comp_eq {E' : TopCat.{u}} (f : E ⟶ E') {p : E ⟶ B} {p' : E' ⟶ B}
    (hf : f ≫ p' = p) (S : Set B) : Set.MapsTo f (p ⁻¹' S) (p' ⁻¹' S) := fun e he ↦ by
  rw [Set.mem_preimage, ← ConcreteCategory.comp_apply, hf]
  exact he

/-- A map {lean}`g` over {lean}`s`, that is with $`g \gg p = p' \gg s`, carries the part of
{lean}`E'` over a subset {lean}`T` of {lean}`B'` into the part of {lean}`E` over any subset
{lean}`U` of {lean}`B` into which {lean}`s` maps {lean}`T`. -/
lemma mapsTo_preimage_of_comp_eq_comp {E' B' : TopCat.{u}} (g : E' ⟶ E) {p : E ⟶ B}
    {p' : E' ⟶ B'} {s : B' ⟶ B} (hg : g ≫ p = p' ≫ s) {T : Set B'} {U : Set B}
    (hs : Set.MapsTo s T U) : Set.MapsTo g (p' ⁻¹' T) (p ⁻¹' U) := fun x hx ↦ by
  rw [Set.mem_preimage, ← ConcreteCategory.comp_apply, hg, ConcreteCategory.comp_apply]
  exact hs hx

/-- A map {lean}`g` over {lean}`s`, that is with $`g \gg p = p' \gg s`, carries the complement of
the part of {lean}`E'` over {lean}`T` into the complement of the part of {lean}`E` over {lean}`U`,
whenever {lean}`s` pulls {lean}`U` back into {lean}`T`. -/
lemma mapsTo_compl_preimage_of_comp_eq_comp {E' B' : TopCat.{u}} (g : E' ⟶ E) {p : E ⟶ B}
    {p' : E' ⟶ B'} {s : B' ⟶ B} (hg : g ≫ p = p' ≫ s) {T : Set B'} {U : Set B}
    (hs : ∀ x, s x ∈ U → x ∈ T) : Set.MapsTo g (p' ⁻¹' T)ᶜ (p ⁻¹' U)ᶜ :=
  g.mapsTo_preimage_of_comp_eq_comp (T := Tᶜ) (U := Uᶜ) hg fun x hx hxu ↦ hx (hs x hxu)

/-- The restriction $`p'^{-1}(T) \longrightarrow p^{-1}(U)` of a map {lean}`g` over {lean}`s`, that
is with $`g \gg p = p' \gg s`, where {lean}`s` maps {lean}`T` into {lean}`U`
({name}`TopCat.Hom.mapsTo_preimage_of_comp_eq_comp`). -/
def preimageMapOver {E' B' : TopCat.{u}} (g : E' ⟶ E) {p : E ⟶ B} {p' : E' ⟶ B'} {s : B' ⟶ B}
    (hg : g ≫ p = p' ≫ s) {T : Set B'} {U : Set B} (hs : Set.MapsTo s T U) :
    TopCat.of (p' ⁻¹' T) ⟶ TopCat.of (p ⁻¹' U) :=
  TopCat.ofHom ⟨(g.mapsTo_preimage_of_comp_eq_comp hg hs).restrict, g.hom.continuous.restrict _⟩

@[simp]
lemma coe_preimageMapOver_apply {E' B' : TopCat.{u}} (g : E' ⟶ E) {p : E ⟶ B} {p' : E' ⟶ B'}
    {s : B' ⟶ B} (hg : g ≫ p = p' ≫ s) {T : Set B'} {U : Set B} (hs : Set.MapsTo s T U)
    (x : TopCat.of (p' ⁻¹' T)) : (g.preimageMapOver hg hs x : E) = g x :=
  (rfl)

/-- The restriction $`p^{-1}(S) \longrightarrow p'^{-1}(S)` of a map {lean}`f` over {lean}`B`, that
is with $`f \gg p' = p`, to the parts over a subset {lean}`S` of {lean}`B`: the morphism of
{name}`TauCeti.restrictPreimageMap`. -/
def preimageMap {E' : TopCat.{u}} (f : E ⟶ E') {p : E ⟶ B} {p' : E' ⟶ B}
    (hf : f ≫ p' = p) (S : Set B) : TopCat.of (p ⁻¹' S) ⟶ TopCat.of (p' ⁻¹' S) :=
  TopCat.ofHom (TauCeti.restrictPreimageMap S (congrArg TopCat.Hom.hom hf))

@[simp]
lemma coe_preimageMap_apply {E' : TopCat.{u}} (f : E ⟶ E') {p : E ⟶ B} {p' : E' ⟶ B}
    (hf : f ≫ p' = p) (S : Set B) (x : TopCat.of (p ⁻¹' S)) : (f.preimageMap hf S x : E') = f x :=
  TauCeti.coe_restrictPreimageMap S _ x

@[simp]
lemma preimageMap_id {p : E ⟶ B} (hf : 𝟙 E ≫ p = p) (S : Set B) :
    preimageMap (𝟙 E) hf S = 𝟙 _ :=
  congrArg TopCat.ofHom (TauCeti.restrictPreimageMap_id S)

/-- Restrictions of maps over {lean}`B` compose. It is stated in this direction so that
{tactic}`simp` can use it: the middle map {lean}`p'` cannot be recovered from the composite. -/
@[reassoc (attr := simp)]
lemma preimageMap_comp_preimageMap {E' E'' : TopCat.{u}} (f : E ⟶ E') (f' : E' ⟶ E'')
    {p : E ⟶ B} {p' : E' ⟶ B} {p'' : E'' ⟶ B} (hf : f ≫ p' = p) (hf' : f' ≫ p'' = p')
    (S : Set B) :
    f.preimageMap hf S ≫ f'.preimageMap hf' S =
      preimageMap (f ≫ f') (by rw [Category.assoc, hf', hf]) S :=
  congrArg TopCat.ofHom (TauCeti.restrictPreimageMap_comp S _ _)

/-- On fibres, the restriction of a map {lean}`f` over {lean}`B` commutes with the inclusions of the
fibres. -/
@[reassoc (attr := simp)]
lemma preimageMap_comp_fiberι {E' : TopCat.{u}} (f : E ⟶ E') {p : E ⟶ B} {p' : E' ⟶ B}
    (hf : f ≫ p' = p) (b : B) : f.preimageMap hf {b} ≫ p'.fiberι b = p.fiberι b ≫ f :=
  TopCat.ext (f.coe_preimageMap_apply hf {b})

/-- If the preimage $`p^{-1}(S)` of a subset {lean}`S` of {lean}`B` is all of {lean}`E`, it is
isomorphic to {lean}`E` through the inclusion. -/
def preimageIsoOfEqUniv (p : E ⟶ B) {S : Set B} (h : p ⁻¹' S = Set.univ) :
    TopCat.of (p ⁻¹' S) ≅ E :=
  TopCat.isoOfHomeo ((Homeomorph.setCongr h).trans (Homeomorph.Set.univ E))

@[simp]
lemma preimageIsoOfEqUniv_hom_apply (p : E ⟶ B) {S : Set B} (h : p ⁻¹' S = Set.univ)
    (x : TopCat.of (p ⁻¹' S)) : (p.preimageIsoOfEqUniv h).hom x = x.val :=
  (rfl)

@[simp]
lemma coe_preimageIsoOfEqUniv_inv_apply (p : E ⟶ B) {S : Set B} (h : p ⁻¹' S = Set.univ)
    (x : E) : ((p.preimageIsoOfEqUniv h).inv x).val = x :=
  (rfl)

/-- The composite of two maps with finite fibres has finite fibres. -/
theorem finite_fibers_comp {E B X : TopCat.{u}} (p : E ⟶ B) (q : B ⟶ X)
    (hfinp : ∀ b, Finite ↥(p ⁻¹' {b})) (hfinq : ∀ x, Finite ↥(q ⁻¹' {x})) :
    ∀ x, Finite ↥((p ≫ q) ⁻¹' {x}) := fun x => by
  rw [TopCat.coe_comp, Set.preimage_comp]
  exact ((Set.finite_coe_iff.mp (hfinq x)).preimage' fun b _ =>
    Set.finite_coe_iff.mp (hfinp b)).to_subtype

end TopCat.Hom

/-! ## The fibre inside the part over a subset -/

namespace ContinuousMap

variable {E' B' : Type u} [TopologicalSpace E'] [TopologicalSpace B'] {Y : Set B'} {y : B'}

/-- The inclusion $`p^{-1}(y) \to p^{-1}(Y)` of the fibre over a point $`y \in Y` into the preimage
of {lean}`Y`. -/
def preimageInclusion (p : C(E', B')) (hy : y ∈ Y) :
    TopCat.of (p ⁻¹' {y}) ⟶ TopCat.of (p ⁻¹' Y) :=
  TopCat.ofHom (ContinuousMap.inclusion (Set.preimage_mono (Set.singleton_subset_iff.2 hy)))

@[simp]
theorem hom_preimageInclusion (p : C(E', B')) (hy : y ∈ Y) :
    (p.preimageInclusion hy).hom =
      ContinuousMap.inclusion (Set.preimage_mono (Set.singleton_subset_iff.2 hy)) :=
  (rfl)

theorem coe_preimageInclusion_apply (p : C(E', B')) (hy : y ∈ Y) (x : p ⁻¹' {y}) :
    ((p.preimageInclusion hy).hom x : E') = x :=
  (rfl)

/-- The inclusion $`p^{-1}(y) \to p^{-1}(Y)` is natural in maps over the base: it commutes with the
restrictions of a map {lean}`f` over $`B` to the preimages of {lean}`({y} : Set B')` and of
{lean}`Y`. -/
@[reassoc (attr := simp)]
theorem preimageInclusion_comp_ofHom_restrictPreimageMap {E'' : Type u} [TopologicalSpace E'']
    {p : C(E', B')} {q : C(E'', B')} {f : C(E', E'')} (hf : q.comp f = p) (hy : y ∈ Y) :
    p.preimageInclusion hy ≫ TopCat.ofHom (TauCeti.restrictPreimageMap Y hf) =
      TopCat.ofHom (TauCeti.restrictPreimageMap {y} hf) ≫ q.preimageInclusion hy :=
  TopCat.ext fun _ ↦ Subtype.ext <| by simp

/-- The fibre $`p^{-1}(y)` is the fibre over {lean}`y` of the restriction $`p^{-1}(Y) \to Y`. -/
def preimageSingletonHomeomorphFiber (p : C(E', B')) (hy : y ∈ Y) :
    (p ⁻¹' {y}) ≃ₜ (p.restrictPreimage Y ⁻¹' {⟨y, hy⟩}) where
  toFun e := ⟨⟨e.val, Set.mem_preimage.2 ((Set.mem_singleton_iff.1 e.property).symm ▸ hy)⟩,
    Subtype.ext e.property⟩
  invFun e := ⟨e.val.val, congrArg Subtype.val e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem coe_coe_preimageSingletonHomeomorphFiber_apply (p : C(E', B')) (hy : y ∈ Y)
    (e : p ⁻¹' {y}) : ((p.preimageSingletonHomeomorphFiber hy e).val : E') = e :=
  (rfl)

@[simp]
theorem coe_preimageSingletonHomeomorphFiber_symm_apply (p : C(E', B')) (hy : y ∈ Y)
    (e : p.restrictPreimage Y ⁻¹' {⟨y, hy⟩}) :
    ((p.preimageSingletonHomeomorphFiber hy).symm e : E') = e.val.val :=
  (rfl)

/-- The inclusion $`p^{-1}(y) \to p^{-1}(Y)` is the fibre inclusion of the restriction
$`p^{-1}(Y) \to Y`, up to {name}`ContinuousMap.preimageSingletonHomeomorphFiber`. -/
theorem preimageInclusion_eq (p : C(E', B')) (hy : y ∈ Y) :
    p.preimageInclusion hy =
      (TopCat.isoOfHomeo (p.preimageSingletonHomeomorphFiber hy)).hom ≫
        (TopCat.ofHom (p.restrictPreimage Y)).fiberι ⟨y, hy⟩ :=
  TopCat.ext fun x ↦ by
    rw [ConcreteCategory.comp_apply, TopCat.Hom.fiberι_apply]
    exact Subtype.ext (p.coe_coe_preimageSingletonHomeomorphFiber_apply hy x).symm

end ContinuousMap

namespace TopCat.Hom

/-- The restriction of a map {lean}`g` over {lean}`s` to the parts over {lean}`T` and over a point
$`y \in Y`, followed by the inclusion $`p^{-1}(y) \to p^{-1}(Y)`, is the restriction of {lean}`g` to
the parts over {lean}`T` and {lean}`Y`. -/
@[reassoc (attr := simp)]
lemma preimageMapOver_comp_preimageInclusion {E B E' B' : TopCat.{u}} (g : E' ⟶ E) {p : E ⟶ B}
    {p' : E' ⟶ B'} {s : B' ⟶ B} (hg : g ≫ p = p' ≫ s) {T : Set B'} {Y : Set B} {y : B}
    (hs : Set.MapsTo s T {y}) (hy : y ∈ Y) :
    g.preimageMapOver hg hs ≫ p.hom.preimageInclusion hy =
      g.preimageMapOver hg (hs.mono_right (Set.singleton_subset_iff.2 hy)) :=
  (rfl)

end TopCat.Hom

namespace CategoryTheory.CommSq

variable {E B E' B' E'' B'' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {p'' : E'' ⟶ B''}
  {f : E ⟶ E'} {g : B ⟶ B'} {f' : E' ⟶ E''} {g' : B' ⟶ B''}

/-- A map of fibrations, that is, a commutative square from {lean}`p` to {lean}`p'`, maps the fibre
of {lean}`p` over {lean}`b` to the fibre of {lean}`p'` over {lean}`g b`. -/
def fiberMap (sq : CommSq f p p' g) (b : B) : p.fiber b ⟶ p'.fiber (g b) :=
  TopCat.ofHom
    { toFun x := ⟨f x.val, by simpa using ConcreteCategory.congr_hom sq.w x.val⟩
      continuous_toFun := by fun_prop }

@[simp]
lemma fiberMap_apply_coe (sq : CommSq f p p' g) (b : B) (x : p.fiber b) :
    (sq.fiberMap b x : E') = f x.val := (rfl)

@[reassoc (attr := simp)]
lemma fiberMap_comp_fiberι (sq : CommSq f p p' g) (b : B) :
    sq.fiberMap b ≫ p'.fiberι (g b) = p.fiberι b ≫ f := (rfl)

/-- The identity square induces the identity on fibres. -/
@[simp]
lemma fiberMap_id (sq : CommSq (𝟙 E) p p (𝟙 B)) (b : B) : sq.fiberMap b = 𝟙 _ := (rfl)

/-- Over the identity of the base, the map on fibres induced by a square is the restriction
{name}`TopCat.Hom.preimageMap` of its top map to the fibres. -/
lemma fiberMap_eq_preimageMap {p' : E' ⟶ B} (sq : CommSq f p p' (𝟙 B)) (hf : f ≫ p' = p)
    (b : B) : sq.fiberMap b = f.preimageMap hf {b} :=
  _root_.TopCat.ext fun x ↦ Subtype.ext
    ((sq.fiberMap_apply_coe b x).trans (f.coe_preimageMap_apply hf {b} x).symm)

/-- The composite of the maps on fibres induced by two squares is the map on fibres induced by their
horizontal composite. It is stated in this direction so that {tactic}`simp` can use it: the middle
map {lean}`p'` cannot be recovered from the composite square, as for {name}`eqToHom_trans`. -/
@[reassoc (attr := simp)]
lemma fiberMap_comp_fiberMap (sq : CommSq f p p' g) (sq' : CommSq f' p' p'' g') (b : B) :
    sq.fiberMap b ≫ sq'.fiberMap (g b) = (sq.horiz_comp sq').fiberMap b := (rfl)

/-- Underlying {name}`ContinuousMap` commutativity {lean}`p'.hom.comp f.hom = g.hom.comp p.hom` of a
commutative square {lean}`sq : CommSq f p p' g` in {name}`TopCat`. -/
theorem hom_comp_eq (sq : CommSq f p p' g) : p'.hom.comp f.hom = g.hom.comp p.hom := by
  rw [← TopCat.hom_comp, ← TopCat.hom_comp, sq.w]

end CategoryTheory.CommSq

namespace CategoryTheory.Limits.Cocone

variable {J : Type*} [Category J] {F : J ⥤ TopCat.{u}} (c : Cocone F) (S : Set c.pt)

/-- *The part of a diagram of spaces over a subset of the apex of a cocone.* For a cocone {lean}`c`
over {lean}`F` and a subset {lean}`S` of its apex, the preimage of {lean}`S` under the leg
{lean}`fun j => c.ι.app j` at $`j` in each space {lean}`fun j => F.obj j` at $`j`, with the
restrictions of the maps of the diagram, which are maps over the apex. -/
@[expose, simps obj map]
def preimageFunctor : J ⥤ TopCat.{u} where
  obj j := TopCat.of (c.ι.app j ⁻¹' S)
  map f := (F.map f).preimageMap (c.w f) S
  map_id j := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- On points, the maps of the part of a diagram over a subset of the apex are the maps of the
diagram. Not {attr}`@[simp]`: its left-hand side is rewritten by {name}`preimageFunctor_map`. -/
lemma coe_preimageFunctor_map_apply {j j' : J} (f : j ⟶ j') (x : c.ι.app j ⁻¹' S) :
    Subtype.val ((c.preimageFunctor S).map f x) = F.map f x :=
  (F.map f).coe_preimageMap_apply (c.w f) S x

/-- *The restriction of a cocone to a subset of its apex.* The legs of a cocone {lean}`c` over a
diagram of spaces, restricted to the preimages of a subset {lean}`S` of the apex, form a cocone with
apex {lean}`S` over the part of the diagram over {lean}`S`
({name}`CategoryTheory.Limits.Cocone.preimageFunctor`). -/
@[expose, simps pt]
def restrictPreimage : Cocone (c.preimageFunctor S) where
  pt := TopCat.of S
  ι :=
    { app j := TopCat.ofHom ((c.ι.app j).hom.restrictPreimage S)
      naturality j j' f := by
        ext x
        apply Subtype.ext
        -- The restriction of `F.map f` is `F.map f` on points, and `c.ι.app j' ∘ F.map f`
        -- is `c.ι.app j`.
        exact (congrArg (c.ι.app j') ((F.map f).coe_preimageMap_apply (c.w f) S x)).trans
          (c.w_apply f x.val) }

@[simp]
lemma restrictPreimage_ι_app_hom (j : J) :
    ((c.restrictPreimage S).ι.app j).hom = (c.ι.app j).hom.restrictPreimage S :=
  (rfl)

/-- The restriction to the parts over {lean}`S` of a map of the diagram that is a closed embedding
is a closed embedding. -/
lemma isClosedEmbedding_preimageFunctor_map {j j' : J} {f : j ⟶ j'}
    (hf : Topology.IsClosedEmbedding (F.map f)) :
    Topology.IsClosedEmbedding ((c.preimageFunctor S).map f) := by
  have h : ⇑((c.preimageFunctor S).map f) =
      TauCeti.restrictPreimageMap S (congrArg TopCat.Hom.hom (c.w f)) :=
    funext fun x ↦ Subtype.ext <| (c.coe_preimageFunctor_map_apply S f x).trans
      (TauCeti.coe_restrictPreimageMap S _ x).symm
  rw [h]
  exact hf.restrictPreimageMap S _

end CategoryTheory.Limits.Cocone
