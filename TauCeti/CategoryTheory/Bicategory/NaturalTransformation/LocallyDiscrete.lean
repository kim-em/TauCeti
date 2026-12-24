/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.Bicategory.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import TauCeti.CategoryTheory.Products.Basic

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Adjunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back pseudofunctors along naturally isomorphic functors

Let $`F` from {name}`CategoryTheory.LocallyDiscrete` $`\Lambda` to $`B` be a pseudofunctor, for
instance a family of categories indexed by a groupoid $`\Lambda`. A functor
$`f : \Gamma \to \Lambda` pulls $`F` back to the {name}`CategoryTheory.Pseudofunctor.comp` of
{name}`CategoryTheory.Functor.toPseudofunctor` $`f` with $`F`. This file shows that the pullback
depends on $`f` in a two-functorial way: a natural transformation $`\alpha : f \longrightarrow g`
induces a strong transformation {forward}`CategoryTheory.Pseudofunctor.mapNatTrans` of $`F` and
$`\alpha` from the pullback of $`F` along $`f` to the pullback of $`F` along $`g`, with
components $`F(\alpha(x))`, whose naturality isomorphism at $`\varphi : x \longrightarrow y` is the
isomorphism $`F(f(\varphi)) \gg F(\alpha(y)) \cong F(\alpha(x)) \gg F(g(\varphi))` of the
naturality square of $`\alpha`. The construction sends identities and composites of natural
transformations to the identity and composites of strong transformations, up to the invertible
modifications {forward}`CategoryTheory.Pseudofunctor.mapNatTransId` of $`F` and
{forward}`CategoryTheory.Pseudofunctor.mapNatTransComp` of $`F` given by the unit and composition
comparisons of $`F`. Consequently a natural isomorphism $`\alpha : f \cong g` induces an adjoint
equivalence {forward}`CategoryTheory.Pseudofunctor.mapNatIso` of $`F` and $`\alpha` between the two
pullbacks in the bicategory of pseudofunctors.

This is the input needed to invert the pullback along an equivalence of parameter groupoids
$`e : \Gamma \simeq \Lambda`: the unit and counit isomorphisms of $`e` give equivalences between the
pullbacks along $`𝟭 \Gamma` and {name}`CategoryTheory.Equivalence.functor` of $`e` followed by
{name}`CategoryTheory.Equivalence.inverse` of $`e`, and along
{name}`CategoryTheory.Equivalence.inverse` of $`e` followed by
{name}`CategoryTheory.Equivalence.functor` of $`e` and $`𝟭 \Lambda`, as in the descent of families
of local categories from the groupoid of opers to the groupoid of local systems.

## Main definitions

* {forward}`CategoryTheory.Pseudofunctor.mapNatTrans`: the strong transformation induced by a
  natural transformation of functors into the indexing category;
* {forward}`CategoryTheory.Pseudofunctor.mapNatTransId`,
  {forward}`CategoryTheory.Pseudofunctor.mapNatTransComp`: its compatibility with identities and
  composites;
* {forward}`CategoryTheory.Pseudofunctor.mapNatIso`: the equivalence of pullbacks induced by a
  natural isomorphism;
* {forward}`CategoryTheory.Pseudofunctor.pullbackIdHom`,
  {forward}`CategoryTheory.Pseudofunctor.pullbackIdInv`: the strong transformations, with identity
  components, between the pullback along $`𝟭 \Gamma` and the original pseudofunctor;
* {forward}`CategoryTheory.Pseudofunctor.pullbackCompHom`,
  {forward}`CategoryTheory.Pseudofunctor.pullbackCompInv`,
  {forward}`CategoryTheory.Pseudofunctor.pullbackCompEquiv`: the strong transformations, with
  identity components, and adjoint equivalence between the pullback along $`f \ggg g` and the
  pullback along $`g` and then along $`f`;
* {forward}`CategoryTheory.Pseudofunctor.pullbackCompOfEqHom`,
  {forward}`CategoryTheory.Pseudofunctor.pullbackCompOfEqInv`,
  {forward}`CategoryTheory.Pseudofunctor.pullbackCompOfEqEquiv`: the strong transformations and
  adjoint equivalence between the pullback along $`h` and the iterated pullback along $`g` then
  $`f`, given $`f \ggg g = h`;
* {forward}`CategoryTheory.Pseudofunctor.restrictFiberPullback`,
  {forward}`CategoryTheory.Pseudofunctor.restrictFiberPullbackInv`,
  {forward}`CategoryTheory.Pseudofunctor.restrictFiberPullbackEquiv`: the strong transformations,
  with identity components, and adjoint equivalence comparing the strict fiber restriction of a
  pullback along $`\psi \times 𝟭` with the strict fiber restriction at $`\psi l`.

## References

* Niles Johnson and Donald Yau, _2-Dimensional Categories_, Oxford University Press (2021),
  [arXiv:2002.06055](https://arxiv.org/abs/2002.06055), for pseudofunctors, strong
  transformations and modifications.
* Edward Frenkel,
  [Langlands Correspondence for Loop Groups](https://math.berkeley.edu/~frenkel/loop.pdf),
  Cambridge Studies in Advanced Mathematics 103 (2007): the families of local categories over
  the groupoid of local Langlands parameters, and their descent to local systems.
-/

public section

universe w₃ v₃ u₃ v₂ u₂ v₁ u₁

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

variable {Γ : Type u₁} [Category.{v₁} Γ] {Λ : Type u₂} [Category.{v₂} Λ]
  {B : Type u₃} [Bicategory.{w₃, v₃} B] (F : LocallyDiscrete Λ ⥤ᵖ B)

/-- The strong transformation {lean}`f.toPseudofunctor.comp F ⟶ g.toPseudofunctor.comp F` induced by
a natural transformation $`\alpha : f \longrightarrow g`. Its component at $`x` is $`F(\alpha(x))`,
and its naturality isomorphism at $`\varphi : x \longrightarrow y` is the isomorphism
$`F(f(\varphi)) \gg F(\alpha(y)) \cong F(\alpha(x)) \gg F(g(\varphi))` of the naturality square of
{lean}`α`. -/
-- The body is exposed so that the naturality isomorphisms can be stated in terms of the
-- components, as in `mapNatTrans_naturality`.
@[expose] def mapNatTrans {f g : Γ ⥤ Λ} (α : f ⟶ g) :
    f.toPseudofunctor.comp F ⟶ g.toPseudofunctor.comp F where
  app x := F.map (α.app x.as).toLoc
  naturality φ := F.isoMapOfCommSq (CommSq.mk (α.naturality φ.as)).toLoc
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The objects in the goal are values of `Functor.toPseudofunctor`, which the `simp` lemmas
    -- about whiskering do not match at reducible transparency. The statement is proved for
    -- arbitrary objects and then unified with the goal.
    have key {X Y Y' Z : B} (u : X ⟶ Y) (v : Y ⟶ Z) (u' : X ⟶ Y') (v' : Y' ⟶ Z)
        (θ : u ≫ v ≅ u' ≫ v') : 𝟙 u ▷ v ≫ θ.hom = θ.hom ≫ u' ◁ 𝟙 v' := by
      simp
    exact key _ _ _ _ _
  naturality_id x := by
    rw [comp_mapId_eq_mapId', comp_mapId_eq_mapId']
    exact F.isoMapOfCommSq_hom_whiskerLeft_mapId' _ _ _
  naturality_comp φ ψ := by
    rw [comp_mapComp_eq_mapComp', comp_mapComp_eq_mapComp']
    exact F.isoMapOfCommSq_hom_whiskerLeft_mapComp' _ _ _ _ _

@[simp]
lemma mapNatTrans_app {f g : Γ ⥤ Λ} (α : f ⟶ g) (x : LocallyDiscrete Γ) :
    (F.mapNatTrans α).app x = F.map (α.app x.as).toLoc :=
  (rfl)

@[simp]
lemma mapNatTrans_naturality {f g : Γ ⥤ Λ} (α : f ⟶ g) {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (F.mapNatTrans α).naturality φ = F.isoMapOfCommSq (CommSq.mk (α.naturality φ.as)).toLoc :=
  (rfl)

/-- The strong transformation induced by the identity natural transformation of {lean}`f` is
isomorphic to the identity strong transformation, by the unit comparisons of {lean}`F`. -/
def mapNatTransId (f : Γ ⥤ Λ) : F.mapNatTrans (𝟙 f) ≅ 𝟙 (f.toPseudofunctor.comp F) :=
  isoMk (fun x ↦ F.mapId' ((𝟙 f : f ⟶ f).app x.as).toLoc (by simp))
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapId'
      (CommSq.mk ((𝟙 f : f ⟶ f).naturality φ.as)).toLoc _ _).symm)

@[simp]
lemma mapNatTransId_hom_as_app (f : Γ ⥤ Λ) (x : LocallyDiscrete Γ) :
    (F.mapNatTransId f).hom.as.app x =
      (F.mapId' ((𝟙 f : f ⟶ f).app x.as).toLoc (by simp)).hom :=
  (rfl)

@[simp]
lemma mapNatTransId_inv_as_app (f : Γ ⥤ Λ) (x : LocallyDiscrete Γ) :
    (F.mapNatTransId f).inv.as.app x =
      (F.mapId' ((𝟙 f : f ⟶ f).app x.as).toLoc (by simp)).inv :=
  (rfl)

/-- The strong transformation induced by a composite $`\alpha \gg \beta` of natural transformations
is isomorphic to the composite of the strong transformations induced by {lean}`α` and {lean}`β`, by
the composition comparisons of {lean}`F`. -/
def mapNatTransComp {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h) :
    F.mapNatTrans (α ≫ β) ≅ F.mapNatTrans α ≫ F.mapNatTrans β :=
  isoMk (fun x ↦ F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc ((α ≫ β).app x.as).toLoc
      (by simp [← Quiver.Hom.comp_toLoc]))
    (fun φ ↦ (F.isoMapOfCommSq_hom_whiskerRight_mapComp' (CommSq.mk (α.naturality φ.as)).toLoc
      (CommSq.mk (β.naturality φ.as)).toLoc (CommSq.mk ((α ≫ β).naturality φ.as)).toLoc
      _ _).symm)

@[simp]
lemma mapNatTransComp_hom_as_app {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h)
    (x : LocallyDiscrete Γ) :
    (F.mapNatTransComp α β).hom.as.app x =
      (F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc ((α ≫ β).app x.as).toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).hom :=
  (rfl)

@[simp]
lemma mapNatTransComp_inv_as_app {f g h : Γ ⥤ Λ} (α : f ⟶ g) (β : g ⟶ h)
    (x : LocallyDiscrete Γ) :
    (F.mapNatTransComp α β).inv.as.app x =
      (F.mapComp' (α.app x.as).toLoc (β.app x.as).toLoc ((α ≫ β).app x.as).toLoc
        (by simp [← Quiver.Hom.comp_toLoc])).inv :=
  (rfl)

/-- A natural isomorphism $`\alpha : f \cong g` induces an adjoint equivalence between the pullbacks
{lean}`f.toPseudofunctor.comp F` and {lean}`g.toPseudofunctor.comp F` in the bicategory of
pseudofunctors, with $`1`-morphisms the strong transformations induced by {lean}`α.hom` and
{lean}`α.inv`. -/
def mapNatIso {f g : Γ ⥤ Λ} (α : f ≅ g) :
    Bicategory.Equivalence (f.toPseudofunctor.comp F) (g.toPseudofunctor.comp F) :=
  Equivalence.mkOfAdjointifyCounit
    ((F.mapNatTransId f).symm ≪≫ eqToIso (congrArg F.mapNatTrans α.hom_inv_id.symm) ≪≫
      F.mapNatTransComp α.hom α.inv)
    ((F.mapNatTransComp α.inv α.hom).symm ≪≫ eqToIso (congrArg F.mapNatTrans α.inv_hom_id) ≪≫
      F.mapNatTransId g)

@[simp]
lemma mapNatIso_hom {f g : Γ ⥤ Λ} (α : f ≅ g) : (F.mapNatIso α).hom = F.mapNatTrans α.hom := by
  rw [mapNatIso, Equivalence.mkOfAdjointifyCounit]

@[simp]
lemma mapNatIso_inv {f g : Γ ⥤ Λ} (α : f ≅ g) : (F.mapNatIso α).inv = F.mapNatTrans α.inv := by
  rw [mapNatIso, Equivalence.mkOfAdjointifyCounit]

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Pseudofunctor

open Bicategory StrongTrans

universe v₄ u₄

variable {B : Type u₃} [Bicategory.{w₃, v₃} B] {Γ : Type u₁} [Category.{v₁} Γ]
  {Λ : Type u₂} [Category.{v₂} Λ] {Λ' : Type u₄} [Category.{v₄} Λ']

/-! ### Pulling back along identity and composite functors -/

/-- The strong transformation {lean}`(𝟭 Γ).toPseudofunctor.comp F ⟶ F` with identity components and
naturality isomorphisms given by the unitors. -/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackIdHom (F : LocallyDiscrete Γ ⥤ᵖ B) : (𝟭 Γ).toPseudofunctor.comp F ⟶ F where
  app x := 𝟙 (F.obj x)
  naturality φ := ρ_ (F.map φ) ≪≫ (λ_ (F.map φ)).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- After identifying the unit and composition comparisons of the pullback with those of `F`,
  -- the conditions are those of the identity transformation of `F`.
  naturality_id x := by
    rw [toPseudofunctor_id_comp_mapId]
    exact (StrongTrans.id F).naturality_id x
  naturality_comp φ ψ := by
    rw [toPseudofunctor_id_comp_mapComp]
    exact (StrongTrans.id F).naturality_comp φ ψ

/-- The strong transformation {lean}`F ⟶ (𝟭 Γ).toPseudofunctor.comp F` with identity components and
naturality isomorphisms given by the unitors. -/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackIdInv (F : LocallyDiscrete Γ ⥤ᵖ B) : F ⟶ (𝟭 Γ).toPseudofunctor.comp F where
  app x := 𝟙 (F.obj x)
  naturality φ := ρ_ (F.map φ) ≪≫ (λ_ (F.map φ)).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- As in `pullbackIdHom`.
  naturality_id x := by
    rw [toPseudofunctor_id_comp_mapId]
    exact (StrongTrans.id F).naturality_id x
  naturality_comp φ ψ := by
    rw [toPseudofunctor_id_comp_mapComp]
    exact (StrongTrans.id F).naturality_comp φ ψ

/-- The strong transformation from the pullback along {lean}`f ⋙ g` to the pullback along {lean}`g`
and then along {lean}`f`, with identity components and naturality isomorphisms given by the unitors.
-/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackCompHom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (f ⋙ g).toPseudofunctor.comp F ⟶ f.toPseudofunctor.comp (g.toPseudofunctor.comp F) where
  app x := 𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)
  naturality φ := ρ_ (F.map (g.map (f.map φ.as)).toLoc) ≪≫ (λ_ _).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- After identifying the unit and composition comparisons of the two pullbacks, the conditions
  -- are those of the identity transformation of the pullback along `f ⋙ g`.
  naturality_id x := by
    rw [← toPseudofunctor_comp_comp_mapId]
    exact (StrongTrans.id ((f ⋙ g).toPseudofunctor.comp F)).naturality_id x
  naturality_comp φ ψ := by
    rw [← toPseudofunctor_comp_comp_mapComp]
    exact (StrongTrans.id ((f ⋙ g).toPseudofunctor.comp F)).naturality_comp φ ψ

/-- The strong transformation from the pullback along {lean}`g` and then along {lean}`f` to the
pullback along {lean}`f ⋙ g`, with identity components and naturality isomorphisms given by the
unitors. -/
-- The body is exposed: the types of the naturality isomorphisms mention the components, so
-- their `simps` lemmas, and the transformations between precomposition pseudofunctors built
-- from this one, typecheck only when the components unfold.
@[expose, simps]
def pullbackCompInv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    f.toPseudofunctor.comp (g.toPseudofunctor.comp F) ⟶ (f ⋙ g).toPseudofunctor.comp F where
  app x := 𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)
  naturality φ := ρ_ (F.map (g.map (f.map φ.as)).toLoc) ≪≫ (λ_ _).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    -- The two sides mention `F.map φ` and the definitionally equal image of `φ` under the
    -- pullback, so the identity is applied by unification.
    exact rightUnitor_trans_leftUnitor_symm_naturality (𝟙 _)
  -- As in `pullbackCompHom`, with the roles of the two pullbacks exchanged.
  naturality_id x := by
    rw [toPseudofunctor_comp_comp_mapId]
    exact (StrongTrans.id (f.toPseudofunctor.comp (g.toPseudofunctor.comp F))).naturality_id x
  naturality_comp φ ψ := by
    rw [toPseudofunctor_comp_comp_mapComp]
    exact (StrongTrans.id
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F))).naturality_comp φ ψ

/-- The adjoint equivalence between the pullback along {lean}`f ⋙ g` and the pullback along
{lean}`g` and then along {lean}`f`, with $`1`-morphisms {name}`pullbackCompHom` and
{name}`pullbackCompInv`. -/
-- The body is exposed so that `hom` and `inv` reduce to `pullbackCompHom` and `pullbackCompInv`
-- in downstream statements.
@[expose] def pullbackCompEquiv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    Bicategory.Equivalence ((f ⋙ g).toPseudofunctor.comp F)
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F)) where
  hom := pullbackCompHom f g F
  inv := pullbackCompInv f g F
  unit := isoMk (fun x ↦ (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).symm)
    (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor_inv _)
  counit := isoMk (fun x ↦ λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩)))
    (fun φ ↦ rightUnitor_trans_leftUnitor_symm_naturality_leftUnitor _)
  left_triangle := by
    apply Iso.ext
    apply (left_triangle_iff_components _ _).mpr
    intro x
    -- The identity adjunction uses right unitors, while the pullback uses left unitors.
    let X := F.obj ⟨g.obj (f.obj x.as)⟩
    change leftZigzag (λ_ (𝟙 X)).inv (λ_ (𝟙 X)).hom = _
    rw [unitors_inv_equal, unitors_equal]
    exact (Bicategory.Adjunction.id X).left_triangle

@[simp]
lemma pullbackCompEquiv_hom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompEquiv f g F).hom = pullbackCompHom f g F :=
  rfl

@[simp]
lemma pullbackCompEquiv_inv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompEquiv f g F).inv = pullbackCompInv f g F :=
  rfl

@[simp]
lemma pullbackCompEquiv_unit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).unit.hom.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv :=
  (rfl)

@[simp]
lemma pullbackCompEquiv_unit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).unit.inv.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom :=
  (rfl)

@[simp]
lemma pullbackCompEquiv_counit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).counit.hom.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom :=
  (rfl)

@[simp]
lemma pullbackCompEquiv_counit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (F : LocallyDiscrete Λ' ⥤ᵖ B)
    (x : LocallyDiscrete Γ) :
    (pullbackCompEquiv f g F).counit.inv.as.app x =
      (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv :=
  (rfl)

/-- The strong transformation from the pullback along {lean}`h` to the pullback along {lean}`g` and
then along {lean}`f`, given {lean}`he : f ⋙ g = h`. Its components are {name}`eqToHom` along
{lean}`he.symm` (which reduces definitionally to the identity when {lean}`h.obj` is definitionally
{lean}`(f ⋙ g).obj`), and its naturality and coherence are inherited from {name}`pullbackCompHom`.
-/
-- The body is exposed so that the components reduce to `eqToHom` (and to `𝟙 _` when `h.obj` is
-- definitionally `(f ⋙ g).obj`).
@[expose] def pullbackCompOfEqHom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    h.toPseudofunctor.comp F ⟶ f.toPseudofunctor.comp (g.toPseudofunctor.comp F) where
  app x := eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he.symm)
  naturality φ := by subst he; exact (pullbackCompHom f g F).naturality φ
  naturality_naturality η := by subst he; exact (pullbackCompHom f g F).naturality_naturality η
  naturality_id x := by subst he; exact (pullbackCompHom f g F).naturality_id x
  naturality_comp φ ψ := by subst he; exact (pullbackCompHom f g F).naturality_comp φ ψ

/-- The strong transformation from the pullback along {lean}`g` and then along {lean}`f` to the
pullback along {lean}`h`, given {lean}`he : f ⋙ g = h`. Its components are {name}`eqToHom` along
{lean}`he` (which reduces definitionally to the identity when {lean}`h.obj` is definitionally
{lean}`(f ⋙ g).obj`), and its naturality and coherence are inherited from {name}`pullbackCompInv`.
-/
-- The body is exposed so that the components reduce to `eqToHom` (and to `𝟙 _` when `h.obj` is
-- definitionally `(f ⋙ g).obj`).
@[expose] def pullbackCompOfEqInv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    f.toPseudofunctor.comp (g.toPseudofunctor.comp F) ⟶ h.toPseudofunctor.comp F where
  app x := eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he)
  naturality φ := by subst he; exact (pullbackCompInv f g F).naturality φ
  naturality_naturality η := by subst he; exact (pullbackCompInv f g F).naturality_naturality η
  naturality_id x := by subst he; exact (pullbackCompInv f g F).naturality_id x
  naturality_comp φ ψ := by subst he; exact (pullbackCompInv f g F).naturality_comp φ ψ

@[simp]
lemma pullbackCompOfEqHom_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqHom f g h he F).app x =
      eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he.symm) :=
  rfl

@[simp]
lemma pullbackCompOfEqInv_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqInv f g h he F).app x =
      eqToHom (congrArg (fun k : Γ ⥤ Λ' ↦ F.obj ⟨k.obj x.as⟩) he) :=
  rfl

/-- The naturality isomorphism of {name}`pullbackCompOfEqHom` is transported along {lean}`he` from
that of {name}`pullbackCompHom`. -/
lemma pullbackCompOfEqHom_naturality (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (pullbackCompOfEqHom f g h he F).naturality φ =
      cast (by subst he; rfl) ((pullbackCompHom f g F).naturality φ) := by
  subst he
  rfl

/-- The naturality isomorphism of {name}`pullbackCompOfEqInv` is transported along {lean}`he` from
that of {name}`pullbackCompInv`. -/
lemma pullbackCompOfEqInv_naturality (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) {x y : LocallyDiscrete Γ} (φ : x ⟶ y) :
    (pullbackCompOfEqInv f g h he F).naturality φ =
      cast (by subst he; rfl) ((pullbackCompInv f g F).naturality φ) := by
  subst he
  rfl

/-- The adjoint equivalence between the pullback along {lean}`h` and the pullback along {lean}`g`
and then along {lean}`f`, given {lean}`he : f ⋙ g = h`, with $`1`-morphisms
{name}`pullbackCompOfEqHom` and {name}`pullbackCompOfEqInv`. -/
-- The body is exposed so that `hom` and `inv` reduce to `pullbackCompOfEqHom` and
-- `pullbackCompOfEqInv` in downstream statements.
@[expose] def pullbackCompOfEqEquiv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    Bicategory.Equivalence (h.toPseudofunctor.comp F)
      (f.toPseudofunctor.comp (g.toPseudofunctor.comp F)) where
  hom := pullbackCompOfEqHom f g h he F
  inv := pullbackCompOfEqInv f g h he F
  unit := by subst he; exact (pullbackCompEquiv f g F).unit
  counit := by subst he; exact (pullbackCompEquiv f g F).counit
  left_triangle := by subst he; exact (pullbackCompEquiv f g F).left_triangle

@[simp]
lemma pullbackCompOfEqEquiv_hom (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompOfEqEquiv f g h he F).hom = pullbackCompOfEqHom f g h he F :=
  rfl

@[simp]
lemma pullbackCompOfEqEquiv_inv (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ') (he : f ⋙ g = h)
    (F : LocallyDiscrete Λ' ⥤ᵖ B) :
    (pullbackCompOfEqEquiv f g h he F).inv = pullbackCompOfEqInv f g h he F :=
  rfl

/-- The forward unit component is the corresponding unitor transported along {lean}`he`. -/
lemma pullbackCompOfEqEquiv_unit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).unit.hom.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv := by
  subst he
  rfl

/-- The inverse unit component is the corresponding unitor transported along {lean}`he`. -/
lemma pullbackCompOfEqEquiv_unit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).unit.inv.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom := by
  subst he
  rfl

/-- The forward counit component is the corresponding unitor transported along {lean}`he`. -/
lemma pullbackCompOfEqEquiv_counit_hom_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).counit.hom.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).hom := by
  subst he
  rfl

/-- The inverse counit component is the corresponding unitor transported along {lean}`he`. -/
lemma pullbackCompOfEqEquiv_counit_inv_as_app (f : Γ ⥤ Λ) (g : Λ ⥤ Λ') (h : Γ ⥤ Λ')
    (he : f ⋙ g = h) (F : LocallyDiscrete Λ' ⥤ᵖ B) (x : LocallyDiscrete Γ) :
    (pullbackCompOfEqEquiv f g h he F).counit.inv.as.app x =
      cast (by subst he; rfl) (λ_ (𝟙 (F.obj ⟨g.obj (f.obj x.as)⟩))).inv := by
  subst he
  rfl

/-! ### Comparing strict fiber restrictions under pullback -/

/-- The comparison of the restriction to the strict fiber at {lean}`l` of the composite of {lean}`F`
with $`\psi \times \mathbb{1} : \Lambda \times D \to \Gamma \times D` with the restriction of
{lean}`F` to the strict fiber at $`\psi l`. The two restrictions have the same value
$`F(\psi(l), d)` on objects, and their values $`F` applied to the {name}`Quiver.Hom.toLoc` of
$`\psi(\mathbb{1}_l) \times_m f` and $`F` applied to the {name}`Quiver.Hom.toLoc` of
$`\mathbb{1}_{\psi(l)} \times_m f` on arrows are equal by {lean}`ψ.map_id`. The components are
definitionally identities, and the naturality isomorphisms are induced by these equalities and the
unitors. -/
-- The body is exposed so that the component reduces definitionally to
-- `𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩)`. In `Cat` (as used by `EquivariantGroupoidLift.pullback`),
-- precomposing with this identity component yields definitionally the other factor's component;
-- in an arbitrary bicategory, the composite component is identified with the other component by
-- a unitor.
@[expose] def restrictFiberPullback {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    StrongTrans (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l)
      (F.restrictFiber (ψ.obj l)) :=
  pullbackCompOfEqInv (Prod.sectR l D) (ψ.prod (𝟭 D)) (Prod.sectR (ψ.obj l) D)
    (Prod.sectR_comp_prod_id_eq ψ l) F

/-- The inverse comparison to {name}`restrictFiberPullback`, from the strict fiber restriction of
{lean}`F` at $`\psi l` to the strict fiber restriction at {lean}`l` of the pullback of {lean}`F`
along $`\psi \times 𝟭`. -/
-- The body is exposed so that the component reduces definitionally to
-- `𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩)`, matching `restrictFiberPullback`.
@[expose] def restrictFiberPullbackInv {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    StrongTrans (F.restrictFiber (ψ.obj l))
      (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l) :=
  pullbackCompOfEqHom (Prod.sectR l D) (ψ.prod (𝟭 D)) (Prod.sectR (ψ.obj l) D)
    (Prod.sectR_comp_prod_id_eq ψ l) F

/-- The adjoint equivalence between the strict fiber restriction at {lean}`l` of the pullback of
{lean}`F` along $`\psi \times 𝟭` and the strict fiber restriction of {lean}`F` at $`\psi l`, with
forward arrow {name}`restrictFiberPullback` and reverse arrow {name}`restrictFiberPullbackInv`. -/
-- The body is exposed so that `hom` and `inv` reduce definitionally to `restrictFiberPullback`
-- and `restrictFiberPullbackInv`.
@[expose] def restrictFiberPullbackEquiv {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    Bicategory.Equivalence (((ψ.prod (𝟭 D)).toPseudofunctor.comp F).restrictFiber l)
      (F.restrictFiber (ψ.obj l)) :=
  (pullbackCompOfEqEquiv (Prod.sectR l D) (ψ.prod (𝟭 D)) (Prod.sectR (ψ.obj l) D)
    (Prod.sectR_comp_prod_id_eq ψ l) F).symm

/-- The components of {name}`restrictFiberPullback` are identities. -/
@[simp]
lemma restrictFiberPullback_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullback F ψ l).app a = 𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) :=
  rfl

/-- The components of {name}`restrictFiberPullbackInv` are identities. -/
@[simp]
lemma restrictFiberPullbackInv_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackInv F ψ l).app a = 𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩) :=
  rfl

/-- The naturality isomorphisms of {name}`restrictFiberPullback` are induced by
{name}`restrictFiber_comp_prod_map` and the unitors. -/
@[simp]
lemma restrictFiberPullback_naturality {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ)
    {a b : LocallyDiscrete D} (f : a ⟶ b) :
    (restrictFiberPullback F ψ l).naturality f =
      ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l f) ≪≫ (λ_ _).symm :=
  (pullbackCompOfEqInv_naturality (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F f).trans
      (cast_rightUnitor_trans_leftUnitor_symm rfl (restrictFiber_comp_prod_map F ψ l f))

/-- The naturality isomorphisms of {name}`restrictFiberPullbackInv` are induced by
{name}`Eq.symm` of {name}`restrictFiber_comp_prod_map` and the unitors. -/
@[simp]
lemma restrictFiberPullbackInv_naturality {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ)
    {a b : LocallyDiscrete D} (f : a ⟶ b) :
    (restrictFiberPullbackInv F ψ l).naturality f =
      ρ_ _ ≪≫ eqToIso (restrictFiber_comp_prod_map F ψ l f).symm ≪≫ (λ_ _).symm :=
  (pullbackCompOfEqHom_naturality (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F f).trans
      (cast_rightUnitor_trans_leftUnitor_symm (restrictFiber_comp_prod_map F ψ l f) rfl)

@[simp]
lemma restrictFiberPullbackEquiv_hom {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    (restrictFiberPullbackEquiv F ψ l).hom = restrictFiberPullback F ψ l :=
  rfl

@[simp]
lemma restrictFiberPullbackEquiv_inv {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) :
    (restrictFiberPullbackEquiv F ψ l).inv = restrictFiberPullbackInv F ψ l :=
  rfl

-- The two functors in `Prod.sectR_comp_prod_id_eq ψ l` agree definitionally on
-- objects. Both send `a.as` to `(ψ.obj l, a.as)`. Hence the comparison components
-- are identities, and the casts in the four unitor formulas have identical source
-- and target types. The equivalence here is reversed, interchanging unit and counit.
@[simp]
lemma restrictFiberPullbackEquiv_unit_hom_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).unit.hom.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).inv :=
  (pullbackCompOfEqEquiv_counit_inv_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

@[simp]
lemma restrictFiberPullbackEquiv_unit_inv_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).unit.inv.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).hom :=
  (pullbackCompOfEqEquiv_counit_hom_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

@[simp]
lemma restrictFiberPullbackEquiv_counit_hom_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).counit.hom.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).hom :=
  (pullbackCompOfEqEquiv_unit_inv_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

@[simp]
lemma restrictFiberPullbackEquiv_counit_inv_as_app {D : Type*} [Category* D]
    (F : LocallyDiscrete (Γ × D) ⥤ᵖ B) (ψ : Λ ⥤ Γ) (l : Λ) (a : LocallyDiscrete D) :
    (restrictFiberPullbackEquiv F ψ l).counit.inv.as.app a =
      (λ_ (𝟙 (F.obj ⟨(ψ.obj l, a.as)⟩))).inv :=
  (pullbackCompOfEqEquiv_unit_hom_as_app (Prod.sectR l D) (ψ.prod (𝟭 D))
    (Prod.sectR (ψ.obj l) D) (Prod.sectR_comp_prod_id_eq ψ l) F a).trans (cast_eq _ _)

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Functor

open Bicategory
open scoped Pseudofunctor.StrongTrans

/-- Promote a natural transformation into a strict bicategory using
{name}`Pseudofunctor.mapNatTrans` for the promoted identity functor. -/
def toPseudofunctorNatTrans {D B : Type*} [Category* D] [Bicategory B] [Strict B] {F K : D ⥤ B}
    (e : F ⟶ K) : F.toPseudofunctor' ⟶ K.toPseudofunctor' :=
  cast (congrArg₂ Pseudofunctor.StrongTrans
    (F.toPseudofunctor_comp_id_eq_toPseudofunctor')
    (K.toPseudofunctor_comp_id_eq_toPseudofunctor')) ((𝟭 B).toPseudofunctor'.mapNatTrans e)

/-- A promoted natural transformation has the original components. -/
@[simp]
theorem toPseudofunctorNatTrans_app {D B : Type*} [Category* D] [Bicategory B] [Strict B]
    {F K : D ⥤ B} (e : F ⟶ K) (x : LocallyDiscrete D) :
    (toPseudofunctorNatTrans e).app x = e.app x.as := by
  have aux {P P' Q Q' : LocallyDiscrete D ⥤ᵖ B} (hP : P = P') (hQ : Q = Q')
      (η : P ⟶ Q) : HEq ((cast (congrArg₂ Pseudofunctor.StrongTrans hP hQ) η).app x) (η.app x) := by
    subst P' Q'
    rfl
  exact eq_of_heq (aux (F.toPseudofunctor_comp_id_eq_toPseudofunctor')
    (K.toPseudofunctor_comp_id_eq_toPseudofunctor') _)

/-- The naturality isomorphism of a promoted transformation comes from the original naturality
equality. The heterogeneous equality accounts for the component types of the two isomorphisms. -/
theorem toPseudofunctorNatTrans_naturality {D B : Type*} [Category* D] [Bicategory B] [Strict B]
    {F K : D ⥤ B} (e : F ⟶ K) {x y : LocallyDiscrete D} (f : x ⟶ y) :
    HEq ((toPseudofunctorNatTrans e).naturality f) (eqToIso (e.naturality f.as)) := by
  have aux {P P' Q Q' : LocallyDiscrete D ⥤ᵖ B} (hP : P = P') (hQ : Q = Q')
      (η : P ⟶ Q) :
      HEq ((cast (congrArg₂ Pseudofunctor.StrongTrans hP hQ) η).naturality f) (η.naturality f) := by
    subst P' Q'
    rfl
  refine (aux (F.toPseudofunctor_comp_id_eq_toPseudofunctor')
    (K.toPseudofunctor_comp_id_eq_toPseudofunctor') _).trans (heq_of_eq ?_)
  rw [Pseudofunctor.mapNatTrans_naturality]
  rw [Pseudofunctor.isoMapOfCommSq_eq _ _ _ rfl]
  -- The comparisons for the promoted identity are all induced by equalities.
  simp only [Pseudofunctor.mapComp', PrelaxFunctor.map₂Iso_eqToIso,
    Functor.toPseudofunctor'_mapComp]
  repeat erw [eqToIso_trans]
  all_goals rfl

end CategoryTheory.Functor
