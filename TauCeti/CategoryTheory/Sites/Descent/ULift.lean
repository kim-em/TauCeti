/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting the universes of the fibres of a stack

Let $`F \colon \operatorname{LocallyDiscrete}(B_0) \to \mathrm{Cat}_{v', u'}` be a pseudofunctor.
Replacing every fibre $`F(b)` by the equivalent category
$`\operatorname{ULiftHom}_{w}(\operatorname{ULift}_{w'}(F(b)))`, whose objects live in
{forward_lean}`Type (max u' w')` and whose morphisms live in {forward_lean}`Type (max v' w)`, gives
a pseudofunctor
$`\operatorname{ulift}(F) \colon \operatorname{LocallyDiscrete}(B_0) \to \mathrm{Cat}_{\max(v', w), \max(u', w')}`
({forward (full := CategoryTheory.Pseudofunctor.ulift)}`Pseudofunctor.ulift`). Its pullback functors
and its unit and composition isomorphisms are those of $`F`, conjugated by the equivalences
$`F(b) \simeq \operatorname{ulift}(F)(b)` ({forward}`CategoryTheory.Pseudofunctor.ulift.equivalence`
$`b`).

For a category $`C`, a pseudofunctor
$`F \colon \operatorname{LocallyDiscrete}(C^{\mathrm{op}}) \to \mathrm{Cat}` and a family of
morphisms $`f i : X i \longrightarrow S`, the descent data for $`F` and for
$`\operatorname{ulift}(F)` relative to $`f` are equivalent
({forward (full := CategoryTheory.Pseudofunctor.ulift.descentDataEquivalence)}`Pseudofunctor.ulift.descentDataEquivalence`),
compatibly with the functors from the fibres over $`S`
({forward (full := CategoryTheory.Pseudofunctor.ulift.toDescentDataIso)}`Pseudofunctor.ulift.toDescentDataIso`).
Hence $`\operatorname{ulift}(F)` is a prestack, respectively a stack, for a Grothendieck topology
$`J` if and only if $`F` is
({forward (full := CategoryTheory.Pseudofunctor.isPrestack_ulift_iff)}`Pseudofunctor.isPrestack_ulift_iff`,
{forward (full := CategoryTheory.Pseudofunctor.isStack_ulift_iff)}`Pseudofunctor.isStack_ulift_iff`).

Strong transformations only relate pseudofunctors with values in the same
{forward_lean (ns := CategoryTheory.Pseudofunctor.ulift)}`Cat.{v', u'}`, so
{name (scope := "TauCeti.CategoryTheory.Sites.Descent.StrongTrans")}`CategoryTheory.Pseudofunctor.isStack_iff_of_isEquivalence`
cannot directly compare $`F` with a pseudofunctor whose fibres live in larger universes. To transfer
the stack property in that situation, one compares $`\operatorname{ulift}(F)` with the other
pseudofunctor instead, and
{forward (full := CategoryTheory.Pseudofunctor.isStack_ulift_iff)}`isStack_ulift_iff` brings the
stack property back to $`F`.

The descent data, prestacks and stacks are Mathlib's
{name (full := CategoryTheory.Pseudofunctor.DescentData)}`Pseudofunctor.DescentData`,
{name (full := CategoryTheory.Pseudofunctor.IsPrestack)}`Pseudofunctor.IsPrestack` and
{name (full := CategoryTheory.Pseudofunctor.IsStack)}`Pseudofunctor.IsStack`, by Joël Riou and
Christian Merten.

## Main declarations

* {forward}`CategoryTheory.Pseudofunctor.ulift`: the pseudofunctor with lifted fibres.
* {forward}`CategoryTheory.Pseudofunctor.ulift.descentDataEquivalence`: descent data for $`F` and
  for $`\operatorname{ulift}(F)` are equivalent.
* {forward}`CategoryTheory.Pseudofunctor.isPrestack_ulift_iff`,
  {forward}`CategoryTheory.Pseudofunctor.isStack_ulift_iff`: $`\operatorname{ulift}(F)` is a
  prestack, respectively a stack, if and only if $`F` is.
-/

public section

universe w w' t v' v u' u

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory LocallyDiscreteOpToCat

attribute [local instance] uliftCategory

section

variable {B₀ : Type*} [Category B₀] (F : LocallyDiscrete B₀ ⥤ᵖ Cat.{v', u'})

open ULiftHomULiftCategory in
/-- The pseudofunctor {lean}`F` with fibres
$`\operatorname{ULiftHom}_{w}(\operatorname{ULift}_{w'}(F(b)))`: its pullback functors and its unit
and composition isomorphisms are those of {lean}`F`, conjugated by the equivalences
{name}`ULiftHomULiftCategory.equiv`. In {lean}`F.ulift.{w, w'}` the universe $`w` lifts the
morphisms and $`w'` the objects, as in {lean}`Cat.{max v' w, max u' w'}`. -/
@[expose] def ulift : LocallyDiscrete B₀ ⥤ᵖ Cat.{max v' w, max u' w'} :=
  -- A morphism of `ULiftHom (ULift F(b))` is by definition `ULift.up` of a morphism of `F(b)`,
  -- and `(equiv _).functor.map` is `ULift.up`. So each naturality and coherence field below is
  -- `congrArg ULift.up` applied to the corresponding equation for `F`.
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun b ↦ Cat.of (ULiftHom.{w} (ULift.{w'} (F.obj (.mk b)))))
    (fun f ↦ (equiv.{w, w'} _).inverse ⋙ (F.map f.toLoc).toFunctor ⋙ (equiv.{w, w'} _).functor)
    (fun b ↦ NatIso.ofComponents (fun x ↦ (equiv.{w, w'} _).functor.mapIso
      ((Cat.Hom.toNatIso (F.mapId' (𝟙 b).toLoc rfl)).app ((equiv.{w, w'} _).inverse.obj x)))
      (fun φ ↦ congrArg ULift.up ((F.mapId' (𝟙 b).toLoc rfl).hom.toNatTrans.naturality φ.down)))
    (fun f g fg h ↦ NatIso.ofComponents (fun x ↦ (equiv.{w, w'} _).functor.mapIso
      ((Cat.Hom.toNatIso (F.mapComp' f.toLoc g.toLoc fg.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, h]))).app ((equiv.{w, w'} _).inverse.obj x)))
      (fun φ ↦ congrArg ULift.up ((F.mapComp' f.toLoc g.toLoc fg.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, h])).hom.toNatTrans.naturality φ.down)))
    (fun f g h fg gh fgh hfg hgh hfgh x ↦ congrArg ULift.up
      (F.mapComp'_hom_app_comp_map_mapComp'_hom_app f.toLoc g.toLoc h.toLoc fg.toLoc gh.toLoc
        fgh.toLoc (by rw [← Quiver.Hom.comp_toLoc, hfg]) (by rw [← Quiver.Hom.comp_toLoc, hgh])
        (by rw [← Quiver.Hom.comp_toLoc, hfgh])
        (by rw [← Quiver.Hom.comp_toLoc, Category.comp_eq_of_comp_eq hfg hgh hfgh])
        ((equiv.{w, w'} _).inverse.obj x)))
    (fun f x ↦ congrArg ULift.up
      (F.mapComp'_hom_app_comp_map_mapId'_hom_app (𝟙 _).toLoc rfl f.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, Category.id_comp]) ((equiv.{w, w'} _).inverse.obj x)))
    (fun f x ↦ congrArg ULift.up
      (F.mapComp'_hom_app_comp_mapId'_hom_app (𝟙 _).toLoc rfl f.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, Category.comp_id]) ((equiv.{w, w'} _).inverse.obj x)))

/-- The equivalence {name}`ULiftHomULiftCategory.equiv` between a fibre of {lean}`F` and the
corresponding fibre of {lean}`F.ulift`. -/
abbrev ulift.equivalence (b : LocallyDiscrete B₀) : F.obj b ≌ (F.ulift.{w, w'}).obj b :=
  ULiftHomULiftCategory.equiv.{w, w'} _

/-- The fibre of {lean}`F.ulift` over {lean}`b` is
$`\operatorname{ULiftHom}_{w}(\operatorname{ULift}_{w'}(F(b)))`. -/
lemma ulift_obj (b : LocallyDiscrete B₀) :
    (F.ulift.{w, w'}).obj b = Cat.of (ULiftHom.{w} (ULift.{w'} (F.obj b))) :=
  rfl

/-- The pullback functors of {lean}`F.ulift` are those of {lean}`F`, conjugated by the equivalences
{name}`ulift.equivalence`. -/
@[simp]
lemma ulift_map_toFunctor {b b' : LocallyDiscrete B₀} (f : b ⟶ b') :
    (F.ulift.{w, w'}.map f).toFunctor = (ulift.equivalence.{w, w'} F b).inverse ⋙
      (F.map f).toFunctor ⋙ (ulift.equivalence.{w, w'} F b').functor :=
  rfl

/-- The unit isomorphisms of {lean}`F.ulift` are those of {lean}`F`. -/
@[simp]
lemma ulift_mapId_hom_toNatTrans_app (b : LocallyDiscrete B₀) (x : (F.ulift.{w, w'}).obj b) :
    (F.ulift.{w, w'}.mapId b).hom.toNatTrans.app x = (ulift.equivalence.{w, w'} F b).functor.map
      ((F.mapId b).hom.toNatTrans.app ((ulift.equivalence.{w, w'} F b).inverse.obj x)) := by
  -- By construction, the unit isomorphism of `F.ulift` at `b` lifts that of `F` at the identity
  -- of `b.as`, which is the identity of `b`.
  rw [← F.mapId'_eq_mapId]
  rfl

/-- The inverses of the unit isomorphisms of {lean}`F.ulift` are those of {lean}`F`. -/
@[simp]
lemma ulift_mapId_inv_toNatTrans_app (b : LocallyDiscrete B₀) (x : (F.ulift.{w, w'}).obj b) :
    (F.ulift.{w, w'}.mapId b).inv.toNatTrans.app x = (ulift.equivalence.{w, w'} F b).functor.map
      ((F.mapId b).inv.toNatTrans.app ((ulift.equivalence.{w, w'} F b).inverse.obj x)) := by
  rw [← F.mapId'_eq_mapId]
  rfl

/-- The composition isomorphisms of {lean}`F.ulift`, at arbitrary factorizations, are those of
{lean}`F`. -/
@[simp]
lemma ulift_mapComp'_hom_toNatTrans_app {b₀ b₁ b₂ : LocallyDiscrete B₀} (f : b₀ ⟶ b₁)
    (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂) (h : f ≫ g = fg) (x : (F.ulift.{w, w'}).obj b₀) :
    (F.ulift.{w, w'}.mapComp' f g fg h).hom.toNatTrans.app x =
      (ulift.equivalence.{w, w'} F b₂).functor.map ((F.mapComp' f g fg h).hom.toNatTrans.app
        ((ulift.equivalence.{w, w'} F b₀).inverse.obj x)) := by
  subst h
  conv_lhs => rw [mapComp'_eq_mapComp]
  -- By construction, the composition isomorphism of `F.ulift` lifts the flexible one of `F` at
  -- the composite of `f.as` and `g.as`, which is `f ≫ g`.
  rfl

/-- The inverses of the composition isomorphisms of {lean}`F.ulift`, at arbitrary factorizations,
are those of {lean}`F`. -/
@[simp]
lemma ulift_mapComp'_inv_toNatTrans_app {b₀ b₁ b₂ : LocallyDiscrete B₀} (f : b₀ ⟶ b₁)
    (g : b₁ ⟶ b₂) (fg : b₀ ⟶ b₂) (h : f ≫ g = fg) (x : (F.ulift.{w, w'}).obj b₀) :
    (F.ulift.{w, w'}.mapComp' f g fg h).inv.toNatTrans.app x =
      (ulift.equivalence.{w, w'} F b₂).functor.map ((F.mapComp' f g fg h).inv.toNatTrans.app
        ((ulift.equivalence.{w, w'} F b₀).inverse.obj x)) := by
  subst h
  conv_lhs => rw [mapComp'_eq_mapComp]
  -- By construction, the composition isomorphism of `F.ulift` lifts the flexible one of `F` at
  -- the composite of `f.as` and `g.as`, which is `f ≫ g`.
  rfl

end

section Descent

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'})

/-- The pullback {name}`LocallyDiscreteOpToCat.pullHom` of a morphism for {lean}`F.ulift` is the
pullback of the underlying morphism for {lean}`F`. -/
lemma ulift_pullHom ⦃X₁ X₂ : C⦄ ⦃M₁ : (F.ulift.{w, w'}).obj (.mk (op X₁))⦄
    ⦃M₂ : (F.ulift.{w, w'}).obj (.mk (op X₂))⦄ ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (φ : ((F.ulift.{w, w'}).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
      ((F.ulift.{w, w'}).map f₂.op.toLoc).toFunctor.obj M₂) ⦃Y' : C⦄
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂) :
    pullHom φ g gf₁ gf₂ hgf₁ hgf₂ = (ulift.equivalence.{w, w'} F _).functor.map
      (pullHom (F := F) (f₁ := f₁) (f₂ := f₂) (M₁ := (ulift.equivalence.{w, w'} F _).inverse.obj M₁)
        (M₂ := (ulift.equivalence.{w, w'} F _).inverse.obj M₂)
        ((ulift.equivalence.{w, w'} F _).inverse.map φ) g gf₁ gf₂ hgf₁ hgf₂) := by
  rw [pullHom, ulift_mapComp'_hom_toNatTrans_app, ulift_mapComp'_inv_toNatTrans_app]
  -- The pullback functors of `F.ulift` are those of `F` conjugated by `ulift.equivalence`
  -- (`ulift_map_toFunctor`), so this is `Functor.map_comp` for the lifting functor.
  exact ((Functor.map_comp _ _ _).trans (_ ≫= Functor.map_comp _ _ _)).symm

variable {ι : Type t} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

namespace ulift

/-- A descent datum for {lean}`F` gives a descent datum for {lean}`F.ulift`, with the lifted objects
and compatibility morphisms. -/
@[expose, simps]
def descentDataFunctor : F.DescentData f ⥤ (F.ulift.{w, w'}).DescentData f where
  obj D :=
    { obj i := (equivalence.{w, w'} F _).functor.obj (D.obj i)
      hom _ q _ _ f₁ f₂ hf₁ hf₂ := (equivalence.{w, w'} F _).functor.map (D.hom q f₁ f₂ hf₁ hf₂)
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        (ulift_pullHom.{w, w'} F _ g gf₁ gf₂ hgf₁ hgf₂).trans (congrArg
          (equivalence.{w, w'} F _).functor.map
          (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂))
      hom_self Y q i g hg :=
        (congrArg (equivalence.{w, w'} F _).functor.map (D.hom_self q g hg)).trans
          (Functor.map_id _ _)
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := (Functor.map_comp _ _ _).symm.trans
        (congrArg (equivalence.{w, w'} F _).functor.map (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)) }
  map φ :=
    { hom i := (equivalence.{w, w'} F _).functor.map (φ.hom i)
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := (Functor.map_comp _ _ _).symm.trans
        ((congrArg (equivalence.{w, w'} F _).functor.map (φ.comm q f₁ f₂ hf₁ hf₂)).trans
          (Functor.map_comp _ _ _)) }

/-- A descent datum for {lean}`F.ulift` gives a descent datum for {lean}`F`, with the underlying
objects and compatibility morphisms. -/
@[expose, simps]
def descentDataInverse : (F.ulift.{w, w'}).DescentData f ⥤ F.DescentData f where
  obj D :=
    { obj i := (equivalence.{w, w'} F _).inverse.obj (D.obj i)
      hom _ q _ _ f₁ f₂ hf₁ hf₂ := (equivalence.{w, w'} F _).inverse.map (D.hom q f₁ f₂ hf₁ hf₂)
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ :=
        congrArg (equivalence.{w, w'} F _).inverse.map
          ((ulift_pullHom.{w, w'} F _ g gf₁ gf₂ hgf₁ hgf₂).symm.trans
            (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂))
      hom_self Y q i g hg :=
        (congrArg (equivalence.{w, w'} F _).inverse.map (D.hom_self q g hg)).trans
          (Functor.map_id _ _)
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ := (Functor.map_comp _ _ _).symm.trans
        (congrArg (equivalence.{w, w'} F _).inverse.map (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)) }
  map φ :=
    { hom i := (equivalence.{w, w'} F _).inverse.map (φ.hom i)
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ := (Functor.map_comp _ _ _).symm.trans
        ((congrArg (equivalence.{w, w'} F _).inverse.map (φ.comm q f₁ f₂ hf₁ hf₂)).trans
          (Functor.map_comp _ _ _)) }

/-- Descent data for {lean}`F` and for {lean}`F.ulift` relative to a family of morphisms are
equivalent. -/
@[expose, simps]
def descentDataEquivalence : F.DescentData f ≌ (F.ulift.{w, w'}).DescentData f where
  functor := descentDataFunctor F f
  inverse := descentDataInverse F f
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp _ := by ext; exact Category.id_comp _

/-- The equivalence {name}`ulift.descentDataEquivalence` is compatible with the functors from the
fibres over {lean}`S` to descent data, through the identities of the lifted objects. -/
def toDescentDataIso :
    F.toDescentData f ⋙ (descentDataEquivalence.{w, w'} F f).functor ≅
      (equivalence.{w, w'} F _).functor ⋙ (F.ulift.{w, w'}).toDescentData f :=
  NatIso.ofComponents
    (fun M ↦ DescentData.isoMk (fun _ ↦ Iso.refl _) fun Y q i₁ i₂ f₁ f₂ _ _ ↦ by
      simp only [Iso.refl_hom]
      refine ((Functor.map_id _ _ =≫ _).trans (Category.id_comp _)).trans
        (Eq.trans ?_ ((_ ≫= Functor.map_id _ _).trans (Category.comp_id _)).symm)
      -- The compatibility morphisms of the descent datum of a lifted object are composites of
      -- composition isomorphisms of `F.ulift`.
      change (F.ulift.{w, w'}.mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc _).inv.toNatTrans.app
          _ ≫ (F.ulift.{w, w'}.mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc _).hom.toNatTrans.app
          _ = _
      rw [ulift_mapComp'_inv_toNatTrans_app, ulift_mapComp'_hom_toNatTrans_app]
      exact (Functor.map_comp _ _ _).symm)
    fun _ ↦ by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm

end ulift

variable {F f}

/-- The functor from the fibre of {lean}`F.ulift` over {lean}`S` to descent data relative to
{lean}`f` is fully faithful if and only if that of {lean}`F` is. -/
lemma nonempty_fullyFaithful_toDescentData_ulift_iff :
    Nonempty ((F.ulift.{w, w'}).toDescentData f).FullyFaithful ↔
      Nonempty (F.toDescentData f).FullyFaithful := by
  let e := ulift.equivalence.{w, w'} F (.mk (op S))
  let E := ulift.descentDataEquivalence.{w, w'} F f
  let α := ulift.toDescentDataIso.{w, w'} F f
  refine ⟨fun ⟨h⟩ ↦ ⟨?_⟩, fun ⟨h⟩ ↦ ⟨?_⟩⟩
  · exact ((e.fullyFaithfulFunctor.comp h).comp E.fullyFaithfulInverse).ofIso
      (Functor.isoWhiskerRight α.symm E.inverse ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _)
  · exact ((e.fullyFaithfulInverse.comp h).comp E.fullyFaithfulFunctor).ofIso
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse α ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
        Functor.leftUnitor _)

/-- The functor from the fibre of {lean}`F.ulift` over {lean}`S` to descent data relative to
{lean}`f` is an equivalence if and only if that of {lean}`F` is. -/
lemma isEquivalence_toDescentData_ulift_iff :
    ((F.ulift.{w, w'}).toDescentData f).IsEquivalence ↔ (F.toDescentData f).IsEquivalence := by
  let e := ulift.equivalence.{w, w'} F (.mk (op S))
  let E := ulift.descentDataEquivalence.{w, w'} F f
  let α := ulift.toDescentDataIso.{w, w'} F f
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have := Functor.isEquivalence_of_iso α.symm
    exact Functor.isEquivalence_of_comp_right _ E.functor
  · have := Functor.isEquivalence_of_iso α
    exact Functor.isEquivalence_of_comp_left e.functor _

variable (F)

/-- {lean}`F.ulift` satisfies the descent of morphisms along a presieve if and only if {lean}`F`
does. -/
lemma isPrestackFor_ulift_iff (R : Presieve S) :
    (F.ulift.{w, w'}).IsPrestackFor R ↔ F.IsPrestackFor R := by
  simp only [isPrestackFor_iff]
  exact nonempty_fullyFaithful_toDescentData_ulift_iff

/-- {lean}`F.ulift` has effective descent along a presieve if and only if {lean}`F` does. -/
lemma isStackFor_ulift_iff (R : Presieve S) :
    (F.ulift.{w, w'}).IsStackFor R ↔ F.IsStackFor R := by
  simp only [isStackFor_iff]
  exact isEquivalence_toDescentData_ulift_iff

variable {J : GrothendieckTopology C}

/-- {lean}`F.ulift` is a prestack for {lean}`J` if and only if {lean}`F` is. -/
theorem isPrestack_ulift_iff : (F.ulift.{w, w'}).IsPrestack J ↔ F.IsPrestack J :=
  ⟨fun _ ↦ .of_isPrestackFor fun _ R hR ↦
      (isPrestackFor_ulift_iff F R.arrows).1 ((F.ulift.{w, w'}).isPrestackFor' R hR),
    fun _ ↦ .of_isPrestackFor fun _ R hR ↦
      (isPrestackFor_ulift_iff F R.arrows).2 (F.isPrestackFor' R hR)⟩

/-- *Lifting the universes of the fibres preserves stacks*: {lean}`F.ulift` is a stack for {lean}`J`
if and only if {lean}`F` is. -/
theorem isStack_ulift_iff : (F.ulift.{w, w'}).IsStack J ↔ F.IsStack J :=
  ⟨fun _ ↦ .of_isStackFor fun _ R hR ↦
      (isStackFor_ulift_iff F R.arrows).1 ((F.ulift.{w, w'}).isStackFor' R hR),
    fun _ ↦ .of_isStackFor fun _ R hR ↦
      (isStackFor_ulift_iff F R.arrows).2 (F.isStackFor' R hR)⟩

/-- The lift of a stack is a stack. -/
instance [F.IsStack J] : (F.ulift.{w, w'}).IsStack J :=
  (isStack_ulift_iff F).2 inferInstance

end Descent

end CategoryTheory.Pseudofunctor
