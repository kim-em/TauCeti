/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

/-!
# Cartesian functors between Grothendieck constructions

For fibred categories `𝒳` and `𝒴` over `𝒮` with cleavages `L` and `L'`, cartesian functors
`𝒳 ⥤ᵇ 𝒴` induce strong transformations between the pseudofunctors of the cleavages
(`BasedFunctor.pseudofunctorStrongTrans`), and natural transformations over the identity of `𝒮`
induce modifications. This is a fully faithful functor
`BasedFunctor.pseudofunctorStrongTransFunctor L L'` from the category `CartesianFunctors 𝒳 𝒴`: a
natural transformation over `𝒮` is determined by its components on the fibres, and a modification
gives a natural transformation over `𝒮` since every morphism of `𝒳` factors as a vertical morphism
followed by a chosen cartesian lift.

For pseudofunctors `F` and `G`, every strong transformation between the pseudofunctors of
cleavages of `∫ᶜ F` and `∫ᶜ G` is induced by a cartesian functor `basedMap α`, by conjugation with
the equivalences `toPseudofunctorEquivalence`. Combining with precomposition and postcomposition
by these equivalences, strong transformations `F ⟶ G` are equivalent to cartesian functors
`∫ᶜ F ⥤ᵇ ∫ᶜ G` (`Pseudofunctor.CoGrothendieck.basedMapEquivalence`), with `α` corresponding to
`basedMap α` (`basedMapEquivalenceFunctorObjIso`). This is the action on hom categories of the
equivalence between pseudofunctors and fibred categories (Stacks, Tag 02XJ).

## Main declarations

* `CategoryTheory.Bicategory.Equivalence.precompInvEquivalence`,
  `CategoryTheory.Bicategory.Equivalence.postcompEquivalence`: composition with an equivalence in
  a bicategory is an equivalence of hom categories.
* `CategoryTheory.CartesianFunctors 𝒳 𝒴`: the category of cartesian functors over `𝒮`.
* `CategoryTheory.BasedFunctor.fullyFaithfulPseudofunctorStrongTransFunctor`.
* `CategoryTheory.Pseudofunctor.CoGrothendieck.basedMapEquivalence`.

## References

* [Stacks Project, Section 02XJ](https://stacks.math.columbia.edu/tag/02XJ)
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

open CategoryTheory.Functor

namespace CategoryTheory

open Bicategory Opposite Pseudofunctor.StrongTrans Fiber

namespace Bicategory.Equivalence

variable {B : Type*} [Bicategory B] {a a' : B} (e : a ≌ a') (b : B)

/-- Precomposition with the inverse of an equivalence `e : a ≌ a'` in a bicategory is an
equivalence of hom categories `(a ⟶ b) ≌ (a' ⟶ b)`. -/
noncomputable def precompInvEquivalence : (a ⟶ b) ≌ (a' ⟶ b) :=
  .mk { obj f := e.inv ≫ f, map θ := e.inv ◁ θ } { obj g := e.hom ≫ g, map θ := e.hom ◁ θ }
    (NatIso.ofComponents (fun f ↦ (λ_ f).symm ≪≫ whiskerRightIso e.unit f ≪≫ α_ _ _ _)
      fun θ ↦ by
        dsimp
        simp only [whiskerRightIso_hom, Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right])
    (NatIso.ofComponents (fun g ↦ (α_ _ _ _).symm ≪≫ whiskerRightIso e.counit g ≪≫ λ_ g)
      fun θ ↦ by
        dsimp
        simp only [whiskerRightIso_hom, Category.assoc]
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          leftUnitor_naturality])

/-- Postcomposition with an equivalence `e : a ≌ a'` in a bicategory is an equivalence of hom
categories `(b ⟶ a) ≌ (b ⟶ a')`. -/
noncomputable def postcompEquivalence : (b ⟶ a) ≌ (b ⟶ a') :=
  .mk { obj f := f ≫ e.hom, map θ := θ ▷ e.hom } { obj g := g ≫ e.inv, map θ := θ ▷ e.inv }
    (NatIso.ofComponents (fun f ↦ (ρ_ f).symm ≪≫ whiskerLeftIso f e.unit ≪≫ (α_ _ _ _).symm)
      fun θ ↦ by
        dsimp
        simp only [whiskerLeftIso_hom, Category.assoc]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left])
    (NatIso.ofComponents (fun g ↦ α_ _ _ _ ≪≫ whiskerLeftIso g e.counit ≪≫ ρ_ g)
      fun θ ↦ by
        dsimp
        simp only [whiskerLeftIso_hom, Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          rightUnitor_naturality])

end Bicategory.Equivalence

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮]

/-- The category of cartesian functors between two categories over `𝒮`, with the natural
transformations over the identity of `𝒮` as morphisms. -/
abbrev CartesianFunctors (𝒳 𝒴 : BasedCategory.{v₂, u₂} 𝒮) :=
  ObjectProperty.FullSubcategory (fun Φ : 𝒳 ⥤ᵇ 𝒴 ↦ Φ.IsCartesian)

namespace BasedFunctor

variable {𝒳 𝒴 : BasedCategory.{v₂, u₂} 𝒮} [𝒳.p.IsFibered] [𝒴.p.IsFibered]
  (L : 𝒳.p.Cleavage) (L' : 𝒴.p.Cleavage)

instance (Φ : CartesianFunctors 𝒳 𝒴) : Φ.obj.IsCartesian := Φ.property

/-- Cartesian functors induce strong transformations between the pseudofunctors of cleavages,
and natural transformations over the identity of `𝒮` induce modifications. -/
@[simps! obj map_as]
noncomputable def pseudofunctorStrongTransFunctor :
    CartesianFunctors 𝒳 𝒴 ⥤ (L.pseudofunctor ⟶ L'.pseudofunctor) where
  obj Φ := Φ.obj.pseudofunctorStrongTrans L L'
  map θ := ⟨BasedNatTrans.pseudofunctorModification L L' θ.hom⟩
  map_id _ := by
    ext S : 2
    simp
    rfl
  map_comp _ _ := by
    ext S : 2
    simp
    rfl

variable {L L'}

section Preimage

variable {Φ Ψ : CartesianFunctors 𝒳 𝒴}
  (Γ : Φ.obj.pseudofunctorStrongTrans L L' ⟶ Ψ.obj.pseudofunctorStrongTrans L L')

/-- The component at `a` of the natural transformation over `𝒮` given by a modification: the
component of the modification over `𝒳.p.obj a`, at `a`. -/
noncomputable def preimageApp (a : 𝒳.obj) : Φ.obj.obj a ⟶ Ψ.obj.obj a :=
  fiberInclusion.map ((Γ.as.app ⟨op (𝒳.p.obj a)⟩).toNatTrans.app (Fiber.mk rfl))

lemma preimageApp_eq {S : 𝒮} (a : Fiber 𝒳.p S) :
    preimageApp Γ a.val = fiberInclusion.map ((Γ.as.app ⟨op S⟩).toNatTrans.app a) := by
  obtain ⟨a, rfl⟩ := a
  rfl

/-- The modification condition of `Γ`, at the chosen cartesian lift of `f` with codomain `b`. -/
lemma preimageApp_comp_map_cleavageHom {R S : 𝒮} (f : R ⟶ S) (b : Fiber 𝒳.p S) :
    preimageApp Γ (L.obj f b).val ≫ Ψ.obj.map (L.hom f b) =
      Φ.obj.map (L.hom f b) ≫ preimageApp Γ b.val := by
  have h := app_comp_naturalityObjIso_hom Γ f.op.toLoc b
  erw [naturalityObjIso_hom, naturalityObjIso_hom] at h
  change (Γ.as.app ⟨op R⟩).toNatTrans.app (L.obj f b) ≫
      (Ψ.obj.fiberFunctorPullbackIso L L' f).inv.app b =
    (Φ.obj.fiberFunctorPullbackIso L L' f).inv.app b ≫
      (L'.pullback f).map ((Γ.as.app ⟨op S⟩).toNatTrans.app b) at h
  have h' := congrArg fiberInclusion.map h
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h'
  have h'' := h' =≫ L'.hom f ((Ψ.obj.fiberFunctor S).obj b)
  simp only [Category.assoc] at h''
  -- `erw`: the fibre morphisms are typed in the values of the pseudofunctors of the cleavages.
  erw [fiberFunctorPullbackIso_inv_app_fac, Cleavage.pullback_map_fac,
    fiberFunctorPullbackIso_inv_app_fac_assoc] at h''
  rw [mapCleavageHom_eq, mapCleavageHom_eq] at h''
  rw [preimageApp_eq Γ (L.obj f b), preimageApp_eq Γ b]
  exact h''

/-- The natural transformation over `𝒮` between cartesian functors given by a modification
between the induced strong transformations. -/
noncomputable def preimage : Φ ⟶ Ψ :=
  ObjectProperty.homMk
    { app := preimageApp Γ
      naturality a b φ := by
        let a' : Fiber 𝒳.p (𝒳.p.obj a) := Fiber.mk rfl
        let b' : Fiber 𝒳.p (𝒳.p.obj b) := Fiber.mk rfl
        let φ' : fiberInclusion.obj a' ⟶ fiberInclusion.obj b' := φ
        have : IsHomLift 𝒳.p (𝒳.p.map φ) φ' := IsHomLift.map 𝒳.p φ
        let v : a' ⟶ L.obj (𝒳.p.map φ) b' := L.lift (𝒳.p.map φ) φ'
        have hφ : φ = fiberInclusion.map v ≫ L.hom (𝒳.p.map φ) b' :=
          (L.lift_fac (𝒳.p.map φ) φ').symm
        have hv : Φ.obj.map (fiberInclusion.map v) ≫
            fiberInclusion.map ((Γ.as.app ⟨op (𝒳.p.obj a)⟩).toNatTrans.app
              (L.obj (𝒳.p.map φ) b')) =
            preimageApp Γ a ≫ Ψ.obj.map (fiberInclusion.map v) :=
          congrArg fiberInclusion.map ((Γ.as.app ⟨op (𝒳.p.obj a)⟩).toNatTrans.naturality v)
        have hc := preimageApp_comp_map_cleavageHom Γ (𝒳.p.map φ) b'
        rw [preimageApp_eq Γ (L.obj _ b')] at hc
        have e₁ : Φ.obj.map φ = Φ.obj.map (fiberInclusion.map v) ≫
            Φ.obj.map (L.hom (𝒳.p.map φ) b') :=
          (congrArg Φ.obj.map hφ).trans (Φ.obj.map_comp _ _)
        have e₂ : Ψ.obj.map φ = Ψ.obj.map (fiberInclusion.map v) ≫
            Ψ.obj.map (L.hom (𝒳.p.map φ) b') :=
          (congrArg Ψ.obj.map hφ).trans (Ψ.obj.map_comp _ _)
        rw [e₁, e₂]
        exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc.symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans
            (Category.assoc _ _ _))))
      isHomLift' a := ((Γ.as.app ⟨op (𝒳.p.obj a)⟩).toNatTrans.app (Fiber.mk rfl)).property }

end Preimage

variable (L L') in
/-- Cartesian functors between fibred categories correspond to strong transformations between
the pseudofunctors of cleavages: `pseudofunctorStrongTransFunctor` is fully faithful. -/
noncomputable def fullyFaithfulPseudofunctorStrongTransFunctor :
    (pseudofunctorStrongTransFunctor L L').FullyFaithful where
  preimage Γ := preimage Γ
  map_preimage Γ := Pseudofunctor.StrongTrans.homCategory.ext fun S ↦ by
    rw [pseudofunctorStrongTransFunctor_map_as, BasedNatTrans.pseudofunctorModification_app]
    exact Cat.Hom₂.ext (NatTrans.ext (funext fun x ↦ Fiber.hom_ext
      ((BasedNatTrans.fiberInclusion_map_fiberNatTrans_app _ _ x).trans (preimageApp_eq Γ x))))
  preimage_map θ := by
    ext a
    change preimageApp _ a = _
    unfold preimageApp
    rw [pseudofunctorStrongTransFunctor_map_as, BasedNatTrans.pseudofunctorModification_app]
    exact BasedNatTrans.fiberInclusion_map_fiberNatTrans_app _ _ _

end BasedFunctor

namespace Pseudofunctor.CoGrothendieck

open Bicategory.Equivalence BasedFunctor

variable {F G : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{max v₁ v₂, max u₁ u₂}}
  (L : (forget F).Cleavage) (L' : (forget G).Cleavage)

/-- For `α : F ⟶ G`, the strong transformation between the pseudofunctors of cleavages induced by
the cartesian functor `basedMap α` is the conjugate of `α` by `toPseudofunctorEquivalence`. -/
noncomputable def basedMapPseudofunctorStrongTransIso (α : F ⟶ G) :
    (basedMap α).pseudofunctorStrongTrans L L' ≅
      (toPseudofunctorEquivalence L).inv ≫ α ≫ (toPseudofunctorEquivalence L').hom :=
  ((precompInvEquivalence (toPseudofunctorEquivalence L) _).counitIso.app _).symm ≪≫
    (precompInvEquivalence (toPseudofunctorEquivalence L) _).functor.mapIso
      (whiskerRightIso (eqToIso (toPseudofunctorEquivalence_hom L)) _ ≪≫
        toPseudofunctorStrongTransCompIso α L L' ≪≫
          whiskerLeftIso α (eqToIso (toPseudofunctorEquivalence_hom L')).symm)

/-- Every strong transformation between the pseudofunctors of cleavages of `∫ᶜ F` and `∫ᶜ G` is
induced by a cartesian functor, namely `basedMap` of its conjugate by
`toPseudofunctorEquivalence`. -/
noncomputable def basedMapConjIso (η : L.pseudofunctor ⟶ L'.pseudofunctor) :
    (basedMap ((toPseudofunctorEquivalence L).hom ≫ η ≫
      (toPseudofunctorEquivalence L').inv)).pseudofunctorStrongTrans L L' ≅ η :=
  ((precompInvEquivalence (toPseudofunctorEquivalence L) _).fullyFaithfulInverse).preimageIso
    (whiskerRightIso (eqToIso (toPseudofunctorEquivalence_hom L)) _ ≪≫
      toPseudofunctorStrongTransCompIso _ L L' ≪≫
      whiskerLeftIso _ (eqToIso (toPseudofunctorEquivalence_hom L')).symm ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso η (toPseudofunctorEquivalence L').counit ≪≫
        ρ_ η))

instance :
    (pseudofunctorStrongTransFunctor (𝒳 := basedCategory F) (𝒴 := basedCategory G) L L').EssSurj
    where
  mem_essImage η := ⟨⟨basedMap _, inferInstance⟩, ⟨basedMapConjIso L L' η⟩⟩

instance : (pseudofunctorStrongTransFunctor (𝒳 := basedCategory F) (𝒴 := basedCategory G) L
    L').IsEquivalence where
  faithful := (fullyFaithfulPseudofunctorStrongTransFunctor (𝒳 := basedCategory F)
    (𝒴 := basedCategory G) L L').faithful
  full := (fullyFaithfulPseudofunctorStrongTransFunctor (𝒳 := basedCategory F)
    (𝒴 := basedCategory G) L L').full

variable (F G) in
/-- **Strong transformations are cartesian functors.** Strong transformations `F ⟶ G` between
pseudofunctors are equivalent to cartesian functors `∫ᶜ F ⥤ ∫ᶜ G` over `𝒮`, with natural
transformations over the identity of `𝒮` as morphisms. A transformation `α` corresponds to
`basedMap α` (`basedMapEquivalenceFunctorObjIso`). -/
noncomputable def basedMapEquivalence :
    (F ⟶ G) ≌ CartesianFunctors (basedCategory F) (basedCategory G) :=
  ((postcompEquivalence (toPseudofunctorEquivalence (IsPreFibered.cleavage (forget G))) F).trans
    (precompInvEquivalence (toPseudofunctorEquivalence (IsPreFibered.cleavage (forget F))) _)).trans
      (pseudofunctorStrongTransFunctor (𝒳 := basedCategory F) (𝒴 := basedCategory G)
        (IsPreFibered.cleavage (forget F))
        (IsPreFibered.cleavage (forget G))).asEquivalence.symm

/-- The equivalence `basedMapEquivalence` sends a transformation `α` to `basedMap α`. -/
noncomputable def basedMapEquivalenceFunctorObjIso (α : F ⟶ G) :
    (basedMapEquivalence F G).functor.obj α ≅ ⟨basedMap α, inferInstance⟩ :=
  (pseudofunctorStrongTransFunctor (𝒳 := basedCategory F) (𝒴 := basedCategory G)
        (IsPreFibered.cleavage (forget F))
    (IsPreFibered.cleavage (forget G))).asEquivalence.inverse.mapIso
      (basedMapPseudofunctorStrongTransIso _ _ α).symm ≪≫
    ((pseudofunctorStrongTransFunctor (𝒳 := basedCategory F) (𝒴 := basedCategory G)
        (IsPreFibered.cleavage (forget F))
      (IsPreFibered.cleavage (forget G))).asEquivalence.unitIso.app
        ⟨basedMap α, inferInstance⟩).symm

end Pseudofunctor.CoGrothendieck

end CategoryTheory
