/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.RelativeSpec.Basic

/-!
# The relative spectrum and pullback

Pullback of modules along a morphism `β : F' ⟶ F` of presheaves on the algebraic affine site is
monoidal, with identity structure maps, since tensor products and the unit are computed
pointwise. So an algebra `𝒜` over `F` pulls back to an algebra `pullbackMon β 𝒜` over `F'`, whose
value at a point `x` is the value of `𝒜` at `β x` (`monAtPullbackIso`). The relative spectrum
commutes with this pullback: the square

```
relativeSpec (pullbackMon β 𝒜) ⟶ relativeSpec 𝒜
              |                         |
              F'         ---β--->       F
```

is a pullback square of presheaves (`isPullback_relativeSpecPullbackMap`). Together with
`relativeSpecEquiv`, this is the compatibility of the relative spectrum with pullback.

## Main declarations

* The `Functor.Monoidal` instance on `TauCeti.FunctorOfPoints.Module.pullback β`.
* `TauCeti.FunctorOfPoints.Module.pullbackMon β 𝒜`: the pullback of an algebra.
* `TauCeti.FunctorOfPoints.relativeSpecPullbackMap`: the comparison map of relative spectra.
* `TauCeti.FunctorOfPoints.isPullback_relativeSpecPullbackMap`: it is a pullback square.
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite MonoidalCategory MonObj

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F F' : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

namespace Module

variable (β : F' ⟶ F)

lemma tensorHom_comp_eqToHom (M N : Module F) {A : CommAlgCat.{u} R} {x y : F.obj (op (op A))}
    (h : x = y) {P Q : ModuleCat.{u} A} (f : P ⟶ M.obj x) (g : Q ⟶ N.obj x) :
    (f ⊗ₘ g) ≫ eqToHom (congrArg (M.tensorObj N).obj h) =
      (f ≫ eqToHom (congrArg M.obj h)) ⊗ₘ (g ≫ eqToHom (congrArg N.obj h)) := by
  subst h
  simp

lemma pullbackObj_tensorObj_baseChange_hom (M N : Module F) {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F'.obj (op (op A))) :
    ((pullbackObj β (M.tensorObj N)).baseChange φ x).hom =
      (((pullbackObj β M).tensorObj (pullbackObj β N)).baseChange φ x).hom := by
  rw [pullbackObj_baseChange, Iso.trans_hom, tensorObj_baseChange_hom, tensorObj_baseChange_hom,
    pullbackObj_baseChange, pullbackObj_baseChange, Iso.trans_hom, Iso.trans_hom, eqToIso.hom,
    eqToIso.hom, eqToIso.hom, Category.assoc,
    tensorHom_comp_eqToHom M N (NatTrans.naturality_apply β φ.op.op x).symm]
  rfl

/-- Pullback of modules is monoidal, with identity structure maps: tensor products and the unit
are computed pointwise. -/
noncomputable instance : (pullback β).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (fun _ ↦ Iso.refl _) fun φ x ↦ by
        -- `erw`: the components of the isomorphism are identities only up to unfolding.
        erw [CategoryTheory.Functor.map_id, Category.id_comp]
      μIso M N := isoMk (fun _ ↦ Iso.refl _) fun {A B} φ x ↦ by
        -- `erw`: the components of the isomorphism are identities only up to unfolding.
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        exact pullbackObj_tensorObj_baseChange_hom β M N φ x
      μIso_hom_natural_left _ _ := hom_ext fun _ ↦
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl
      μIso_hom_natural_right _ _ := hom_ext fun _ ↦
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl
      associativity X Y Z := hom_ext fun {A} x ↦ by
        change (𝟙 (X.obj (β.app (op (op A)) x) ⊗ Y.obj (β.app (op (op A)) x)) ⊗ₘ
              𝟙 (Z.obj (β.app (op (op A)) x))) ≫ 𝟙 _ ≫
            (α_ (X.obj (β.app (op (op A)) x)) (Y.obj (β.app (op (op A)) x))
              (Z.obj (β.app (op (op A)) x))).hom =
          (α_ _ _ _).hom ≫ (𝟙 (X.obj (β.app (op (op A)) x)) ⊗ₘ
            𝟙 (Y.obj (β.app (op (op A)) x) ⊗ Z.obj (β.app (op (op A)) x))) ≫ 𝟙 _
        simp
      left_unitality _ := hom_ext fun _ ↦
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl
      right_unitality _ := hom_ext fun _ ↦
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl }

lemma pullbackObj_baseChangeSemilinearMap_apply (M : Module F) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F'.obj (op (op A))) (m : (pullbackObj β M).obj x) :
    (pullbackObj β M).baseChangeSemilinearMap φ x m =
      (eqToHom (congrArg M.obj (NatTrans.naturality_apply β φ.op.op x).symm)).hom
        (M.baseChangeSemilinearMap φ (β.app _ x) m) :=
  (baseChangeSemilinearMap_apply _ φ x m).trans
    (congrArg (eqToHom (congrArg M.obj (NatTrans.naturality_apply β φ.op.op x).symm)).hom
      (baseChangeSemilinearMap_apply M φ _ m).symm)

variable (𝒜 : Mon (Module F))

/-- The pullback of an algebra over `F` along `β : F' ⟶ F`. -/
noncomputable abbrev pullbackMon : Mon (Module F') :=
  (pullback β).mapMon.obj 𝒜

/-- The value of the pullback of `𝒜` at a point `x` of `F'` is the value of `𝒜` at `β x`. -/
noncomputable def monAtPullbackIso {A : CommAlgCat.{u} R} (x : F'.obj (op (op A))) :
    monAt (pullbackMon β 𝒜) x ≅ monAt 𝒜 (β.app _ x) :=
  Mon.mkIso (Iso.refl _) (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
    (ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl)

end Module

open _root_.TauCeti.FunctorOfPoints.Module

variable (β : F' ⟶ F) (𝒜 : Mon (Module F))

lemma map_relativeSpecPullback {D D' : CommAlgCat.{u} R} (k : D ⟶ D')
    (p : RelativeSpec.Pt (pullbackMon β 𝒜) D) :
    RelativeSpec.map 𝒜 k ⟨β.app _ p.1, (monAtPullbackIso β 𝒜 p.1).inv ≫ p.2⟩ =
      ⟨β.app _ (RelativeSpec.map _ k p).1,
        (monAtPullbackIso β 𝒜 _).inv ≫ (RelativeSpec.map _ k p).2⟩ := by
  obtain ⟨x, s⟩ := p
  refine RelativeSpec.Pt.mk_eq_mk (NatTrans.naturality_apply β k.op.op x).symm
    ((eq_liftEquiv_iff 𝒜 k _ _ _).2 fun m ↦ ?_).symm
  -- `erw`: the points of the relative spectrum are typed through `monAt`.
  erw [RelativeSpec.eqToHom_comp_apply (NatTrans.naturality_apply β k.op.op x).symm]
  exact (congrArg (liftEquiv (pullbackMon β 𝒜) k x (s ≫ toRestrictMon k)).hom.hom
    (pullbackObj_baseChangeSemilinearMap_apply β 𝒜.X k x m).symm).trans
      (liftEquiv_apply (pullbackMon β 𝒜) k x (s ≫ toRestrictMon k) m)

/-- The map of relative spectra over `β : F' ⟶ F`, sending a point `(x, s)` to `(β x, s)`. -/
@[simps]
noncomputable def relativeSpecPullbackMap : relativeSpec (pullbackMon β 𝒜) ⟶ relativeSpec 𝒜 where
  app _ := ↾fun p ↦ ⟨β.app _ p.1, (monAtPullbackIso β 𝒜 p.1).inv ≫ p.2⟩
  naturality _ _ k := ConcreteCategory.hom_ext _ _ fun p ↦
    (map_relativeSpecPullback β 𝒜 k.unop.unop p).symm

@[reassoc (attr := simp)]
lemma relativeSpecPullbackMap_proj :
    relativeSpecPullbackMap β 𝒜 ≫ relativeSpecProj 𝒜 = relativeSpecProj (pullbackMon β 𝒜) ≫ β :=
  rfl

/-- **The relative spectrum commutes with pullback.** The relative spectrum of the pullback of an
algebra `𝒜` along `β : F' ⟶ F` is the pullback of the relative spectrum of `𝒜` along `β`. -/
theorem isPullback_relativeSpecPullbackMap :
    IsPullback (relativeSpecPullbackMap β 𝒜) (relativeSpecProj (pullbackMon β 𝒜))
      (relativeSpecProj 𝒜) β := by
  refine IsPullback.of_forall_isPullback_app fun X ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨rfl, fun ⟨x, s⟩ ⟨x', s'⟩ ⟨ht, hl⟩ ↦ ?_, fun ⟨y, t⟩ x' hk ↦ ?_⟩
  · obtain rfl : x = x' := hl
    have h : (monAtPullbackIso β 𝒜 x).inv ≫ s = (monAtPullbackIso β 𝒜 x).inv ≫ s' :=
      eq_of_heq (Sigma.mk.inj ht).2
    rw [cancel_epi] at h
    subst h
    rfl
  · obtain rfl : y = β.app _ x' := hk
    refine ⟨⟨x', (monAtPullbackIso β 𝒜 x').hom ≫ t⟩, ?_, rfl⟩
    change (⟨β.app _ x', (monAtPullbackIso β 𝒜 x').inv ≫ (monAtPullbackIso β 𝒜 x').hom ≫ t⟩ :
      RelativeSpec.Pt 𝒜 _) = ⟨β.app _ x', t⟩
    rw [Iso.inv_hom_id_assoc]

end TauCeti.FunctorOfPoints
