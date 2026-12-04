/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.RelativeSpec.Functor

/-!
# The relative spectrum is fully faithful

On commutative algebras over `F`, the relative spectrum functor
`(CommMon (Module F))ᵒᵖ ⥤ Over F` is fully faithful. Every point of `relativeSpec ℬ` is the image
of a universal point `univPt ℬ x`, with values in the algebra `ℬ_x`, along an algebra map
(`exists_eq_map_univPt`). So a morphism `g : relativeSpec ℬ ⟶ relativeSpec 𝒜` over `F` is
determined by the images of the universal points, which are algebra maps `𝒜_x → ℬ_x`; these
commute with base change by the naturality of `g`, and form the preimage `𝒜 ⟶ ℬ` of `g`.

The algebra maps underlying a point are extracted by `RelativeSpec.Pt.restrict`, which avoids
transport along equalities of points of `F`.

## Main declarations

* `TauCeti.FunctorOfPoints.RelativeSpec.relativeSpecMap_injective`: faithfulness.
* `TauCeti.FunctorOfPoints.RelativeSpec.relativeSpecMap_preimage`: fullness.
* `TauCeti.FunctorOfPoints.fullyFaithfulRelativeSpecCommMonFunctor`: the relative spectrum is fully
  faithful on commutative algebras.
-/

@[expose] public section

universe u

open CategoryTheory Opposite MonoidalCategory TensorProduct MonObj
open scoped ChangeOfRings

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace RelativeSpec

open _root_.TauCeti.FunctorOfPoints.Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

section Restrict

variable {𝒜 : Mon (Module F)} {A D : CommAlgCat.{u} R}

/-- The algebra map `𝒜_x → D` over `χ : A ⟶ D` underlying a point `p` of the relative spectrum
with `p.1 = F(χ) x`. -/
noncomputable def Pt.restrict (p : Pt 𝒜 D) (χ : A ⟶ D) (x : F.obj (op (op A)))
    (h : F.map χ.op.op x = p.1) : monAt 𝒜 x ⟶ restrictMon χ :=
  (liftEquiv 𝒜 χ x).symm (eqToHom (by rw [h]) ≫ p.2)

lemma Pt.mk_restrict (p : Pt 𝒜 D) (χ : A ⟶ D) (x : F.obj (op (op A)))
    (h : F.map χ.op.op x = p.1) :
    (⟨F.map χ.op.op x, liftEquiv 𝒜 χ x (p.restrict χ x h)⟩ : Pt 𝒜 D) = p :=
  Pt.mk_eq_mk h ((liftEquiv 𝒜 χ x).apply_symm_apply _)

lemma Pt.restrict_apply (p : Pt 𝒜 D) (χ : A ⟶ D) (x : F.obj (op (op A)))
    (h : F.map χ.op.op x = p.1) (m : 𝒜.X.obj x) :
    (p.restrict χ x h).hom.hom m =
      p.2.hom.hom ((eqToHom (by rw [h]) : 𝒜.X.obj _ ⟶ 𝒜.X.obj p.1).hom
        (𝒜.X.baseChangeSemilinearMap χ x m)) :=
  (liftEquiv_symm_apply 𝒜 χ x _ m).trans (eqToHom_comp_apply h _ _)

lemma Pt.restrict_mk (χ : A ⟶ D) (x : F.obj (op (op A))) (s : monAt 𝒜 x ⟶ restrictMon χ) :
    Pt.restrict ⟨F.map χ.op.op x, liftEquiv 𝒜 χ x s⟩ χ x rfl = s := by
  simp [Pt.restrict]

/-- Points with the same restriction agree. -/
lemma Pt.ext_restrict {p p' : Pt 𝒜 D} (χ : A ⟶ D) (x : F.obj (op (op A)))
    (h : F.map χ.op.op x = p.1) (h' : F.map χ.op.op x = p'.1)
    (H : ∀ m, (p.restrict χ x h).hom.hom m = (p'.restrict χ x h').hom.hom m) : p = p' := by
  have e : p.restrict χ x h = p'.restrict χ x h' := by
    ext m
    exact H m
  rw [← p.mk_restrict χ x h, ← p'.mk_restrict χ x h', e]

lemma Pt.restrict_congr {p p' : Pt 𝒜 D} (hp : p = p') {χ χ' : A ⟶ D} (hχ : χ = χ')
    (x : F.obj (op (op A))) (h : F.map χ.op.op x = p.1) (h' : F.map χ'.op.op x = p'.1)
    (m : 𝒜.X.obj x) : (p.restrict χ x h).hom.hom m = (p'.restrict χ' x h').hom.hom m := by
  subst hp hχ
  rfl

lemma Pt.restrict_map {C : CommAlgCat.{u} R} (p : Pt 𝒜 D) (χ : A ⟶ D) (ψ : D ⟶ C)
    (x : F.obj (op (op A))) (h : F.map χ.op.op x = p.1)
    (h' : F.map (χ ≫ ψ).op.op x = (map 𝒜 ψ p).1) (m : 𝒜.X.obj x) :
    ((map 𝒜 ψ p).restrict (χ ≫ ψ) x h').hom.hom m = ψ ((p.restrict χ x h).hom.hom m) := by
  obtain ⟨y, t⟩ := p
  dsimp only at h
  subst h
  rw [Pt.restrict_apply, Pt.restrict_apply]
  dsimp only [map]
  erw [baseChangeSemilinearMap_comp, eqToHom_hom_eqToHom_hom, eqToHom_refl, liftEquiv_apply,
    comp_toRestrictMon_apply]
  rfl

lemma Pt.restrict_baseChangeSemilinearMap {B : CommAlgCat.{u} R} (p : Pt 𝒜 D) (φ : A ⟶ B)
    (χ : B ⟶ D) (x : F.obj (op (op A))) (h : F.map χ.op.op (F.map φ.op.op x) = p.1)
    (h' : F.map (φ ≫ χ).op.op x = p.1) (m : 𝒜.X.obj x) :
    (p.restrict χ _ h).hom.hom (𝒜.X.baseChangeSemilinearMap φ x m) =
      (p.restrict (φ ≫ χ) x h').hom.hom m := by
  rw [Pt.restrict_apply, Pt.restrict_apply, baseChangeSemilinearMap_comp,
    eqToHom_hom_eqToHom_hom]

lemma Pt.restrict_mapHom {ℬ : Mon (Module F)} (f : 𝒜 ⟶ ℬ) (p : Pt ℬ D) (χ : A ⟶ D)
    (x : F.obj (op (op A))) (h : F.map χ.op.op x = p.1) (m : 𝒜.X.obj x) :
    ((mapHom f p).restrict χ x h).hom.hom m = (p.restrict χ x h).hom.hom (f.hom.app x m) := by
  obtain ⟨y, t⟩ := p
  dsimp only at h
  subst h
  refine (Pt.restrict_apply (mapHom f ⟨_, t⟩) χ x rfl m).trans ?_
  refine Eq.trans ?_ (Pt.restrict_apply ⟨_, t⟩ χ x rfl _).symm
  exact congrArg t.hom.hom (Hom.app_baseChangeSemilinearMap f.hom χ x m)

end Restrict

variable (𝒜 : Mon (Module F)) [IsCommMonObj 𝒜.X] {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))

/-- The algebra `𝒜_x`, restricted along its structure map, is `𝒜_x` as a monoid object of
`A`-modules. -/
noncomputable def restrictMonAlgebraAtIso : restrictMon (algebraAtι 𝒜 x) ≅ monAt 𝒜 x :=
  Mon.mkIso
    (LinearEquiv.toModuleIso
      ({ toFun c := (c : AlgebraAt 𝒜 x)
         invFun c := (c : AlgebraAt 𝒜 x)
         map_add' _ _ := rfl
         map_smul' a c := (Algebra.smul_def (A := AlgebraAt 𝒜 x) a c).symm
         left_inv _ := rfl
         right_inv _ := rfl } : (restrictMon (algebraAtι 𝒜 x)).X ≃ₗ[A] (monAt 𝒜 x).X))
    (by
      ext
      exact restrictMon_one_apply (algebraAtι 𝒜 x) 1)
    (ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ restrictMon_mul_apply _ _ _)

/-- The universal point of the relative spectrum over `x`, with values in `𝒜_x`. -/
noncomputable abbrev univPt : Pt 𝒜 (algebraAt 𝒜 x) :=
  ptOfAlgHom 𝒜 x (𝟙 _)

/-- Every point of the relative spectrum is the image of a universal point. -/
lemma exists_eq_map_univPt {B : CommAlgCat.{u} R} (p : Pt 𝒜 B) :
    ∃ h : algebraAt 𝒜 p.1 ⟶ B, map 𝒜 h (univPt 𝒜 p.1) = p := by
  obtain ⟨y, t⟩ := p
  let s := (liftEquiv 𝒜 (𝟙 B) y).symm (eqToHom (by simp) ≫ t)
  refine ⟨toAlgHom (𝟙 B) s, ?_⟩
  refine (map_ptOfAlgHom _ _).trans ?_
  refine (mk_liftEquiv_congr 𝒜 y ((Category.id_comp _).trans (algebraAtι_comp_toAlgHom _ s))
    fun _ ↦ rfl).trans (Pt.mk_eq_mk (by simp) ((liftEquiv 𝒜 (𝟙 B) y).apply_symm_apply _))

lemma univPt_restrict (c : 𝒜.X.obj x) :
    ((univPt 𝒜 x).restrict (algebraAtι 𝒜 x ≫ 𝟙 _) x rfl).hom.hom c = c :=
  congrArg (fun s ↦ s.hom.hom c)
    (Pt.restrict_mk (𝒜 := 𝒜) (algebraAtι 𝒜 x ≫ 𝟙 _) x (ofAlgHom (𝟙 _)))

/-- A point `p` over `F(χ) x` is the image of the universal point over `x` along the algebra map
`𝒜_x → D` underlying `p`. -/
lemma map_univPt_toAlgHom_restrict {D : CommAlgCat.{u} R} (χ : A ⟶ D) (p : Pt 𝒜 D)
    (h : F.map χ.op.op x = p.1) :
    map 𝒜 (toAlgHom χ (p.restrict χ x h)) (univPt 𝒜 x) = p := by
  refine (map_ptOfAlgHom _ _).trans ?_
  refine Eq.trans ?_ (p.mk_restrict χ x h)
  exact mk_liftEquiv_congr 𝒜 x ((Category.id_comp _).trans (algebraAtι_comp_toAlgHom _ _))
    (s := ofAlgHom (𝟙 _ ≫ toAlgHom χ (p.restrict χ x h))) (s' := p.restrict χ x h) fun _ ↦ rfl

section Preimage

variable {𝒜 ℬ : Mon (Module F)} [IsCommMonObj ℬ.X] (g : relativeSpec ℬ ⟶ relativeSpec 𝒜)
  (hg : g ≫ relativeSpecProj 𝒜 = relativeSpecProj ℬ)

omit [IsCommMonObj ℬ.X] in
include hg in
lemma app_fst {D : CommAlgCat.{u} R} (p : Pt ℬ D) : (g.app (op (op D)) p).1 = p.1 := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op (op D))) p
  exact this

omit [IsCommMonObj ℬ.X] in
lemma app_map {D D' : CommAlgCat.{u} R} (h : D ⟶ D') (p : Pt ℬ D) :
    g.app (op (op D')) (map ℬ h p) = map 𝒜 h (g.app (op (op D)) p) := by
  exact NatTrans.naturality_apply g h.op.op p

/-- The component at `x` of the morphism of algebras underlying `g`: the algebra map `𝒜_x → ℬ_x`
given by the image under `g` of the universal point of `relativeSpec ℬ` over `x`. -/
noncomputable def preimageApp {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    monAt 𝒜 x ⟶ monAt ℬ x :=
  (g.app (op (op (algebraAt ℬ x))) (univPt ℬ x)).restrict (algebraAtι ℬ x) x
      (by rw [app_fst g hg]; rfl) ≫
    (restrictMonAlgebraAtIso ℬ x).hom

lemma preimageApp_apply {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) (m : 𝒜.X.obj x) :
    (preimageApp g hg x).hom.hom m =
      ((g.app (op (op (algebraAt ℬ x))) (univPt ℬ x)).restrict (algebraAtι ℬ x) x
        (by rw [app_fst g hg]; rfl)).hom.hom m :=
  rfl

lemma preimageApp_baseChangeSemilinearMap {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : F.obj (op (op A))) (m : 𝒜.X.obj x) :
    (preimageApp g hg (F.map φ.op.op x)).hom.hom (𝒜.X.baseChangeSemilinearMap φ x m) =
      ℬ.X.baseChangeSemilinearMap φ x ((preimageApp g hg x).hom.hom m) := by
  set y := F.map φ.op.op x
  have h₀ : F.map (φ ≫ algebraAtι ℬ y).op.op x = (univPt ℬ y).1 := by simp [y, ptOfAlgHom]
  set ψ := toAlgHom (φ ≫ algebraAtι ℬ y) ((univPt ℬ y).restrict _ x h₀)
  have hu : map ℬ ψ (univPt ℬ x) = univPt ℬ y := map_univPt_toAlgHom_restrict ℬ x _ _ h₀
  have hψ : φ ≫ algebraAtι ℬ y = algebraAtι ℬ x ≫ ψ := (algebraAtι_comp_toAlgHom _ _).symm
  have hgu : g.app (op (op (algebraAt ℬ y))) (univPt ℬ y) =
      map 𝒜 ψ (g.app (op (op (algebraAt ℬ x))) (univPt ℬ x)) :=
    (congrArg (g.app (op (op (algebraAt ℬ y)))) hu.symm).trans (app_map g ψ _)
  have hA : F.map (φ ≫ algebraAtι ℬ y).op.op x =
      (g.app (op (op (algebraAt ℬ y))) (univPt ℬ y)).1 := by
    rw [app_fst g hg]
    exact h₀
  have hB : F.map (algebraAtι ℬ x ≫ ψ).op.op x =
      (map 𝒜 ψ (g.app (op (op (algebraAt ℬ x))) (univPt ℬ x))).1 := by
    rw [← hgu, ← hψ]
    exact hA
  have hC : F.map (algebraAtι ℬ x).op.op x =
      (g.app (op (op (algebraAt ℬ x))) (univPt ℬ x)).1 := by
    rw [app_fst g hg]
    rfl
  have hψ_apply (c : ℬ.X.obj x) : ψ c = ℬ.X.baseChangeSemilinearMap φ x c := by
    change ((univPt ℬ y).restrict _ x h₀).hom.hom c = _
    rw [← Pt.restrict_baseChangeSemilinearMap (univPt ℬ y) φ _ x (by simp [y, ptOfAlgHom])]
    exact (Pt.restrict_congr rfl (Category.comp_id _).symm y _ rfl _).trans (univPt_restrict ℬ y _)
  rw [preimageApp_apply, preimageApp_apply, Pt.restrict_baseChangeSemilinearMap _ _ _ _ _ hA,
    Pt.restrict_congr hgu hψ x hA hB, Pt.restrict_map _ _ _ _ hC]
  exact hψ_apply _

/-- The morphism of modules underlying the morphism of algebras given by `g`. -/
@[simps]
noncomputable def preimageHom : 𝒜.X ⟶ ℬ.X where
  app x := (preimageApp g hg x).hom
  naturality φ x := ModuleCat.ExtendScalars.hom_ext fun m ↦ by
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ModuleCat.ExtendScalars.map_tmul,
      ← baseChangeSemilinearMap_apply, ← baseChangeSemilinearMap_apply]
    exact (preimageApp_baseChangeSemilinearMap g hg φ x m).symm

/-- The morphism of algebras `𝒜 ⟶ ℬ` given by a morphism `relativeSpec ℬ ⟶ relativeSpec 𝒜`
over `F`. -/
noncomputable def preimage : 𝒜 ⟶ ℬ where
  hom := preimageHom g hg
  isMonHom_hom :=
    { one_hom := hom_ext fun x ↦ by
        have h := IsMonHom.one_hom (preimageApp g hg x).hom
        erw [Functor.obj.η_def, Functor.obj.η_def] at h
        simp only [eval_ε, eval_map] at h
        exact h
      mul_hom := hom_ext fun x ↦ by
        have h := IsMonHom.mul_hom (preimageApp g hg x).hom
        erw [Functor.obj.μ_def, Functor.obj.μ_def] at h
        simp only [eval_μ, eval_map] at h
        exact h }

lemma relativeSpecMap_preimage : relativeSpecMap (preimage g hg) = g := by
  ext D : 2
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  obtain ⟨h, hp⟩ := exists_eq_map_univPt ℬ p
  rw [← hp]
  refine (map_mapHom _ _ _).symm.trans (Eq.trans ?_ (app_map g h _).symm)
  congr 1
  refine Pt.ext_restrict (algebraAtι ℬ p.1) p.1 rfl (by rw [app_fst g hg]; rfl) fun m ↦ ?_
  refine (Pt.restrict_mapHom (preimage g hg) (univPt ℬ p.1) _ _ rfl m).trans ?_
  exact (Pt.restrict_congr rfl (Category.comp_id _).symm _ _ rfl _).trans (univPt_restrict ℬ _ _)

end Preimage

/-- A morphism of algebras is determined by the morphism of relative spectra it induces. -/
lemma relativeSpecMap_injective {𝒜 ℬ : Mon (Module F)} [IsCommMonObj ℬ.X] {f f' : 𝒜 ⟶ ℬ}
    (h : relativeSpecMap f = relativeSpecMap f') : f = f' := by
  refine Mon.Hom.ext (hom_ext fun {_} x ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_))
  have hp := ConcreteCategory.congr_hom (NatTrans.congr_app h (op (op (algebraAt ℬ x))))
    (univPt ℬ x)
  have e := Pt.restrict_congr hp rfl x rfl rfl m
  have e₁ := Pt.restrict_mapHom f (univPt ℬ x) (algebraAtι ℬ x ≫ 𝟙 _) x rfl m
  have e₂ := Pt.restrict_mapHom f' (univPt ℬ x) (algebraAtι ℬ x ≫ 𝟙 _) x rfl m
  rw [univPt_restrict] at e₁ e₂
  exact e₁.symm.trans (e.trans e₂)

end RelativeSpec

open RelativeSpec

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

variable (F) in
/-- The relative spectrum as a functor from commutative algebras over `F` to presheaves over `F`.
-/
noncomputable abbrev relativeSpecCommMonFunctor : (CommMon (Module F))ᵒᵖ ⥤ Over F :=
  (CommMon.forget₂Mon (Module F)).op ⋙ relativeSpecFunctor F

/-- The relative spectrum is fully faithful on commutative algebras. -/
noncomputable def fullyFaithfulRelativeSpecCommMonFunctor :
    (relativeSpecCommMonFunctor F).FullyFaithful where
  preimage {𝒜 _} g :=
    haveI : IsCommMonObj 𝒜.unop.toMon.X := 𝒜.unop.comm
    (CommMon.homMk (RelativeSpec.preimage g.left (Over.w g))).op
  map_preimage {𝒜 _} g :=
    have : IsCommMonObj (unop ((CommMon.forget₂Mon (Module F)).op.obj 𝒜)).X := 𝒜.unop.comm
    Over.OverMorphism.ext (relativeSpecMap_preimage g.left (Over.w g))
  preimage_map {𝒜 _} f := by
    have : IsCommMonObj 𝒜.unop.toMon.X := 𝒜.unop.comm
    refine Quiver.Hom.unop_inj (CommMon.hom_ext _ _ ?_)
    exact congrArg Mon.Hom.hom (relativeSpecMap_injective
      (relativeSpecMap_preimage (relativeSpecMap f.unop.hom) (relativeSpecMap_proj _)))

end TauCeti.FunctorOfPoints
