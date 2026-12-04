/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.RelativeSpec.Basic

/-!
# Functoriality of the relative spectrum

A morphism `f : 𝒜 ⟶ ℬ` of monoid objects of `Module F` induces a morphism
`relativeSpecMap f : relativeSpec ℬ ⟶ relativeSpec 𝒜` over `F`, precomposing the algebra maps
`ℬ_x → A` with `f_x : 𝒜_x → ℬ_x`. This makes the relative spectrum a functor
`relativeSpecFunctor F : (Mon (Module F))ᵒᵖ ⥤ Over F`.

## Main declarations

* `TauCeti.FunctorOfPoints.relativeSpecMap`: the morphism of relative spectra induced by a
  morphism of algebras.
* `TauCeti.FunctorOfPoints.relativeSpecFunctor`: the relative spectrum as a functor to presheaves
  over `F`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite MonoidalCategory TensorProduct
open scoped ChangeOfRings

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- Morphisms of modules commute with the semilinear base change maps. -/
lemma Hom.app_baseChangeSemilinearMap {M N : Module F} (f : M ⟶ N) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F.obj (op (op A))) (m : M.obj x) :
    f.app (F.map φ.op.op x) (M.baseChangeSemilinearMap φ x m) =
      N.baseChangeSemilinearMap φ x (f.app x m) := by
  rw [baseChangeSemilinearMap_apply, baseChangeSemilinearMap_apply]
  exact (congrArg (fun g ↦ g.hom ((1 : B) ⊗ₜ[A, (φ.hom : A →+* B)] m)) (f.naturality φ x)).symm

end Module

namespace RelativeSpec

open _root_.TauCeti.FunctorOfPoints.Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {𝒜 ℬ : Mon (Module F)}

/-- The map of points of relative spectra induced by a morphism `f : 𝒜 ⟶ ℬ`: precomposition of
the algebra maps with `f_x : 𝒜_x ⟶ ℬ_x`. -/
noncomputable def mapHom (f : 𝒜 ⟶ ℬ) {A : CommAlgCat.{u} R} (p : Pt ℬ A) : Pt 𝒜 A :=
  ⟨p.1, (eval p.1).mapMon.map f ≫ p.2⟩

lemma map_mapHom (f : 𝒜 ⟶ ℬ) {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (p : Pt ℬ A) :
    map 𝒜 φ (mapHom f p) = mapHom f (map ℬ φ p) := by
  obtain ⟨x, t⟩ := p
  refine Sigma.ext rfl (heq_of_eq ((eq_liftEquiv_iff 𝒜 φ x _ _).2 fun m ↦ ?_).symm)
  refine (congrArg (liftEquiv ℬ φ x (t ≫ toRestrictMon φ)).hom.hom
    (Hom.app_baseChangeSemilinearMap f.hom φ x m)).trans ((liftEquiv_apply ℬ φ x _ _).trans ?_)
  exact (comp_toRestrictMon_apply φ t _).trans
    (comp_toRestrictMon_apply φ ((eval x).mapMon.map f ≫ t) m).symm

end RelativeSpec

open RelativeSpec

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The morphism of relative spectra induced by a morphism `f : 𝒜 ⟶ ℬ` of algebras. -/
@[simps]
noncomputable def relativeSpecMap {𝒜 ℬ : Mon (Module F)} (f : 𝒜 ⟶ ℬ) :
    relativeSpec ℬ ⟶ relativeSpec 𝒜 where
  app _ := ↾(mapHom f)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun p ↦ (map_mapHom f φ.unop.unop p).symm

@[reassoc (attr := simp)]
lemma relativeSpecMap_proj {𝒜 ℬ : Mon (Module F)} (f : 𝒜 ⟶ ℬ) :
    relativeSpecMap f ≫ relativeSpecProj 𝒜 = relativeSpecProj ℬ :=
  rfl

variable (F) in
/-- The relative spectrum as a functor from algebras over `F` to presheaves over `F`. -/
@[simps]
noncomputable def relativeSpecFunctor : (Mon (Module F))ᵒᵖ ⥤ Over F where
  obj 𝒜 := Over.mk (relativeSpecProj 𝒜.unop)
  map f := Over.homMk (relativeSpecMap f.unop)
  map_id _ := by
    ext _ p
    rfl
  map_comp _ _ := by
    ext _ p
    rfl

end TauCeti.FunctorOfPoints
