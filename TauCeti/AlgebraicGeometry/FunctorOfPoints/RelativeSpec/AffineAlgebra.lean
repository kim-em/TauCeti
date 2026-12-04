/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import TauCeti.Algebra.Category.CommAlgCat.Pushout
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Pushout
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.RelativeSpec.Basic

/-!
# The quasi-coherent algebra of an affine morphism

Let `α : G ⟶ F` be an affine morphism of presheaves on the algebraic affine site
(`TauCeti.FunctorOfPoints.IsAffineHom`). For a point `x ∈ F(A)` the pullback of `α` along
`h_A ⟶ F` is represented by an `A`-algebra `fiber hα x`, with structure map `fiberι hα x` and
universal point `fiberPt hα x ∈ G(fiber hα x)`. Along `φ : A ⟶ B` the universal property gives
transition maps `fiberMap hα φ x y h : fiber hα x ⟶ fiber hα y` for `F(φ) x = y`, and the square of
structure and transition maps is a pushout of algebras (`isPushout_fiberMap`), by the
universal property of the fibres. So `B ⊗_A fiber hα x ≅ fiber hα y`, and the fibres form a module
`hα.module` over `F`. Pointwise multiplication and structure maps make it a commutative algebra
over `F`, `hα.commMon`. This is the algebra whose relative spectrum is `α`
(`TauCeti.FunctorOfPoints.IsAffineHom.relativeSpecIso`).

## Main declarations

* `TauCeti.FunctorOfPoints.IsAffineHom.fiber`, `fiberι`, `fiberPt`, `fiberLift`, `fiberMap`: the
  algebras representing the fibres of an affine morphism and their universal property.
* `TauCeti.FunctorOfPoints.IsAffineHom.isPushout_fiberMap`: the fibres are stable under base
  change.
* `TauCeti.FunctorOfPoints.IsAffineHom.module`: the fibres as a module over `F`.
* `TauCeti.FunctorOfPoints.IsAffineHom.commMon`: the fibres as a commutative algebra over `F`.

## Implementation notes

The fibre over `x` is a commutative `R`-algebra; its `A`-module structure is restriction of
scalars along the structure map. The isomorphism `B ⊗_A fiber hα x ≅ fiber hα y` is the adjoint
of the transition map, an isomorphism by `ModuleCat.isIso_of_isPushout_of_one_tmul`. The
transition maps take an arbitrary target point `y` with a proof of `F(φ) x = y`, so that their
identity and composition laws hold without transport, and transport of fibres along equalities of
points is itself a transition map (`eqToHom_fiberModule_apply`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite MonoidalCategory
open scoped ChangeOfRings TensorProduct

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} {α : G ⟶ F}

namespace Module

/-- A family of linear maps commutes with base change as soon as it commutes with the semilinear
maps `m ↦ 1 ⊗ m` underlying the base change isomorphisms. -/
lemma naturality_of_baseChangeSemilinearMap {M N : Module F} {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F.obj (op (op A))) (f : M.obj x ⟶ N.obj x)
    (f' : M.obj (F.map φ.op.op x) ⟶ N.obj (F.map φ.op.op x))
    (h : ∀ m, f' (M.baseChangeSemilinearMap φ x m) = N.baseChangeSemilinearMap φ x (f m)) :
    (ModuleCat.extendScalars (φ.hom : A →+* B)).map f ≫ (N.baseChange φ x).hom =
      (M.baseChange φ x).hom ≫ f' := by
  refine ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
  -- `erw`: the element `1 ⊗ m` is typed with the restriction of scalars of `B` as left factor.
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    ← baseChangeSemilinearMap_apply, ← baseChangeSemilinearMap_apply]
  exact (h m).symm

/-- The semilinear base change map of a tensor product of modules over `F` is the tensor product
of the semilinear base change maps. -/
lemma tensorObj_baseChangeSemilinearMap_tmul (M N : Module F) {A B : CommAlgCat.{u} R}
    (φ : A ⟶ B) (x : F.obj (op (op A))) (m : M.obj x) (n : N.obj x) :
    (M ⊗ N).baseChangeSemilinearMap φ x (m ⊗ₜ n) =
      M.baseChangeSemilinearMap φ x m ⊗ₜ N.baseChangeSemilinearMap φ x n := by
  rw [baseChangeSemilinearMap_apply, baseChangeSemilinearMap_apply,
    baseChangeSemilinearMap_apply]
  -- `erw`: `δ` of extension of scalars is stated for the tensor product with `f.toAlgebra`.
  erw [tensorObj_baseChange_hom, ConcreteCategory.comp_apply, ModuleCat.extendScalars_δ_tmul]
  rfl

end Module

namespace IsAffineHom

variable (hα : IsAffineHom α) {A B C D : CommAlgCat.{u} R}

/-- The algebra representing the fibre of an affine morphism `α : G ⟶ F` over a point
`x ∈ F(A)`: the pullback of `α` along `h_A ⟶ F` is `h_{fiber hα x}`. -/
noncomputable def fiber (x : F.obj (op (op A))) : CommAlgCat.{u} R :=
  (hα.pullback (yonedaEquiv.symm x)).unop

/-- The structure map `A ⟶ fiber hα x`. -/
noncomputable def fiberι (x : F.obj (op (op A))) : A ⟶ hα.fiber x :=
  (hα.snd (yonedaEquiv.symm x)).unop

/-- The universal point of `G` over `x`, with values in `fiber hα x`. -/
noncomputable def fiberPt (x : F.obj (op (op A))) : G.obj (op (op (hα.fiber x))) :=
  yonedaEquiv (hα.fst (yonedaEquiv.symm x))

lemma app_fiberPt (x : F.obj (op (op A))) :
    α.app _ (hα.fiberPt x) = F.map (hα.fiberι x).op.op x := by
  have h := congrArg yonedaEquiv (hα.w (yonedaEquiv.symm x))
  rw [yonedaEquiv_comp, yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply] at h
  exact h

variable {hα} in
/-- Two algebra maps out of `fiber hα x` agree if they agree on the structure map and on the
universal point. -/
lemma fiber_hom_ext {x : F.obj (op (op A))} {h h' : hα.fiber x ⟶ D}
    (hι : hα.fiberι x ≫ h = hα.fiberι x ≫ h')
    (hpt : G.map h.op.op (hα.fiberPt x) = G.map h'.op.op (hα.fiberPt x)) : h = h' := by
  refine Quiver.Hom.op_inj (hα.hom_ext ?_ (Quiver.Hom.unop_inj hι))
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_comp, ← map_yonedaEquiv, ← map_yonedaEquiv]
  exact hpt

/-- The algebra map `fiber hα x ⟶ D` classifying a point `b ∈ G(D)` over `F(k) x`. -/
noncomputable def fiberLift (x : F.obj (op (op A))) (k : A ⟶ D) (b : G.obj (op (op D)))
    (hb : α.app _ b = F.map k.op.op x) : hα.fiber x ⟶ D :=
  (hα.lift (yonedaEquiv.symm b) k.op (by
    rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_left, hb])).unop

@[reassoc (attr := simp)]
lemma fiberι_fiberLift (x : F.obj (op (op A))) (k : A ⟶ D) (b : G.obj (op (op D)))
    (hb : α.app _ b = F.map k.op.op x) : hα.fiberι x ≫ hα.fiberLift x k b hb = k :=
  Quiver.Hom.op_inj (hα.lift_snd _ _ _)

@[simp]
lemma map_fiberLift_fiberPt (x : F.obj (op (op A))) (k : A ⟶ D) (b : G.obj (op (op D)))
    (hb : α.app _ b = F.map k.op.op x) :
    G.map (hα.fiberLift x k b hb).op.op (hα.fiberPt x) = b := by
  have h := congrArg yonedaEquiv (hα.lift_fst (yonedaEquiv.symm b) k.op (by
    rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_left, hb]))
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← map_yonedaEquiv] at h
  exact h

/-- The transition map `fiber hα x ⟶ fiber hα y` along `φ : A ⟶ B` with `F(φ) x = y`. -/
noncomputable def fiberMap (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) : hα.fiber x ⟶ hα.fiber y :=
  hα.fiberLift x (φ ≫ hα.fiberι y) (hα.fiberPt y) (by
    rw [app_fiberPt, ← h, op_comp, op_comp, Functor.map_comp_apply])

@[reassoc (attr := simp)]
lemma fiberι_fiberMap (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) : hα.fiberι x ≫ hα.fiberMap φ x y h = φ ≫ hα.fiberι y :=
  hα.fiberι_fiberLift _ _ _ _

@[simp]
lemma map_fiberMap_fiberPt (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) :
    G.map (hα.fiberMap φ x y h).op.op (hα.fiberPt x) = hα.fiberPt y :=
  hα.map_fiberLift_fiberPt _ _ _ _

lemma fiberMap_id (x : F.obj (op (op A))) (h : F.map (𝟙 A).op.op x = x) :
    hα.fiberMap (𝟙 A) x x h = 𝟙 _ :=
  fiber_hom_ext (by simp) (by simp)

lemma fiberMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (z : F.obj (op (op C))) (h : F.map φ.op.op x = y) (h' : F.map ψ.op.op y = z)
    (h'' : F.map (φ ≫ ψ).op.op x = z) :
    hα.fiberMap (φ ≫ ψ) x z h'' = hα.fiberMap φ x y h ≫ hα.fiberMap ψ y z h' :=
  fiber_hom_ext (by simp) (by simp [op_comp])

/-- The fibre over `F(φ) x` is the base change of the fibre over `x` along `φ`: the square of
structure and transition maps is a pushout of algebras. -/
lemma isPushout_fiberMap (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) :
    IsPushout (hα.fiberι x) φ (hα.fiberMap φ x y h) (hα.fiberι y) := by
  have hb (s : PushoutCocone (hα.fiberι x) φ) :
      α.app _ (G.map s.inl.op.op (hα.fiberPt x)) = F.map s.inr.op.op y := by
    rw [NatTrans.naturality_apply, app_fiberPt, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      s.condition, op_comp, op_comp, Functor.map_comp_apply, h]
  refine .of_isColimit (PushoutCocone.IsColimit.mk (hα.fiberι_fiberMap φ x y h)
    (fun s ↦ hα.fiberLift y s.inr (G.map s.inl.op.op (hα.fiberPt x)) (hb s)) (fun s ↦ ?_)
    (fun s ↦ hα.fiberι_fiberLift _ _ _ _) (fun s m h₁ h₂ ↦ ?_))
  · refine fiber_hom_ext ?_ ?_
    · rw [fiberι_fiberMap_assoc, fiberι_fiberLift, s.condition]
    · simp only [op_comp, Functor.map_comp_apply, map_fiberMap_fiberPt, map_fiberLift_fiberPt]
  · refine fiber_hom_ext ?_ ?_
    · rw [h₂, fiberι_fiberLift]
    · rw [map_fiberLift_fiberPt, ← h₁, ← map_fiberMap_fiberPt hα φ x y h, op_comp, op_comp,
        Functor.map_comp_apply]

/-! ### The module of fibres -/

/-- The fibre `fiber hα x`, as an `A`-module through its structure map. -/
noncomputable abbrev fiberModule (x : F.obj (op (op A))) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars ((hα.fiberι x).hom : A →+* hα.fiber x)).obj
    (𝟙_ (ModuleCat.{u} (hα.fiber x)))

/-- The transition map `fiber hα x ⟶ fiber hα y` along `φ`, as an `A`-linear map. -/
noncomputable def fiberModuleMap (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) :
    hα.fiberModule x ⟶ (ModuleCat.restrictScalars (φ.hom : A →+* B)).obj (hα.fiberModule y) :=
  ModuleCat.ofHom (X := hα.fiberModule x)
    (Y := (ModuleCat.restrictScalars (φ.hom : A →+* B)).obj (hα.fiberModule y))
    { toFun c := (hα.fiberMap φ x y h).hom (show hα.fiber x from c)
      map_add' := map_add (hα.fiberMap φ x y h).hom
      map_smul' a c := by
        change (hα.fiberMap φ x y h).hom ((hα.fiberι x).hom a * (show hα.fiber x from c)) =
          (hα.fiberι y).hom (φ.hom a) * (hα.fiberMap φ x y h).hom (show hα.fiber x from c)
        rw [map_mul, ← CommAlgCat.comp_apply, fiberι_fiberMap, CommAlgCat.comp_apply] }

/-- The base change map `B ⊗_A fiber hα x ⟶ fiber hα y`, `b ⊗ c ↦ b · fiberMap c`. -/
noncomputable def fiberBaseChangeMap (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) :
    (ModuleCat.extendScalars (φ.hom : A →+* B)).obj (hα.fiberModule x) ⟶ hα.fiberModule y :=
  ((ModuleCat.extendRestrictScalarsAdj (φ.hom : A →+* B)).homEquiv _ _).symm
    (hα.fiberModuleMap φ x y h)

lemma fiberBaseChangeMap_one_tmul (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) (c : hα.fiberModule x) :
    hα.fiberBaseChangeMap φ x y h ((1 : B) ⊗ₜ[A, (φ.hom : A →+* B)] c) =
      (hα.fiberMap φ x y h).hom (show hα.fiber x from c) := by
  have e := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (hα.fiberBaseChangeMap φ x y h) c
  rw [fiberBaseChangeMap, Equiv.apply_symm_apply] at e
  exact e.symm

/-- The base change map of the fibres is an isomorphism, since the fibre over `F(φ) x` is the
pushout of the fibre over `x` along `φ`. -/
instance isIso_fiberBaseChangeMap (φ : A ⟶ B) (x : F.obj (op (op A))) (y : F.obj (op (op B)))
    (h : F.map φ.op.op x = y) : IsIso (hα.fiberBaseChangeMap φ x y h) := by
  let ψ : hα.fiber x →+* hα.fiber y := (hα.fiberMap φ x y h).hom
  let N := (ModuleCat.extendScalars ψ).obj (𝟙_ (ModuleCat.{u} (hα.fiber x)))
  let lin : hα.fiberModule x ⟶ (ModuleCat.restrictScalars (φ.hom : A →+* B)).obj
      ((ModuleCat.restrictScalars ((hα.fiberι y).hom : B →+* hα.fiber y)).obj N) :=
    ModuleCat.ofHom (X := hα.fiberModule x) (Y := (ModuleCat.restrictScalars (φ.hom : A →+* B)).obj
      ((ModuleCat.restrictScalars ((hα.fiberι y).hom : B →+* hα.fiber y)).obj N))
      { toFun c := (1 : hα.fiber y) ⊗ₜ[hα.fiber x, ψ] (show 𝟙_ (ModuleCat.{u} (hα.fiber x)) from c)
        map_add' c c' := TensorProduct.tmul_add _ _ _
        map_smul' a c := by
          have hψ : ψ ((hα.fiberι x).hom a) = (hα.fiberι y).hom (φ.hom a) :=
            congrArg (fun f ↦ f.hom a) (hα.fiberι_fiberMap φ x y h)
          change (1 : hα.fiber y) ⊗ₜ[hα.fiber x, ψ]
              ((hα.fiberι x).hom a • (show 𝟙_ (ModuleCat.{u} (hα.fiber x)) from c)) =
            HSMul.hSMul (α := hα.fiber y) (β := N) ((hα.fiberι y).hom (φ.hom a))
              ((1 : hα.fiber y) ⊗ₜ[hα.fiber x, ψ] (show 𝟙_ (ModuleCat.{u} (hα.fiber x)) from c))
          rw [ModuleCat.ExtendScalars.one_tmul_smul, ModuleCat.ExtendScalars.smul_one_tmul, hψ] }
  have hlin (m : hα.fiberModule x) :
      ((ModuleCat.extendRestrictScalarsAdj (φ.hom : A →+* B)).homEquiv _ _).symm lin
        ((1 : B) ⊗ₜ[A, (φ.hom : A →+* B)] m) = lin m := by
    have e := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply
      (((ModuleCat.extendRestrictScalarsAdj (φ.hom : A →+* B)).homEquiv _ _).symm lin) m
    rw [Equiv.apply_symm_apply] at e
    exact e.symm
  have hP := (CommAlgCat.isPushout_forget₂ (hα.isPushout_fiberMap φ x y h).flip)
  have hφ : IsIso (((ModuleCat.extendRestrictScalarsAdj (φ.hom : A →+* B)).homEquiv _ _).symm
      lin) :=
    ModuleCat.isIso_of_isPushout_of_one_tmul _ _ _ ψ hP (𝟙_ _) _ hlin
  have e : hα.fiberBaseChangeMap φ x y h =
      ((ModuleCat.extendRestrictScalarsAdj (φ.hom : A →+* B)).homEquiv _ _).symm lin ≫
        (ModuleCat.restrictScalars ((hα.fiberι y).hom : B →+* hα.fiber y)).map
          (Functor.OplaxMonoidal.η (ModuleCat.extendScalars ψ)) := by
    refine ModuleCat.ExtendScalars.hom_ext fun c ↦ ?_
    refine (hα.fiberBaseChangeMap_one_tmul φ x y h c).trans ?_
    exact ((congrArg (Functor.OplaxMonoidal.η (ModuleCat.extendScalars ψ)).hom (hlin c)).trans
      ((ModuleCat.extendScalars_η_tmul ψ 1 c).trans (mul_one _))).symm
  rw [e]
  infer_instance

/-- Transport of fibres along an equality of points is the transition map along the identity. -/
lemma eqToHom_fiberModule_apply {x x' : F.obj (op (op A))} (h : x = x')
    (h' : F.map (𝟙 A).op.op x = x') (c : hα.fiberModule x) :
    (eqToHom (congrArg hα.fiberModule h)).hom c =
      (hα.fiberMap (𝟙 A) x x' h').hom (show hα.fiber x from c) := by
  subst h
  rw [fiberMap_id]
  rfl

/-- The quasi-coherent module of an affine morphism `α : G ⟶ F`: its value at `x ∈ F(A)` is the
algebra `fiber hα x` representing the fibre of `α` over `x`, as an `A`-module. -/
noncomputable def module : Module F where
  obj x := hα.fiberModule x
  baseChange φ x := asIso (hα.fiberBaseChangeMap φ x _ rfl)
  baseChange_id {A} x := by
    refine ModuleCat.ExtendScalars.hom_ext fun c ↦ ?_
    refine (hα.fiberBaseChangeMap_one_tmul _ x _ rfl c).trans ?_
    -- `erw`: the unitor is evaluated through the adjunction `homEquiv`, by definition.
    erw [ModuleCat.comp_apply, ModuleCat.extendScalarsId'_hom_app_one_tmul]
    exact (hα.eqToHom_fiberModule_apply (by simp) rfl c).symm
  baseChange_comp {A B C} φ ψ x := by
    refine ModuleCat.ExtendScalars.hom_ext fun c ↦ ?_
    refine (hα.fiberBaseChangeMap_one_tmul _ x _ rfl c).trans ?_
    -- `erw`: the elements `1 ⊗ (1 ⊗ c)` are typed in restrictions of scalars.
    erw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.extendScalarsComp'_hom_app_one_tmul, ModuleCat.ExtendScalars.map_tmul,
      asIso_hom, asIso_hom, fiberBaseChangeMap_one_tmul, fiberBaseChangeMap_one_tmul,
      eqToHom_fiberModule_apply _ (by simp [op_comp]) (by simp)]
    have key : hα.fiberMap (φ ≫ ψ) x _ rfl = hα.fiberMap φ x _ rfl ≫ hα.fiberMap ψ _ _ rfl ≫
        hα.fiberMap (𝟙 C) (F.map ψ.op.op (F.map φ.op.op x)) (F.map (φ ≫ ψ).op.op x) (by simp) :=
      fiber_hom_ext (by simp) (by simp [op_comp])
    rw [key]
    rfl

/-! ### The algebra structure -/

lemma module_obj (x : F.obj (op (op A))) : hα.module.obj x = hα.fiberModule x := rfl

lemma module_baseChange_hom_one_tmul (φ : A ⟶ B) (x : F.obj (op (op A)))
    (c : hα.fiberModule x) :
    (hα.module.baseChange φ x).hom ((1 : B) ⊗ₜ[A, (φ.hom : A →+* B)] c) =
      (hα.fiberMap φ x _ rfl).hom (show hα.fiber x from c) :=
  hα.fiberBaseChangeMap_one_tmul φ x _ rfl c

lemma module_baseChangeSemilinearMap_apply (φ : A ⟶ B) (x : F.obj (op (op A)))
    (c : hα.module.obj x) :
    hα.module.baseChangeSemilinearMap φ x c =
      (hα.fiberMap φ x _ rfl).hom (show hα.fiber x from c) :=
  (Module.baseChangeSemilinearMap_apply _ φ x c).trans (hα.module_baseChange_hom_one_tmul φ x c)

/-- The structure map `A ⟶ fiber hα x`, as an `A`-linear map. -/
noncomputable def moduleOneApp (x : F.obj (op (op A))) :
    (𝟙_ (Module F)).obj x ⟶ hα.module.obj x :=
  ModuleCat.ofHom (X := (𝟙_ (Module F)).obj x) (Y := hα.module.obj x)
    { toFun a := (hα.fiberι x).hom a
      map_add' := map_add _
      map_smul' := map_mul (hα.fiberι x).hom }

lemma moduleOneApp_apply (x : F.obj (op (op A))) (a : A) :
    hα.moduleOneApp x a = (hα.fiberι x).hom a :=
  rfl

/-- The multiplication of `fiber hα x`, as an `A`-linear map. -/
noncomputable def moduleMulApp (x : F.obj (op (op A))) :
    hα.module.obj x ⊗ hα.module.obj x ⟶ hα.module.obj x :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun c c' ↦ (show hα.fiber x from c) * (show hα.fiber x from c'))
    (fun c c' c'' ↦ add_mul (show hα.fiber x from c) c' c'')
    (fun a c c' ↦ mul_assoc ((hα.fiberι x).hom a) (show hα.fiber x from c) c')
    (fun c c' c'' ↦ mul_add (show hα.fiber x from c) c' c'')
    (fun a c c' ↦ mul_left_comm (show hα.fiber x from c) ((hα.fiberι x).hom a) c')

lemma moduleMulApp_tmul (x : F.obj (op (op A))) (c c' : hα.module.obj x) :
    hα.moduleMulApp x (c ⊗ₜ c') = (show hα.fiber x from c) * (show hα.fiber x from c') :=
  rfl

/-- The unit `𝒪_F ⟶ hα.module`, the structure maps `A ⟶ fiber hα x`. -/
noncomputable def moduleOne : 𝟙_ (Module F) ⟶ hα.module where
  app x := hα.moduleOneApp x
  naturality {A B} φ x := Module.naturality_of_baseChangeSemilinearMap φ x _ _ fun a ↦ by
    refine (congrArg (hα.moduleOneApp _)
      (Module.structureSheaf_baseChangeSemilinearMap_apply φ x a)).trans ?_
    rw [module_baseChangeSemilinearMap_apply]
    exact (congrArg (fun f ↦ f.hom a) (hα.fiberι_fiberMap φ x _ rfl)).symm

/-- The multiplication `hα.module ⊗ hα.module ⟶ hα.module` of the fibres. -/
noncomputable def moduleMul : hα.module ⊗ hα.module ⟶ hα.module where
  app x := hα.moduleMulApp x
  naturality {A B} φ x := Module.naturality_of_baseChangeSemilinearMap φ x _ _ fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul c c' =>
      rw [Module.tensorObj_baseChangeSemilinearMap_tmul]
      -- `erw`: the factors of the tensor product are values of `hα.module`, not syntactically
      -- `fiberModule`.
      erw [moduleMulApp_tmul, moduleMulApp_tmul, module_baseChangeSemilinearMap_apply,
        module_baseChangeSemilinearMap_apply, module_baseChangeSemilinearMap_apply]
      exact (map_mul (hα.fiberMap φ x _ rfl).hom (show hα.fiber x from c) c').symm

/-- The fibres of an affine morphism form a monoid in modules over `F`: its multiplication and
unit are pointwise those of the algebras `fiber hα x`. -/
noncomputable instance : MonObj hα.module where
  one := hα.moduleOne
  mul := hα.moduleMul
  one_mul := Module.hom_ext fun _ ↦ ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl
  mul_one := Module.hom_ext fun x ↦ ModuleCat.MonoidalCategory.tensor_ext fun c _ ↦
    mul_comm (show hα.fiber x from c) _
  mul_assoc := Module.hom_ext fun x ↦ ModuleCat.MonoidalCategory.tensor_ext₃' fun a b c ↦
    mul_assoc (show hα.fiber x from a) b c

noncomputable instance : IsCommMonObj hα.module where
  mul_comm := Module.hom_ext fun x ↦ ModuleCat.MonoidalCategory.tensor_ext fun a b ↦
    mul_comm (show hα.fiber x from b) a

/-- The commutative algebra over `F` of an affine morphism `α : G ⟶ F`. -/
noncomputable def commMon : CommMon (Module F) :=
  .mk hα.module

end IsAffineHom

end TauCeti.FunctorOfPoints
