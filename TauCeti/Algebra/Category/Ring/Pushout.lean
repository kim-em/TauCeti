/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.TensorProduct.Pi

/-!
# Pushouts of finite products in `CommRingCat`

If `Pᵢ = A' ⊗_A Bᵢ` are pushouts in `CommRingCat` along a common map `A → A'`, then `∏ Pᵢ` is the
pushout of `∏ Bᵢ` along `A → A'` (`TauCeti.isPushout_pi`), so faithful flatness of a map
`A → ∏ Bᵢ` passes to the cobase-changed map `A' → ∏ Pᵢ`, although the factors `A → Bᵢ` need not
be faithfully flat individually. Dually, pushing out a finite product decomposition `R ≅ ∏ Bᵢ`
along any `R → C` gives a finite product decomposition `C ≅ ∏ (C ⊗_R Bᵢ)`.

## Main statements

* `CommRingCat.bijective_pi_of_isPushout`: pushouts of a finite product decomposition of a ring
  give a finite product decomposition of the target.
* `RingHom.FaithfullyFlat.pi_of_isPushout`: cobase change in `CommRingCat` of a faithfully flat
  map into a finite product.
-/

public section

open CategoryTheory

universe u

namespace RingHom.FaithfullyFlat

/-- **Cobase change of a faithfully flat map into a finite product.** If `A → ∏ Bᵢ` is faithfully
flat and the squares `A ⟶ Bᵢ ⟶ Pᵢ`, `A ⟶ A' ⟶ Pᵢ` are pushouts in `CommRingCat`, then
`A' → ∏ Pᵢ` is faithfully flat. -/
theorem pi_of_isPushout {ι : Type*} [_root_.Finite ι] {A A' : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {f : ∀ i, A ⟶ B i} {g : A ⟶ A'} {inl : ∀ i, B i ⟶ P i}
    {inr : ∀ i, A' ⟶ P i} (hf : (RingHom.pi fun i ↦ (f i).hom).FaithfullyFlat)
    (h : ∀ i, IsPushout (f i) g (inl i) (inr i)) :
    (RingHom.pi fun i ↦ (inr i).hom).FaithfullyFlat := by
  let _ : Algebra A A' := g.hom.toAlgebra
  let _ (i : ι) : Algebra A (B i) := (f i).hom.toAlgebra
  let _ (i : ι) : Algebra A' (P i) := (inr i).hom.toAlgebra
  let _ (i : ι) : Algebra (B i) (P i) := (inl i).hom.toAlgebra
  let _ (i : ι) : Algebra A (P i) := ((inl i).hom.comp (f i).hom).toAlgebra
  let _ : Algebra (∀ i, B i) (∀ i, P i) :=
    (RingHom.pi fun i ↦ (inl i).hom.comp (Pi.evalRingHom (fun i ↦ B i) i)).toAlgebra
  -- All scalar towers hold by the definitions of the algebra structures, except `A → A' → Pᵢ`,
  -- which is the commutativity of the pushout squares. The action of `∏ Bᵢ` on `∏ Pᵢ` is the
  -- one of the algebra structure, not the pointwise action `Pi.smul'`; the two agree only up to
  -- unfolding, so it is named explicitly.
  have _ (i : ι) : IsScalarTower A (B i) (P i) := .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower A A' (P i) :=
    .of_algebraMap_eq fun a ↦ congrArg (fun φ ↦ φ.hom a) (h i).w
  have : @IsScalarTower A (∀ i, B i) (∀ i, P i) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : Algebra.IsPushout A (B i) A' (P i) :=
    CommRingCat.isPushout_iff_isPushout.mp (h i)
  have hpo := TauCeti.isPushout_pi (R := A) (R' := A') (S := fun i ↦ B i) (S' := fun i ↦ P i)
    fun _ _ ↦ rfl
  have := (TauCeti.faithfullyFlat_pi_iff_module _).mp hf
  exact (TauCeti.faithfullyFlat_pi_iff_module _).mpr
    (.of_linearEquiv _ _ hpo.symm.out.equiv.symm)

end RingHom.FaithfullyFlat

/-- **Pushouts of a finite product decomposition.** If `π : R → ∏ Bᵢ` is bijective and each `Pᵢ` is
the pushout of `πᵢ : R → Bᵢ` along `g : R → C`, then the maps `C → Pᵢ` identify `C` with
`∏ Pᵢ`. -/
theorem CommRingCat.bijective_pi_of_isPushout {ι : Type*} [_root_.Finite ι] {R C : CommRingCat.{u}}
    {B P : ι → CommRingCat.{u}} {π : ∀ i, R ⟶ B i}
    (hπ : Function.Bijective (RingHom.pi fun i ↦ (π i).hom))
    {g : R ⟶ C} {inl : ∀ i, B i ⟶ P i} {inr : ∀ i, C ⟶ P i}
    (h : ∀ i, IsPushout (π i) g (inl i) (inr i)) :
    Function.Bijective (RingHom.pi fun i ↦ (inr i).hom) := by
  classical
  cases nonempty_fintype ι
  let _ : Algebra R C := g.hom.toAlgebra
  let _ (i : ι) : Algebra R (B i) := (π i).hom.toAlgebra
  let _ (i : ι) : Algebra C (P i) := (inr i).hom.toAlgebra
  let _ (i : ι) : Algebra (B i) (P i) := (inl i).hom.toAlgebra
  let _ (i : ι) : Algebra R (P i) := ((inr i).hom.comp g.hom).toAlgebra
  have _ (i : ι) : IsScalarTower R C (P i) := .of_algebraMap_eq fun _ ↦ rfl
  have _ (i : ι) : IsScalarTower R (B i) (P i) :=
    .of_algebraMap_eq fun r ↦ (congrArg (fun φ ↦ φ.hom r) (h i).w).symm
  have hpo (i : ι) : Algebra.IsPushout R C (B i) (P i) :=
    (CommRingCat.isPushout_iff_isPushout.mp (h i).flip)
  -- `C ≃ C ⊗ R ≃ C ⊗ ∏ Bᵢ ≃ ∏ (C ⊗ Bᵢ) ≃ ∏ Pᵢ`, sending `c` to `(inr i c)ᵢ`.
  let eR : R ≃ₗ[R] ∀ i, B i :=
    LinearEquiv.ofBijective (LinearMap.pi fun i ↦ Algebra.linearMap R (B i)) hπ
  let e : C ≃ₗ[R] ∀ i, P i :=
    (TensorProduct.rid R C).symm ≪≫ₗ eR.lTensor C ≪≫ₗ TensorProduct.piRight R R C (fun i ↦ B i) ≪≫ₗ
      LinearEquiv.piCongrRight fun i ↦ ((hpo i).equiv).toLinearEquiv.restrictScalars R
  convert e.bijective using 1
  ext c i
  have h1 : eR 1 i = 1 := map_one (π i).hom
  simp [e, h1, Algebra.IsPushout.equiv_tmul, RingHom.algebraMap_toAlgebra]
