/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Tannaka.Hull.Equivalence
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Coalgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Reconstruction of an abelian category with a fibre functor as finite comodules

Let $`K` be a field, $`C` an essentially small abelian $`K`-linear category and $`\omega` a functor
from $`C` to {name}`ModuleCat` $`K` a $`K`-linear, exact and faithful functor with
finite-dimensional values. This file proves that the lift $`\omega`, namely
{name}`CategoryTheory.Functor.toReconstructionComodule` $`\omega` (a functor from $`C` to
$`\operatorname{FGComoduleCat}(K, B)`) of $`\omega` to finite comodules over its coalgebra $`B` =
{name}`CategoryTheory.Functor.ReconstructionCoalgebra` $`\omega` is an equivalence of categories
({forward}`CategoryTheory.Functor.reconstructionEquivalence`). Its composite with the forgetful
functor to vector spaces is $`\omega`
({name}`CategoryTheory.Functor.toReconstructionComoduleCompForget₂Iso`). No tensor structure on
$`C`, and no semisimplicity, is used.

The proof combines the finite case with filtered descent. On the hull $`\langle X_s\rangle` of a
stage, $`\omega` identifies $`\langle X_s\rangle` with finite modules over $`A_s` =
{name}`CategoryTheory.Functor.hullAlgebra` $`\omega` $`X_s`
({name}`CategoryTheory.Functor.hullEquivalence`), and $`A_s`-modules are $`A_s^\vee`-comodules. A
finite $`B`-comodule descends to a comodule over some $`A_s^\vee`
({name}`TauCeti.Comodule.exists_comoduleFactor_ofCoalgHom`), hence comes from an object of
$`\langle X_s\rangle`; a morphism of $`B`-comodules between objects of $`\langle X_s\rangle` is a
morphism of $`A_t^\vee`-comodules for a larger stage $`t`
({name}`TauCeti.Comodule.Hom.exists_map_lTensor_comp_coact_eq`), hence comes from a morphism of
$`\langle X_t\rangle`.

For a fibre functor $`w` from $`C` to {name}`FGModuleCat` $`K`, apply this to
$`w` composed with {name}`CategoryTheory.forget₂` from {name}`FGModuleCat` $`K` to
{name}`ModuleCat` $`K`.

## Main results

* {forward}`CategoryTheory.Functor.reconstructionEquivalence`: the equivalence between $`C` and
  $`\operatorname{FGComoduleCat}(K, \operatorname{ReconstructionCoalgebra}(\omega))`, whose functor
  is {name}`CategoryTheory.Functor.toReconstructionComodule`.

## References

* P. Deligne, J. S. Milne, _Tannakian categories_, Proposition 2.14 and its proof.
* A. Huber, S. Müller-Stach, _Periods and Nori motives_, Propositions 7.4.1–7.4.2.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.Tannaka
open scoped TensorProduct

universe w v u

namespace CategoryTheory.Functor

attribute [local instance] Abelian.hasFiniteBiproducts natEndModule

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]

/-- The lift of {lean}`ω` to comodules is faithful. -/
instance [ω.Faithful] : ω.toReconstructionComodule.Faithful :=
  Functor.Faithful.of_comp_iso ω.toReconstructionComoduleCompForget₂Iso

variable [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]

/-- The lift of {lean}`ω` to comodules is full. -/
instance : ω.toReconstructionComodule.Full where
  map_surjective {Y Y'} φ := by
    obtain ⟨s, h, h'⟩ := exists_subquotientHull_smallModelBiproduct Y Y'
    obtain ⟨t, hst, ht⟩ := ω.exists_le_map_comp_reconstructionStageComodule_coact_eq
      h h' φ.hom.toLinearMap φ.hom.map_coact
    have hφ := (ω.map_comp_reconstructionStageComodule_coact_iff _ _ _).1 ht
    let φ' : (ω.hullModuleFunctor (smallModelBiproduct C t)).obj ⟨Y, _⟩ ⟶
        (ω.hullModuleFunctor (smallModelBiproduct C t)).obj ⟨Y', _⟩ :=
      ObjectProperty.homMk (ModuleCat.ofHom
        { toFun := φ.hom.toLinearMap
          map_add' := φ.hom.toLinearMap.map_add
          map_smul' η y := by
            have := LinearMap.congr_fun (hφ (ω.hullEndAlgEquiv _ η)) y
            rw [hullAction_hullEndAlgEquiv, hullAction_hullEndAlgEquiv] at this
            -- `η` acts on the fibres through its components (`natEndModule_smul`).
            exact this })
    obtain ⟨g, hg⟩ := (ω.hullModuleFunctor (smallModelBiproduct C t)).map_surjective φ'
    refine ⟨g.hom, ?_⟩
    ext y
    exact (ω.hullModuleFunctor_map_hom_hom_apply g y).symm.trans
      (congrArg (fun ψ ↦ ψ.hom.hom y) hg)

/-- Every finite comodule over the coalgebra of {lean}`ω` is isomorphic to the comodule of an object
of {lean}`C`. -/
instance : ω.toReconstructionComodule.EssSurj where
  mem_essImage M := by
    let := Module.addCommMonoidToAddCommGroup K (M := M)
    obtain ⟨s, σ, hσ⟩ := ω.exists_reconstructionStage_comodule M
    -- Unfold `ReconstructionStage` to view `σ` as a comodule over the convolution dual,
    -- so the algebra-action dictionary applies.
    let : Comodule K (ConvolutionDual K (ω.hullAlgebra (smallModelBiproduct C s))) M := σ
    let ρ := (Comodule.algebraAction (R := K) (A := ω.hullAlgebra (smallModelBiproduct C s))
      (M := M)).comp (ω.hullEndAlgEquiv (smallModelBiproduct C s)).toAlgHom
    let : Module (End ((subquotientHull (smallModelBiproduct C s)).ι ⋙ ω)) M :=
      Module.compHom M ρ.toRingHom
    have action_smul (η : End ((subquotientHull (smallModelBiproduct C s)).ι ⋙ ω))
        (m : M) : η • m = ρ η m := rfl
    have : IsScalarTower K (End ((subquotientHull (smallModelBiproduct C s)).ι ⋙ ω)) M :=
      IsScalarTower.of_algebraMap_smul fun c m ↦ by
        rw [action_smul, AlgHom.commutes, Module.algebraMap_end_apply]
    have : Module.Finite (End ((subquotientHull (smallModelBiproduct C s)).ι ⋙ ω)) M :=
      Module.Finite.of_restrictScalars_finite K _ M
    obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (F := ω.hullModuleFunctor (smallModelBiproduct C s)) (FGModuleCat.of _ M)
    let e' : ((subquotientHull (smallModelBiproduct C s)).ι ⋙ ω).obj Y ≃ₗ[
        End ((subquotientHull (smallModelBiproduct C s)).ι ⋙ ω)] M :=
      FGModuleCat.isoToLinearEquiv e
    let ℓ : ω.obj Y.obj ≃ₗ[K] M := e'.restrictScalars K
    have key : TensorProduct.map ℓ.toLinearMap LinearMap.id ∘ₗ
        (ω.reconstructionStageComodule Y.property).coact = σ.coact ∘ₗ ℓ.toLinearMap := by
      have := (Comodule.map_coact_ofAlgebraAction_iff (ω.hullAction Y.property)
        (Comodule.algebraAction (R := K) (A := ω.hullAlgebra (smallModelBiproduct C s)) (M := M))
        ℓ.toLinearMap).2 fun a ↦ LinearMap.ext fun y ↦ by
          obtain ⟨η, rfl⟩ := (ω.hullEndAlgEquiv (smallModelBiproduct C s)).surjective a
          rw [LinearMap.comp_apply, hullAction_hullEndAlgEquiv]
          -- On both sides `η` acts by `natEndModule` and through `ρ`: this is the
          -- `End`-linearity of `e'`.
          exact e'.map_smul η y
      rwa [Comodule.ofAlgebraAction_algebraAction] at this
    refine ⟨Y.obj, ⟨FGComoduleCat.isoOfLinearEquiv ℓ ?_⟩⟩
    rw [coact_toReconstructionComodule_obj, ← hσ, LinearMap.comp_assoc]
    exact ω.map_comp_reconstructionComodule_coact_of_stage Y.property σ key

/-- The lift of {lean}`ω` to comodules is an equivalence of categories. -/
instance : ω.toReconstructionComodule.IsEquivalence where

/-- *Reconstruction of an abelian category from a fibre functor.* For a field {lean}`K`, an
essentially small abelian {lean}`K`-linear category {lean}`C` and a {lean}`K`-linear, exact and
faithful functor {lean}`ω` from {lean}`C` to finite-dimensional vector spaces, {lean}`C` is
equivalent to the category of finite comodules over the coalgebra {lean}`ω.ReconstructionCoalgebra`.
The functor of the equivalence is {lean}`ω.toReconstructionComodule`, whose underlying vector spaces
are the values of {lean}`ω` ({name}`CategoryTheory.Functor.toReconstructionComoduleCompForget₂Iso`).
The body is exposed so that the functor of the equivalence is definitionally
{lean}`ω.toReconstructionComodule`, as the structures transported along the equivalence require. -/
@[expose]
noncomputable def reconstructionEquivalence :
    C ≌ FGComoduleCat.{u, u, u} K ω.ReconstructionCoalgebra :=
  ω.toReconstructionComodule.asEquivalence

/-- The functor of {name}`reconstructionEquivalence` is the lift of {lean}`ω` to comodules. -/
@[simp]
theorem reconstructionEquivalence_functor :
    ω.reconstructionEquivalence.functor = ω.toReconstructionComodule :=
  (rfl)

end CategoryTheory.Functor
